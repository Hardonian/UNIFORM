from __future__ import annotations

import argparse
import json
import platform
import subprocess
import sys
from collections.abc import Mapping
from fractions import Fraction
from pathlib import Path
from typing import Any

from . import __version__, workbench
from .algebraic import certify_algebraic_profile, load_algebraic_profile
from .cert_ops import (
    diff_certificates,
    doctor_fix_suggestions,
    export_certificate_latex,
    parse_gambit_nfg_file,
    run_benchmark_suite,
    scaffold_project,
    verify_cert_paths,
)
from .grid import periodic_grid_search, write_grid_csv
from .io import (
    atomic_write_text,
    dump_json,
    load_absorption_path,
    load_json,
    load_polytope_families,
    load_quitting_game,
    load_stationary_profile,
    load_stochastic_game,
)
from .lean_exporter import (
    export_farkas_lean,
    export_lean_certificate,
    export_sturm_lean,
    resolve_namespace,
)
from .polytopes import iterate_essential_aps
from .proofs import FarkasCertificate, SmtProofTrace
from .quitting import (
    Profile,
    QuittingGame,
    finite_horizon_certificate,
    normalize_profile,
    periodic_regret_certificate,
)
from .rational import parse_rational, rational_text
from .repro import run_repro
from .screening import verify_screen_document
from .server import _doctor_diagnostics, start_server
from .smt import export_periodic_qfnra, independently_check_model
from .solver import (
    build_solver_artifact,
    build_stochastic_solver_artifact,
    campaign_summary,
    persist_solver_artifact,
)
from .stochastic_smt import (
    export_discounted_stationary_qfnra,
    independently_check_stochastic_model,
)


def _profile(game_path: str, profile_path: str) -> tuple[QuittingGame, Profile]:
    game = load_quitting_game(game_path)
    data = load_json(profile_path)
    raw = data.get("profile") if isinstance(data, dict) else data
    if not isinstance(raw, list):
        raise TypeError("profile file must be an array or an object with a profile array")
    return game, normalize_profile(game, raw)


def _bounded_int(text: str) -> int:
    if len(text) > 21 or abs(int(text)).bit_length() > 64:
        raise ValueError("integer limit")
    return int(text)


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="uniform",
        description="Exact UNIFORM Lab research tools. Append --json or --jsonl to any command.",
    )
    parser.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)
    validate = sub.add_parser("validate-game", help="strictly validate a quitting-game JSON file")
    validate.add_argument("game")

    periodic = sub.add_parser("periodic", help="certify exact bounded-period regret")
    periodic.add_argument("game")
    periodic.add_argument("profile")
    periodic.add_argument("--output")

    algebraic = sub.add_parser(
        "algebraic-periodic", help="certify a periodic profile over one exact algebraic root"
    )
    algebraic.add_argument("game")
    algebraic.add_argument("profile")
    algebraic.add_argument("--output")

    grid = sub.add_parser("grid", help="exhaustively search an exact rational profile grid")
    grid.add_argument("game")
    grid.add_argument("--denominator", type=_bounded_int, required=True)
    grid.add_argument("--period", type=_bounded_int, required=True)
    grid.add_argument("--keep", type=_bounded_int, default=10)
    grid.add_argument("--max-profiles", type=_bounded_int)
    grid.add_argument("--shard-index", type=_bounded_int, default=0)
    grid.add_argument("--shard-count", type=_bounded_int, default=1)
    grid.add_argument("--output")
    grid.add_argument("--csv")

    horizon = sub.add_parser("horizon", help="compute an exact finite-horizon certificate")
    horizon.add_argument("game")
    horizon.add_argument("profile")
    horizon.add_argument("horizon", type=_bounded_int)
    horizon.add_argument("--start-phase", type=_bounded_int, default=0)

    smt = sub.add_parser("smt", help="export bounded-period QF_NRA")
    smt.add_argument("game")
    smt.add_argument("--period", type=_bounded_int, required=True)
    smt.add_argument("--epsilon", default="0")
    smt.add_argument("--output", required=True)

    solve = sub.add_parser("solve", help="run z3/cvc5 and stamp the result")
    solve.add_argument("smt_file")
    solve.add_argument("--solver", choices=("z3", "cvc5"), required=True)
    solve.add_argument("--timeout", type=float, default=60)
    solve.add_argument("--proof", action="store_true")
    solve.add_argument("--game")
    solve.add_argument("--period", type=_bounded_int)
    solve.add_argument("--epsilon", default="0")
    solve.add_argument("--output-dir")

    campaign = sub.add_parser(
        "solve-campaign", help="export, run, stamp, and cross-check a bounded solver campaign"
    )
    campaign.add_argument("game")
    campaign.add_argument("--period", type=_bounded_int, required=True)
    campaign.add_argument("--epsilon", default="0")
    campaign.add_argument("--solvers", choices=("z3", "cvc5"), nargs="+", default=["z3", "cvc5"])
    campaign.add_argument("--timeout", type=float, default=60)
    campaign.add_argument("--proof", action="store_true")
    campaign.add_argument("--output-dir", required=True)
    campaign.add_argument("--resume", action="store_true")

    check = sub.add_parser("check-model", help="independently check a rational SAT model")
    check.add_argument("game")
    check.add_argument("model")
    check.add_argument("--period", type=_bounded_int, required=True)
    check.add_argument("--epsilon", default="0")

    stochastic_smt = sub.add_parser(
        "stochastic-smt", help="export discounted stationary stochastic-game QF_NRA"
    )
    stochastic_smt.add_argument("game")
    stochastic_smt.add_argument("--beta", default="9/10")
    stochastic_smt.add_argument("--epsilon", default="0")
    stochastic_smt.add_argument("--output", required=True)

    stochastic_campaign = sub.add_parser(
        "stochastic-solve-campaign",
        help="run and independently check a discounted stationary solver campaign",
    )
    stochastic_campaign.add_argument("game")
    stochastic_campaign.add_argument("--beta", default="9/10")
    stochastic_campaign.add_argument("--epsilon", default="0")
    stochastic_campaign.add_argument(
        "--solvers", choices=("z3", "cvc5"), nargs="+", default=["z3", "cvc5"]
    )
    stochastic_campaign.add_argument("--timeout", type=float, default=60)
    stochastic_campaign.add_argument("--proof", action="store_true")
    stochastic_campaign.add_argument("--output-dir", required=True)
    stochastic_campaign.add_argument("--resume", action="store_true")

    stochastic_check = sub.add_parser(
        "stochastic-check-model", help="independently check a rational stochastic SAT model"
    )
    stochastic_check.add_argument("game")
    stochastic_check.add_argument("model")
    stochastic_check.add_argument("--beta", default="9/10")
    stochastic_check.add_argument("--epsilon", default="0")

    screen = sub.add_parser("verify-screen", help="verify Rust screening output exactly")
    screen.add_argument("screen_file")

    path_check = sub.add_parser("path-check", help="check a finite symbolic absorption path")
    path_check.add_argument("game")
    path_check.add_argument("path")
    path_check.add_argument("--epsilon", default="0")

    aps = sub.add_parser(
        "aps-polytopes", help="iterate the exact rational-polytope essential APS operator"
    )
    aps.add_argument("game")
    aps.add_argument("sets")
    aps.add_argument("--steps", type=_bounded_int, default=1)
    aps.add_argument("--output")

    stochastic = sub.add_parser(
        "stochastic", help="exact discounted and finite-horizon stochastic-game checks"
    )
    stochastic.add_argument("game")
    stochastic.add_argument("profile")
    stochastic.add_argument("--beta", default="9/10")
    stochastic.add_argument("--horizon", type=_bounded_int, default=10)

    sub.add_parser("environment", help="print reproducibility-relevant runtime metadata")

    serve = sub.add_parser("serve", help="launch the local interactive research workbench")
    serve.add_argument("--host", default="127.0.0.1")
    serve.add_argument("--port", type=_bounded_int, default=8080)
    serve.add_argument("--open", action="store_true", help="open web browser automatically")

    workbench.register(sub)
    sub.add_parser(
        "mcp-serve",
        help="run the stdio JSON-RPC 2.0 Model Context Protocol (MCP) server",
    )

    doctor_p = sub.add_parser(
        "doctor", help="run comprehensive toolchain and environment diagnostics"
    )
    doctor_p.add_argument("--fix", action="store_true", help="print actionable install commands")
    doctor_p.add_argument("--json", action="store_true", help="emit JSON diagnostics")

    cert_verify_p = sub.add_parser(
        "cert-verify", help="verify one or more uniform-cert-v1 JSON certificates"
    )
    cert_verify_p.add_argument("certificates", nargs="+")
    cert_verify_p.add_argument("--json", action="store_true")

    cert_diff_p = sub.add_parser(
        "cert-diff", help="compute exact rational, Sturm, and provenance diff of two certificates"
    )
    cert_diff_p.add_argument("left")
    cert_diff_p.add_argument("right")
    cert_diff_p.add_argument("--json", action="store_true")

    bench_p = sub.add_parser("bench", help="run the repository exact-certificate benchmark suite")
    bench_p.add_argument("action", nargs="?", choices=["run"])
    bench_p.add_argument("--generate", action="store_true")
    bench_p.add_argument("--markdown", action="store_true")
    bench_p.add_argument("--json", action="store_true")

    gambit_p = sub.add_parser(
        "interop-gambit", help="parse a Gambit .nfg file into exact UNIFORM IR"
    )
    gambit_p.add_argument("nfg_file")
    gambit_p.add_argument("--output")

    latex_p = sub.add_parser(
        "export-latex", help="export a uniform-cert-v1 certificate as publication-ready LaTeX"
    )
    latex_p.add_argument("certificate")
    latex_p.add_argument("--output")

    init_p = sub.add_parser("init", help="scaffold a starter UNIFORM quitting-game project")
    init_p.add_argument("directory")
    init_p.add_argument("--name", default="MyQuittingGame")
    init_p.add_argument("--players", type=_bounded_int, default=3)

    repro_p = sub.add_parser(
        "repro", help="run cross-platform UNIFORM verification gates (Windows/Linux/macOS)"
    )
    repro_p.add_argument("--full", action="store_true", help="Include build and test gates")
    repro_p.add_argument("--skip-lean", action="store_true")
    repro_p.add_argument("--skip-rust", action="store_true")
    repro_p.add_argument("--skip-pytest", action="store_true")
    repro_p.add_argument("--json", action="store_true")

    export_lean = sub.add_parser(
        "export-lean", help="export a Lean 4 exact-arithmetic certificate file"
    )
    export_lean.add_argument("game")
    export_lean.add_argument("profile")
    export_lean.add_argument("--output")
    export_lean.add_argument("--module-name", default=None)
    export_lean.add_argument("--game-name", default=None)

    export_farkas = sub.add_parser(
        "export-lean-farkas",
        help="export a semantic Lean 4 infeasibility proof from a Farkas certificate JSON",
    )
    export_farkas.add_argument("farkas_json")
    export_farkas.add_argument("--output")
    export_farkas.add_argument("--module-name", default="Uniform.Generated.FarkasCert")

    export_sturm = sub.add_parser(
        "export-lean-sturm",
        help="export a semantic Lean 4 unique-real-root theorem backed by SturmSoundness",
    )
    export_sturm.add_argument(
        "--coeffs",
        required=True,
        help="Comma-separated ascending rational coefficients, e.g. '-1,1,1'",
    )
    export_sturm.add_argument("--lo", required=True)
    export_sturm.add_argument("--hi", required=True)
    export_sturm.add_argument("--output")
    export_sturm.add_argument("--module-name", default="Uniform.Generated.SturmRootCert")

    proof_check = sub.add_parser(
        "proof-check",
        help="verify a Farkas certificate or structurally audit an SMT proof trace",
    )
    proof_check.add_argument("proof_file")

    eliminate = sub.add_parser(
        "eliminate",
        help="exact symbolic resultant elimination and characteristic polynomial derivation",
    )
    eliminate.add_argument("game")
    eliminate.add_argument("--output")

    bivariate = sub.add_parser(
        "bivariate-prune", help="exact 2D branch-and-prune interval root exclusion"
    )
    bivariate.add_argument("game")
    bivariate.add_argument("--domain-lo", default="1/100")
    bivariate.add_argument("--domain-hi", default="99/100")
    bivariate.add_argument("--max-evaluations", type=_bounded_int, default=500)
    bivariate.add_argument("--min-width", default="1/256")
    bivariate.add_argument("--output")

    proof_check.add_argument("--type", choices=("smt", "farkas"), default="smt")
    proof_check.add_argument("--output")
    sub.add_parser("autopilot").add_argument("game", type=Path)
    sub.add_parser("shell", help="Textual grid monitor").add_argument("game", nargs="?", type=Path)
    completion = sub.add_parser("completion")
    completion.add_argument("shell", choices=["bash", "zsh", "fish", "powershell"])
    pipeline = sub.add_parser("verify-pipeline")
    pipeline.add_argument("game", type=Path)
    completion.set_defaults(words=" ".join(sorted(sub.choices)))
    return parser


def _run(argv: list[str] | None = None, *, structured: bool = False, events: Any = None) -> int:
    args = _parser().parse_args(argv)
    if structured:
        args.json = True
    if args.command == "mcp-serve":
        from .mcp import serve

        return serve(sys.stdin.buffer, sys.stdout)
    if args.command == "shell":
        from .terminal import dashboard

        try:
            dashboard(args.game).run()
        except (RuntimeError, ValueError, OSError) as exc:
            print(exc, file=sys.stderr)
            return 2
        return 0
    if args.command == "completion":
        words = args.words
        print(
            {
                "bash": f"complete -W '{words}' uniform",
                "zsh": f"#compdef uniform\\n_arguments '1:command:({words})'".replace("\\n", "\n"),
                "fish": f"complete -c uniform -f -a '{words}'",
                "powershell": "Register-ArgumentCompleter -Native -CommandName uniform "
                + "{ param($wordToComplete) '"
                + words
                + "' -split ' ' | "
                + 'Where-Object { $_ -like "$wordToComplete*" } }',
            }[args.shell]
        )
        return 0
    if args.command in ("verify-pipeline", "autopilot"):
        from .pipeline import autopilot, pipeline

        result = (autopilot if args.command == "autopilot" else pipeline)(args.game)
        print(dump_json(result))
        return 0 if result["ok"] else 1
    if hasattr(args, "handler"):
        return workbench.render(args)
    if args.command == "validate-game":
        game = load_quitting_game(args.game)
        print(
            dump_json(
                {
                    "valid": True,
                    "players": game.players,
                    "absorbing_outcomes": len(game.payoffs),
                    "pure_instant_equilibria": list(game.pure_instant_equilibria()),
                }
            ),
            end="",
        )
        return 0
    if args.command == "periodic":
        game, profile = _profile(args.game, args.profile)
        payload = periodic_regret_certificate(game, profile).to_dict()
        text = dump_json(payload, args.output)
        if args.output is None:
            print(text, end="")
        return 0
    if args.command == "algebraic-periodic":
        game = load_quitting_game(args.game)
        data = load_json(args.profile)
        if not isinstance(data, Mapping):
            raise TypeError("algebraic profile file must contain an object")
        field, algebraic_profile = load_algebraic_profile(game, data)
        algebraic_certificate = certify_algebraic_profile(game, field, algebraic_profile)
        text = dump_json(algebraic_certificate.to_dict(), args.output)
        if args.output is None:
            print(text, end="")
        return 0 if algebraic_certificate.exact_equilibrium_in_scope else 2
    if args.command == "grid":
        game = load_quitting_game(args.game)
        grid_result = periodic_grid_search(
            game,
            args.denominator,
            args.period,
            keep=args.keep,
            max_profiles=args.max_profiles,
            shard_index=args.shard_index,
            shard_count=args.shard_count,
        )
        if args.csv is not None:
            write_grid_csv(grid_result, args.csv)
        text = dump_json(grid_result.to_dict(), args.output)
        if args.output is None:
            print(text, end="")
        return 0
    if args.command == "horizon":
        game, profile = _profile(args.game, args.profile)
        horizon_certificate = finite_horizon_certificate(
            game, profile, args.horizon, start_phase=args.start_phase
        )
        print(
            dump_json(
                {
                    "schema": "uniform.horizon-certificate/v1",
                    "evaluation": "absorption payoff by H; continuation payoff at boundary",
                    "horizon": horizon_certificate.horizon,
                    "start_phase": horizon_certificate.start_phase,
                    "value": [rational_text(x) for x in horizon_certificate.value],
                    "best_deviation_value": [
                        rational_text(x) for x in horizon_certificate.best_deviation_value
                    ],
                    "regret": [rational_text(x) for x in horizon_certificate.regret],
                    "maximum_regret": rational_text(horizon_certificate.maximum_regret),
                }
            ),
            end="",
        )
        return 0
    if args.command == "smt":
        game = load_quitting_game(args.game)
        epsilon = parse_rational(args.epsilon, field="epsilon")
        atomic_write_text(args.output, export_periodic_qfnra(game, args.period, epsilon))
        print(args.output)
        return 0
    if args.command == "solve":
        optional_game = load_quitting_game(args.game) if args.game is not None else None
        if optional_game is not None and args.period is None:
            raise ValueError("--period is required when --game is supplied")
        artifact = build_solver_artifact(
            args.smt_file,
            args.solver,
            timeout=args.timeout,
            produce_proof=args.proof,
            game=optional_game,
            period=args.period,
            epsilon=parse_rational(args.epsilon, field="epsilon"),
        )
        if args.output_dir is not None:
            persist_solver_artifact(artifact, args.output_dir)
        print(dump_json(artifact.to_dict(include_raw=args.output_dir is None)), end="")
        return 0 if artifact.run.status in {"sat", "unsat", "unknown"} else 2
    if args.command == "solve-campaign":
        game = load_quitting_game(args.game)
        epsilon = parse_rational(args.epsilon, field="epsilon")
        output = Path(args.output_dir)
        output.mkdir(parents=True, exist_ok=True)
        query = output / "query.smt2"
        atomic_write_text(query, export_periodic_qfnra(game, args.period, epsilon))
        artifacts = []
        for solver in dict.fromkeys(args.solvers):
            artifact = build_solver_artifact(
                query,
                solver,
                timeout=args.timeout,
                resume=args.resume,
                produce_proof=args.proof,
                game=game,
                period=args.period,
                epsilon=epsilon,
            )
            artifacts.append(artifact)
            persist_solver_artifact(artifact, output)
            if events is not None:
                print(
                    json.dumps({"event": "solver", "result": artifact.to_dict(include_raw=False)}),
                    file=events,
                    flush=True,
                )
        summary = campaign_summary(artifacts)
        summary_path = output / "campaign.json"
        dump_json(summary, summary_path)
        print(dump_json(summary), end="")
        if any(artifact.run.status in {"error", "missing"} for artifact in artifacts):
            return 2
        return 0 if summary["decisive_solvers_agree"] else 3
    if args.command == "check-model":
        game = load_quitting_game(args.game)
        text = Path(args.model).read_text(encoding="utf-8")
        model, profile, valid = independently_check_model(
            game, args.period, parse_rational(args.epsilon, field="epsilon"), text
        )
        print(
            dump_json(
                {
                    "solver_status": model.status,
                    "independently_valid": valid,
                    "profile": [[rational_text(x) for x in phase] for phase in profile],
                    "unparsed_algebraic_values": model.algebraic_or_unknown,
                }
            ),
            end="",
        )
        return 0 if valid else 2
    if args.command == "stochastic-smt":
        stochastic_game = load_stochastic_game(args.game)
        beta = parse_rational(args.beta, field="beta")
        epsilon = parse_rational(args.epsilon, field="epsilon")
        atomic_write_text(
            args.output, export_discounted_stationary_qfnra(stochastic_game, beta, epsilon)
        )
        print(args.output)
        return 0
    if args.command == "stochastic-solve-campaign":
        stochastic_game = load_stochastic_game(args.game)
        beta = parse_rational(args.beta, field="beta")
        epsilon = parse_rational(args.epsilon, field="epsilon")
        output = Path(args.output_dir)
        output.mkdir(parents=True, exist_ok=True)
        query = output / "query.smt2"
        atomic_write_text(query, export_discounted_stationary_qfnra(stochastic_game, beta, epsilon))
        artifacts = []
        for solver in dict.fromkeys(args.solvers):
            artifact = build_stochastic_solver_artifact(
                query,
                solver,
                game=stochastic_game,
                beta=beta,
                epsilon=epsilon,
                timeout=args.timeout,
                resume=args.resume,
                produce_proof=args.proof,
            )
            artifacts.append(artifact)
            persist_solver_artifact(artifact, output)
            if events is not None:
                print(
                    json.dumps({"event": "solver", "result": artifact.to_dict(include_raw=False)}),
                    file=events,
                    flush=True,
                )
        summary = campaign_summary(artifacts)
        dump_json(summary, output / "campaign.json")
        print(dump_json(summary), end="")
        if any(artifact.run.status in {"error", "missing"} for artifact in artifacts):
            return 2
        return 0 if summary["decisive_solvers_agree"] else 3
    if args.command == "stochastic-check-model":
        stochastic_game = load_stochastic_game(args.game)
        beta = parse_rational(args.beta, field="beta")
        epsilon = parse_rational(args.epsilon, field="epsilon")
        model_text = Path(args.model).read_text(encoding="utf-8")
        model, stationary_profile, valid = independently_check_stochastic_model(
            stochastic_game, beta, epsilon, model_text
        )
        print(
            dump_json(
                {
                    "schema": "uniform.stochastic-model-check/v1",
                    "solver_status": model.status,
                    "independently_valid": valid,
                    "beta": rational_text(beta),
                    "epsilon": rational_text(epsilon),
                    "profile": [
                        [
                            [rational_text(value) for value in probabilities]
                            for probabilities in state_profile
                        ]
                        for state_profile in stationary_profile
                    ],
                    "unparsed_algebraic_values": model.algebraic_or_unknown,
                }
            ),
            end="",
        )
        return 0 if valid else 2
    if args.command == "verify-screen":
        document = load_json(args.screen_file)
        if not isinstance(document, dict):
            raise TypeError("screen file must be a JSON object")
        games = verify_screen_document(document)
        print(
            dump_json(
                {
                    "schema": "uniform.screen-verification/v1",
                    "verified_candidates": len(games),
                    "check": "absence of pure equilibrium in the one-shot continuation-payoff game",
                    "global_nonexistence_claim": False,
                }
            ),
            end="",
        )
        return 0
    if args.command == "path-check":
        game = load_quitting_game(args.game)
        path = load_absorption_path(game, args.path)
        structural = path.check()
        sequential = path.sequential_epsilon_check(parse_rational(args.epsilon, field="epsilon"))
        print(
            dump_json(
                {
                    "schema": "uniform.absorption-path-check/v1",
                    "structurally_valid": structural.valid,
                    "structural_errors": structural.errors,
                    "sequentially_epsilon_perfect": sequential.valid,
                    "sequential_violations": sequential.violations,
                    "epsilon": rational_text(sequential.epsilon),
                }
            ),
            end="",
        )
        return 0 if structural.valid and sequential.valid else 2
    if args.command == "aps-polytopes":
        game = load_quitting_game(args.game)
        initial = load_polytope_families(game, args.sets)
        aps_result = iterate_essential_aps(game, initial, args.steps)
        text = dump_json(aps_result.to_dict(), args.output)
        if args.output is None:
            print(text, end="")
        return 0
    if args.command == "stochastic":
        stochastic_game = load_stochastic_game(args.game)
        stationary_profile = load_stationary_profile(stochastic_game, args.profile)
        beta = parse_rational(args.beta, field="beta")
        values = stochastic_game.discounted_values(stationary_profile, beta)
        discounted_regret = stochastic_game.discounted_stationary_regret(stationary_profile, beta)
        horizon_regret = stochastic_game.finite_horizon_regret(stationary_profile, args.horizon)

        def matrix(value: tuple[tuple[Fraction, ...], ...]) -> list[list[str]]:
            return [[rational_text(entry) for entry in row] for row in value]

        print(
            dump_json(
                {
                    "schema": "uniform.stochastic-certificate/v1",
                    "beta": rational_text(beta),
                    "discounted_values": matrix(values),
                    "discounted_stationary_regret": matrix(discounted_regret),
                    "horizon": args.horizon,
                    "finite_horizon_regret": matrix(horizon_regret),
                }
            ),
            end="",
        )
        return 0
    if args.command == "environment":
        from .solver import preflight_solver_diagnostics

        solver_diag = preflight_solver_diagnostics(("z3", "cvc5"))
        print(
            json.dumps(
                {
                    "python": sys.version,
                    "implementation": platform.python_implementation(),
                    "platform": platform.platform(),
                    "solvers": {
                        solver: {
                            "command_line": info["executable"],
                            "python_binding": info["python_binding"],
                            "backend": info["backend"],
                            "source": info["source"],
                            "version": info["version"],
                            "available": info["available"],
                            "env_var": info["env_var"],
                        }
                        for solver, info in solver_diag.items()
                    },
                },
                indent=2,
            )
        )
        return 0
    if args.command == "serve":
        start_server(host=args.host, port=args.port, open_browser=args.open)
        return 0
    if args.command == "doctor":
        diagnostics = _doctor_diagnostics()
        fixes = doctor_fix_suggestions(diagnostics)
        if args.json:
            payload = {**workbench.doctor(), "diagnostics": diagnostics, "fixes": fixes}
            print(dump_json(payload), end="")
            return 0
        if not args.fix:
            return workbench.render(args)
        checks = [
            ("Python Runtime", sys.version.split()[0], True),
            ("Platform", platform.platform(), True),
            (
                "Cargo / Rust (optional)",
                "Available" if diagnostics["rust_cargo"] else "Missing",
                diagnostics["rust_cargo"],
            ),
            (
                "Lean 4 / Lake (optional)",
                "Available" if diagnostics["lake"] else "Missing",
                diagnostics["lake"],
            ),
            (
                "Z3 binding (optional)",
                "Available" if diagnostics["z3_binding"] else "Missing",
                diagnostics["z3_binding"],
            ),
            (
                "cvc5 binding (optional)",
                "Available" if diagnostics["cvc5_binding"] else "Missing",
                diagnostics["cvc5_binding"],
            ),
            ("Bundled JSON schemas", str(diagnostics["schemas_available"]), True),
            ("Exact Fractional Core", "Active", True),
            ("Real Algebraic Fields", "Sturm sequences active", True),
            ("Essential APS Polytopes", "Canonical Caratheodory active", True),
        ]
        print("=== UNIFORM Lab System Diagnostics ===")
        for name, detail, ok in checks:
            status = "[OK] " if ok else "[WARN]"
            print(f"{status} {name:<26} : {detail}")
        health = workbench.doctor()
        print("Lean pin", health["lean"])
        for tool, info in health["tools"].items():
            if not info["available"]:
                print(tool, info["hint"])
        if args.fix and fixes:
            print("--- Suggested Remediation Commands ---")
            for item in fixes:
                print(f"  {item['tool']}: {item['command']}")
        print("-" * 50)
        print("Core Status: READY; optional backends are reported separately")
        return 0
    if args.command == "cert-verify":
        results = verify_cert_paths(args.certificates)
        all_ok = all(r["ok"] for r in results)
        if args.json:
            payload = results[0] if len(results) == 1 else {"ok": all_ok, "results": results}
            print(dump_json(payload), end="")
        else:
            for r in results:
                print(
                    f"[{r['status']}] {r['path']} "
                    f"(id={r['certificate_id']}, regret={r['computed_max_regret']})"
                )
                for err in r["errors"]:
                    print(f"  error: {err}", file=sys.stderr)
        return 0 if all_ok else 1
    if args.command == "cert-diff":
        diff = diff_certificates(args.left, args.right)
        if args.json:
            print(dump_json(diff), end="")
        else:
            print(f"Left:  {diff['left_id']} ({diff['left_path']})")
            print(f"Right: {diff['right_id']} ({diff['right_path']})")
            print(f"Same game hash: {diff['same_game_hash']}")
            print(f"Epsilon delta:  {diff['epsilon']['delta']}")
            print(f"Regret delta:   {diff['max_unilateral_regret']['delta']}")
            print(
                f"Status:         {diff['provenance']['left_status']} -> "
                f"{diff['provenance']['right_status']}"
            )
        return 0
    if args.command == "bench":
        report = run_benchmark_suite(generate=args.generate)
        if args.markdown:
            from scripts.run_benchmarks import render_markdown_table

            print(render_markdown_table(report))
        else:
            print(dump_json(report), end="")
        return 0 if report.get("ok") else 1
    if args.command == "interop-gambit":
        ir = parse_gambit_nfg_file(args.nfg_file)
        text = dump_json(ir, args.output)
        if args.output is None:
            print(text, end="")
        return 0
    if args.command == "export-latex":
        raw_cert = load_json(args.certificate)
        if not isinstance(raw_cert, Mapping):
            raise TypeError("certificate file must contain a JSON object")
        latex = export_certificate_latex(raw_cert)
        if args.output:
            atomic_write_text(args.output, latex)
        else:
            print(latex, end="")
        return 0
    if args.command == "init":
        summary = scaffold_project(args.directory, name=args.name, players=args.players)
        print(dump_json(summary), end="")
        return 0
    if args.command == "repro":
        if not (args.full or args.skip_lean or args.skip_rust or args.skip_pytest):
            return workbench.render(args)
        report = run_repro(
            skip_lean=args.skip_lean,
            skip_rust=args.skip_rust,
            skip_pytest=args.skip_pytest,
        )
        if args.json:
            print(dump_json(report), end="")
        else:
            for step in report["steps"]:
                tag = "SKIP" if step["skipped"] else ("PASS" if step["ok"] else "FAIL")
                print(f"[{tag}] {step['name']} ({step['duration_seconds']}s)")
        return 0 if report["ok"] else 1
    if args.command == "export-lean":
        game, profile = _profile(args.game, args.profile)
        cert = periodic_regret_certificate(game, profile)
        derived_game_name = args.game_name or Path(args.game).stem
        module_name = args.module_name
        if module_name is None and args.output:
            module_name = resolve_namespace(
                None,
                Path(args.output).stem,
                game.players,
                cert.period,
            )
        code = export_lean_certificate(
            game, cert, module_name=module_name, game_name=derived_game_name
        )
        if args.output:
            atomic_write_text(args.output, code)
        else:
            print(code, end="")
        return 0
    if args.command == "export-lean-farkas":
        raw_farkas = load_json(args.farkas_json)
        if not isinstance(raw_farkas, Mapping):
            raise TypeError("Farkas JSON file must contain an object")
        cert_f = FarkasCertificate(
            matrix=tuple(tuple(parse_rational(v) for v in row) for row in raw_farkas["matrix"]),
            bounds=tuple(parse_rational(v) for v in raw_farkas["bounds"]),
            multipliers=tuple(parse_rational(v) for v in raw_farkas["multipliers"]),
        )
        code = export_farkas_lean(cert_f, module_name=args.module_name)
        if args.output:
            atomic_write_text(args.output, code)
        else:
            print(code, end="")
        return 0
    if args.command == "export-lean-sturm":
        stripped = args.coeffs.strip()
        if stripped.startswith("[") and stripped.endswith("]"):
            stripped = stripped[1:-1]
        raw_tokens = [tok.strip() for tok in stripped.split(",") if tok.strip()]
        if not raw_tokens:
            raise ValueError("--coeffs must provide at least one rational coefficient")
        if len(raw_tokens) > 65:
            raise ValueError("degree limit 64")
        coeffs = tuple(parse_rational(tok, field="coeffs") for tok in raw_tokens)
        lo_q = parse_rational(args.lo, field="lo")
        hi_q = parse_rational(args.hi, field="hi")
        code = export_sturm_lean(coeffs, lo_q, hi_q, module_name=args.module_name)
        if args.output:
            atomic_write_text(args.output, code)
        else:
            print(code, end="")
        return 0
    if args.command == "proof-check":
        proof_text = Path(args.proof_file).read_text(encoding="utf-8")
        if args.type == "farkas":
            data = json.loads(proof_text)
            cert_farkas = FarkasCertificate(
                matrix=tuple(tuple(parse_rational(v) for v in row) for row in data["matrix"]),
                bounds=tuple(parse_rational(v) for v in data["bounds"]),
                multipliers=tuple(parse_rational(v) for v in data["multipliers"]),
            )
            result = cert_farkas.to_dict()
        else:
            trace = SmtProofTrace.parse(proof_text)
            result = trace.to_dict()
        output_text = dump_json(result, args.output)
        if args.output is None:
            print(output_text, end="")
        checked = result.get("valid", result.get("structurally_valid", False))
        return 0 if checked else 2
    if args.command == "eliminate":
        from .elimination import eliminate_quitting_game

        game = load_quitting_game(args.game)
        elim_result = eliminate_quitting_game(game)
        output_text = dump_json(elim_result.to_dict(), args.output)
        if args.output is None:
            print(output_text, end="")
        return 0
    if args.command == "bivariate-prune":
        from .bivariate import BivariateBox, RationalInterval, prune_quitting_game

        game = load_quitting_game(args.game)
        d_lo = parse_rational(args.domain_lo, field="domain-lo")
        d_hi = parse_rational(args.domain_hi, field="domain-hi")
        min_w = parse_rational(args.min_width, field="min-width")
        domain = BivariateBox(RationalInterval(d_lo, d_hi), RationalInterval(d_lo, d_hi))
        biv_cert = prune_quitting_game(
            game, domain=domain, max_evaluations=args.max_evaluations, min_width=min_w
        )
        output_text = dump_json(biv_cert.to_dict(), args.output)
        if args.output is None:
            print(output_text, end="")
        return 0 if biv_cert.certified_unsat else 2
    raise AssertionError("unreachable")


def main(argv: list[str] | None = None) -> int:
    """CLI entry point with concise diagnostics for expected user/input failures."""

    args = list(sys.argv[1:] if argv is None else argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    if [a for a in args if a not in ("--json", "--jsonl")] == ["mcp-serve"]:
        return _run(["mcp-serve"])
    if {"--json", "--jsonl"}.intersection(args):
        events = sys.stdout if "--jsonl" in args else None
        return workbench.structured(args, lambda argv: _run(argv, structured=True, events=events))
    try:
        return _run(args)
    except (
        OSError,
        TypeError,
        ValueError,
        KeyError,
        IndexError,
        RuntimeError,
        ImportError,
        ArithmeticError,
        subprocess.SubprocessError,
    ) as exc:
        print(f"uniform: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
