# Security policy

## Supported versions

| Version | Supported |
| --- | --- |
| 1.0.0rc1 (latest pre-release) | Best effort until 1.0.0 |
| Latest published release | Security fixes applied |
| Older releases | Upgrade to the latest release |

## Private reporting

Please report suspected vulnerabilities privately through GitHub Security Advisories for
`Hardonian/UNIFORM`. Do not include sensitive data in a public issue. Include the affected
version, reproduction steps, impact, and any proposed mitigation. We aim to acknowledge a
report within a few business days and coordinate a fix and disclosure.

## Zero-secret policy

- Never commit API keys, tokens, private keys, passwords, customer data, or `.env` files.
- Keep local secret material outside the repository (for example in a user-level secret
  store or environment variables that are not committed).
- `scripts/check_secrets.py` provides a deterministic regex-based secret scan (with an
  optional gitleaks backend) and is run by `./scripts/verify_all.sh` and CI. A clean scan is
  required for every pull request; do not bypass or silence the gate.
- If a secret is accidentally exposed, treat it as compromised: rotate it immediately,
  report privately via GitHub Security Advisories, and remove it from history with owner
  coordination.

## Deployment boundary

`uniform serve` is a local research workbench, not a multi-tenant production service. It has
no authentication or TLS termination. It defaults to `127.0.0.1`, limits JSON bodies to
1 MiB, bounds web-triggered grid work, and does not enable cross-origin access. If
deliberately bound to a non-loopback interface, place it behind authentication, TLS, and
network controls.

Solver inputs, JSON documents, and generated Lean files should be treated as untrusted data.
Run expensive external solvers with resource limits and never interpret a retained native
proof as independently checked unless a compatible semantic proof checker has accepted it.
