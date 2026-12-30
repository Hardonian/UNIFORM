"""External solver interop adapters for UNIFORM Phase 8 (Gambit, OpenSpiel/MARL, formal bridge)."""

from .bridge import (
    BridgeRejectionError,
    CertifiedDraft,
    propose_verify_certify,
    render_lean_formalization_template,
)
from .gambit_adapter import (
    GambitFloatCoercionError,
    GambitParseError,
    UnsupportedGambitFeatureError,
    export_nfg,
    parse_efg_minimal,
    parse_nfg,
)
from .openspiel_adapter import (
    DiscountScalingGuardError,
    MarkovGameSpec,
    OpenSpielGameProtocol,
    OpenSpielStateProtocol,
    check_non_absorbing_cycles,
    from_markov_spec,
    from_pyspiel_game,
    rescale_unnormalized_values,
    verify_discount_scaling_invariance,
)

__all__ = [
    "BridgeRejectionError",
    "CertifiedDraft",
    "DiscountScalingGuardError",
    "GambitFloatCoercionError",
    "GambitParseError",
    "MarkovGameSpec",
    "OpenSpielGameProtocol",
    "OpenSpielStateProtocol",
    "UnsupportedGambitFeatureError",
    "check_non_absorbing_cycles",
    "export_nfg",
    "from_markov_spec",
    "from_pyspiel_game",
    "parse_efg_minimal",
    "parse_nfg",
    "propose_verify_certify",
    "render_lean_formalization_template",
    "rescale_unnormalized_values",
    "verify_discount_scaling_invariance",
]
