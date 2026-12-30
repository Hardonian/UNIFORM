"""Pure-Python exact rational and Sturm-algebraic verifier for ``uniform-cert-v1``."""

from .numbers import (
    ExactNumber,
    decode_exact_number,
    encode_algebraic_sturm,
    encode_rational,
    parse_canonical_rational,
)
from .sturm import (
    QPoly,
    RealAlgebraicNumber,
    SturmCertificateError,
    certify_sturm_interval,
    is_square_free,
    poly_gcd,
    refine_sturm_interval,
    sturm_chain,
    sturm_root_count,
)
from .verifier import (
    CertificateError,
    VerificationResult,
    canonical_game_hash,
    verify_certificate,
    verify_certificate_file,
)

__all__ = [
    "CertificateError",
    "ExactNumber",
    "QPoly",
    "RealAlgebraicNumber",
    "SturmCertificateError",
    "VerificationResult",
    "canonical_game_hash",
    "certify_sturm_interval",
    "decode_exact_number",
    "encode_algebraic_sturm",
    "encode_rational",
    "is_square_free",
    "parse_canonical_rational",
    "poly_gcd",
    "refine_sturm_interval",
    "sturm_chain",
    "sturm_root_count",
    "verify_certificate",
    "verify_certificate_file",
]
