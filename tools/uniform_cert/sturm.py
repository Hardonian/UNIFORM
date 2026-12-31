"""Exact pure-Fraction Sturm-sequence root certification and real-algebraic arithmetic (P5).

Implements zero-dependency exact polynomial arithmetic over ``Q`` (``fractions.Fraction``),
Euclidean division, ``poly_gcd``, square-free verification, Sturm chain sign-variation
counting over rational isolating intervals ``[lo, hi]``, exact bisection refinement, and
field arithmetic in ``Q[alpha] / (p(alpha))`` with exact sign/order comparisons.

Zero IEEE-754 floating-point values are used anywhere in this module.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import zip_longest


class SturmCertificateError(ValueError):
    """Raised when a polynomial or Sturm isolating interval fails exact certification."""


def _trim_coeffs(coeffs: Sequence[Fraction]) -> tuple[Fraction, ...]:
    items = list(coeffs)
    while len(items) > 1 and items[-1] == 0:
        items.pop()
    if not items:
        return (Fraction(0),)
    return tuple(items)


@dataclass(frozen=True)
class QPoly:
    """Univariate polynomial in ``Q[x]`` with exact ``Fraction`` coefficients low-to-high."""

    coeffs: tuple[Fraction, ...]

    def __post_init__(self) -> None:
        if not self.coeffs:
            raise SturmCertificateError("polynomial must have at least one coefficient")
        for c in self.coeffs:
            if not isinstance(c, Fraction):
                raise TypeError(f"polynomial coefficient must be Fraction, got {type(c).__name__}")
        object.__setattr__(self, "coeffs", _trim_coeffs(self.coeffs))

    @classmethod
    def constant(cls, value: Fraction | int) -> QPoly:
        return cls((Fraction(value),))

    @classmethod
    def variable(cls) -> QPoly:
        return cls((Fraction(0), Fraction(1)))

    @property
    def is_zero(self) -> bool:
        return self.coeffs == (Fraction(0),)

    @property
    def degree(self) -> int:
        return -1 if self.is_zero else len(self.coeffs) - 1

    @property
    def leading(self) -> Fraction:
        return self.coeffs[-1]

    def evaluate(self, x: Fraction) -> Fraction:
        """Exact Horner evaluation at rational ``x``."""
        acc = Fraction(0)
        for c in reversed(self.coeffs):
            acc = acc * x + c
        return acc

    def derivative(self) -> QPoly:
        if self.degree <= 0:
            return QPoly.constant(0)
        return QPoly(tuple(Fraction(i) * c for i, c in enumerate(self.coeffs[1:], start=1)))

    def monic(self) -> QPoly:
        if self.is_zero:
            return self
        return self / Fraction(self.leading)

    def __neg__(self) -> QPoly:
        return QPoly(tuple(-c for c in self.coeffs))

    def __add__(self, other: QPoly | Fraction | int) -> QPoly:
        rhs = _as_poly(other)
        return QPoly(
            tuple(a + b for a, b in zip_longest(self.coeffs, rhs.coeffs, fillvalue=Fraction(0)))
        )

    __radd__ = __add__

    def __sub__(self, other: QPoly | Fraction | int) -> QPoly:
        return self + (-_as_poly(other))

    def __rsub__(self, other: QPoly | Fraction | int) -> QPoly:
        return _as_poly(other) - self

    def __mul__(self, other: QPoly | Fraction | int) -> QPoly:
        rhs = _as_poly(other)
        if self.is_zero or rhs.is_zero:
            return QPoly.constant(0)
        out = [Fraction(0)] * (len(self.coeffs) + len(rhs.coeffs) - 1)
        for i, a in enumerate(self.coeffs):
            if a == 0:
                continue
            for j, b in enumerate(rhs.coeffs):
                if b == 0:
                    continue
                out[i + j] += a * b
        return QPoly(tuple(out))

    __rmul__ = __mul__

    def __truediv__(self, scalar: Fraction | int) -> QPoly:
        div = Fraction(scalar)
        if div == 0:
            raise ZeroDivisionError("polynomial scalar division by zero")
        return QPoly(tuple(c / Fraction(div) for c in self.coeffs))

    def divmod(self, divisor: QPoly) -> tuple[QPoly, QPoly]:
        """Exact Euclidean polynomial division ``self = q * divisor + r`` over ``Q``."""
        if divisor.is_zero:
            raise ZeroDivisionError("polynomial division by zero")
        if self.degree < divisor.degree:
            return QPoly.constant(0), self
        rem = list(self.coeffs)
        quot = [Fraction(0)] * (self.degree - divisor.degree + 1)
        d_len = len(divisor.coeffs)
        d_lead = divisor.leading
        while not (len(rem) == 1 and rem[0] == 0) and len(rem) >= d_len:
            shift = len(rem) - d_len
            factor = rem[-1] / Fraction(d_lead)
            quot[shift] = factor
            for idx, coeff in enumerate(divisor.coeffs):
                rem[idx + shift] -= factor * coeff
            rem = list(_trim_coeffs(rem))
        return QPoly(tuple(quot)), QPoly(tuple(rem))

    def __mod__(self, divisor: QPoly) -> QPoly:
        return self.divmod(divisor)[1]


def _as_poly(value: QPoly | Fraction | int) -> QPoly:
    if isinstance(value, QPoly):
        return value
    return QPoly.constant(value)


def poly_gcd(left: QPoly, right: QPoly) -> QPoly:
    """Monic greatest common divisor in ``Q[x]``."""
    a, b = left, right
    while not b.is_zero:
        a, b = b, a % b
    return a.monic()


def poly_extended_gcd(left: QPoly, right: QPoly) -> tuple[QPoly, QPoly, QPoly]:
    """Return ``(g, s, t)`` with monic ``g = gcd(left, right) = s * left + t * right``."""
    old_r, r = left, right
    old_s, s = QPoly.constant(1), QPoly.constant(0)
    old_t, t = QPoly.constant(0), QPoly.constant(1)
    while not r.is_zero:
        q, rem = old_r.divmod(r)
        old_r, r = r, rem
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r.is_zero:
        return old_r, old_s, old_t
    scale = old_r.leading
    return old_r / Fraction(scale), old_s / Fraction(scale), old_t / Fraction(scale)


def is_square_free(poly: QPoly) -> bool:
    """Return True iff ``poly`` is non-constant and ``gcd(poly, poly')`` is constant."""
    if poly.degree < 1:
        return False
    return poly_gcd(poly, poly.derivative()).degree == 0


def sturm_chain(poly: QPoly) -> tuple[QPoly, ...]:
    """Construct the exact Sturm sequence ``(p_0, p_1, ..., p_k)`` for ``poly``."""
    if poly.degree < 1:
        raise SturmCertificateError("Sturm chain requires a polynomial of degree >= 1")
    chain: list[QPoly] = [poly, poly.derivative()]
    while not chain[-1].is_zero:
        rem = chain[-2] % chain[-1]
        if rem.is_zero:
            break
        chain.append(-rem)
    return tuple(chain)


def _sign(value: Fraction) -> int:
    if value > 0:
        return 1
    if value < 0:
        return -1
    return 0


def sign_variations(chain: Sequence[QPoly], at: Fraction) -> int:
    """Count sign changes in ``[p(at) for p in chain]``, ignoring zeros."""
    nonzero_signs = [s for s in (_sign(p.evaluate(at)) for p in chain) if s != 0]
    return sum(1 for a, b in zip(nonzero_signs, nonzero_signs[1:], strict=False) if a != b)


def sturm_root_count(poly: QPoly, lo: Fraction, hi: Fraction) -> int:
    """Exact number of distinct real roots of square-free ``poly`` in ``(lo, hi)``."""
    if lo >= hi:
        raise SturmCertificateError(f"isolating interval requires lo < hi, got [{lo}, {hi}]")
    if not is_square_free(poly):
        raise SturmCertificateError("polynomial is not square-free (gcd(p, p') has degree >= 1)")
    if poly.evaluate(lo) == 0 or poly.evaluate(hi) == 0:
        raise SturmCertificateError("isolating interval endpoints must not be roots of p")
    chain = sturm_chain(poly)
    return sign_variations(chain, lo) - sign_variations(chain, hi)


def certify_sturm_interval(poly: QPoly, lo: Fraction, hi: Fraction) -> int:
    """Verify ``poly`` is square-free and has a unique real root in ``(lo, hi)``.

    Returns the exact Sturm variation drop (guaranteed to be ``1``) or raises
    :class:`SturmCertificateError`.
    """
    count = sturm_root_count(poly, lo, hi)
    if count != 1:
        raise SturmCertificateError(
            f"Sturm interval [{lo}, {hi}] is ambiguous/invalid: "
            f"expected exactly 1 sign change, found {count}"
        )
    # Double-check bisection / sign-change consistency for a square-free simple root:
    # A square-free polynomial with a unique real root in (lo, hi) must change sign on [lo, hi].
    if _sign(poly.evaluate(lo)) == _sign(poly.evaluate(hi)):
        raise SturmCertificateError(
            f"square-free polynomial failed endpoint sign-change check on [{lo}, {hi}]"
        )
    return count


def refine_sturm_interval(
    poly: QPoly,
    lo: Fraction,
    hi: Fraction,
    *,
    max_width: Fraction,
) -> tuple[Fraction, Fraction]:
    """Exactly bisect a certified isolating interval until ``hi - lo <= max_width``."""
    if max_width <= 0:
        raise SturmCertificateError("max_width must be positive")
    certify_sturm_interval(poly, lo, hi)
    s_lo = _sign(poly.evaluate(lo))
    a, b = lo, hi
    while b - a > max_width:
        mid = (a + b) / Fraction(2)
        val_mid = poly.evaluate(mid)
        if val_mid == 0:
            # Exact rational root found; bracket tightly around it without making endpoints roots
            eps = min(max_width / Fraction(2), (b - a) / Fraction(4))
            cand_lo, cand_hi = mid - eps, mid + eps
            if poly.evaluate(cand_lo) != 0 and poly.evaluate(cand_hi) != 0:
                if sturm_root_count(poly, cand_lo, cand_hi) == 1:
                    return cand_lo, cand_hi
            return a, b
        if _sign(val_mid) == s_lo:
            a = mid
        else:
            b = mid
    return a, b


def _interval_mul(
    lhs: tuple[Fraction, Fraction], rhs: tuple[Fraction, Fraction]
) -> tuple[Fraction, Fraction]:
    prods = (lhs[0] * rhs[0], lhs[0] * rhs[1], lhs[1] * rhs[0], lhs[1] * rhs[1])
    return min(prods), max(prods)


def poly_interval_bounds(poly: QPoly, lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    """Conservative exact rational interval enclosure of ``poly([lo, hi])`` via Horner."""
    acc = (Fraction(0), Fraction(0))
    var = (lo, hi)
    for c in reversed(poly.coeffs):
        prod = _interval_mul(acc, var)
        acc = (prod[0] + c, prod[1] + c)
    return acc


@dataclass(frozen=True)
class RealAlgebraicNumber:
    """Exact real algebraic number ``expr(alpha)`` where ``alpha`` is the unique root of
    square-free ``poly`` in ``(lo, hi)``.

    All operations are exact in ``Q[alpha] / (poly(alpha))``; comparisons refine the
    isolating interval via exact bisection so zero floats are ever used.
    """

    poly: QPoly
    lo: Fraction
    hi: Fraction
    expr: QPoly = QPoly((Fraction(0), Fraction(1)))

    def __post_init__(self) -> None:
        certify_sturm_interval(self.poly, self.lo, self.hi)
        # Canonicalize expr modulo the monic defining polynomial.
        reduced = self.expr % self.poly.monic()
        object.__setattr__(self, "poly", self.poly.monic())
        object.__setattr__(self, "expr", reduced)

    @classmethod
    def from_rational(
        cls, value: Fraction | int, template: RealAlgebraicNumber
    ) -> RealAlgebraicNumber:
        return cls(template.poly, template.lo, template.hi, QPoly.constant(value))

    def _check_compatible(self, other: RealAlgebraicNumber) -> None:
        if self.poly != other.poly:
            raise SturmCertificateError(
                "cannot combine RealAlgebraicNumbers with different defining polynomials"
            )
        # Ensure intervals overlap and isolate the same root
        ov_lo = max(self.lo, other.lo)
        ov_hi = min(self.hi, other.hi)
        if ov_lo >= ov_hi or sturm_root_count(self.poly, ov_lo, ov_hi) != 1:
            raise SturmCertificateError(
                "cannot combine RealAlgebraicNumbers isolating different roots of the same poly"
            )

    def _merged_interval(self, other: RealAlgebraicNumber) -> tuple[Fraction, Fraction]:
        self._check_compatible(other)
        return max(self.lo, other.lo), min(self.hi, other.hi)

    def sign(self) -> int:
        """Exact sign in ``{-1, 0, 1}`` of ``expr(alpha)``."""
        if self.expr.is_zero:
            return 0
        if self.expr.degree == 0:
            return _sign(self.expr.coeffs[0])
        # Check if expr vanishes at alpha by inspecting gcd(poly, expr) on (lo, hi).
        g = poly_gcd(self.poly, self.expr)
        if g.degree >= 1:
            # Since poly is square-free and has a unique root in (lo, hi), g divides poly
            # and is square-free; check whether that root is a root of g.
            if g.evaluate(self.lo) != 0 and g.evaluate(self.hi) != 0:
                if sturm_root_count(g, self.lo, self.hi) == 1:
                    return 0
            else:
                # Shrink slightly so endpoints aren't roots of g.
                a, b = self.lo, self.hi
                s_lo = _sign(self.poly.evaluate(a))
                for _ in range(16):
                    mid = (a + b) / Fraction(2)
                    vm = self.poly.evaluate(mid)
                    if vm == 0:
                        return _sign(self.expr.evaluate(mid))
                    if _sign(vm) == s_lo:
                        a = mid
                    else:
                        b = mid
                    if g.evaluate(a) != 0 and g.evaluate(b) != 0:
                        if sturm_root_count(g, a, b) == 1:
                            return 0
                        break
        # Guaranteed nonzero at alpha: bisect isolating interval until Horner enclosure excludes 0.
        a, b = self.lo, self.hi
        s_lo = _sign(self.poly.evaluate(a))
        for _ in range(512):
            ev_lo, ev_hi = poly_interval_bounds(self.expr, a, b)
            if ev_lo > 0:
                return 1
            if ev_hi < 0:
                return -1
            mid = (a + b) / Fraction(2)
            vm = self.poly.evaluate(mid)
            if vm == 0:
                return _sign(self.expr.evaluate(mid))
            if _sign(vm) == s_lo:
                a = mid
            else:
                b = mid
        raise SturmCertificateError("failed to resolve sign of RealAlgebraicNumber in 512 steps")

    def as_rational_if_exact(self) -> Fraction | None:
        if self.expr.degree <= 0:
            return self.expr.coeffs[0]
        return None

    def __neg__(self) -> RealAlgebraicNumber:
        return RealAlgebraicNumber(self.poly, self.lo, self.hi, -self.expr)

    def __add__(self, other: RealAlgebraicNumber | Fraction | int) -> RealAlgebraicNumber:
        if isinstance(other, RealAlgebraicNumber):
            lo, hi = self._merged_interval(other)
            return RealAlgebraicNumber(self.poly, lo, hi, self.expr + other.expr)
        return RealAlgebraicNumber(self.poly, self.lo, self.hi, self.expr + Fraction(other))

    __radd__ = __add__

    def __sub__(self, other: RealAlgebraicNumber | Fraction | int) -> RealAlgebraicNumber:
        if isinstance(other, RealAlgebraicNumber):
            lo, hi = self._merged_interval(other)
            return RealAlgebraicNumber(self.poly, lo, hi, self.expr - other.expr)
        return RealAlgebraicNumber(self.poly, self.lo, self.hi, self.expr - Fraction(other))

    def __rsub__(self, other: Fraction | int) -> RealAlgebraicNumber:
        return RealAlgebraicNumber(self.poly, self.lo, self.hi, Fraction(other) - self.expr)

    def __mul__(self, other: RealAlgebraicNumber | Fraction | int) -> RealAlgebraicNumber:
        if isinstance(other, RealAlgebraicNumber):
            lo, hi = self._merged_interval(other)
            return RealAlgebraicNumber(self.poly, lo, hi, self.expr * other.expr)
        return RealAlgebraicNumber(self.poly, self.lo, self.hi, self.expr * Fraction(other))

    __rmul__ = __mul__

    def inverse(self) -> RealAlgebraicNumber:
        if self.sign() == 0:
            raise ZeroDivisionError("division by zero in RealAlgebraicNumber")
        # If poly is reducible, pass to the factor vanishing at alpha via gcd(poly, expr) removal.
        g, s, _ = poly_extended_gcd(self.expr, self.poly)
        if g.degree == 0:
            return RealAlgebraicNumber(self.poly, self.lo, self.hi, s)
        # g does not vanish at alpha (since self.sign() != 0), so alpha is a root of poly / g.
        cofactor = self.poly.divmod(g)[0].monic()
        g2, s2, _ = poly_extended_gcd(self.expr, cofactor)
        if g2.degree != 0:
            raise ZeroDivisionError("algebraic denominator shares factor with minimal poly")
        return RealAlgebraicNumber(cofactor, self.lo, self.hi, s2)

    def __truediv__(self, other: RealAlgebraicNumber | Fraction | int) -> RealAlgebraicNumber:
        if isinstance(other, RealAlgebraicNumber):
            return self * other.inverse()
        div = Fraction(other)
        if div == 0:
            raise ZeroDivisionError("division by zero")
        return RealAlgebraicNumber(self.poly, self.lo, self.hi, self.expr / Fraction(div))

    def __rtruediv__(self, other: Fraction | int) -> RealAlgebraicNumber:
        return Fraction(other) * self.inverse()

    def _cmp(self, other: RealAlgebraicNumber | Fraction | int) -> int:
        return (self - other).sign()

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (RealAlgebraicNumber, Fraction, int)):
            try:
                return self._cmp(other) == 0
            except SturmCertificateError:
                return False
        return NotImplemented

    def __lt__(self, other: RealAlgebraicNumber | Fraction | int) -> bool:
        return self._cmp(other) < 0

    def __le__(self, other: RealAlgebraicNumber | Fraction | int) -> bool:
        return self._cmp(other) <= 0

    def __gt__(self, other: RealAlgebraicNumber | Fraction | int) -> bool:
        return self._cmp(other) > 0

    def __ge__(self, other: RealAlgebraicNumber | Fraction | int) -> bool:
        return self._cmp(other) >= 0
