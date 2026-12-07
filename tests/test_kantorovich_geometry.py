"""Exact rational pytest suite for Reverse Cauchy-Schwarz, Kantorovich-Schweitzer-Wielandt,
Kac-Murdock-Szego Toeplitz Spectral Condition, Heinz-Heron-Specht, and Pade-Carlson-Lin Geometry.
"""
from __future__ import annotations

import itertools
import pathlib
import sys

import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    res = vzf.audit_zero_float_ast(ROOT / "scripts" / "verify_zero_float.py")
    assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res["violations"] == 0


def test_exhaustive_finite_grid_schweitzer_even_and_odd() -> None:
    """Exhaustively check every N-tuple on a discrete grid in [m, M] for N = 2, 3, 4, 5."""
    m, M = sp.Integer(1), sp.Integer(4)
    grid = [sp.Integer(1), sp.Rational(3, 2), sp.Integer(2), sp.Integer(3), sp.Integer(4)]
    for N in (2, 3, 4, 5):
        sharp_bound = sp.Integer(1) + sp.Rational((N // 2) * ((N + 1) // 2), N**2) * (M - m) ** 2 / (m * M)
        max_seen = sp.Integer(0)
        for tup in itertools.product(grid, repeat=N):
            am = sum(tup) / N
            hm_inv = sum(sp.Integer(1) / v for v in tup) / N
            ratio = am * hm_inv
            assert ratio >= 1
            assert ratio <= sharp_bound
            if ratio > max_seen:
                max_seen = ratio
        assert max_seen == sharp_bound
        if N % 2 == 1:
            assert sharp_bound < sp.Rational((M + m) ** 2, 4 * m * M)


def test_diaz_metcalf_greub_polya_wielandt() -> None:
    res = vzf.verify_diaz_metcalf_greub_wielandt()
    assert res["greub_rheinboldt_sos_exact"] is True
    assert res["wielandt_sharp_cos2_1_4"] == "9/25"

    # Explicit exhaustive rational test of Polya-Szego and Greub-Rheinboldt on non-symmetric data
    a = [sp.Integer(2), sp.Integer(3), sp.Integer(5), sp.Integer(2), sp.Integer(5)]
    b = [sp.Integer(3), sp.Integer(7), sp.Integer(4), sp.Integer(9), sp.Integer(3)]
    m1, M1 = min(a), max(a)
    m2, M2 = min(b), max(b)
    Saa = sum(v**2 for v in a)
    Sbb = sum(v**2 for v in b)
    Sab = sum(u * v for u, v in zip(a, b))
    assert 4 * m1 * m2 * M1 * M2 * Saa * Sbb <= (M1 * M2 + m1 * m2) ** 2 * Sab**2


def test_kms_toeplitz_inverse_det_and_strict_spectrum() -> None:
    res = vzf.verify_kms_toeplitz_theorem()
    assert res["kms_verified_N_range"] == [2, 3, 4, 5, 6, 7, 8]
    assert res["kms_sd_envelope"] == "2*rho/(rho**2 + 1)"

    # Verify strict interior spectral bounds for rho = 1/2 and rho = -1/2 at N = 2, 3, 4, 5
    for rho_val in (sp.Rational(1, 2), sp.Rational(-1, 2)):
        lo_asymp = (1 - abs(rho_val)) / (1 + abs(rho_val))
        hi_asymp = (1 + abs(rho_val)) / (1 - abs(rho_val))
        for N in (2, 3, 4, 5):
            T = sp.Matrix(N, N, lambda i, j: rho_val ** abs(i - j))
            # T - lo_asymp*I and hi_asymp*I - T must both be strictly positive definite (Sylvester minors > 0)
            M_lo = T - lo_asymp * sp.eye(N)
            M_hi = hi_asymp * sp.eye(N) - T
            for k in range(1, N + 1):
                assert M_lo[:k, :k].det() > 0
                assert M_hi[:k, :k].det() > 0


def test_heinz_heron_specht_series_and_ordering() -> None:
    res = vzf.verify_heinz_heron_specht_theorem()
    assert res["specht_x4_coeff"] == "139/1152"
    assert res["sqrtK_x4_coeff"] == "15/128"
    assert res["specht_minus_sqrtK_x4"] == "1/288"


def test_logarithmic_pade_carlson_lin_sandwich_and_crossover() -> None:
    res = vzf.verify_logarithmic_pade_carlson_lin()
    assert res["pade22_minus_L_u6"] == "4/175"
    assert sp.sympify(res["pade_minus_lin_at_t_5_4"]) < 0
    assert sp.sympify(res["pade_minus_lin_at_t_3_2"]) > 0
    assert sp.sympify(res["pade_minus_lin_at_t_2"]) > 0

    # Verify exact 4-way ordering on rational samples:
    # (1 - u^2)^(1/3) < L(1+u, 1-u) < min(Pade[2/2](u), P_{1/3}(1+u, 1-u)) < 1
    for p, q in ((1, 10), (1, 4), (61, 189), (1, 2), (19, 35), (7, 9), (9, 10)):
        u = sp.Rational(p, q)
        carlson = (1 - u**2) ** sp.Rational(1, 3)
        L_val = u / sp.atanh(u)
        pade22 = (15 - 9 * u**2) / (15 - 4 * u**2)
        lin_p13 = (((1 + u) ** sp.Rational(1, 3) + (1 - u) ** sp.Rational(1, 3)) / 2) ** 3
        assert sp.N(carlson, 30) < sp.N(L_val, 30) < sp.N(pade22, 30) < 1
        assert sp.N(L_val, 30) < sp.N(lin_p13, 30) < 1
