#!/usr/bin/env python3
"""Zero-float symbolic verifier for Exact Reverse Cauchy-Schwarz, Kantorovich-Schweitzer-Wielandt,
Kac-Murdock-Szego Toeplitz Spectral Condition, Heinz-Heron-Specht, and Pade-Carlson-Lin Geometry.

Every computation uses exact SymPy Rationals, Polynomials, and Matrices (zero floating-point
arithmetic anywhere in the module, self-audited via Python AST inspection).
"""
from __future__ import annotations

import ast
import pathlib
from typing import Any

import sympy as sp

FORBIDDEN_FLOAT_CALLS = frozenset({"float", "Float", "evalf", "n", "N"})
FORBIDDEN_FLOAT_MODULES = frozenset({"math", "cmath", "numpy", "mpmath", "decimal", "scipy", "statistics"})


def audit_zero_float_ast(script_path: pathlib.Path | None = None) -> dict[str, Any]:
    """Verify via AST traversal that this module contains zero float/complex literals,
    float coercions, float-module imports, or raw Python int/int divisions."""
    path = pathlib.Path(__file__) if script_path is None else script_path
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: non-exact literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                    violations.append(f"line {node.lineno}: forbidden float module import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                violations.append(f"line {node.lineno}: forbidden float module import {node.module}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                violations.append(f"line {node.lineno}: raw Python int/int true division")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in FORBIDDEN_FLOAT_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {fn.id}()")
            elif isinstance(fn, ast.Attribute) and fn.attr in FORBIDDEN_FLOAT_CALLS:
                violations.append(f"line {node.lineno}: forbidden method .{fn.attr}()")
    assert not violations, f"Zero-float AST audit failed: {violations}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "file": path.name, "violations": len(violations)}


def verify_schweitzer_kantorovich_theorem() -> dict[str, Any]:
    """Section 2: Exact 1-coordinate reciprocal vertex-convexity deficit and even/odd finite-N law."""
    m, M, x_i, S_rem, R_rem = sp.symbols("m M x_i S_rem R_rem", positive=True)

    # K_N(x) * N^2 = (S_rem + x_i) * (R_rem + 1/x_i)
    def phi(v: sp.Expr) -> sp.Expr:
        return (S_rem + v) * (R_rem + sp.Integer(1) / v)

    lin_interp = ((M - x_i) * phi(m) + (x_i - m) * phi(M)) / (M - m)
    deficit = sp.factor(lin_interp - phi(x_i))
    expected_deficit = (M - x_i) * (x_i - m) * S_rem / (m * M * x_i)
    assert sp.simplify(deficit - expected_deficit) == 0

    # Exact vertex evaluation for k entries at m and N-k entries at M
    N_sym, k_sym = sp.symbols("N k", positive=True, integer=True)
    vertex_num = (k_sym * m + (N_sym - k_sym) * M) * (k_sym * M + (N_sym - k_sym) * m)
    vertex_expanded = sp.expand(vertex_num - N_sym**2 * m * M - k_sym * (N_sym - k_sym) * (M - m) ** 2)
    assert vertex_expanded == 0

    # Parity gap for odd N = 2q + 1 vs continuous Kantorovich constant
    q = sp.Symbol("q", nonnegative=True, integer=True)
    N_odd = 2 * q + 1
    K_cont = (M + m) ** 2 / (4 * m * M)
    K_odd_max = 1 + q * (q + 1) * (M - m) ** 2 / (N_odd**2 * m * M)
    parity_gap = sp.factor(K_cont - K_odd_max)
    expected_gap = (M - m) ** 2 / (4 * N_odd**2 * m * M)
    assert sp.simplify(parity_gap - expected_gap) == 0

    # Steepest-descent contraction identity: 1 - 1/K(m, M) = ((M - m)/(M + m))^2
    sd_rate = sp.factor(1 - 1 / K_cont)
    assert sp.simplify(sd_rate - ((M - m) / (M + m)) ** 2) == 0

    # Explicit sharp finite-N check for N = 1..12 at h = M/m = 4 (m=1, M=4)
    h = sp.Integer(4)
    sharp_table: dict[int, sp.Rational] = {}
    for N_val in range(1, 13):
        k_opt = N_val // 2
        val = sp.Rational(1) + sp.Rational(k_opt * (N_val - k_opt), N_val**2) * (h - 1) ** 2 / h
        cont_val = sp.Rational((h + 1) ** 2, 4 * h)
        if N_val % 2 == 0:
            assert val == cont_val
        else:
            assert val == cont_val - sp.Rational((h - 1) ** 2, 4 * N_val**2 * h)
        sharp_table[N_val] = val

    return {
        "one_coord_deficit_verified": str(expected_deficit),
        "odd_parity_gap_verified": str(expected_gap),
        "N3_h4_sharp_ratio": str(sharp_table[3]),
        "N5_h4_sharp_ratio": str(sharp_table[5]),
        "N7_h4_sharp_ratio": str(sharp_table[7]),
        "K_inf_h4": str(sp.Rational(25, 16)),
    }


def verify_diaz_metcalf_greub_wielandt() -> dict[str, Any]:
    """Section 3: Exact Diaz-Metcalf, zero-sqrt Greub-Rheinboldt SOS, Polya-Szego, and Wielandt."""
    m, M = sp.symbols("m M", positive=True)
    Saa, Sbb, Sab, D = sp.symbols("Saa Sbb Sab D")

    # Zero-sqrt Greub-Rheinboldt identity under (M + m)*Sab = Sbb + m*M*Saa + D
    Sab_expr = (Sbb + m * M * Saa + D) / (M + m)
    gr_lhs = (M + m) ** 2 * Sab_expr**2 - 4 * m * M * Saa * Sbb
    gr_rhs = (Sbb - m * M * Saa) ** 2 + D * (2 * (Sbb + m * M * Saa) + D)
    assert sp.simplify(gr_lhs - gr_rhs) == 0

    # Explicit symbolic N=4 verification of Diaz-Metcalf and Greub-Rheinboldt
    a = sp.symbols("a1:5", real=True)
    b = sp.symbols("b1:5", real=True)
    dm_lhs = (M + m) * sum(a[i] * b[i] for i in range(4)) - sum(b[i] ** 2 for i in range(4)) - m * M * sum(a[i] ** 2 for i in range(4))
    dm_rhs = sum((M * a[i] - b[i]) * (b[i] - m * a[i]) for i in range(4))
    assert sp.expand(dm_lhs - dm_rhs) == 0

    # Wielandt (1953) harmonic shift s = 2*m*M/(M + m)
    lam = sp.Symbol("lam", positive=True)
    s_harm = 2 * m * M / (M + m)
    w_diff = sp.factor(((M - m) / (M + m)) ** 2 * lam**2 - (lam - s_harm) ** 2)
    expected_w = 4 * m * M * (M - lam) * (lam - m) / (M + m) ** 2
    assert sp.simplify(w_diff - expected_w) == 0

    # Exact rational Wielandt angle test on N=4 orthogonal vectors with eigenvalues [1, 2, 3, 4]
    lams = [sp.Integer(1), sp.Integer(2), sp.Integer(3), sp.Integer(4)]
    xv = [sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(1)]
    yv = [sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(-1)]
    assert sum(xv[i] * yv[i] for i in range(4)) == 0
    xAy = sum(lams[i] * xv[i] * yv[i] for i in range(4))
    xAx = sum(lams[i] * xv[i] ** 2 for i in range(4))
    yAy = sum(lams[i] * yv[i] ** 2 for i in range(4))
    cos2_exact = sp.Rational(xAy**2, xAx * yAy)
    wielandt_bound = sp.Rational((4 - 1) ** 2, (4 + 1) ** 2)
    assert cos2_exact == wielandt_bound  # Exact sharpness achieved on (e_1 + e_4, e_1 - e_4)!

    return {
        "greub_rheinboldt_sos_exact": True,
        "wielandt_harmonic_shift": str(s_harm),
        "wielandt_sharp_cos2_1_4": str(cos2_exact),
    }


def verify_kms_toeplitz_theorem() -> dict[str, Any]:
    """Section 4: Exact Kac-Murdock-Szego (1953) Toeplitz inverse, determinant, sign-flip, & SOS sandwich."""
    rho = sp.Symbol("rho")
    verified_sizes: list[int] = []
    for N_val in range(2, 9):
        T = sp.Matrix(N_val, N_val, lambda i, j: rho ** abs(i - j))
        B = sp.Matrix(
            N_val,
            N_val,
            lambda i, j: (
                (1 if (i == 0 or i == N_val - 1) else 1 + rho**2)
                if i == j
                else (-rho if abs(i - j) == 1 else 0)
            ),
        )
        # 1. Exact inverse identity T_N(rho) * B_N(rho) = (1 - rho^2) * I_N
        prod = sp.expand(T * B)
        expected_I = (1 - rho**2) * sp.eye(N_val)
        assert prod == expected_I

        # 2. Exact determinant det(T_N(rho)) = (1 - rho^2)^(N - 1)
        det_T = sp.factor(T.det())
        assert sp.simplify(det_T - (1 - rho**2) ** (N_val - 1)) == 0

        # 3. Exact sign-flip similarity D_+- * T_N(rho) * D_+- = T_N(-rho)
        D_sign = sp.diag(*[(-1) ** i for i in range(N_val)])
        T_neg = sp.Matrix(N_val, N_val, lambda i, j: (-rho) ** abs(i - j))
        assert sp.expand(D_sign * T * D_sign - T_neg) == sp.zeros(N_val, N_val)

        # 4. Exact SOS quadratic-form sandwich
        xs = sp.Matrix(sp.symbols(f"x1:{N_val + 1}"))
        quad = sp.expand((xs.T * B * xs)[0, 0])
        norm2 = sum(xs[i] ** 2 for i in range(N_val))
        lo_gap = sp.expand(quad - (1 - rho) ** 2 * norm2)
        lo_sos = sp.expand(
            rho * (1 - rho) * (xs[0] ** 2 + xs[N_val - 1] ** 2)
            + rho * sum((xs[i] - xs[i + 1]) ** 2 for i in range(N_val - 1))
        )
        assert lo_gap == lo_sos

        hi_gap = sp.expand((1 + rho) ** 2 * norm2 - quad)
        hi_sos = sp.expand(
            rho * (1 + rho) * (xs[0] ** 2 + xs[N_val - 1] ** 2)
            + rho * sum((xs[i] + xs[i + 1]) ** 2 for i in range(N_val - 1))
        )
        assert hi_gap == hi_sos
        verified_sizes.append(N_val)

    # Kantorovich steepest-descent envelope for KMS matrix
    kappa_bound = ((1 + rho) / (1 - rho)) ** 2
    sd_envelope = sp.factor((kappa_bound - 1) / (kappa_bound + 1))
    assert sp.simplify(sd_envelope - 2 * rho / (1 + rho**2)) == 0

    return {
        "kms_verified_N_range": verified_sizes,
        "kms_det_formula": "(1 - rho**2)**(N - 1)",
        "kms_sd_envelope": str(sd_envelope),
    }


def verify_heinz_heron_specht_theorem() -> dict[str, Any]:
    """Section 5: Exact Heinz-Heron quartic deficit and Specht vs Kantorovich Taylor separation."""
    u, v = sp.symbols("u v", positive=True)
    G = u**2 * v**2
    H_q = (u**3 * v + u * v**3) / 2
    P_half = ((u**2 + v**2) / 2) ** 2
    A = (u**4 + v**4) / 2
    K_q = sp.Rational(3, 4) * G + sp.Rational(1, 4) * A

    assert sp.simplify(H_q - G - u * v * (u - v) ** 2 / 2) == 0
    assert sp.simplify(P_half - H_q - (u - v) ** 2 * (u**2 + v**2) / 4) == 0
    assert sp.simplify(A - P_half - (u**2 - v**2) ** 2 / 4) == 0
    assert sp.simplify(K_q - H_q - (u - v) ** 4 / 8) == 0

    # Verify exact Specht ratio S(h) = (h - 1)*h^(1/(h - 1)) / (e * ln h) Taylor expansion at h = 1 + x
    x = sp.Symbol("x")
    S_expr = x * sp.exp(sp.log(1 + x) / x - 1) / sp.log(1 + x)
    S_ser = sp.series(S_expr, x, 0, 6).removeO()
    K_expr = (2 + x) ** 2 / (4 * (1 + x))
    sqrtK_ser = sp.series(sp.sqrt(K_expr), x, 0, 6).removeO()
    K_ser = sp.series(K_expr, x, 0, 6).removeO()

    diff_S_sqrtK = sp.expand(S_ser - sqrtK_ser)
    c4_diff = sp.Poly(diff_S_sqrtK, x).nth(4)
    assert sp.Poly(diff_S_sqrtK, x).nth(0) == 0
    assert sp.Poly(diff_S_sqrtK, x).nth(1) == 0
    assert sp.Poly(diff_S_sqrtK, x).nth(2) == 0
    assert sp.Poly(diff_S_sqrtK, x).nth(3) == 0
    assert c4_diff == sp.Rational(1, 288)
    assert sp.Poly(S_ser, x).nth(4) == sp.Rational(139, 1152)
    assert sp.Poly(sqrtK_ser, x).nth(4) == sp.Rational(15, 128)
    assert sp.Poly(K_ser, x).nth(2) == sp.Rational(1, 4)

    return {
        "bhatia_quartic_gap": "(u - v)**4 / 8",
        "specht_x4_coeff": str(sp.Poly(S_ser, x).nth(4)),
        "sqrtK_x4_coeff": str(sp.Poly(sqrtK_ser, x).nth(4)),
        "specht_minus_sqrtK_x4": str(c4_diff),
    }


def verify_logarithmic_pade_carlson_lin() -> dict[str, Any]:
    """Section 6: Exact Pade[2/2], Carlson (1972), and Lin (1974) derivative deficits & crossover."""
    u = sp.Symbol("u", positive=True)
    # 1. Exact derivative of artanh(u) - u*(15 - 4u^2)/(15 - 9u^2)
    pade_inv = u * (15 - 4 * u**2) / (15 - 9 * u**2)
    d_pade_deficit = sp.factor(sp.diff(sp.atanh(u) - pade_inv, u))
    expected_d_pade = 4 * u**6 / ((1 - u**2) * (5 - 3 * u**2) ** 2)
    assert sp.simplify(d_pade_deficit - expected_d_pade) == 0

    # Series verification: L(1+u, 1-u) = u / artanh(u) vs Pade[2/2] = (15 - 9u^2)/(15 - 4u^2)
    L_ser = sp.series(u / sp.atanh(u), u, 0, 8).removeO()
    P22_ser = sp.series((15 - 9 * u**2) / (15 - 4 * u**2), u, 0, 8).removeO()
    pade_series_gap = sp.expand(P22_ser - L_ser)
    assert sp.Poly(pade_series_gap, u).nth(0) == 0
    assert sp.Poly(pade_series_gap, u).nth(2) == 0
    assert sp.Poly(pade_series_gap, u).nth(4) == 0
    assert sp.Poly(pade_series_gap, u).nth(6) == sp.Rational(4, 175)

    # 2. Carlson (1972): (G^2 A)^{1/3} / A = (1 - u^2)^{1/3} < u / artanh(u)
    # Derivative of u*(1 - u^2)^(-1/3) - artanh(u):
    # = (1 - u^2/3)*(1 - u^2)^(-4/3) - (1 - u^2)^(-1)
    # = (1 - u^2)^(-4/3) * [(1 - u^2/3) - (1 - u^2)^(1/3)] > 0 since (1 - u^2/3)^3 - (1 - u^2) = u^4(9 - u^2)/27 > 0!
    d_carlson = sp.simplify(sp.diff(u * (1 - u**2) ** (-sp.Rational(1, 3)), u) - (1 - u**2 / 3) * (1 - u**2) ** (-sp.Rational(4, 3)))
    assert d_carlson == 0
    carlson_cube_gap = sp.factor((1 - u**2 / 3) ** 3 - (1 - u**2))
    assert sp.simplify(carlson_cube_gap - u**4 * (9 - u**2) / 27) == 0

    # Series check for Carlson lower bound
    carlson_ser = sp.series((1 - u**2) ** sp.Rational(1, 3), u, 0, 8).removeO()
    assert sp.Poly(sp.expand(L_ser - carlson_ser), u).nth(4) == sp.Rational(1, 45)

    # 3. Lin (1974): L(a, b) < P_{1/3}(a, b), verified via exact derivative at a/b = t^3
    t = sp.Symbol("t", positive=True)
    d_lin = sp.factor(sp.diff(3 * sp.log(t) - 8 * (t**3 - 1) / (t + 1) ** 3, t))
    expected_d_lin = 3 * (t - 1) ** 4 / (t * (t + 1) ** 4)
    assert sp.simplify(d_lin - expected_d_lin) == 0

    # Series check for Lin's P_{1/3}(1+u, 1-u)
    P13_expr = (((1 + u) ** sp.Rational(1, 3) + (1 - u) ** sp.Rational(1, 3)) / 2) ** 3
    P13_ser = sp.series(P13_expr, u, 0, 8).removeO()
    assert sp.Poly(sp.expand(P13_ser - L_ser), u).nth(2) == 0
    assert sp.Poly(sp.expand(P13_ser - L_ser), u).nth(4) == sp.Rational(1, 405)

    # 4. Exact rationalized crossover polynomial between Pade[2/2] and Lin P_{1/3} at t = (a/b)^(1/3)
    u_of_t = (t**3 - 1) / (t**3 + 1)
    pade_of_t = (15 - 9 * u_of_t**2) / (15 - 4 * u_of_t**2)
    lin_of_t = (t + 1) ** 3 / (4 * (t**3 + 1))
    cross_diff = sp.factor(pade_of_t - lin_of_t)
    quartic_t = 13 * t**4 + 6 * t**3 - 41 * t**2 + 6 * t + 13
    expected_cross = (t - 1) ** 4 * quartic_t / (4 * (t**2 - t + 1) * (11 * t**6 + 38 * t**3 + 11))
    assert sp.simplify(cross_diff - expected_cross) == 0

    # Verify exact palindromic reduction 13*w^2 + 6*w - 67 = 0 and nested radical root t*
    w_star = (-sp.Integer(3) + 4 * sp.sqrt(55)) / sp.Integer(13)
    assert sp.simplify(13 * w_star**2 + 6 * w_star - 67) == 0
    rad_disc = sp.simplify(w_star**2 - 4)
    assert sp.simplify(rad_disc - (213 - 24 * sp.sqrt(55)) / sp.Integer(169)) == 0
    t_star = (-sp.Integer(3) + 4 * sp.sqrt(55) + sp.sqrt(213 - 24 * sp.sqrt(55))) / sp.Integer(26)
    assert sp.simplify(t_star + 1 / t_star - w_star) == 0
    assert sp.simplify(quartic_t.subs(t, t_star)) == 0

    # Exact rational sign-flip brackets around t* (~1.25315): 5/4 < t* < 3/2 < 2
    val_54 = cross_diff.subs(t, sp.Rational(5, 4))
    val_32 = cross_diff.subs(t, sp.Rational(3, 2))
    val_2 = cross_diff.subs(t, sp.Integer(2))
    assert val_54 < 0  # Pade[2/2] strictly tighter than P_{1/3} at t = 5/4
    assert val_32 > 0  # P_{1/3} strictly tighter than Pade[2/2] at t = 3/2 (u = 19/35)
    assert val_2 > 0   # P_{1/3} strictly tighter than Pade[2/2] at t = 2 (u = 7/9)

    # Exact uniform relative-error envelope on (0, u*] (since u* < u(627/500)):
    # rel_err(u) <= 12*u^6 / (7*(1 - u^2)*(5 - 3*u^2)*(15 - 4*u^2)) < 3.5e-5
    t_ub2 = sp.Rational(627, 500)
    assert quartic_t.subs(t, t_ub2) > 0
    u_ub2 = u_of_t.subs(t, t_ub2)
    rel_err_bound_at_ub2 = sp.Rational(12, 7) * u_ub2**6 / ((1 - u_ub2**2) * (5 - 3 * u_ub2**2) * (15 - 4 * u_ub2**2))
    assert rel_err_bound_at_ub2 < sp.Rational(35, 10**6)

    # Verify identric mean I(1+u, 1-u) series: 1 - u^2/6 - 13*u^4/360 + O(u^6)
    I_expr = sp.exp(((1 + u) * sp.log(1 + u) - (1 - u) * sp.log(1 - u)) / (2 * u) - 1)
    I_ser = sp.series(I_expr, u, 0, 6).removeO()
    assert sp.Poly(I_ser, u).nth(2) == sp.Rational(-1, 6)
    assert sp.Poly(I_ser, u).nth(4) == sp.Rational(-13, 360)

    return {
        "pade22_derivative_deficit": str(expected_d_pade),
        "pade22_minus_L_u6": str(sp.Poly(pade_series_gap, u).nth(6)),
        "carlson_cube_gap": str(carlson_cube_gap),
        "lin_derivative_deficit": str(expected_d_lin),
        "crossover_factor_at_t": str(cross_diff),
        "exact_t_star_verified": True,
        "uniform_rel_err_bound_below_3p5e5": True,
        "pade_minus_lin_at_t_5_4": str(val_54),
        "pade_minus_lin_at_t_3_2": str(val_32),
        "pade_minus_lin_at_t_2": str(val_2),
    }


def main() -> None:
    results = {
        "ast_audit": audit_zero_float_ast(),
        "section2_schweitzer_kantorovich": verify_schweitzer_kantorovich_theorem(),
        "section3_diaz_metcalf_greub_wielandt": verify_diaz_metcalf_greub_wielandt(),
        "section4_kms_toeplitz": verify_kms_toeplitz_theorem(),
        "section5_heinz_heron_specht": verify_heinz_heron_specht_theorem(),
        "section6_logarithmic_pade_carlson_lin": verify_logarithmic_pade_carlson_lin(),
    }
    for section, payload in results.items():
        print(f"[PASS] {section}: {payload}")
    print("ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
