#!/usr/bin/env python3
"""35-digit mpmath coordinate generator for Figure 1 of the manuscript.

Panel (A): Sharp finite-N odd Schweitzer-Kantorovich ratios K_3^max(h) and K_5^max(h)
           (with K_7^max(h) printed as an additional Remark 2.2 benchmark) versus the
           continuous Kantorovich constant K_inf(h) = (h+1)^2/(4h), sqrt(K_inf(h)),
           and Specht's ratio S(h) on h in [1, 10].
Panel (B): Normalized logarithmic mean L(1+u, 1-u)/A = u/artanh(u) sandwiched between
           Carlson's lower bound (1-u^2)^(1/3), the rational Pade[2/2] upper envelope
           (15-9u^2)/(15-4u^2), and Lin's P_{1/3}(1+u, 1-u)/A on u in [0, 0.99],
           plus the exact Pade[2/2]-vs-Lin crossover root (t*, u*, y*) cross-checked
           against the closed-form nested radical.
"""
from __future__ import annotations

import mpmath as mp


def fmt_coords(pts: list[tuple[mp.mpf, mp.mpf]], digits: int = 5) -> str:
    return " ".join(f"({mp.nstr(x, digits)},{mp.nstr(y, digits)})" for x, y in pts)


def main() -> None:
    mp.mp.dps = 35

    # Panel A: h in [1, 10]
    hs = [mp.mpf(1) + mp.mpf(9) * k / 36 for k in range(37)]

    def K_inf(h: mp.mpf) -> mp.mpf:
        return (h + 1) ** 2 / (4 * h)

    def K_odd(N: int, h: mp.mpf) -> mp.mpf:
        q = N // 2
        return 1 + mp.mpf(q * (q + 1)) / (N**2) * (h - 1) ** 2 / h

    def S_specht(h: mp.mpf) -> mp.mpf:
        if h == 1:
            return mp.mpf(1)
        return (h - 1) * mp.power(h, 1 / (h - 1)) / (mp.e * mp.log(h))

    print("=== PANEL A: K_inf(h), K_3(h), K_5(h), K_7(h), S(h), sqrt(K_inf(h)) ===")
    for name, fn in [
        ("K_inf", K_inf),
        ("K_7", lambda h: K_odd(7, h)),
        ("K_5", lambda h: K_odd(5, h)),
        ("K_3", lambda h: K_odd(3, h)),
        ("S_specht", S_specht),
        ("sqrt_K_inf", lambda h: mp.sqrt(K_inf(h))),
    ]:
        pts = [(h, fn(h)) for h in hs]
        print(f"% {name}:")
        print(fmt_coords(pts, 5))

    print("\n=== PANEL A BENCHMARKS AT h = 4, 10 ===")
    for h_int in (2, 4, 10):
        h = mp.mpf(h_int)
        print(
            f"h={h_int}: K_3={mp.nstr(K_odd(3, h), 10)}, K_5={mp.nstr(K_odd(5, h), 10)}, "
            f"K_inf={mp.nstr(K_inf(h), 10)}, S={mp.nstr(S_specht(h), 10)}, "
            f"sqrtK={mp.nstr(mp.sqrt(K_inf(h)), 10)}"
        )

    # Panel B: u in [0, 0.99]
    us = [mp.mpf(k) / 40 for k in range(40)] + [mp.mpf("0.99")]

    def L_norm(u: mp.mpf) -> mp.mpf:
        if u == 0:
            return mp.mpf(1)
        return u / mp.atanh(u)

    def carlson(u: mp.mpf) -> mp.mpf:
        return mp.power(1 - u**2, mp.mpf(1) / 3)

    def pade22(u: mp.mpf) -> mp.mpf:
        return (15 - 9 * u**2) / (15 - 4 * u**2)

    def lin_p13(u: mp.mpf) -> mp.mpf:
        return ((mp.power(1 + u, mp.mpf(1) / 3) + mp.power(1 - u, mp.mpf(1) / 3)) / 2) ** 3

    print("\n=== PANEL B: Carlson, L_norm, Pade[2/2], Lin P_{1/3} ===")
    for name, fn in [
        ("Carlson", carlson),
        ("L_norm", L_norm),
        ("Pade22", pade22),
        ("Lin_P13", lin_p13),
    ]:
        pts = [(u, fn(u)) for u in us]
        print(f"% {name}:")
        print(fmt_coords(pts, 5))

    # Exact crossover root u* where Pade[2/2](u*) = Lin P_{1/3}(u*)
    u_star = mp.findroot(lambda u: pade22(u) - lin_p13(u), mp.mpf("0.326"))
    t_star = mp.power((1 + u_star) / (1 - u_star), mp.mpf(1) / 3)
    t_star_closed = (-3 + 4 * mp.sqrt(55) + mp.sqrt(213 - 24 * mp.sqrt(55))) / 26
    assert abs(t_star - t_star_closed) < mp.mpf("1e-30")
    ratio_star = (1 + u_star) / (1 - u_star)
    y_star = pade22(u_star)
    print("\n=== PANEL B EXACT CROSSOVER ===")
    print(f"u* = {mp.nstr(u_star, 15)}")
    print(f"t* = (a/b)^(1/3) = {mp.nstr(t_star, 15)} (closed-form diff = {mp.nstr(abs(t_star - t_star_closed), 5)})")
    print(f"a/b* = {mp.nstr(ratio_star, 15)}")
    print(f"y* = Pade22(u*) = P13(u*) = {mp.nstr(y_star, 15)}")
    print(f"L_norm(u*) = {mp.nstr(L_norm(u_star), 15)}")
    print(f"Relative error Pade[2/2] vs L at u*: {mp.nstr((y_star - L_norm(u_star)) / L_norm(u_star), 8)}")


if __name__ == "__main__":
    main()
