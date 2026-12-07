# Exact Reverse Cauchy–Schwarz, Kantorovich–Schweitzer–Wielandt, and Kac–Murdock–Szegő Spectral Condition Geometry

**Sharp Even/Odd Finite-$N$ Schweitzer Laws, Zero-Square-Root Diaz–Metcalf and Wielandt Angle Deficits, Tridiagonal Toeplitz SOS Sandwiches, Heinz–Heron Quartic Gaps, and Rational Padé–Lin Logarithmic Mean Envelopes**

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
- **Version:** `1.0.1`
- **Licenses:** Manuscript (`paper/`) under `CC-BY-4.0`; Lean 4 formalization (`lean/`) and Python verification scripts (`scripts/`, `tests/`) under `MIT`.

## Main Results

1. **Sharp Even/Odd Finite-$N$ Schweitzer–Lupaș–Kantorovich Law & Exact 1-Coordinate Vertex-Convexity Deficit (Theorem 2.1):**
   Establishes an exact zero-division 1-coordinate reciprocal vertex-convexity deficit identity on $[m, M]^N$ and proves by structural induction for every integer $N \ge 1$ the classical Schweitzer–Lupaș bound
   $$\left(\frac{1}{N}\sum_{i=1}^N x_i\right)\left(\frac{1}{N}\sum_{i=1}^N \frac{1}{x_i}\right) \le 1 + \frac{\lfloor N/2\rfloor\lceil N/2\rceil}{N^2}\,\frac{(M-m)^2}{mM},$$
   which (for $m < M$) strictly tightens the continuous Kantorovich constant $\frac{(M+m)^2}{4mM}$ by $\frac{(M-m)^2}{4N^2 mM}$ for every odd $N = 2q + 1$.
2. **Zero-Square-Root Greub–Rheinboldt SOS, Diaz–Metcalf, Pólya–Szegő, & Wielandt Harmonic-Shift Deficits (Theorem 3.1):**
   Proves an exact all-$N$ algebraic sum-of-squares deficit identity linking Diaz–Metcalf (1963), Greub–Rheinboldt (1959), and Pólya–Szegő (1925)/Cassels (1951), together with an eigenbasis proof of Wielandt's (1953) angle inequality via the harmonic shift $s = \frac{2mM}{M+m}$.
3. **Exact Kac–Murdock–Szegő Toeplitz Inverse, Determinant, & SOS Spectral Condition Sandwich (Theorem 4.1):**
   Certifies entrywise for all $N \ge 2$ that $T_N(\rho) B_N(\rho) = (1 - \rho^2) I_N$ with $\det T_N(\rho) = (1 - \rho^2)^{N-1}$, and derives exact sum-of-squares quadratic-form upper and lower identities proving strict finite-$N$ spectral inclusion $\frac{1-|\rho|}{1+|\rho|} < \lambda_{\min}(T_N(\rho)) \le \lambda_{\max}(T_N(\rho)) < \frac{1+|\rho|}{1-|\rho|}$, condition bound $\kappa(T_N(\rho)) < \left(\frac{1+|\rho|}{1-|\rho|}\right)^2$, and steepest-descent contraction rate $\frac{\kappa - 1}{\kappa + 1} < \frac{2|\rho|}{1+\rho^2}$.
4. **Heinz–Heron Quartic Deficit & Specht–Kantorovich Series Separation (Theorem 5.1):**
   Establishes exact SOS deficit chains for $G \le H_{1/4} \le P_{1/2} \le A$, Bhatia's (2006) optimal Heron–Heinz quartic gap $K_{1/4}(u^4, v^4) - H_{1/4}(u^4, v^4) = \frac{1}{8}(u-v)^4$, and the exact fourth-order Taylor separation $S(1+x) - \sqrt{K(1+x)} = \frac{1}{288}x^4 + O(x^5)$.
5. **Rational Padé$[2/2]$, Carlson (1972), and Lin (1974) Logarithmic Mean Deficits & Exact Palindromic-Quartic Crossover (Theorem 6.1):**
   Derives exact positive derivative deficits for Carlson's lower bound $(G^2 A)^{1/3} < L$, the rational Padé$[2/2]$ upper envelope $L(1+u, 1-u) < \frac{15 - 9u^2}{15 - 4u^2}$ ($O(u^6)$ error $\frac{4}{175}u^6$), and Lin's power mean $L < P_{1/3}$ ($O(u^4)$ error $\frac{1}{405}u^4$), and solves the exact Padé$[2/2]$-vs-$P_{1/3}$ crossover in closed form via the palindromic quartic $13t^4 + 6t^3 - 41t^2 + 6t + 13 = 0 \iff 13(t+t^{-1})^2 + 6(t+t^{-1}) - 67 = 0$ at $t^* = \frac{-3 + 4\sqrt{55} + \sqrt{213 - 24\sqrt{55}}}{26} \approx 1.253147$ ($a/b \approx 1.967914$).

## Repository Structure

- `lean/ReverseCauchySchwarzKantorovich.lean`: Standalone zero-Mathlib Lean 4.36.0 formalization (26 substantive theorems, `-DwarningAsError=true`, `0 sorry`, core axioms only).
- `lean/AuditAxioms.lean`: 1:1 `#print axioms` audit for all 26 theorems.
- `scripts/verify_zero_float.py`: AST-audited zero-float SymPy symbolic verifier (`ZERO_FLOAT_AST_CLEAN`).
- `scripts/compute_fig1_coords.py`: 35-digit `mpmath` coordinate generator for Figure 1 (plus exact nested-radical crossover cross-check).
- `tests/test_kantorovich_geometry.py`: 6-test `pytest` suite including exhaustive finite-grid Schweitzer checks for $N \in \{1,2,3,4,5\}$, boundary cases ($m=M, \rho=0$), and Sylvester minor checks for $T_N(\rho)$.
- `paper/main.tex`, `paper/references.bib`: Publication-grade A4 LaTeX manuscript (24 verified primary references).

## Reproduction Commands

```bash
# 1. Standalone Lean 4.36.0 verification & 26/26 axiom audit
cd lean && lake build && lake env lean AuditAxioms.lean

# 2. AST-audited zero-float SymPy verification & pytest suite
python scripts/verify_zero_float.py
pytest -v tests/test_kantorovich_geometry.py

# 3. 35-digit mpmath Figure 1 coordinates & crossover verification
python scripts/compute_fig1_coords.py

# 4. LaTeX manuscript compilation
cd paper && pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
```
