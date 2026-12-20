# Young–Euler–Lagrange window inequalities, the two-sided asymptotic interval $[m^{1/m},\,p^{1/p}q^{1/q}]$, and non-extremality of the unweighted shift on $\ell_p^n$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460425.svg)](https://doi.org/10.5281/zenodo.25460425)

Paper and Lean 4 formalisation by Dmitry Serikov (`dmitry.serikoff@gmail.com`).

- `paper/lp_shift_young_euler_lagrange_bounds.pdf`, with its LaTeX source (`paper/lp_shift_young_euler_lagrange_bounds.tex`) and bibliography (`paper/references.bib`).
- `LpShiftYoungEulerLagrange/`: Lean 4 formalisation (Lean `v4.36.0`, Mathlib `v4.36.0`), 6 modules, **591 public declarations** (`0 sorry`, `0 native_decide`, standard axioms only).
- `scripts/verify_lp_shift_young_euler_lagrange.py`, deterministic numerical verification stand (`9/9` checks, `8/8` quantitative benchmarks), with output in `scripts/lp_shift_young_euler_lagrange_verification.json`.

## Mathematical overview

Fix $1 < p < \infty$, let $q = p/(p-1)$ be the Hölder conjugate exponent, put $\alpha_p = |1/p - 1/2|$, and let $m = \min(p, q) \in (1, 2]$. For an operator $T$ on $\ell_p^n$, let $W_p(T) = \{\langle Tx, J_p x\rangle : \|x\|_p = 1\}$ denote its spatial numerical range and let $C^W(T)$ be the smallest constant $K \ge 0$ such that $\|f(T)\|_{p\to p} \le K \sup_{z \in W_p(T)} |f(z)|$ holds for every polynomial $f$.

For the unweighted truncated forward shift $S_n = S_{(1,\dots,1)}$ on $\ell_p^n$, Müller and Tomilov (`arXiv:2606.22693v2`, §5.6, Proposition 5.15; §4.6, Proposition 4.16 in `v1`, using the lower bound of Blazhko et al., *Canad. J. Math.* **78** (2026), Theorem 4.3) established $c\,n^{\alpha_p} \le C^W(S_n) \le e\,n^{\alpha_p}$ with $e \approx 2.71828$, and the upper bound $e\,n^{\alpha_p}$ was extended to positive weighted shifts $S_w$ ($S_w e_j = w_j e_{j+1}$ for $0 \le j \le n-2$, $S_w e_{n-1} = 0$) in `10.5281/zenodo.25173372`. Writing (over sequences with strictly positive effective weights $w_k > 0$ for $k + 1 < n$)

$$\Lambda_{\mathrm{ws}}(p) = \limsup_{n\to\infty}\ \sup_{w > 0}\ \frac{C^W(S_w)}{n^{\alpha_p}},$$

this repository replaces the upper constant $e$ by the Young–Euler–Lagrange window sub-product constant $p^{1/p} q^{1/q} \le 2$ (with strict inequality $p^{1/p} q^{1/q} < 2$ for $p \ne 2$), proves the boosted-chirp lower bound $\Lambda_{\mathrm{ws}}(p) \ge m^{1/m} > 1$, determines the exact Hilbert-space value $\Lambda_{\mathrm{ws}}(2) = 2$ (recovering Choi's $p = 2$ upper bound $2$ with equality), pins down the unweighted shift at $\lim_{n\to\infty} n^{-\alpha_p} C^W(S_n) = 1$, and establishes strict asymptotic non-extremality of the unweighted shift $S_n$ for every $1 < p < \infty$.

## Main formalised results (all unconditional)

| Result | Lean 4 declaration |
|---|---|
| Euler–Lagrange window sub-product inequality $\prod_{k=i}^{j-1}(w_k/r) \le p^{1/p}q^{1/q} \le 2$ and exact equality iff $p=2$ | `EulerLagrangeSubProduct.subProduct_le`, `TaperedChirpAsymptotics.rpow_self_mul_rpow_conj_lt_two_of_ne`, `TaperedChirpAsymptotics.rpow_self_mul_rpow_conj_eq_two_iff` |
| Exact attainment of $p^{1/p}q^{1/q}$ at **every** window length $M \ge 2$ on $(p^{1/p}, 1, \dots, 1, q^{1/q})$ | `EulerLagrangeSubProduct.subProduct_bound_sharp`, `EulerLagrangeSubProduct.subProduct_bound_sharp_of_three_le` |
| Uniform weighted-shift Crouzeix bound $C^W(S_w) \le p^{1/p}q^{1/q} n^{\alpha_p} \le 2 n^{\alpha_p}$ | `AsymptoticShiftInterval.opNormLe_matPoly_shiftMat`, `TaperedChirpAsymptotics.crouzeixConst_shiftMat_le` |
| Young unit-disc inclusion $W_p(S_w) \subseteq \overline{\mathbb{D}}$ for both boosted orientations | `YoungBoostedShift.spatialRangeN_boostFirst_subset_closedBall`, `YoungBoostedShift.spatialRangeN_boostLast_subset_closedBall` |
| Von Neumann's inequality for contractive weighted shifts, proved from scratch without dilation theory | `ShiftVonNeumann.opNormLe_two_poly_unitShiftMat`, `ShiftVonNeumann.opNormLe_two_poly_shiftMat`, `ShiftVonNeumann.opNormLe_two_poly_smul_shiftMat` |
| Unweighted shift upper bound $C^W(S_n) \le (\cos\frac{\pi}{n+1})^{-(n-1)} n^{\alpha_p}$ and exact limit $n^{-\alpha_p} C^W(S_n) \to 1$ | `TaperedChirpAsymptotics.hasCrouzeixBound_unitShiftMat_cos`, `TaperedChirpAsymptotics.tendsto_unitShift_crouzeix_ratio_one` |
| Two-sided asymptotic interval $1 < m^{1/m} \le \liminf_n \sup_{w>0} n^{-\alpha_p} C^W(S_w) \le \Lambda_{\mathrm{ws}}(p) \le p^{1/p}q^{1/q} \le 2$ and exact Hilbert-space value $\Lambda_{\mathrm{ws}}(2) = 2$ | `TaperedChirpAsymptotics.lambdaWS_mem_young_interval`, `TaperedChirpAsymptotics.shiftSupRatio_two_eq_two`, `TaperedChirpAsymptotics.lambdaWS_two_eq_two` |
| Strict asymptotic non-extremality of the unweighted shift $S_n$ for every $1 < p < \infty$ | `TaperedChirpAsymptotics.eventually_unitShift_strictly_subextremal` |
| $2 \times 2$ window $w_0 = p^{1/p}q^{1/q}$: $W_p(S_{(w_0)}) = \overline{\mathbb{D}}$ and exact affine constant $p^{1/p}q^{1/q}$ | `AsymptoticShiftInterval.crouzeix_two_affine` |

## Key mechanisms

1. **Euler–Lagrange exponent cancellation and telescoping.** At an interior maximiser of $F(x) = \sum_{k=0}^{M-2} w_k x_k x_{k+1}^{p-1}$ on the nonnegative $\ell_p$ sphere, the Lagrange multiplier equals the maximum $r = \max F$ itself, and the normalised edge shares $u_k, v_k$ satisfy $u_0 = 1$, $v_{M-2} = 1$, $u_k + v_{k-1} = 1$, together with the coordinate-free identity $(p u_k)^{1/p} (q v_k)^{1/q} = w_k / r$. Regrouping $\prod_{k=i}^{j-1} (w_k/r)$ into adjacent internal pairs $(q v_k)^{1/q} (p u_{k+1})^{1/p} \le u_{k+1} + v_k = 1$ collapses every interior factor to $1$ and leaves only the two boundary factors $p^{1/p}$ and $q^{1/q}$.
2. **Von Neumann's inequality without unitary dilations.** Mathlib contains no von Neumann inequality. For the unweighted shift $S_1$, discrete Parseval over roots of unity turns the Cauchy convolution norm into an average over the unit circle. For contractive weighted shifts $|w_j| \le 1$, $S_w S_w^*$ is already diagonal, so the Sz.-Nagy–Foiaş $C_{\cdot 0}$ defect operator is explicit without operator square roots or functional calculus, and nilpotency makes the observability isometry into $S_1 \otimes I_n$ finite and exact.
3. **Boosted Gaussian-tapered quadratic chirp.** Multiplying a Gaussian-tapered quadratic chirp $P_d(z)$ (analysed via Poisson summation on $\mathbb{Z}$) by $z$ annihilates the constant term without raising its supremum on $\overline{\mathbb{D}}$. Pairing $z P_d(z)$ with $(p^{1/p}, 1, \dots, 1)$ for $1 < p \le 2$ (evaluating at $e_0$ and applying Hölder) and with $(1, \dots, 1, q^{1/q})$ for $p > 2$ (testing the last row against reversed unimodular phases) keeps $W_p(S_w) \subseteq \overline{\mathbb{D}}$ while amplifying the active column or row by the exact factor $m^{1/m} > 1$.
4. **The $2 \times 2$ Blaschke phenomenon.** For $n = 2$ and $\kappa_p = p^{1/p} q^{1/q}$, nilpotency gives $f(S_{(\kappa_p)}) = f(0) I + f'(0) S_{(\kappa_p)}$, yielding the exact constant $\kappa_p$ on affine polynomials (`AsymptoticShiftInterval.crouzeix_two_affine`). Over general polynomials of degree at least two, however (proved in the paper, not formalised in Lean), $\ell_p^2 \leftrightarrow \ell_q^2$ transposition duality and Taylor truncations of the Blaschke factors $B_s(z) = (z + s)/(1 + sz)$ as $s \downarrow 0$ give $C^W(S_{(\kappa_p)}) = \max_{s \in [0, 1]} \|s I + (1 - s^2)\kappa_p E\|_{p\to p} > \kappa_p$ for **every** $p \in (1, \infty) \setminus \{2\}$, so $C^W(S_{(\kappa_p)}) = \kappa_p$ holds if and only if $p = 2$.

## Provenance

- `LpShiftYoungEulerLagrange/LpSpatialNumericalRange.lean` (`2654` lines, `159` declarations) is carried (with namespace rename and Lean 4.36 linter cleanup) from the author's earlier archive `lp-spatial-numerical-range-lean` (Zenodo DOI `10.5281/zenodo.25173372`).
- In `LpShiftYoungEulerLagrange/TaperedChirpAsymptotics.lean` (`2192` lines, `136` declarations), the sine-vector estimate for $S_n$ and the Poisson-summation core of the Gaussian-tapered quadratic chirp are adapted from `TruncatedShiftAsymptoticOne.lean` and `TruncatedShiftTaperedChirpLowerBound.lean` of `10.5281/zenodo.25173372`, simplified via direct path-based disc inclusion and extended to Young-boosted shifts, strict non-extremality of $S_n$, strictness $p^{1/p}q^{1/q} < 2$ for $p \ne 2$, the formal `limsup`/`liminf` interval for $\Lambda_{\mathrm{ws}}(p)$, and the exact Hilbert-space value $\Lambda_{\mathrm{ws}}(2) = 2$.
- `YoungBoostedShift.lean` (`634` lines, `47` declarations), `ShiftVonNeumann.lean` (`908` lines, `91` declarations), `EulerLagrangeSubProduct.lean` (`1589` lines, `91` declarations), and `AsymptoticShiftInterval.lean` (`1104` lines, `67` declarations) are new to this repository.

## Building and auditing

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` runs `#print axioms` on all **591** public declarations across the six modules. Every declaration (and every private/auxiliary constant in the compiled environment) depends solely on a subset of the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero `native_decide`.

## Numerical verification stand

```bash
python3 scripts/verify_lp_shift_young_euler_lagrange.py
```

Requires `numpy`, `scipy`, and `mpmath`. Deterministic apart from wall-clock timings (`SEED = 20261216`); exits `0` when all `9/9` correctness checks and `8/8` quantitative benchmarks pass (`0` uncertified maximisers).

## Licence

Apache-2.0; see `LICENSE`.
