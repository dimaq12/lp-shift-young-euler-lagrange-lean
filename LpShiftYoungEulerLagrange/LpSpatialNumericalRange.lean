/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The spatial numerical range on `ℓ_p^2`

This module studies the spatial numerical range
`W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}` of a `2 × 2` matrix `T = [[a, b], [c, d]]` acting on `ℓ_p^2`,
`1 < p < ∞`, following V. Müller and Y. Tomilov (arXiv:2606.22693, Proposition 2.1
(parametrisation) and Remark 2.2 (ellipses)). We are grateful to the authors for the
clear geometric description on which everything below rests.

Main statements (all machine-checked):

* `pairing2_param`, `unit_sphere_param`: the Müller–Tomilov parametrisation of `⟨T x, J x⟩`;
* `ellipse_form`: each slice `E_r` is an ellipse with semi-axes `Bβ(r) + Cγ(r)` and
  `|Bβ(r) − Cγ(r)|`, where `β(r) = r^{1/q}(1−r)^{1/p}`, `γ(r) = r^{1/p}(1−r)^{1/q}`;
* `pinch_iff`, `pinch_iff_ratio`, `rStar_mem`, `rStar_pinch`, `pinch_unique`: for `p ≠ 2` and
  `bc ≠ 0` the slice degenerates exactly at `r_* = κ/(1+κ)`, `κ = (C/B)^{p/(p−2)}`;
* `betaF_tparam`, `gammaF_tparam`, `betaF_four`, `gammaF_four`: rational parametrisation
  (for `p = 4` every slice is rational in `t`);
* `filled_tube`: `W(T)` is the union of the filled slice ellipses;
* `betaF_deriv2`, `gammaF_deriv2`: `β''/β = γ''/γ = −α(1−α)/(r²(1−r)²)`, `α = 1/p`;
* `concaveOn_axisPlus`, `concaveOn_axisMinus_left`, `concaveOn_axisMinus_right`,
  `star_of_axes_bound`, `star_center_rStar`, `star_center_of_const_sign`;
* `muller_tomilov_lp2_always_star_shaped`, `muller_tomilov_lp2_always_star_shaped'`:
  for every `1 < p < ∞` and every `T ∈ L(ℓ_p^2)` the set `W(T)` is star-shaped, with a star
  centre on the diagonal segment `[d, a]` (the pinch centre `r_* a + (1 − r_*) d` when
  `p ≠ 2`, `bc ≠ 0`; any point of `[d, a]` in the degenerate cases);
* `spatialRange`, `pairing2_unimodular`, `mem_spatialRange_iff`: with `W(T)` defined directly from
  unit vectors of `ℓ_p^2`, the parametrisation above describes `W(T)` exactly (including the
  endpoints `r = 0, 1`);
* `spatialRange_star_shaped`: hence `W(T)`, defined from unit vectors, is star-shaped;
* `rStar_paper_example`: `r_* = 216/341` for the matrix of arXiv:2606.22693, Proposition 2.10 (§2.3);
* `sum_sq_le_card_mul_Lp`: the `ℓ_2^n`/`ℓ_p^n` comparison inequality.

Direct sums of blocks (all machine-checked):

* `pairingN`, `spatialRangeN`: the spatial numerical range of a matrix on `ℓ_p^ι`, `ι` finite;
* `star_center_convexJoin`: if `A` is star-shaped from `a₀ ∈ A` and `B` from `b₀ ∈ B`, every
  point of `[a₀, b₀]` is a star centre of the convex join of `A` and `B` (no assumption on
  `A ∩ B`);
* `spatialRangeN_fromBlocks`: `W(A ⊕_p B)` is the convex join of `W(A)` and `W(B)` (this
  generalises the padding identity of Remark 2.11 of arXiv:2606.22693, §2.3);
* `spatialRangeN_reindex`, `spatialRangeN_one`, `spatialRangeN_two`, `starKernel_fromBlocks`;
* `lp_block_one_two_always_star_shaped`: in every finite dimension, an operator which is (up to a
  permutation of coordinates) an `ℓ_p`-direct sum of `1 × 1` and `2 × 2` blocks has a star-shaped
  spatial numerical range, star-shaped from one of its points; the star kernel contains the convex
  hull of star centres chosen in the blocks.

Tridiagonal Toeplitz operators `T = a₋₁ S_L + a₀ I + a₁ S_R` on `ℓ_p(ℕ)` with unequal
coefficients (Remark 4.8 of arXiv:2606.22693, §4.2), on finitely supported vectors (machine-checked):

* `tridiagPairing_eq`: the direct expansion of `⟨T x, J x⟩` into edge terms;
* `tridiag_support_eq`: exact variational formula for the support function
  `sup Re(e^{-iψ}(⟨T x, J x⟩ - a₀)) = sup_w ∑ₙ |e^{-iψ} a₁ wₙ^{1/p} wₙ₊₁^{1-1/p} + e^{iψ} ā₋₁ wₙ₊₁^{1/p} wₙ^{1-1/p}|`
  (supremum over probability weights `w`), for every direction `ψ`;
* `tridiag_upper_bound_strict_gap`: for `T = S_R` and `p ≠ 2` all values lie in the closed unit
  disc, whereas the upper-bound set `2 𝓔_p(1, 0)` of Theorem 4.2 has a point of modulus
  `2 p^{-1/p} (1 - 1/p)^{1-1/p} > 1`;
* `periodic_point_mem_closure`, `spectralEllipse_im_le`, `tridiag_strict_thickening_beyond_ellipse`,
  `thickening_condition_iff`, `exists_delta_ne_zero`, `tridiag_thickening_nonvacuous`: for real
  `0 ≤ a₋₁ ≤ a₁`, the two-periodic phase-flipped vectors give points of `closure W(T)` with
  imaginary displacement `(a₁ + a₋₁) δ_p(u, v)`, which strictly exceeds the vertical semi-axis
  `a₁ - a₋₁` of the spectral ellipse of Proposition 4.3 when `a₁ - a₋₁ < (a₁ + a₋₁)|δ_p(u, v)|`;
  this happens for suitable coefficients whenever `p ≠ 2`.

The Banach-space numerical range in standard Mathlib types (machine-checked):

* `lumerNumericalRange`: `W(T) = {f (T x) : ‖x‖ = 1, ‖f‖ = 1, f x = 1}` for `T : X →L[ℂ] X`,
  `f : StrongDual ℂ X`; this is the definition `W(T) = {⟨T x, x*⟩ : (x, x*) ∈ Π(X)}` of
  arXiv:2606.22693, §1.1;
* `hasDerivAt_norm_add_mul_rpow`, `eq_dualityMap_of_norming`, `dualityMap_norming`,
  `existsUnique_norming_functional`: every unit vector of `WithLp p (Fin 2 → ℂ)`, `1 < p < ∞`, has
  exactly one norming functional, `y ↦ ∑ⱼ yⱼ x̄ⱼ |xⱼ|^{p-2}` (the proof uses differentiability of
  the norm, not the equality case of Hölder's inequality);
* `lumerNumericalRange_eq_spatialRange`: on `WithLp p (Fin 2 → ℂ)` the Banach-space numerical
  range coincides with `spatialRange`;
* `muller_tomilov_piLp2_lumer_starConvex`: the star-shapedness theorem stated with `WithLp`,
  `→L[ℂ]`, `StrongDual` and `StarConvex ℝ` only.

The chiral four-cycle for `(p, a₁, a₋₁, ψ) = (4, 1, 1/2, π/2)` (machine-checked):

* `chiralEdge`, `norm_supportTerm_eq_chiralEdge`: the edge summand
  `f(u, v) = |u^{1/4} v^{3/4} - ½ v^{1/4} u^{3/4}|` of `tridiag_support_eq`;
* `two_periodic_unequal_le`: `f(u, v) + f(v, u) ≤ 3√2/8` whenever `u, v ≥ 0`, `u + v = 1`;
* `chiral_four_cycle_beats_two_periodic`: for `w = (3⁴, 4⁴, 6⁴, 8⁴)/5729` the cycle sum
  `∑ᵢ f(wᵢ, wᵢ₊₁)` equals `210/337 > 3√2/8`;
* `chiral_chain_exceeds_two_periodic`, `exists_unit_pairing_exceeds_two_periodic`: on the
  eight-site chain repeating the cycle twice the support functional equals `3294/5729 > 3√2/8`,
  so the support function of `W(T)` in the direction `ψ = π/2` is not attained by two-periodic
  vectors.

The variational formula gives the support function, and hence the closed convex set
`W_e(T) = closure W(T)`, as the value of an explicit optimisation problem; a closed-form
evaluation of that problem for unequal coefficients is not attempted here. The passage from
finitely supported vectors to all of `ℓ_p(ℕ)` (density) is standard and is not formalized.

Star-shapedness on `ℓ_p^n` for `n ≥ 3` beyond the block-diagonal case, and on `ℓ_p`, and the
finite-dimensional Crouzeix-growth question of Müller and Tomilov, are not addressed here and
remain open.
-/

open Real Complex

namespace LpShiftYoungEulerLagrange.LpSpatialNumericalRange

noncomputable section

/-- `β(r) = r^{1/q} (1-r)^{1/p}` with `1/q = 1 - 1/p`. -/
def betaF (p r : ℝ) : ℝ := r ^ (1 - 1 / p) * (1 - r) ^ (1 / p)

/-- `γ(r) = r^{1/p} (1-r)^{1/q}`. -/
def gammaF (p r : ℝ) : ℝ := r ^ (1 / p) * (1 - r) ^ (1 - 1 / p)

/-- The Müller–Tomilov point `a r + d (1-r) + b β(r) e^{iθ} + c γ(r) e^{-iθ}`. -/
def wpt (p : ℝ) (a b c d : ℂ) (r θ : ℝ) : ℂ :=
  a * r + d * (1 - r) + b * betaF p r * exp (θ * I) + c * gammaF p r * exp (-(θ * I))

/-- The spatial pairing `⟨T x, J(x)⟩` on `ℓ_p^2`, `J(x)_j = x_j |x_j|^{p-2}`. -/
def pairing2 (p : ℝ) (a b c d x₁ x₂ : ℂ) : ℂ :=
  (a * x₁ + b * x₂) * (starRingEnd ℂ x₁) * ((‖x₁‖ ^ (p - 2) : ℝ) : ℂ)
    + (c * x₁ + d * x₂) * (starRingEnd ℂ x₂) * ((‖x₂‖ ^ (p - 2) : ℝ) : ℂ)

lemma rpow_key1 {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    s ^ (1 / p) * (s ^ (1 / p)) ^ (p - 2) = s ^ (1 - 1 / p) := by
  rw [← Real.rpow_mul hs.le, ← Real.rpow_add hs]
  congr 1
  field_simp
  ring

lemma rpow_key2 {s p : ℝ} (hs : 0 < s) :
    s ^ (1 / p) * s ^ (1 - 1 / p) = s := by
  rw [← Real.rpow_add hs]
  norm_num

/-- The parametrising vectors `(r^{1/p}, e^{iθ}(1-r)^{1/p})` lie on the unit sphere of `ℓ_p^2`. -/
theorem unit_sphere_param {p r : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r ^ (1 / p)) ^ p + ((1 - r) ^ (1 / p)) ^ p = 1 := by
  have h1 : 0 ≤ 1 - r := by linarith
  rw [one_div, Real.rpow_inv_rpow hr0 hp.ne', Real.rpow_inv_rpow h1 hp.ne']
  ring

/-- **Müller–Tomilov parametrisation (Prop. `lp2-reduction`).** On the unit vector
`x = (r^{1/p}, e^{iθ}(1-r)^{1/p})` of `ℓ_p^2`, `⟨T x, J x⟩ = a r + d(1-r) + bβ e^{iθ} + cγ e^{-iθ}`. -/
theorem pairing2_param {p r : ℝ} (hp : 1 < p) (hr0 : 0 < r) (hr1 : r < 1)
    (a b c d : ℂ) (θ : ℝ) :
    pairing2 p a b c d ((r ^ (1 / p) : ℝ) : ℂ) (exp (θ * I) * (((1 - r) ^ (1 / p) : ℝ) : ℂ))
      = wpt p a b c d r θ := by
  have hp0 : 0 < p := by linarith
  have hs : 0 < 1 - r := by linarith
  set u : ℝ := r ^ (1 / p) with hu
  set v : ℝ := (1 - r) ^ (1 / p) with hv
  have hu0 : 0 ≤ u := Real.rpow_nonneg hr0.le _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hs.le _
  have hnu : ‖(u : ℂ)‖ = u := Complex.norm_of_nonneg hu0
  have hnv : ‖exp (θ * I) * (v : ℂ)‖ = v := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_of_nonneg hv0]
  have hconj : starRingEnd ℂ (exp (θ * I)) = exp (-(θ * I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hee : exp (θ * I) * exp (-(θ * I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have k1 : u * u ^ (p - 2) = r ^ (1 - 1 / p) := rpow_key1 hr0 hp0
  have k2 : u * r ^ (1 - 1 / p) = r := rpow_key2 hr0
  have k3 : v * v ^ (p - 2) = (1 - r) ^ (1 - 1 / p) := rpow_key1 hs hp0
  have k4 : v * (1 - r) ^ (1 - 1 / p) = 1 - r := rpow_key2 hs
  have K1 : (u : ℂ) * ((u ^ (p - 2) : ℝ) : ℂ) = ((r ^ (1 - 1 / p) : ℝ) : ℂ) := by
    exact_mod_cast k1
  have K2 : (u : ℂ) * ((r ^ (1 - 1 / p) : ℝ) : ℂ) = (r : ℂ) := by
    exact_mod_cast k2
  have K3 : (v : ℂ) * ((v ^ (p - 2) : ℝ) : ℂ) = (((1 - r) ^ (1 - 1 / p) : ℝ) : ℂ) := by
    exact_mod_cast k3
  have K4 : (v : ℂ) * (((1 - r) ^ (1 - 1 / p) : ℝ) : ℂ) = ((1 - r : ℝ) : ℂ) := by
    exact_mod_cast k4
  unfold pairing2 wpt betaF gammaF
  rw [hnu, hnv, map_mul, hconj, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [← hu, ← hv]
  have e1 : (a * u + b * (exp (θ * I) * v)) * u * ((u ^ (p - 2) : ℝ) : ℂ)
      = a * (u * (u * ((u ^ (p - 2) : ℝ) : ℂ)))
        + b * exp (θ * I) * v * (u * ((u ^ (p - 2) : ℝ) : ℂ)) := by ring
  have e2 : (c * u + d * (exp (θ * I) * v)) * (exp (-(θ * I)) * v) * ((v ^ (p - 2) : ℝ) : ℂ)
      = c * exp (-(θ * I)) * u * (v * ((v ^ (p - 2) : ℝ) : ℂ))
        + d * (exp (θ * I) * exp (-(θ * I))) * (v * (v * ((v ^ (p - 2) : ℝ) : ℂ))) := by ring
  rw [e1, e2, K1, K3, K2, K4, hee]
  push_cast
  ring

/-- **Ellipse form of the slices.** With `b = B e^{iφ}`, `c = C e^{iψ}`, the slice point equals
`e^{iσ}((Bβ+Cγ) cos η + i (Bβ-Cγ) sin η)`, `σ = (φ+ψ)/2`, `η = θ + (φ-ψ)/2`. -/
theorem ellipse_form (B C φ ψ β γ θ : ℝ) :
    (B * exp (φ * I)) * β * exp (θ * I) + (C * exp (ψ * I)) * γ * exp (-(θ * I))
      = exp (((φ + ψ) / 2 : ℝ) * I) *
        (((B * β + C * γ : ℝ) : ℂ) * Complex.cos ((θ + (φ - ψ) / 2 : ℝ))
          + I * ((B * β - C * γ : ℝ) : ℂ) * Complex.sin ((θ + (φ - ψ) / 2 : ℝ))) := by
  set x : ℂ := exp ((φ / 2 : ℝ) * I)
  set y : ℂ := exp ((ψ / 2 : ℝ) * I)
  set e : ℂ := exp ((θ : ℝ) * I)
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hy : y ≠ 0 := Complex.exp_ne_zero _
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hφ : exp (φ * I) = x * x := by
    simp only [x]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hψ : exp (ψ * I) = y * y := by
    simp only [y]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hθ' : exp (-(θ * I)) = e⁻¹ := by
    simp only [e]; rw [← Complex.exp_neg]
  have hσ : exp (((φ + ψ) / 2 : ℝ) * I) = x * y := by
    simp only [x, y]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hη : exp (((θ + (φ - ψ) / 2 : ℝ) : ℂ) * I) = e * x * y⁻¹ := by
    simp only [x, y, e]; rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hη' : exp (-(((θ + (φ - ψ) / 2 : ℝ) : ℂ) * I)) = e⁻¹ * x⁻¹ * y := by
    rw [Complex.exp_neg, hη]; field_simp
  rw [Complex.cos, Complex.sin]
  have hm : -(((θ + (φ - ψ) / 2 : ℝ) : ℂ)) * I = -(((θ + (φ - ψ) / 2 : ℝ) : ℂ) * I) := by ring
  rw [hm, hη, hη', hφ, hψ, hθ', hσ]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `β = γ · (r/(1-r))^{(p-2)/p}` on `(0,1)`. -/
lemma betaF_eq_gammaF_mul {p r : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hr1 : r < 1) :
    betaF p r = gammaF p r * (r / (1 - r)) ^ ((p - 2) / p) := by
  have hs : 0 < 1 - r := by linarith
  unfold betaF gammaF
  rw [Real.div_rpow hr0.le hs.le]
  have h1 : r ^ (1 - 1 / p) = r ^ (1 / p) * r ^ ((p - 2) / p) := by
    rw [← Real.rpow_add hr0]; congr 1; field_simp; ring
  have h2 : (1 - r) ^ (1 - 1 / p) = (1 - r) ^ (1 / p) * (1 - r) ^ ((p - 2) / p) := by
    rw [← Real.rpow_add hs]; congr 1; field_simp; ring
  have h3 : 0 < (1 - r) ^ ((p - 2) / p) := Real.rpow_pos_of_pos hs _
  rw [h1, h2]
  field_simp

lemma gammaF_pos {p r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < gammaF p r := by
  unfold gammaF
  exact mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.rpow_pos_of_pos (by linarith) _)

lemma betaF_pos {p r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < betaF p r := by
  unfold betaF
  exact mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.rpow_pos_of_pos (by linarith) _)

/-- **Pinch criterion.** The slice ellipse degenerates (`Bβ(r) = Cγ(r)`) iff
`(r/(1-r))^{(p-2)/p} = C/B`. -/
theorem pinch_iff {p r B C : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hr1 : r < 1) (hB : 0 < B) :
    B * betaF p r = C * gammaF p r ↔ (r / (1 - r)) ^ ((p - 2) / p) = C / B := by
  rw [betaF_eq_gammaF_mul hp hr0 hr1]
  have hg := gammaF_pos (p := p) hr0 hr1
  constructor
  · intro h
    field_simp
    nlinarith [h]
  · intro h
    rw [h]; field_simp

/-- **Pinch criterion, solved form** (`p ≠ 2`): `r/(1-r) = (C/B)^{p/(p-2)}`. -/
theorem pinch_iff_ratio {p r B C : ℝ} (hp : 0 < p) (hp2 : p ≠ 2) (hr0 : 0 < r) (hr1 : r < 1)
    (hB : 0 < B) (hC : 0 ≤ C) :
    B * betaF p r = C * gammaF p r ↔ r / (1 - r) = (C / B) ^ (p / (p - 2)) := by
  rw [pinch_iff hp hr0 hr1 hB]
  have hs : 0 < 1 - r := by linarith
  have hx : 0 ≤ r / (1 - r) := (div_pos hr0 hs).le
  have hy : 0 ≤ C / B := div_nonneg hC hB.le
  have he : (p - 2) / p ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp2) hp.ne'
  have hinv : p / (p - 2) = ((p - 2) / p)⁻¹ := by rw [inv_div]
  rw [hinv]
  constructor
  · intro h; rw [← h, Real.rpow_rpow_inv hx he]
  · intro h; rw [h, Real.rpow_inv_rpow hy he]

/-- The pinch parameter `r_* = κ/(1+κ)`, `κ = (C/B)^{p/(p-2)}`. -/
def rStar (p B C : ℝ) : ℝ := (C / B) ^ (p / (p - 2)) / (1 + (C / B) ^ (p / (p - 2)))

theorem rStar_mem {p B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    0 < rStar p B C ∧ rStar p B C < 1 := by
  have hk : 0 < (C / B) ^ (p / (p - 2)) := Real.rpow_pos_of_pos (div_pos hC hB) _
  unfold rStar
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

/-- The slice at `r_*` is degenerate (a segment). -/
theorem rStar_pinch {p B C : ℝ} (hp : 0 < p) (hp2 : p ≠ 2) (hB : 0 < B) (hC : 0 < C) :
    B * betaF p (rStar p B C) = C * gammaF p (rStar p B C) := by
  obtain ⟨h0, h1⟩ := rStar_mem (p := p) hB hC
  rw [pinch_iff_ratio hp hp2 h0 h1 hB hC.le]
  have hk : 0 < (C / B) ^ (p / (p - 2)) := Real.rpow_pos_of_pos (div_pos hC hB) _
  unfold rStar
  field_simp
  ring

/-- Uniqueness: `r_*` is the only degenerate slice in `(0,1)`. -/
theorem pinch_unique {p r B C : ℝ} (hp : 0 < p) (hp2 : p ≠ 2) (hr0 : 0 < r) (hr1 : r < 1)
    (hB : 0 < B) (hC : 0 ≤ C) (h : B * betaF p r = C * gammaF p r) : r = rStar p B C := by
  rw [pinch_iff_ratio hp hp2 hr0 hr1 hB hC] at h
  have hs : 0 < 1 - r := by linarith
  unfold rStar
  rw [← h]
  field_simp
  ring

/-- **Rational `t`-parametrisation:** with `r = t^p/(1+t^p)`, `β = t^{p-1}/(1+t^p)`. -/
theorem betaF_tparam {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    betaF p (t ^ p / (1 + t ^ p)) = t ^ (p - 1) / (1 + t ^ p) := by
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hD : 0 < 1 + t ^ p := by linarith
  have h1r : 1 - t ^ p / (1 + t ^ p) = 1 / (1 + t ^ p) := by field_simp; ring
  unfold betaF
  rw [h1r, Real.div_rpow htp.le hD.le, Real.div_rpow zero_le_one hD.le, Real.one_rpow,
    ← Real.rpow_mul ht.le]
  have e1 : p * (1 - 1 / p) = p - 1 := by field_simp
  rw [e1]
  have hsplit : (1 + t ^ p) = (1 + t ^ p) ^ (1 - 1 / p) * (1 + t ^ p) ^ (1 / p) := by
    rw [← Real.rpow_add hD]; norm_num
  have hA : 0 < (1 + t ^ p) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hD _
  have hB : 0 < (1 + t ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hD _
  conv_rhs => rw [hsplit]
  field_simp

/-- **Rational `t`-parametrisation:** with `r = t^p/(1+t^p)`, `γ = t/(1+t^p)`. -/
theorem gammaF_tparam {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    gammaF p (t ^ p / (1 + t ^ p)) = t / (1 + t ^ p) := by
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hD : 0 < 1 + t ^ p := by linarith
  have h1r : 1 - t ^ p / (1 + t ^ p) = 1 / (1 + t ^ p) := by field_simp; ring
  unfold gammaF
  rw [h1r, Real.div_rpow htp.le hD.le, Real.div_rpow zero_le_one hD.le, Real.one_rpow,
    ← Real.rpow_mul ht.le]
  have e1 : p * (1 / p) = 1 := by field_simp
  rw [e1, Real.rpow_one]
  have hsplit : (1 + t ^ p) = (1 + t ^ p) ^ (1 / p) * (1 + t ^ p) ^ (1 - 1 / p) := by
    rw [← Real.rpow_add hD]; norm_num
  have hA : 0 < (1 + t ^ p) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hD _
  have hB : 0 < (1 + t ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hD _
  conv_rhs => rw [hsplit]
  field_simp

/-- `p = 4`: the slices are rational in `t`: `β = t³/(1+t⁴)`. -/
theorem betaF_four {t : ℝ} (ht : 0 < t) :
    betaF 4 (t ^ 4 / (1 + t ^ 4)) = t ^ 3 / (1 + t ^ 4) := by
  have h := betaF_tparam (p := 4) (by norm_num) ht
  have e4 : t ^ (4 : ℝ) = t ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast t 4
  have e3 : t ^ ((4 : ℝ) - 1) = t ^ (3 : ℕ) := by
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e4, e3] at h
  exact h

/-- `p = 4`: `γ = t/(1+t⁴)`. -/
theorem gammaF_four {t : ℝ} (ht : 0 < t) :
    gammaF 4 (t ^ 4 / (1 + t ^ 4)) = t / (1 + t ^ 4) := by
  have h := gammaF_tparam (p := 4) (by norm_num) ht
  have e4 : t ^ (4 : ℝ) = t ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast t 4
  rw [e4] at h
  exact h

/-- **`ℓ_2^n` vs `ℓ_p^n` comparison** (`p > 2`):
`∑ |x_i|^2 ≤ n^{1-2/p} (∑ |x_i|^p)^{2/p}` — the source of the scale `n^{1/2-1/p}`. -/
theorem sum_sq_le_card_mul_Lp {ι : Type*} (s : Finset ι) (x : ι → ℝ) {p : ℝ} (hp : 2 < p) :
    ∑ i ∈ s, |x i| ^ (2 : ℝ) ≤ (s.card : ℝ) ^ (1 - 2 / p) * (∑ i ∈ s, |x i| ^ p) ^ (2 / p) := by
  have hP : (p / 2).HolderConjugate (p / (p - 2)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp
    ring
  have h := Real.inner_le_Lp_mul_Lq s (fun i => |x i| ^ (2 : ℝ)) (fun _ => (1 : ℝ)) hP
  simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at h
  have habs : ∀ i, |(|x i| ^ (2 : ℝ))| ^ (p / 2) = |x i| ^ p := by
    intro i
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1; field_simp
  simp only [habs] at h
  have e1 : 1 / (p / 2) = 2 / p := by field_simp
  have e2 : 1 / (p / (p - 2)) = 1 - 2 / p := by
    have : p ≠ 0 := by linarith
    field_simp
  rw [e1, e2] at h
  linarith [h, mul_comm ((∑ i ∈ s, |x i| ^ p) ^ (2 / p)) ((s.card : ℝ) ^ (1 - 2 / p))]


/-! ### The filled-tube theorem: `W(T)` is the union of the *filled* ellipses -/

open Filter Topology Set

/-- Abstract intermediate-value core of the filled-tube theorem. -/
lemma tube_ivt {P Q X Y : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) (hX : Continuous X)
    (hY : Continuous Y) {r1 : ℝ} (hr1 : 0 ≤ r1) (hQ0 : Q 0 = 0) (hQr1 : Q r1 ≠ 0)
    (hQP : ∀ r ∈ Icc 0 r1, Q r ^ 2 ≤ P r ^ 2)
    (hΨ : X r1 ^ 2 * Q r1 ^ 2 + Y r1 ^ 2 * P r1 ^ 2 - P r1 ^ 2 * Q r1 ^ 2 ≤ 0) :
    ∃ r ∈ Icc 0 r1, (Q r ≠ 0 ∧ X r ^ 2 * Q r ^ 2 + Y r ^ 2 * P r ^ 2 - P r ^ 2 * Q r ^ 2 = 0)
      ∨ (Q r = 0 ∧ Y r = 0 ∧ X r ^ 2 ≤ P r ^ 2) := by
  set Ψ : ℝ → ℝ := fun r => X r ^ 2 * Q r ^ 2 + Y r ^ 2 * P r ^ 2 - P r ^ 2 * Q r ^ 2 with hΨdef
  have hΨc : Continuous Ψ := by fun_prop
  set Z : Set ℝ := Icc 0 r1 ∩ {r | Q r = 0} with hZ
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_eq hQ continuous_const)
  have h0Z : (0 : ℝ) ∈ Z := ⟨⟨le_rfl, hr1⟩, hQ0⟩
  have hZb : BddAbove Z := ⟨r1, fun r hr => hr.1.2⟩
  set r0 := sSup Z with hr0
  have hr0Z : r0 ∈ Z := hZc.csSup_mem ⟨0, h0Z⟩ hZb
  have hr0le : r0 ≤ r1 := hr0Z.1.2
  have hr0nn : 0 ≤ r0 := hr0Z.1.1
  have hr0lt : r0 < r1 := lt_of_le_of_ne hr0le (fun h => hQr1 (h ▸ hr0Z.2))
  have hQne : ∀ r, r0 < r → r ≤ r1 → Q r ≠ 0 := by
    intro r h1 h2 hq
    exact absurd (le_csSup hZb ⟨⟨by linarith, h2⟩, hq⟩) (not_le.mpr h1)
  by_cases hb : Y r0 = 0 ∧ X r0 ^ 2 ≤ P r0 ^ 2
  · exact ⟨r0, hr0Z.1, Or.inr ⟨hr0Z.2, hb⟩⟩
  have hev : ∀ᶠ r in 𝓝[>] r0, 0 < Ψ r := by
    by_cases ha : P r0 ^ 2 < X r0 ^ 2 + Y r0 ^ 2
    · have h1 : ∀ᶠ r in 𝓝 r0, P r ^ 2 < X r ^ 2 + Y r ^ 2 :=
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ha
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hr0lt] with r hr hrI
      have hq : Q r ≠ 0 := hQne r hrI.1 hrI.2.le
      have hq2 : 0 < Q r ^ 2 := by positivity
      have hqp := hQP r ⟨by linarith [hrI.1], hrI.2.le⟩
      have k1 : 0 < Q r ^ 2 * (X r ^ 2 + Y r ^ 2 - P r ^ 2) := mul_pos hq2 (by linarith)
      have k2 : 0 ≤ Y r ^ 2 * (P r ^ 2 - Q r ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
      simp only [hΨdef]
      nlinarith [k1, k2]
    · have hYne : Y r0 ≠ 0 := by
        intro hy
        apply hb
        refine ⟨hy, ?_⟩
        rw [hy] at ha
        linarith [not_lt.mp ha]
      have hY2 : 0 < Y r0 ^ 2 := by positivity
      have hP2 : 0 < P r0 ^ 2 := by nlinarith [not_lt.mp ha, sq_nonneg (X r0)]
      have hΨ0 : 0 < Ψ r0 := by
        have hq0 : Q r0 = 0 := hr0Z.2
        simp only [hΨdef]
        rw [hq0]
        nlinarith [mul_pos hY2 hP2]
      exact (continuousAt_const.eventually_lt hΨc.continuousAt hΨ0).filter_mono nhdsWithin_le_nhds
  obtain ⟨r', hr'Ψ, hr'I⟩ := (hev.and (Ioo_mem_nhdsGT hr0lt)).exists
  obtain ⟨r2, hr2, hr2Ψ⟩ :=
    intermediate_value_Icc' hr'I.2.le hΨc.continuousOn ⟨hΨ, hr'Ψ.le⟩
  refine ⟨r2, ⟨by linarith [hr'I.1, hr2.1], hr2.2⟩, Or.inl ⟨hQne r2 (by linarith [hr'I.1, hr2.1]) hr2.2, ?_⟩⟩
  exact hr2Ψ

/-- From the ellipse equation to an angle. -/
lemma angle_of_ellipse {P Q X Y : ℝ} (hQP : Q ^ 2 ≤ P ^ 2)
    (h : (Q ≠ 0 ∧ X ^ 2 * Q ^ 2 + Y ^ 2 * P ^ 2 - P ^ 2 * Q ^ 2 = 0)
      ∨ (Q = 0 ∧ Y = 0 ∧ X ^ 2 ≤ P ^ 2)) :
    ∃ η : ℝ, X = P * Real.cos η ∧ Y = Q * Real.sin η := by
  rcases h with ⟨hq, hΨ⟩ | ⟨hq, hy, hx⟩
  · have hq2 : 0 < Q ^ 2 := by positivity
    have hP : P ≠ 0 := by
      intro hp; rw [hp] at hQP; nlinarith
    set w : ℂ := ⟨X / P, Y / Q⟩
    have hn2 : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      field_simp
      linarith
    have hn : ‖w‖ = 1 := by
      have := norm_nonneg w
      nlinarith
    have hw : w ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    refine ⟨Complex.arg w, ?_, ?_⟩
    · rw [Complex.cos_arg hw, hn, div_one]; simp only [w]; field_simp
    · rw [Complex.sin_arg, hn, div_one]; simp only [w]; field_simp
  · by_cases hP : P = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [hP] at hx ⊢; nlinarith [sq_nonneg X]
      · rw [hy, hq]; ring
    · have hs : (X / P) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]; exact hx
      have habs := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hs)
      refine ⟨Real.arccos (X / P), ?_, ?_⟩
      · rw [Real.cos_arccos habs.1 habs.2]; field_simp
      · rw [hy, hq]; ring

lemma continuous_betaF {p : ℝ} (hp : 1 < p) : Continuous (betaF p) := by
  have h1 : (0 : ℝ) ≤ 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  have h2 : (0 : ℝ) ≤ 1 / p := by positivity
  unfold betaF
  exact (Real.continuous_rpow_const h1).mul
    ((Real.continuous_rpow_const h2).comp (continuous_const.sub continuous_id))

lemma continuous_gammaF {p : ℝ} (hp : 1 < p) : Continuous (gammaF p) := by
  have h1 : (0 : ℝ) ≤ 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  have h2 : (0 : ℝ) ≤ 1 / p := by positivity
  unfold gammaF
  exact (Real.continuous_rpow_const h2).mul
    ((Real.continuous_rpow_const h1).comp (continuous_const.sub continuous_id))

lemma betaF_zero {p : ℝ} (hp : 1 < p) : betaF p 0 = 0 := by
  have : (1 : ℝ) - 1 / p ≠ 0 := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  unfold betaF; rw [Real.zero_rpow this, zero_mul]

lemma gammaF_zero {p : ℝ} (hp : 1 < p) : gammaF p 0 = 0 := by
  have : (1 : ℝ) / p ≠ 0 := by positivity
  unfold gammaF; rw [Real.zero_rpow this, zero_mul]

lemma betaF_nonneg {p r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ betaF p r :=
  mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _)

lemma gammaF_nonneg {p r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ gammaF p r :=
  mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _)

/-- Membership in the spatial numerical range `W(T)` of `T = [[a,b],[c,d]]` on `ℓ_p^2`
(Müller–Tomilov parametrisation, endpoints `r = 0, 1` included). -/
def InW (p : ℝ) (a b c d z : ℂ) : Prop :=
  ∃ r ∈ Icc (0 : ℝ) 1, ∃ θ : ℝ, z = wpt p a b c d r θ

/-- **Filled-tube theorem.** On `ℓ_p^2` (`1 < p`), every point of every *filled* slice ellipse
`a r + d(1-r) + bβ(r) ω + cγ(r) ω̄`, `|ω| ≤ 1`, lies in `W(T)`.  Hence
`W(T) = ⋃_{r∈[0,1]} K_r` with `K_r` the filled ellipses (the hollow tube already fills them). -/
theorem filled_tube {p : ℝ} (hp : 1 < p) (a d : ℂ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (φ ψ : ℝ) {r1 : ℝ} (h0 : 0 ≤ r1) (h1 : r1 ≤ 1) (ω : ℂ) (hω : ‖ω‖ ≤ 1) :
    InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d
      (a * r1 + d * (1 - r1) + (B * exp (φ * I)) * betaF p r1 * ω
        + (C * exp (ψ * I)) * gammaF p r1 * (starRingEnd ℂ ω)) := by
  set z : ℂ := a * r1 + d * (1 - r1) + (B * exp (φ * I)) * betaF p r1 * ω
        + (C * exp (ψ * I)) * gammaF p r1 * (starRingEnd ℂ ω) with hz
  set σ : ℝ := (φ + ψ) / 2
  set δ : ℝ := (φ - ψ) / 2
  set u : ℝ → ℂ := fun r => exp (-((σ : ℂ) * I)) * (z - (a * r + d * (1 - r))) with hu
  set X : ℝ → ℝ := fun r => (u r).re
  set Y : ℝ → ℝ := fun r => (u r).im
  set P : ℝ → ℝ := fun r => B * betaF p r + C * gammaF p r
  set Q : ℝ → ℝ := fun r => B * betaF p r - C * gammaF p r
  have hβc := continuous_betaF hp
  have hγc := continuous_gammaF hp
  have huc : Continuous u := by simp only [hu]; fun_prop
  have hXc : Continuous X := Complex.continuous_re.comp huc
  have hYc : Continuous Y := Complex.continuous_im.comp huc
  have hPc : Continuous P := by fun_prop
  have hQc : Continuous Q := by fun_prop
  have hQP : ∀ r ∈ Icc (0 : ℝ) r1, Q r ^ 2 ≤ P r ^ 2 := by
    intro r hr
    have hb0 := betaF_nonneg (p := p) hr.1 (hr.2.trans h1)
    have hg0 := gammaF_nonneg (p := p) hr.1 (hr.2.trans h1)
    simp only [P, Q]
    nlinarith [mul_nonneg (mul_nonneg hB hb0) (mul_nonneg hC hg0)]
  have hQ0 : Q 0 = 0 := by simp only [Q, betaF_zero hp, gammaF_zero hp]; ring
  -- the slice at `r1` in normal form
  set ω' : ℂ := exp ((δ : ℂ) * I) * ω
  have hσφ : exp (-((σ : ℂ) * I)) * exp (φ * I) = exp ((δ : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; simp only [σ, δ]; push_cast; ring
  have hσψ : exp (-((σ : ℂ) * I)) * exp (ψ * I) = starRingEnd ℂ (exp ((δ : ℂ) * I)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [σ, δ, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hur1 : u r1 = (B * betaF p r1 : ℝ) * ω' + (C * gammaF p r1 : ℝ) * starRingEnd ℂ ω' := by
    simp only [hu, hz, ω', map_mul]
    have e : exp (-((σ : ℂ) * I)) *
        (a * r1 + d * (1 - r1) + B * exp (φ * I) * betaF p r1 * ω
          + C * exp (ψ * I) * gammaF p r1 * (starRingEnd ℂ ω) - (a * r1 + d * (1 - r1)))
        = B * betaF p r1 * (exp (-((σ : ℂ) * I)) * exp (φ * I)) * ω
          + C * gammaF p r1 * (exp (-((σ : ℂ) * I)) * exp (ψ * I)) * starRingEnd ℂ ω := by ring
    rw [e, hσφ, hσψ]; push_cast; ring
  have hXr1 : X r1 = P r1 * ω'.re := by
    simp only [X, P, hur1]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hYr1 : Y r1 = Q r1 * ω'.im := by
    simp only [Y, Q, hur1]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hω' : ω'.re ^ 2 + ω'.im ^ 2 ≤ 1 := by
    have hn : ‖ω'‖ = ‖ω‖ := by
      simp only [ω', norm_mul]
      rw [show ((δ : ℂ) * I) = ((δ : ℝ) : ℂ) * I from rfl, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2 : ‖ω'‖ ^ 2 = ω'.re ^ 2 + ω'.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h2, hn]
    nlinarith [norm_nonneg ω]
  -- find a slice through `z`
  have hfind : ∃ r ∈ Icc (0 : ℝ) r1,
      (Q r ≠ 0 ∧ X r ^ 2 * Q r ^ 2 + Y r ^ 2 * P r ^ 2 - P r ^ 2 * Q r ^ 2 = 0)
        ∨ (Q r = 0 ∧ Y r = 0 ∧ X r ^ 2 ≤ P r ^ 2) := by
    by_cases hq : Q r1 = 0
    · refine ⟨r1, ⟨h0, le_rfl⟩, Or.inr ⟨hq, by rw [hYr1, hq, zero_mul], ?_⟩⟩
      rw [hXr1]
      have : ω'.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg ω'.im]
      nlinarith [sq_nonneg (P r1)]
    · refine tube_ivt hPc hQc hXc hYc h0 hQ0 hq hQP ?_
      rw [hXr1, hYr1]
      have : 0 ≤ P r1 ^ 2 * Q r1 ^ 2 := by positivity
      nlinarith [mul_nonneg this (sub_nonneg.mpr hω')]
  obtain ⟨r, hr, hcase⟩ := hfind
  obtain ⟨η, hXη, hYη⟩ := angle_of_ellipse (hQP r hr) hcase
  refine ⟨r, ⟨hr.1, hr.2.trans h1⟩, η - δ, ?_⟩
  have hur : u r = ((P r : ℝ) : ℂ) * (Real.cos η : ℂ) + I * ((Q r : ℝ) : ℂ) * (Real.sin η : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [show (u r).re = X r from rfl, hXη]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [show (u r).im = Y r from rfl, hYη]; ring
  have hzr : z = a * r + d * (1 - r) + exp ((σ : ℂ) * I) * u r := by
    simp only [hu]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]; ring
  have hE := ellipse_form B C φ ψ (betaF p r) (gammaF p r) (η - δ)
  have hηeq : ((η - δ + (φ - ψ) / 2 : ℝ)) = η := by simp only [δ]; ring
  rw [hηeq] at hE
  rw [hzr, hur]
  unfold wpt
  have hσ' : (((φ + ψ) / 2 : ℝ) : ℂ) = (σ : ℂ) := rfl
  rw [hσ'] at hE
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  simp only [P, Q] at *
  rw [add_assoc (a * r + d * (1 - r)), hE]

/-- **Star-shapedness for equal diagonal entries (new exact case).** If `a = d`, then
`W(T)` on `ℓ_p^2` is star-shaped with centre `a`, for every `b, c` and every `1 < p`. -/
theorem star_shaped_of_diag_eq {p : ℝ} (hp : 1 < p) (a : ℂ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (φ ψ : ℝ) (z : ℂ) (hz : InW p a (B * exp (φ * I)) (C * exp (ψ * I)) a z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InW p a (B * exp (φ * I)) (C * exp (ψ * I)) a (a + t * (z - a)) := by
  obtain ⟨r, hr, θ, rfl⟩ := hz
  have hω : ‖(t : ℂ) * exp (θ * I)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg ht0]; exact ht1
  have key := filled_tube hp a a hB hC φ ψ hr.1 hr.2 _ hω
  have hc : starRingEnd ℂ ((t : ℂ) * exp (θ * I)) = (t : ℂ) * exp (-(θ * I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
    simp [Complex.conj_ofReal]
  rw [hc] at key
  convert key using 1
  unfold wpt
  ring

/-! ### Concavity of the semi-axes and star-shapedness of `W(T)` on `ℓ_p^2` -/

/-- `e_{m,n}(r) = r^m (1-r)^n`; `β = e_{1-1/p, 1/p}`, `γ = e_{1/p, 1-1/p}`. -/
def emon (m n r : ℝ) : ℝ := r ^ m * (1 - r) ^ n

/-- logarithmic derivative `m/r - n/(1-r)`. -/
def gfac (m n r : ℝ) : ℝ := m * r⁻¹ - n * (1 - r)⁻¹

lemma hasDerivAt_emon {m n r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (emon m n) (emon m n r * gfac m n r) r := by
  have hs : 0 < 1 - r := by linarith
  have h1 := (hasDerivAt_id' r).rpow_const (p := m) (Or.inl hr0.ne')
  have h2 := ((hasDerivAt_id' r).const_sub 1).rpow_const (p := n) (Or.inl hs.ne')
  have h := h1.mul h2
  have hf : emon m n = fun y => y ^ m * (1 - y) ^ n := rfl
  rw [hf]
  refine h.congr_deriv ?_
  show 1 * m * r ^ (m - 1) * (1 - r) ^ n + r ^ m * (-1 * n * (1 - r) ^ (n - 1))
    = r ^ m * (1 - r) ^ n * (m * r⁻¹ - n * (1 - r)⁻¹)
  rw [Real.rpow_sub_one hr0.ne', Real.rpow_sub_one hs.ne']
  field_simp
  ring

lemma hasDerivAt_gfac {m n r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (gfac m n) (-(m * (r ^ 2)⁻¹) - n * ((1 - r) ^ 2)⁻¹) r := by
  have hs : 0 < 1 - r := by linarith
  have h1 := (hasDerivAt_inv hr0.ne').const_mul m
  have h2 := (((hasDerivAt_id' r).const_sub 1).inv hs.ne').const_mul n
  have h := h1.sub h2
  have hf : gfac m n = fun y => m * y⁻¹ - n * (1 - y)⁻¹ := rfl
  rw [hf]
  refine h.congr_deriv ?_
  field_simp

/-- **`e'' = -mn e / (r²(1-r)²)`** for `m + n = 1` (the common second-derivative identity). -/
lemma hasDerivAt_emon_deriv {m n r : ℝ} (hmn : m + n = 1) (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x => emon m n x * gfac m n x)
      (-(m * n) * emon m n r / (r ^ 2 * (1 - r) ^ 2)) r := by
  have hs : 0 < 1 - r := by linarith
  have h := (hasDerivAt_emon (m := m) (n := n) hr0 hr1).mul (hasDerivAt_gfac (m := m) (n := n) hr0 hr1)
  refine h.congr_deriv ?_
  have hn : n = 1 - m := by linarith
  subst hn
  unfold gfac
  field_simp
  ring

theorem betaF_deriv2 {p r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x => emon (1 - 1 / p) (1 / p) x * gfac (1 - 1 / p) (1 / p) x)
      (-((1 / p) * (1 - 1 / p)) * betaF p r / (r ^ 2 * (1 - r) ^ 2)) r := by
  have h := hasDerivAt_emon_deriv (m := 1 - 1 / p) (n := 1 / p) (by ring) hr0 hr1
  refine h.congr_deriv ?_
  unfold emon betaF; ring

theorem gammaF_deriv2 {p r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun x => emon (1 / p) (1 - 1 / p) x * gfac (1 / p) (1 - 1 / p) x)
      (-((1 / p) * (1 - 1 / p)) * gammaF p r / (r ^ 2 * (1 - r) ^ 2)) r := by
  have h := hasDerivAt_emon_deriv (m := 1 / p) (n := 1 - 1 / p) (by ring) hr0 hr1
  refine h.congr_deriv ?_
  unfold emon gammaF; ring

/-- **Concavity of nonnegative combinations `c₁β + c₂γ`** on any `[u,v] ⊆ [0,1]` where they are `≥ 0`. -/
theorem concaveOn_of_pos_comb_beta_gamma {p : ℝ} (hp : 1 < p) {c1 c2 u v : ℝ} (hu : 0 ≤ u)
    (hv : v ≤ 1) (hf : ∀ r ∈ Set.Icc u v, 0 ≤ c1 * betaF p r + c2 * gammaF p r) :
    ConcaveOn ℝ (Set.Icc u v) (fun r => c1 * betaF p r + c2 * gammaF p r) := by
  set m := 1 - 1 / p
  set n := 1 / p
  have hmpos : 0 < m := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    simp only [m]; linarith
  have hnpos : 0 < n := by simp only [n]; positivity
  have hb : betaF p = emon m n := rfl
  have hg : gammaF p = emon n m := rfl
  set f : ℝ → ℝ := fun r => c1 * betaF p r + c2 * gammaF p r with hfdef
  set F1 : ℝ → ℝ := fun r => c1 * (emon m n r * gfac m n r) + c2 * (emon n m r * gfac n m r)
  have hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (F1 y) y := by
    intro y hy
    have := ((hasDerivAt_emon (m := m) (n := n) hy.1 hy.2).const_mul c1).add
      ((hasDerivAt_emon (m := n) (n := m) hy.1 hy.2).const_mul c2)
    simp only [hfdef, hb, hg]
    exact this
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F1 (-(m * n) * f y / (y ^ 2 * (1 - y) ^ 2)) y := by
    intro y hy
    have := ((hasDerivAt_emon_deriv (m := m) (n := n) (by simp only [m, n]; ring) hy.1 hy.2).const_mul c1).add
      ((hasDerivAt_emon_deriv (m := n) (n := m) (by simp only [m, n]; ring) hy.1 hy.2).const_mul c2)
    refine this.congr_deriv ?_
    simp only [hfdef, hb, hg]
    ring
  have heq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv f =ᶠ[nhds y] F1 := by
    intro y hy
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
    exact (hd1 x hx).deriv
  have hsub : ∀ x ∈ Set.Ioo u v, x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨lt_of_le_of_lt hu hx.1, lt_of_lt_of_le hx.2 hv⟩
  have hfc : Continuous f :=
    (continuous_const.mul (continuous_betaF hp)).add (continuous_const.mul (continuous_gammaF hp))
  apply concaveOn_of_deriv2_nonpos (convex_Icc u v) hfc.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (hd1 x (hsub x hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x hx => ((hd2 x (hsub x hx)).differentiableAt.congr_of_eventuallyEq
      (heq x (hsub x hx))).differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have hx01 := hsub x hx
    show deriv (deriv f) x ≤ 0
    rw [(heq x hx01).deriv_eq, (hd2 x hx01).deriv]
    have hfx : 0 ≤ f x := hf x ⟨hx.1.le, hx.2.le⟩
    have hden : 0 ≤ x ^ 2 * (1 - x) ^ 2 := by positivity
    apply div_nonpos_of_nonpos_of_nonneg _ hden
    have : 0 ≤ m * n * f x := mul_nonneg (mul_nonneg hmpos.le hnpos.le) hfx
    linarith

/-- `A_+ = Bβ + Cγ` is concave on `[0,1]`. -/
theorem concaveOn_axisPlus {p B C : ℝ} (hp : 1 < p) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun r => B * betaF p r + C * gammaF p r) :=
  concaveOn_of_pos_comb_beta_gamma hp le_rfl le_rfl (fun _ hr =>
    add_nonneg (mul_nonneg hB (betaF_nonneg hr.1 hr.2)) (mul_nonneg hC (gammaF_nonneg hr.1 hr.2)))

lemma betaF_one {p : ℝ} (hp : 1 < p) : betaF p 1 = 0 := by
  have : (1 : ℝ) / p ≠ 0 := by positivity
  unfold betaF; rw [sub_self, Real.zero_rpow this, mul_zero]

lemma gammaF_one {p : ℝ} (hp : 1 < p) : gammaF p 1 = 0 := by
  have : (1 : ℝ) - 1 / p ≠ 0 := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  unfold gammaF; rw [sub_self, Real.zero_rpow this, mul_zero]

/-- Sign of `Bβ - Cγ` to the right of the pinch: `(p-2)(Bβ - Cγ) ≥ 0` on `[r_*, 1]`. -/
lemma axisMinus_sign_right {p B C r : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (hB : 0 < B) (hC : 0 < C)
    (hr : r ≤ 1) (hrs : rStar p B C ≤ r) :
    0 ≤ (p - 2) * (B * betaF p r - C * gammaF p r) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hs0, hs1⟩ := rStar_mem (p := p) hB hC
  rcases eq_or_lt_of_le hr with h1 | h1
  · rw [h1, betaF_one hp, gammaF_one hp]; simp
  have hr0 : 0 < r := lt_of_lt_of_le hs0 hrs
  have hs : 0 < 1 - r := by linarith
  rw [betaF_eq_gammaF_mul hp0 hr0 h1]
  have hg := gammaF_pos (p := p) hr0 h1
  set κ := (C / B) ^ (p / (p - 2)) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (div_pos hC hB) _
  have hx : κ ≤ r / (1 - r) := by
    have : κ / (1 + κ) ≤ r := hrs
    rw [div_le_iff₀ (by linarith)] at this
    rw [le_div_iff₀ hs]; linarith
  have he : (p - 2) / p ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp2) hp0.ne'
  have hκe : κ ^ ((p - 2) / p) = C / B := by
    rw [hκ, show p / (p - 2) = ((p - 2) / p)⁻¹ by rw [inv_div]]
    exact Real.rpow_inv_rpow (div_pos hC hB).le he
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · have hle : (r / (1 - r)) ^ ((p - 2) / p) ≤ κ ^ ((p - 2) / p) :=
      Real.rpow_le_rpow_of_nonpos hκ0 hx (div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le)
    rw [hκe] at hle
    have : B * (r / (1 - r)) ^ ((p - 2) / p) ≤ C := by
      rw [le_div_iff₀ hB] at hle; linarith
    have h2 : B * (gammaF p r * (r / (1 - r)) ^ ((p - 2) / p)) - C * gammaF p r
        = gammaF p r * (B * (r / (1 - r)) ^ ((p - 2) / p) - C) := by ring
    rw [h2]
    have : gammaF p r * (B * (r / (1 - r)) ^ ((p - 2) / p) - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hg.le (by linarith)
    nlinarith
  · have hle : κ ^ ((p - 2) / p) ≤ (r / (1 - r)) ^ ((p - 2) / p) :=
      Real.rpow_le_rpow hκ0.le hx (div_nonneg (by linarith) hp0.le)
    rw [hκe] at hle
    have : C ≤ B * (r / (1 - r)) ^ ((p - 2) / p) := by
      rw [div_le_iff₀ hB] at hle; linarith
    have h2 : B * (gammaF p r * (r / (1 - r)) ^ ((p - 2) / p)) - C * gammaF p r
        = gammaF p r * (B * (r / (1 - r)) ^ ((p - 2) / p) - C) := by ring
    rw [h2]
    have : 0 ≤ gammaF p r * (B * (r / (1 - r)) ^ ((p - 2) / p) - C) :=
      mul_nonneg hg.le (by linarith)
    nlinarith

/-- Sign of `Bβ - Cγ` to the left of the pinch: `(p-2)(Bβ - Cγ) ≤ 0` on `[0, r_*]`. -/
lemma axisMinus_sign_left {p B C r : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (hB : 0 < B) (hC : 0 < C)
    (hr : 0 ≤ r) (hrs : r ≤ rStar p B C) :
    (p - 2) * (B * betaF p r - C * gammaF p r) ≤ 0 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hs0, hs1⟩ := rStar_mem (p := p) hB hC
  rcases eq_or_lt_of_le hr with h0 | h0
  · rw [← h0, betaF_zero hp, gammaF_zero hp]; simp
  have h1 : r < 1 := lt_of_le_of_lt hrs hs1
  have hs : 0 < 1 - r := by linarith
  rw [betaF_eq_gammaF_mul hp0 h0 h1]
  have hg := gammaF_pos (p := p) h0 h1
  set κ := (C / B) ^ (p / (p - 2)) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (div_pos hC hB) _
  have hx : r / (1 - r) ≤ κ := by
    have : r ≤ κ / (1 + κ) := hrs
    rw [le_div_iff₀ (by linarith)] at this
    rw [div_le_iff₀ hs]; linarith
  have hx0 : 0 < r / (1 - r) := div_pos h0 hs
  have he : (p - 2) / p ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp2) hp0.ne'
  have hκe : κ ^ ((p - 2) / p) = C / B := by
    rw [hκ, show p / (p - 2) = ((p - 2) / p)⁻¹ by rw [inv_div]]
    exact Real.rpow_inv_rpow (div_pos hC hB).le he
  have h2 : B * (gammaF p r * (r / (1 - r)) ^ ((p - 2) / p)) - C * gammaF p r
      = gammaF p r * (B * (r / (1 - r)) ^ ((p - 2) / p) - C) := by ring
  rw [h2]
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · have hle : κ ^ ((p - 2) / p) ≤ (r / (1 - r)) ^ ((p - 2) / p) :=
      Real.rpow_le_rpow_of_nonpos hx0 hx (div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le)
    rw [hκe] at hle
    have : C ≤ B * (r / (1 - r)) ^ ((p - 2) / p) := by
      rw [div_le_iff₀ hB] at hle; linarith
    have : 0 ≤ gammaF p r * (B * (r / (1 - r)) ^ ((p - 2) / p) - C) :=
      mul_nonneg hg.le (by linarith)
    nlinarith
  · have hle : (r / (1 - r)) ^ ((p - 2) / p) ≤ κ ^ ((p - 2) / p) :=
      Real.rpow_le_rpow hx0.le hx (div_nonneg (by linarith) hp0.le)
    rw [hκe] at hle
    have : B * (r / (1 - r)) ^ ((p - 2) / p) ≤ C := by
      rw [le_div_iff₀ hB] at hle; linarith
    have : gammaF p r * (B * (r / (1 - r)) ^ ((p - 2) / p) - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hg.le (by linarith)
    nlinarith

/-- `A_- = |Bβ - Cγ|` is concave on `[r_*, 1]`. -/
theorem concaveOn_axisMinus_right {p B C : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (hB : 0 < B) (hC : 0 < C) :
    ConcaveOn ℝ (Set.Icc (rStar p B C) 1) (fun r => |B * betaF p r - C * gammaF p r|) := by
  obtain ⟨hs0, hs1⟩ := rStar_mem (p := p) hB hC
  set s : ℝ := if 2 < p then 1 else -1 with hsdef
  have hsQ : ∀ r ∈ Set.Icc (rStar p B C) 1, 0 ≤ s * (B * betaF p r - C * gammaF p r) := by
    intro r hr
    have h := axisMinus_sign_right hp hp2 hB hC hr.2 hr.1
    by_cases h2 : 2 < p
    · simp only [hsdef, h2, ↓reduceIte, one_mul]; nlinarith
    · have : p < 2 := lt_of_le_of_ne (not_lt.mp h2) hp2
      simp only [hsdef, h2, ↓reduceIte]; nlinarith
  have habs : ∀ r ∈ Set.Icc (rStar p B C) 1,
      |B * betaF p r - C * gammaF p r| = (s * B) * betaF p r + (-(s * C)) * gammaF p r := by
    intro r hr
    have h := hsQ r hr
    by_cases h2 : 2 < p
    · simp only [hsdef, h2, ↓reduceIte] at h ⊢
      rw [abs_of_nonneg (by linarith)]; ring
    · simp only [hsdef, h2, ↓reduceIte] at h ⊢
      rw [abs_of_nonpos (by linarith)]; ring
  have hc := concaveOn_of_pos_comb_beta_gamma (c1 := s * B) (c2 := -(s * C)) hp hs0.le le_rfl
    (fun r hr => by rw [← habs r hr]; exact abs_nonneg _)
  exact hc.congr (fun r hr => (habs r hr).symm)

/-- `A_- = |Bβ - Cγ|` is concave on `[0, r_*]`. -/
theorem concaveOn_axisMinus_left {p B C : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (hB : 0 < B) (hC : 0 < C) :
    ConcaveOn ℝ (Set.Icc 0 (rStar p B C)) (fun r => |B * betaF p r - C * gammaF p r|) := by
  obtain ⟨hs0, hs1⟩ := rStar_mem (p := p) hB hC
  set s : ℝ := if 2 < p then -1 else 1 with hsdef
  have hsQ : ∀ r ∈ Set.Icc 0 (rStar p B C), 0 ≤ s * (B * betaF p r - C * gammaF p r) := by
    intro r hr
    have h := axisMinus_sign_left hp hp2 hB hC hr.1 hr.2
    by_cases h2 : 2 < p
    · simp only [hsdef, h2, ↓reduceIte]; nlinarith
    · have : p < 2 := lt_of_le_of_ne (not_lt.mp h2) hp2
      simp only [hsdef, h2, ↓reduceIte, one_mul]; nlinarith
  have habs : ∀ r ∈ Set.Icc 0 (rStar p B C),
      |B * betaF p r - C * gammaF p r| = (s * B) * betaF p r + (-(s * C)) * gammaF p r := by
    intro r hr
    have h := hsQ r hr
    by_cases h2 : 2 < p
    · simp only [hsdef, h2, ↓reduceIte] at h ⊢
      rw [abs_of_nonpos (by linarith)]; ring
    · simp only [hsdef, h2, ↓reduceIte] at h ⊢
      rw [abs_of_nonneg (by linarith)]; ring
  have hc := concaveOn_of_pos_comb_beta_gamma (c1 := s * B) (c2 := -(s * C)) hp le_rfl hs1.le
    (fun r hr => by rw [← habs r hr]; exact abs_nonneg _)
  exact hc.congr (fun r hr => (habs r hr).symm)

/-- Points of an axis-aligned filled ellipse of slice `r` lie in `W(T)`. -/
lemma filled_of_axes {p : ℝ} (hp : 1 < p) (a d : ℂ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (φ ψ : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (ξ ζ : ℝ) (hξζ : ξ ^ 2 + ζ ^ 2 ≤ 1) :
    InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d
      (a * r + d * (1 - r) + exp ((((φ + ψ) / 2 : ℝ)) * I) *
        (((B * betaF p r + C * gammaF p r : ℝ) : ℂ) * (ξ : ℂ)
          + I * ((B * betaF p r - C * gammaF p r : ℝ) : ℂ) * (ζ : ℂ))) := by
  set ω : ℂ := exp (-(((φ - ψ) / 2 : ℝ) : ℂ) * I) * ((ξ : ℂ) + (ζ : ℂ) * I)
  have hω : ‖ω‖ ≤ 1 := by
    have hn : ‖ω‖ = ‖(ξ : ℂ) + (ζ : ℂ) * I‖ := by
      simp only [ω, norm_mul]
      rw [show (-(((φ - ψ) / 2 : ℝ) : ℂ) * I) = ((-((φ - ψ) / 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2 : ‖(ξ : ℂ) + (ζ : ℂ) * I‖ ^ 2 = ξ ^ 2 + ζ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    rw [hn]
    nlinarith [norm_nonneg ((ξ : ℂ) + (ζ : ℂ) * I)]
  have key := filled_tube hp a d hB hC φ ψ h0 h1 ω hω
  convert key using 1
  set x : ℂ := exp ((φ / 2 : ℝ) * I)
  set y : ℂ := exp ((ψ / 2 : ℝ) * I)
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hy : y ≠ 0 := Complex.exp_ne_zero _
  have hφ : exp (φ * I) = x * x := by
    simp only [x]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hψ : exp (ψ * I) = y * y := by
    simp only [y]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hσ : exp ((((φ + ψ) / 2 : ℝ)) * I) = x * y := by
    simp only [x, y]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hδ : exp (-(((φ - ψ) / 2 : ℝ) : ℂ) * I) = x⁻¹ * y := by
    simp only [x, y]; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  have hδc : starRingEnd ℂ (exp (-(((φ - ψ) / 2 : ℝ) : ℂ) * I)) = x * y⁻¹ := by
    rw [← Complex.exp_conj]
    simp only [x, y]
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hc : starRingEnd ℂ ω = x * y⁻¹ * ((ξ : ℂ) - (ζ : ℂ) * I) := by
    simp only [ω, map_mul, map_add, hδc, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hc, hφ, hψ, hσ]
  simp only [ω]
  rw [hδ]
  push_cast
  field_simp
  ring_nf

lemma scale_axis {X Y t x : ℝ} (h : |t * X| ≤ |Y|) : ∃ ξ : ℝ, Y * ξ = t * X * x ∧ ξ ^ 2 ≤ x ^ 2 := by
  by_cases hY : Y = 0
  · refine ⟨0, ?_, by rw [zero_pow two_ne_zero]; exact sq_nonneg x⟩
    rw [hY, abs_zero] at h
    have : t * X = 0 := abs_nonpos_iff.mp h
    rw [hY, this]; ring
  · refine ⟨t * X * x / Y, by field_simp, ?_⟩
    have hsq : (t * X) ^ 2 ≤ Y ^ 2 := sq_le_sq.mpr h
    have hY2 : 0 < Y ^ 2 := by positivity
    rw [div_pow, div_le_iff₀ hY2]
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg x)]

/-- **Star-centre criterion.** If both semi-axes satisfy `|t·A(r₁)| ≤ |A((1-t)r₀ + t r₁)|`, then
`c(r₀) = a r₀ + d(1-r₀)` is a star-centre of `W(T)`. -/
theorem star_of_axes_bound {p : ℝ} (hp : 1 < p) (a d : ℂ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (φ ψ : ℝ) {r0 : ℝ} (h00 : 0 ≤ r0) (h01 : r0 ≤ 1)
    (hax : ∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |t * (B * betaF p r1 + C * gammaF p r1)|
          ≤ |B * betaF p ((1 - t) * r0 + t * r1) + C * gammaF p ((1 - t) * r0 + t * r1)|
        ∧ |t * (B * betaF p r1 - C * gammaF p r1)|
          ≤ |B * betaF p ((1 - t) * r0 + t * r1) - C * gammaF p ((1 - t) * r0 + t * r1)|) :
    ∀ z, InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d z →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d ((1 - t) * (a * r0 + d * (1 - r0)) + t * z) := by
  intro z hz t ht
  obtain ⟨r1, hr1, θ, rfl⟩ := hz
  set rt := (1 - t) * r0 + t * r1 with hrt
  set η := θ + (φ - ψ) / 2
  obtain ⟨ξ, hξ, hξ2⟩ := scale_axis (x := Real.cos η) (hax r1 hr1 t ht).1
  obtain ⟨ζ, hζ, hζ2⟩ := scale_axis (x := Real.sin η) (hax r1 hr1 t ht).2
  have hrt0 : 0 ≤ rt := by nlinarith [ht.1, ht.2, hr1.1]
  have hrt1 : rt ≤ 1 := by nlinarith [ht.1, ht.2, hr1.2]
  have key := filled_of_axes hp a d hB hC φ ψ hrt0 hrt1 ξ ζ
    (by nlinarith [Real.sin_sq_add_cos_sq η])
  convert key using 1
  have hE := ellipse_form B C φ ψ (betaF p r1) (gammaF p r1) θ
  have cξ : ((B * betaF p rt + C * gammaF p rt : ℝ) : ℂ) * (ξ : ℂ)
      = (t : ℂ) * ((B * betaF p r1 + C * gammaF p r1 : ℝ) : ℂ) * (Real.cos η : ℂ) := by
    exact_mod_cast hξ
  have cζ : ((B * betaF p rt - C * gammaF p rt : ℝ) : ℂ) * (ζ : ℂ)
      = (t : ℂ) * ((B * betaF p r1 - C * gammaF p r1 : ℝ) : ℂ) * (Real.sin η : ℂ) := by
    exact_mod_cast hζ
  have cζ' : I * ((B * betaF p rt - C * gammaF p rt : ℝ) : ℂ) * (ζ : ℂ)
      = I * ((t : ℂ) * ((B * betaF p r1 - C * gammaF p r1 : ℝ) : ℂ) * (Real.sin η : ℂ)) := by
    rw [mul_assoc, cζ]
  rw [cξ, cζ']
  unfold wpt
  rw [add_assoc (a * (r1 : ℂ) + d * (1 - (r1 : ℂ))), hE]
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  simp only [hrt, η]
  push_cast
  ring

/-- Constant-sign version of the axis bound (feeds `star_of_axes_bound`). -/
lemma axes_bound_of_sign {p : ℝ} (hp : 1 < p) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {r0 : ℝ}
    (h00 : 0 ≤ r0) (h01 : r0 ≤ 1)
    (hsign : ∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ r ∈ Set.Icc (min r0 r1) (max r0 r1), 0 ≤ s * (B * betaF p r - C * gammaF p r)) :
    ∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |t * (B * betaF p r1 + C * gammaF p r1)|
          ≤ |B * betaF p ((1 - t) * r0 + t * r1) + C * gammaF p ((1 - t) * r0 + t * r1)|
        ∧ |t * (B * betaF p r1 - C * gammaF p r1)|
          ≤ |B * betaF p ((1 - t) * r0 + t * r1) - C * gammaF p ((1 - t) * r0 + t * r1)| := by
  intro r1 hr1 t ht
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  constructor
  · have hc := (concaveOn_axisPlus (p := p) hp hB hC).2 ⟨h00, h01⟩ hr1 h1t ht.1 (by ring)
    simp only [smul_eq_mul] at hc
    have hP0 : 0 ≤ B * betaF p r0 + C * gammaF p r0 :=
      add_nonneg (mul_nonneg hB (betaF_nonneg h00 h01)) (mul_nonneg hC (gammaF_nonneg h00 h01))
    have hP1 : 0 ≤ B * betaF p r1 + C * gammaF p r1 :=
      add_nonneg (mul_nonneg hB (betaF_nonneg hr1.1 hr1.2)) (mul_nonneg hC (gammaF_nonneg hr1.1 hr1.2))
    rw [abs_of_nonneg (mul_nonneg ht.1 hP1)]
    have : (1 - t) * (B * betaF p r0 + C * gammaF p r0) ≥ 0 := mul_nonneg h1t hP0
    calc t * (B * betaF p r1 + C * gammaF p r1)
        ≤ (1 - t) * (B * betaF p r0 + C * gammaF p r0) + t * (B * betaF p r1 + C * gammaF p r1) := by
          linarith
      _ ≤ _ := hc
      _ ≤ _ := le_abs_self _
  · obtain ⟨s, hs, hsQ⟩ := hsign r1 hr1
    have hu : 0 ≤ min r0 r1 := le_min h00 hr1.1
    have hv : max r0 r1 ≤ 1 := max_le h01 hr1.2
    have hcomb : ∀ r ∈ Set.Icc (min r0 r1) (max r0 r1),
        s * (B * betaF p r - C * gammaF p r) = (s * B) * betaF p r + (-(s * C)) * gammaF p r := by
      intro r _; ring
    have hc0 := concaveOn_of_pos_comb_beta_gamma (c1 := s * B) (c2 := -(s * C)) hp hu hv
      (fun r hr => by rw [← hcomb r hr]; exact hsQ r hr)
    have hm0 : r0 ∈ Set.Icc (min r0 r1) (max r0 r1) := ⟨min_le_left _ _, le_max_left _ _⟩
    have hm1 : r1 ∈ Set.Icc (min r0 r1) (max r0 r1) := ⟨min_le_right _ _, le_max_right _ _⟩
    have hc := hc0.2 hm0 hm1 h1t ht.1 (by ring)
    simp only [smul_eq_mul] at hc
    have hQ0 := hsQ r0 hm0
    have hQ1 := hsQ r1 hm1
    have habs1 : |B * betaF p r1 - C * gammaF p r1| = s * (B * betaF p r1 - C * gammaF p r1) := by
      rcases hs with rfl | rfl
      · rw [one_mul] at hQ1 ⊢; exact abs_of_nonneg hQ1
      · rw [abs_of_nonpos (by linarith)]; ring
    have hle : ∀ y : ℝ, s * y ≤ |y| := by
      intro y
      rcases hs with rfl | rfl
      · rw [one_mul]; exact le_abs_self y
      · rw [neg_one_mul]; exact neg_le_abs y
    rw [abs_mul, abs_of_nonneg ht.1, habs1]
    have e1 : (s * B) * betaF p ((1 - t) * r0 + t * r1) + (-(s * C)) * gammaF p ((1 - t) * r0 + t * r1)
        = s * (B * betaF p ((1 - t) * r0 + t * r1) - C * gammaF p ((1 - t) * r0 + t * r1)) := by ring
    have e0 : (1 - t) * ((s * B) * betaF p r0 + (-(s * C)) * gammaF p r0)
        + t * ((s * B) * betaF p r1 + (-(s * C)) * gammaF p r1)
        = (1 - t) * (s * (B * betaF p r0 - C * gammaF p r0))
          + t * (s * (B * betaF p r1 - C * gammaF p r1)) := by ring
    rw [e0, e1] at hc
    have : 0 ≤ (1 - t) * (s * (B * betaF p r0 - C * gammaF p r0)) := mul_nonneg h1t hQ0
    calc t * (s * (B * betaF p r1 - C * gammaF p r1))
        ≤ (1 - t) * (s * (B * betaF p r0 - C * gammaF p r0))
            + t * (s * (B * betaF p r1 - C * gammaF p r1)) := by linarith
      _ ≤ _ := hc
      _ ≤ _ := hle _

/-- **Explicit pinch centre.** For `p ≠ 2`, `B, C > 0`, the point `z_* = r_* a + (1-r_*) d` is a
star-centre of `W(T)`. -/
theorem star_center_rStar {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (a d : ℂ) {B C : ℝ} (hB : 0 < B)
    (hC : 0 < C) (φ ψ : ℝ) :
    ∀ z, InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d z →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d
          ((1 - t) * (a * rStar p B C + d * (1 - rStar p B C)) + t * z) := by
  obtain ⟨hs0, hs1⟩ := rStar_mem (p := p) hB hC
  apply star_of_axes_bound hp a d hB.le hC.le φ ψ hs0.le hs1.le
  apply axes_bound_of_sign hp hB.le hC.le hs0.le hs1.le
  intro r1 hr1
  rcases le_total (rStar p B C) r1 with hle | hle
  · refine ⟨if 2 < p then 1 else -1, by split_ifs <;> simp, ?_⟩
    intro r hr
    rw [min_eq_left hle, max_eq_right hle] at hr
    have h := axisMinus_sign_right hp hp2 hB hC (hr.2.trans hr1.2) hr.1
    by_cases h2 : 2 < p
    · simp only [h2, ↓reduceIte, one_mul]; nlinarith
    · have : p < 2 := lt_of_le_of_ne (not_lt.mp h2) hp2
      simp only [h2, ↓reduceIte]; nlinarith
  · refine ⟨if 2 < p then -1 else 1, by split_ifs <;> simp, ?_⟩
    intro r hr
    rw [min_eq_right hle, max_eq_left hle] at hr
    have h := axisMinus_sign_left hp hp2 hB hC (hr1.1.trans hr.1) hr.2
    by_cases h2 : 2 < p
    · simp only [h2, ↓reduceIte]; nlinarith
    · have : p < 2 := lt_of_le_of_ne (not_lt.mp h2) hp2
      simp only [h2, ↓reduceIte, one_mul]; nlinarith

/-- Degenerate cases (`B = 0`, `C = 0` or `p = 2`): `Bβ - Cγ` has constant sign on `[0,1]`, so
every `c(r₀)`, `r₀ ∈ [0,1]`, is a star-centre. -/
theorem star_center_of_const_sign {p : ℝ} (hp : 1 < p) (a d : ℂ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (φ ψ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hsQ : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s * (B * betaF p r - C * gammaF p r))
    {r0 : ℝ} (h00 : 0 ≤ r0) (h01 : r0 ≤ 1) :
    ∀ z, InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d z →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d ((1 - t) * (a * r0 + d * (1 - r0)) + t * z) := by
  apply star_of_axes_bound hp a d hB hC φ ψ h00 h01
  apply axes_bound_of_sign hp hB hC h00 h01
  intro r1 hr1
  exact ⟨s, hs, fun r hr => hsQ r ⟨le_trans (le_min h00 hr1.1) hr.1, hr.2.trans (max_le h01 hr1.2)⟩⟩

/-- **Müller–Tomilov star-shapedness on `ℓ_p^2`.** For every `1 < p < ∞` and every
`T = [[a, B e^{iφ}], [C e^{iψ}, d]]`, `W(T)` is star-shaped: there is `r₀ ∈ [0,1]` with
`z_* = a r₀ + d(1-r₀) ∈ W(T)` and `(1-t) z_* + t z ∈ W(T)` for all `z ∈ W(T)`, `t ∈ [0,1]`.
One may take `r₀ = r_*` when `p ≠ 2`, `B, C > 0` (`star_center_rStar`), and any `r₀` otherwise. -/
theorem muller_tomilov_lp2_always_star_shaped {p : ℝ} (hp : 1 < p) (a d : ℂ) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (φ ψ : ℝ) :
    ∃ r0 ∈ Set.Icc (0 : ℝ) 1,
      InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d (a * r0 + d * (1 - r0)) ∧
      ∀ z, InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d z →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d ((1 - t) * (a * r0 + d * (1 - r0)) + t * z) := by
  have hstar : ∃ r0 ∈ Set.Icc (0 : ℝ) 1,
      ∀ z, InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d z →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d
            ((1 - t) * (a * r0 + d * (1 - r0)) + t * z) := by
    by_cases hdeg : B = 0 ∨ C = 0 ∨ p = 2
    · have hsgn : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s * (B * betaF p r - C * gammaF p r) := by
        rcases hdeg with h | h | h
        · refine ⟨-1, Or.inr rfl, fun r hr => ?_⟩
          rw [h]; nlinarith [mul_nonneg hC (gammaF_nonneg (p := p) hr.1 hr.2)]
        · refine ⟨1, Or.inl rfl, fun r hr => ?_⟩
          rw [h]; nlinarith [mul_nonneg hB (betaF_nonneg (p := p) hr.1 hr.2)]
        · have hbg : ∀ r, betaF p r = gammaF p r := by
            intro r; unfold betaF gammaF; rw [h]; norm_num
          rcases le_total C B with hBC | hBC
          · refine ⟨1, Or.inl rfl, fun r hr => ?_⟩
            rw [hbg r, one_mul]
            nlinarith [gammaF_nonneg (p := p) hr.1 hr.2]
          · refine ⟨-1, Or.inr rfl, fun r hr => ?_⟩
            rw [hbg r]
            nlinarith [gammaF_nonneg (p := p) hr.1 hr.2]
      obtain ⟨s, hs, hsQ⟩ := hsgn
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, star_center_of_const_sign hp a d hB hC φ ψ hs hsQ le_rfl zero_le_one⟩
    · push Not at hdeg
      obtain ⟨hB0, hC0, hp2⟩ := hdeg
      obtain ⟨hs0, hs1⟩ := rStar_mem (p := p) (lt_of_le_of_ne hB (Ne.symm hB0))
        (lt_of_le_of_ne hC (Ne.symm hC0))
      exact ⟨rStar p B C, ⟨hs0.le, hs1.le⟩,
        star_center_rStar hp hp2 a d (lt_of_le_of_ne hB (Ne.symm hB0))
          (lt_of_le_of_ne hC (Ne.symm hC0)) φ ψ⟩
  obtain ⟨r0, hr0, hst⟩ := hstar
  refine ⟨r0, hr0, ?_, hst⟩
  have hW : InW p a (B * exp (φ * I)) (C * exp (ψ * I)) d (wpt p a (B * exp (φ * I)) (C * exp (ψ * I)) d 0 0) :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 0, rfl⟩
  have := hst _ hW 0 ⟨le_rfl, zero_le_one⟩
  simpa using this

/-- **Müller–Tomilov star-shapedness on `ℓ_p^2`, arbitrary complex entries.** For every
`1 < p < ∞` and all `a b c d : ℂ`, `W([[a,b],[c,d]])` is star-shaped with a centre on `[d, a]`. -/
theorem muller_tomilov_lp2_always_star_shaped' {p : ℝ} (hp : 1 < p) (a b c d : ℂ) :
    ∃ r0 ∈ Set.Icc (0 : ℝ) 1, InW p a b c d (a * r0 + d * (1 - r0)) ∧
      ∀ z, InW p a b c d z → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        InW p a b c d ((1 - t) * (a * r0 + d * (1 - r0)) + t * z) := by
  have h := muller_tomilov_lp2_always_star_shaped hp a d (norm_nonneg b) (norm_nonneg c)
    (Complex.arg b) (Complex.arg c)
  rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I] at h
  exact h

/-- Müller–Tomilov's matrix `S` on `ℓ_3^2` (`B = 1`, `C = 6/5`): `r_* = 216/341`. -/
theorem rStar_paper_example : rStar 3 1 (6 / 5) = 216 / 341 := by
  unfold rStar
  have h : (3 : ℝ) / (3 - 2) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]
  norm_num

end

end LpShiftYoungEulerLagrange.LpSpatialNumericalRange

/-! ## The spatial numerical range defined from unit vectors -/

open Real Complex Set

namespace LpShiftYoungEulerLagrange.LpSpatialNumericalRange

/-- The spatial numerical range of `T = [[a, b], [c, d]]` on `ℓ_p^2`, defined directly from unit
vectors: `W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}`. -/
def spatialRange (p : ℝ) (a b c d : ℂ) : Set ℂ :=
  {z | ∃ x₁ x₂ : ℂ, ‖x₁‖ ^ p + ‖x₂‖ ^ p = 1 ∧ z = pairing2 p a b c d x₁ x₂}

/-- The spatial pairing is invariant under multiplication of `x` by a unimodular scalar. -/
theorem pairing2_unimodular (p : ℝ) (a b c d x₁ x₂ u : ℂ) (hu : ‖u‖ = 1) :
    pairing2 p a b c d (u * x₁) (u * x₂) = pairing2 p a b c d x₁ x₂ := by
  have hu2 : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  unfold pairing2
  simp only [norm_mul, hu, one_mul, map_mul]
  linear_combination ((a * x₁ + b * x₂) * starRingEnd ℂ x₁ * ((‖x₁‖ ^ (p - 2) : ℝ) : ℂ)
    + (c * x₁ + d * x₂) * starRingEnd ℂ x₂ * ((‖x₂‖ ^ (p - 2) : ℝ) : ℂ)) * hu2

theorem one_sub_inv_ne_zero {p : ℝ} (hp : 1 < p) : (1 : ℝ) - 1 / p ≠ 0 := by
  have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  linarith

theorem norm_eq_one_of_rpow {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (h : x ^ p = 1) : x = 1 := by
  have := congrArg (fun s => s ^ (1 / p)) h
  simp only [Real.one_rpow] at this
  rwa [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one] at this

/-- **The parametrisation describes the spatial numerical range exactly.** For `1 < p`, a point
lies in `W(T)` (defined from unit vectors of `ℓ_p^2`) if and only if it is of the form
`a r + d (1 - r) + b β(r) e^{iθ} + c γ(r) e^{-iθ}` with `r ∈ [0, 1]` and `θ ∈ ℝ`. -/
theorem mem_spatialRange_iff {p : ℝ} (hp : 1 < p) (a b c d z : ℂ) :
    z ∈ spatialRange p a b c d ↔ InW p a b c d z := by
  have hp0 : 0 < p := by linarith
  constructor
  · rintro ⟨x₁, x₂, hx, rfl⟩
    by_cases h1 : x₁ = 0
    · subst h1
      have hx2 : ‖x₂‖ ^ p = 1 := by
        rw [norm_zero, Real.zero_rpow hp0.ne', zero_add] at hx; exact hx
      have hn : ‖x₂‖ = 1 := norm_eq_one_of_rpow hp0 (norm_nonneg _) hx2
      have hc : x₂ * starRingEnd ℂ x₂ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
      refine ⟨0, ⟨le_refl _, zero_le_one⟩, 0, ?_⟩
      unfold pairing2 wpt
      simp only [betaF_zero hp, gammaF_zero hp, hn, Real.one_rpow, map_zero, mul_zero, zero_mul,
        add_zero, zero_add, ofReal_zero, ofReal_one, mul_one, sub_zero]
      linear_combination d * hc
    by_cases h2 : x₂ = 0
    · subst h2
      have hx1 : ‖x₁‖ ^ p = 1 := by
        rw [norm_zero, Real.zero_rpow hp0.ne', add_zero] at hx; exact hx
      have hn : ‖x₁‖ = 1 := norm_eq_one_of_rpow hp0 (norm_nonneg _) hx1
      have hc : x₁ * starRingEnd ℂ x₁ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
      refine ⟨1, ⟨zero_le_one, le_refl _⟩, 0, ?_⟩
      unfold pairing2 wpt
      simp only [betaF_one hp, gammaF_one hp, hn, Real.one_rpow, map_zero, mul_zero, zero_mul,
        add_zero, ofReal_zero, ofReal_one, mul_one, sub_self]
      linear_combination a * hc
    have hn1 : 0 < ‖x₁‖ := norm_pos_iff.mpr h1
    have hn2 : 0 < ‖x₂‖ := norm_pos_iff.mpr h2
    set u : ℂ := starRingEnd ℂ x₁ / ((‖x₁‖ : ℝ) : ℂ) with hu_def
    have hne : ((‖x₁‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn1.ne'
    have hu : ‖u‖ = 1 := by
      rw [hu_def, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hn1, div_self hn1.ne']
    have hux1 : u * x₁ = ((‖x₁‖ : ℝ) : ℂ) := by
      have hm : starRingEnd ℂ x₁ * x₁ = ((‖x₁‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hu_def, div_mul_eq_mul_div, hm]
      field_simp
    set w : ℂ := u * x₂ with hw_def
    have hw : ‖w‖ = ‖x₂‖ := by rw [hw_def, norm_mul, hu, one_mul]
    set r : ℝ := ‖x₁‖ ^ p with hr_def
    have hr0 : 0 < r := Real.rpow_pos_of_pos hn1 p
    have h1r : 1 - r = ‖x₂‖ ^ p := by rw [hr_def]; linarith
    have hr1 : r < 1 := by have := Real.rpow_pos_of_pos hn2 p; linarith
    have hrp : r ^ (1 / p) = ‖x₁‖ := by
      rw [hr_def, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hsp : (1 - r) ^ (1 / p) = ‖x₂‖ := by
      rw [h1r, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    refine ⟨r, ⟨hr0.le, hr1.le⟩, Complex.arg w, ?_⟩
    have hwpolar : exp ((Complex.arg w : ℂ) * I) * (((1 - r) ^ (1 / p) : ℝ) : ℂ) = w := by
      rw [hsp, ← hw, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I w
    calc pairing2 p a b c d x₁ x₂ = pairing2 p a b c d (u * x₁) (u * x₂) :=
          (pairing2_unimodular p a b c d x₁ x₂ u hu).symm
      _ = pairing2 p a b c d ((r ^ (1 / p) : ℝ) : ℂ)
            (exp ((Complex.arg w : ℂ) * I) * (((1 - r) ^ (1 / p) : ℝ) : ℂ)) := by
          rw [hux1, hwpolar, hrp]
      _ = wpt p a b c d r (Complex.arg w) := pairing2_param hp hr0 hr1 a b c d _
  · rintro ⟨r, ⟨hr0, hr1⟩, θ, rfl⟩
    rcases eq_or_lt_of_le hr0 with h0 | h0
    · subst h0
      have hc : exp (θ * I) * starRingEnd ℂ (exp (θ * I)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
      refine ⟨0, exp (θ * I), ?_, ?_⟩
      · rw [norm_zero, Real.zero_rpow hp0.ne', Complex.norm_exp_ofReal_mul_I, Real.one_rpow]
        norm_num
      · unfold pairing2 wpt
        simp only [betaF_zero hp, gammaF_zero hp, Complex.norm_exp_ofReal_mul_I, Real.one_rpow,
          map_zero, mul_zero, zero_mul, add_zero, zero_add, ofReal_zero, ofReal_one, mul_one,
          sub_zero, norm_zero]
        linear_combination (-d) * hc
    rcases eq_or_lt_of_le hr1 with h1 | h1
    · subst h1
      refine ⟨1, 0, ?_, ?_⟩
      · rw [norm_zero, Real.zero_rpow hp0.ne', norm_one, Real.one_rpow]; norm_num
      · unfold pairing2 wpt
        simp [betaF_one hp, gammaF_one hp]
    refine ⟨((r ^ (1 / p) : ℝ) : ℂ), exp (θ * I) * (((1 - r) ^ (1 / p) : ℝ) : ℂ), ?_, ?_⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0 _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact unit_sphere_param hp0 hr0 hr1
    · exact (pairing2_param hp h0 h1 a b c d θ).symm

/-- **Star-shapedness of the spatial numerical range on `ℓ_p^2`**, for `W(T)` defined from unit
vectors of `ℓ_p^2`, `1 < p < ∞`, and an arbitrary `2 × 2` matrix `T = [[a, b], [c, d]]`. -/
theorem spatialRange_star_shaped {p : ℝ} (hp : 1 < p) (a b c d : ℂ) :
    ∃ z₀ ∈ spatialRange p a b c d, ∀ z ∈ spatialRange p a b c d, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) * z₀ + t * z ∈ spatialRange p a b c d := by
  obtain ⟨r0, -, h0, hstar⟩ := muller_tomilov_lp2_always_star_shaped' hp a b c d
  refine ⟨_, (mem_spatialRange_iff hp _ _ _ _ _).2 h0, fun z hz t ht => ?_⟩
  exact (mem_spatialRange_iff hp _ _ _ _ _).2
    (hstar z ((mem_spatialRange_iff hp _ _ _ _ _).1 hz) t ht)

end LpShiftYoungEulerLagrange.LpSpatialNumericalRange

/-! ## Direct sums of blocks and the convex join -/

open Real Complex Set

namespace LpShiftYoungEulerLagrange.LpSpatialNumericalRange

/-- The star kernel of a set, restricted to its own points: the points `c ∈ S` from which `S` is
star-shaped. -/
def starKernel {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Set E :=
  {c | c ∈ S ∧ StarConvex ℝ c S}

/-- **Star centres of a convex join.** If `A` is star-shaped from `a₀ ∈ A` and `B` is star-shaped
from `b₀ ∈ B`, then every point of the segment `[a₀, b₀]` is a star centre of the convex join of
`A` and `B`. No assumption on `A ∩ B` is needed. -/
theorem star_center_convexJoin {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : Set E}
    {a₀ b₀ : E} (ha : a₀ ∈ starKernel A) (hb : b₀ ∈ starKernel B) :
    segment ℝ a₀ b₀ ⊆ starKernel (convexJoin ℝ A B) := by
  rintro z₀ ⟨θ, θ', hθ, hθ', hθθ, rfl⟩
  refine ⟨segment_subset_convexJoin ha.1 hb.1 ⟨θ, θ', hθ, hθ', hθθ, rfl⟩, ?_⟩
  intro z hz α β hα hβ hαβ
  obtain ⟨a, haA, b, hbB, s, t, hs, ht, hst, rfl⟩ := mem_convexJoin.1 hz
  set σ := α * θ + β * s with hσ
  set τ := α * θ' + β * t with hτ
  have hσ0 : 0 ≤ σ := by positivity
  have hτ0 : 0 ≤ τ := by positivity
  have hστ : σ + τ = 1 := by
    rw [hσ, hτ]; linear_combination α * hθθ + β * hst + hαβ
  have key : α • (θ • a₀ + θ' • b₀) + β • (s • a + t • b)
      = ((α * θ) • a₀ + (β * s) • a) + ((α * θ') • b₀ + (β * t) • b) := by
    simp only [smul_add, smul_smul]; abel
  rw [key]
  rcases eq_or_lt_of_le hσ0 with h0 | h0
  · -- `σ = 0`: the point lies in `B`
    have h1 : α * θ = 0 := by nlinarith [mul_nonneg hα hθ, mul_nonneg hβ hs]
    have h2 : β * s = 0 := by nlinarith [mul_nonneg hα hθ, mul_nonneg hβ hs]
    have hτ1 : α * θ' + β * t = 1 := by rw [← hτ]; linarith
    have hmem : (α * θ') • b₀ + (β * t) • b ∈ B :=
      hb.2 hbB (by positivity) (by positivity) hτ1
    rw [h1, h2, zero_smul, zero_smul, add_zero, zero_add]
    exact segment_subset_convexJoin ha.1 hmem ⟨0, 1, le_refl _, zero_le_one, by norm_num,
      by simp⟩
  rcases eq_or_lt_of_le hτ0 with h0' | h0'
  · have h1 : α * θ' = 0 := by nlinarith [mul_nonneg hα hθ', mul_nonneg hβ ht]
    have h2 : β * t = 0 := by nlinarith [mul_nonneg hα hθ', mul_nonneg hβ ht]
    have hσ1 : α * θ + β * s = 1 := by rw [← hσ]; linarith
    have hmem : (α * θ) • a₀ + (β * s) • a ∈ A :=
      ha.2 haA (by positivity) (by positivity) hσ1
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero]
    exact segment_subset_convexJoin hmem hb.1 ⟨1, 0, zero_le_one, le_refl _, by norm_num,
      by simp⟩
  -- generic case
  have hmA : (α * θ / σ) • a₀ + (β * s / σ) • a ∈ A :=
    ha.2 haA (by positivity) (by positivity) (by rw [← add_div, ← hσ, div_self h0.ne'])
  have hmB : (α * θ' / τ) • b₀ + (β * t / τ) • b ∈ B :=
    hb.2 hbB (by positivity) (by positivity) (by rw [← add_div, ← hτ, div_self h0'.ne'])
  refine segment_subset_convexJoin hmA hmB ⟨σ, τ, hσ0, hτ0, hστ, ?_⟩
  simp only [smul_add, smul_smul]
  rw [mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0'.ne',
    mul_div_cancel₀ _ h0'.ne']

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The spatial pairing `⟨T x, J x⟩ = ∑ⱼ (T x)ⱼ x̄ⱼ |xⱼ|^{p-2}` on `ℓ_p^ι`. -/
def pairingN (p : ℝ) (T : Matrix ι ι ℂ) (x : ι → ℂ) : ℂ :=
  ∑ j, (T.mulVec x) j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)

/-- The spatial numerical range `W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}` of a matrix on `ℓ_p^ι`. -/
def spatialRangeN (p : ℝ) (T : Matrix ι ι ℂ) : Set ℂ :=
  {z | ∃ x : ι → ℂ, ∑ j, ‖x j‖ ^ p = 1 ∧ z = pairingN p T x}

lemma rpow_sub_two_mul_sq {p c : ℝ} (hc : 0 < c) : c ^ (p - 2) * c ^ 2 = c ^ p := by
  rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc]; norm_num

/-- Homogeneity of the spatial pairing: `⟨T(cx), J(cx)⟩ = c^p ⟨T x, J x⟩` for `c ≥ 0`. -/
theorem pairingN_smul {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) (x : ι → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    pairingN p T ((c : ℂ) • x) = ((c ^ p : ℝ) : ℂ) * pairingN p T x := by
  rcases eq_or_lt_of_le hc with h0 | h0
  · subst h0
    simp [pairingN, Real.zero_rpow hp.ne']
  unfold pairingN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h0, map_mul, Complex.conj_ofReal]
  rw [Real.mul_rpow h0.le (norm_nonneg _), ← rpow_sub_two_mul_sq (p := p) h0]
  push_cast
  ring

theorem norm_rpow_smul_sum {p : ℝ} (x : ι → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j, ‖((c : ℂ) • x) j‖ ^ p = c ^ p * ∑ j, ‖x j‖ ^ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc]
  exact Real.mul_rpow hc (norm_nonneg _)

/-- Every vector carries `ℓ_p`-mass `m = ∑ |xⱼ|^p`, and its pairing is `m` times a point of
`W(T)` (any point if `m = 0`). -/
theorem pairingN_eq_mass_smul {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) (x : ι → ℂ)
    (hW : (spatialRangeN p T).Nonempty) :
    ∃ w ∈ spatialRangeN p T, pairingN p T x = ((∑ j, ‖x j‖ ^ p : ℝ) : ℂ) * w := by
  set m := ∑ j, ‖x j‖ ^ p with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_lt_of_le hm0 with h0 | h0
  · obtain ⟨w, hw⟩ := hW
    refine ⟨w, hw, ?_⟩
    have hx : x = 0 := by
      funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Real.rpow_nonneg (norm_nonneg (x j)) p)).1 h0.symm j (Finset.mem_univ _)
      have : ‖x j‖ = 0 := by
        rcases eq_or_lt_of_le (norm_nonneg (x j)) with h | h
        · exact h.symm
        · exact absurd hj (Real.rpow_pos_of_pos h p).ne'
      simpa using this
    rw [← h0, hx]
    simp [pairingN]
  set c : ℝ := m ^ (-(1 / p)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hm0 _
  have hcp : c ^ p = m⁻¹ := by
    rw [hc, ← Real.rpow_mul hm0, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
  refine ⟨pairingN p T ((c : ℂ) • x), ⟨(c : ℂ) • x, ?_, rfl⟩, ?_⟩
  · rw [norm_rpow_smul_sum x hc0, hcp, ← hm, inv_mul_cancel₀ h0.ne']
  · rw [pairingN_smul hp T x hc0, hcp, ← mul_assoc]
    have : ((m : ℝ) : ℂ) * ((m⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one]
    rw [this, one_mul]

/-- The pairing of a block-diagonal matrix splits over the blocks. -/
theorem pairingN_fromBlocks (p : ℝ) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (x : ι ⊕ κ → ℂ) :
    pairingN p (Matrix.fromBlocks A 0 0 B) x
      = pairingN p A (x ∘ Sum.inl) + pairingN p B (x ∘ Sum.inr) := by
  unfold pairingN
  rw [Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
  simp

/-- **The spatial numerical range of an `ℓ_p`-direct sum is the convex join of the ranges of the
summands** (for `p > 0`, nonempty ranges). This is the identity behind Remark 2.11 of
arXiv:2606.22693, which treats a scalar second summand. -/
theorem spatialRangeN_fromBlocks {p : ℝ} (hp : 0 < p) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hA : (spatialRangeN p A).Nonempty) (hB : (spatialRangeN p B).Nonempty) :
    spatialRangeN p (Matrix.fromBlocks A 0 0 B)
      = convexJoin ℝ (spatialRangeN p A) (spatialRangeN p B) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := pairingN_eq_mass_smul hp A (x ∘ Sum.inl) hA
    obtain ⟨b, hb, hxb⟩ := pairingN_eq_mass_smul hp B (x ∘ Sum.inr) hB
    rw [Fintype.sum_sum_type] at hx
    refine mem_convexJoin.2 ⟨a, ha, b, hb, ∑ j, ‖x (Sum.inl j)‖ ^ p, ∑ j, ‖x (Sum.inr j)‖ ^ p,
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _,
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _, hx, ?_⟩
    rw [pairingN_fromBlocks, hxa, hxb]
    simp [Complex.real_smul]
  · intro hz
    obtain ⟨a, ⟨xa, hxa, rfl⟩, b, ⟨xb, hxb, rfl⟩, s, t, hs, ht, hst, rfl⟩ := mem_convexJoin.1 hz
    set y : ι ⊕ κ → ℂ := Sum.elim (((s ^ (1 / p) : ℝ) : ℂ) • xa) (((t ^ (1 / p) : ℝ) : ℂ) • xb)
    have hsp : (s ^ (1 / p)) ^ p = s := by
      rw [← Real.rpow_mul hs, one_div_mul_cancel hp.ne', Real.rpow_one]
    have htp : (t ^ (1 / p)) ^ p = t := by
      rw [← Real.rpow_mul ht, one_div_mul_cancel hp.ne', Real.rpow_one]
    refine ⟨y, ?_, ?_⟩
    · rw [Fintype.sum_sum_type]
      simp only [y, Sum.elim_inl, Sum.elim_inr]
      rw [norm_rpow_smul_sum xa (Real.rpow_nonneg hs _),
        norm_rpow_smul_sum xb (Real.rpow_nonneg ht _), hsp, htp, hxa, hxb]
      linarith
    · rw [pairingN_fromBlocks]
      have h1 : y ∘ Sum.inl = ((s ^ (1 / p) : ℝ) : ℂ) • xa := by funext j; simp [y]
      have h2 : y ∘ Sum.inr = ((t ^ (1 / p) : ℝ) : ℂ) • xb := by funext j; simp [y]
      rw [h1, h2, pairingN_smul hp A xa (Real.rpow_nonneg hs _),
        pairingN_smul hp B xb (Real.rpow_nonneg ht _), hsp, htp]
      simp [Complex.real_smul]

/-- The spatial numerical range is invariant under a permutation of the coordinates. -/
theorem spatialRangeN_reindex (p : ℝ) (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    spatialRangeN p (Matrix.reindex e e A) = spatialRangeN p A := by
  have hpair : ∀ y : κ → ℂ, pairingN p (Matrix.reindex e e A) y = pairingN p A (y ∘ e) := by
    intro y
    unfold pairingN
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    rw [← Equiv.sum_comp e]
    simp
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y ∘ e, ?_, hpair y⟩
    rw [← hy, ← Equiv.sum_comp e]; rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ e.symm, ?_, ?_⟩
    · rw [← hx, ← Equiv.sum_comp e.symm]; rfl
    · rw [hpair]; congr 1; funext j; simp

/-- A `1 × 1` block has the one-point spatial numerical range `{a}` (for `p > 0`). -/
theorem spatialRangeN_one {p : ℝ} (hp : 0 < p) (a : ℂ) :
    spatialRangeN p (Matrix.of fun _ _ : Fin 1 => a) = {a} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Fin.sum_univ_one] at hx
    have hn : ‖x 0‖ = 1 := norm_eq_one_of_rpow hp (norm_nonneg _) hx
    have hc : x 0 * starRingEnd ℂ (x 0) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    simp only [pairingN, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.of_apply, hn,
      Real.one_rpow, Complex.ofReal_one, mul_one, Set.mem_singleton_iff]
    linear_combination a * hc
  · rintro rfl
    refine ⟨fun _ => 1, by simp, ?_⟩
    simp [pairingN, Matrix.mulVec, dotProduct]

/-- On `Fin 2`, `spatialRangeN` is the `ℓ_p^2` spatial numerical range `spatialRange`. -/
theorem spatialRangeN_two (p : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    spatialRangeN p T = spatialRange p (T 0 0) (T 0 1) (T 1 0) (T 1 1) := by
  have hpair : ∀ x : Fin 2 → ℂ,
      pairingN p T x = pairing2 p (T 0 0) (T 0 1) (T 1 0) (T 1 1) (x 0) (x 1) := by
    intro x
    simp [pairingN, pairing2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, x 1, by simpa [Fin.sum_univ_two] using hx, hpair x⟩
  · rintro ⟨x₁, x₂, hx, rfl⟩
    refine ⟨![x₁, x₂], by simpa [Fin.sum_univ_two] using hx, ?_⟩
    rw [hpair]; rfl

/-- Matrices that are, up to a permutation of coordinates, `ℓ_p`-direct sums of `1 × 1` and
`2 × 2` blocks. -/
inductive IsBlockSum12 : {ι : Type} → [Fintype ι] → Matrix ι ι ℂ → Prop
  | one (a : ℂ) : IsBlockSum12 (Matrix.of fun _ _ : Fin 1 => a)
  | two (T : Matrix (Fin 2) (Fin 2) ℂ) : IsBlockSum12 T
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} :
      IsBlockSum12 A → IsBlockSum12 B → IsBlockSum12 (Matrix.fromBlocks A 0 0 B)
  | reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {A : Matrix ι ι ℂ} :
      IsBlockSum12 A → IsBlockSum12 (Matrix.reindex e e A)

/-- `starKernel` in the form used by `spatialRange_star_shaped`. -/
theorem mem_starKernel_of {S : Set ℂ} {z₀ : ℂ} (h0 : z₀ ∈ S)
    (h : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * z₀ + t * z ∈ S) : z₀ ∈ starKernel S := by
  refine ⟨h0, fun z hz a b ha hb hab => ?_⟩
  have := h z hz b ⟨hb, by linarith⟩
  have ha' : (a : ℂ) = 1 - b := by
    rw [show a = 1 - b by linarith]; push_cast; ring
  simpa [Complex.real_smul, ha'] using this

/-- **Block sums: star centres combine along segments.** If `a₀` and `b₀` are star centres of
`W(A)` and `W(B)` lying in these sets, every point of `[a₀, b₀]` is a star centre of
`W(A ⊕_p B)` lying in it. -/
theorem starKernel_fromBlocks {p : ℝ} (hp : 0 < p) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    {a₀ b₀ : ℂ} (ha : a₀ ∈ starKernel (spatialRangeN p A))
    (hb : b₀ ∈ starKernel (spatialRangeN p B)) :
    segment ℝ a₀ b₀ ⊆ starKernel (spatialRangeN p (Matrix.fromBlocks A 0 0 B)) := by
  rw [spatialRangeN_fromBlocks hp A B ⟨a₀, ha.1⟩ ⟨b₀, hb.1⟩]
  exact star_center_convexJoin ha hb

/-- **Star-shapedness for `ℓ_p`-direct sums of `1 × 1` and `2 × 2` blocks.** For `1 < p < ∞` and
every matrix which, up to a permutation of coordinates, is an `ℓ_p`-direct sum of `1 × 1` and
`2 × 2` blocks (in any finite dimension), the spatial numerical range `W(T)` is star-shaped from
one of its own points. Combined with `starKernel_fromBlocks`, the star kernel contains the convex
hull of star centres chosen in the blocks. -/
theorem lp_block_one_two_always_star_shaped {p : ℝ} (hp : 1 < p) {ι : Type} [Fintype ι]
    {T : Matrix ι ι ℂ} (hT : IsBlockSum12 T) : (starKernel (spatialRangeN p T)).Nonempty := by
  have hp0 : 0 < p := by linarith
  induction hT with
  | one a =>
    refine ⟨a, ?_⟩
    rw [spatialRangeN_one hp0]
    exact ⟨rfl, fun y hy a b _ _ hab => by
      rw [Set.mem_singleton_iff] at hy ⊢; rw [hy, ← add_smul, hab, one_smul]⟩
  | two T =>
    obtain ⟨z₀, h0, h⟩ := spatialRange_star_shaped hp (T 0 0) (T 0 1) (T 1 0) (T 1 1)
    refine ⟨z₀, ?_⟩
    rw [spatialRangeN_two]
    exact mem_starKernel_of h0 h
  | sum hA hB ihA ihB =>
    obtain ⟨a₀, ha⟩ := ihA
    obtain ⟨b₀, hb⟩ := ihB
    exact ⟨a₀, starKernel_fromBlocks hp0 _ _ ha hb (left_mem_segment ℝ a₀ b₀)⟩
  | reindex e hA ih =>
    rw [spatialRangeN_reindex]
    exact ih

end

end LpShiftYoungEulerLagrange.LpSpatialNumericalRange

/-! ## Tridiagonal Toeplitz operators on `ℓ_p(ℕ)` with unequal coefficients -/

open Real Complex Set Filter Topology

namespace LpShiftYoungEulerLagrange.LpSpatialNumericalRange

noncomputable section

/-- The right shift: `(S_R x)ₙ = xₙ₋₁`, `(S_R x)₀ = 0`. -/
def shiftR (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

/-- The duality vector entry `J(x)ₙ = x̄ₙ |xₙ|^{p-2}` (unnormalised). -/
def dualC (p : ℝ) (z : ℂ) : ℂ := starRingEnd ℂ z * ((‖z‖ ^ (p - 2) : ℝ) : ℂ)

/-- `T = a₋₁ S_L + a₀ I + a₁ S_R` applied to a sequence. -/
def tridiagApply (am1 a0 a1 : ℂ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  am1 * x (n + 1) + a0 * x n + a1 * shiftR x n

/-- The spatial pairing `⟨T x, J x⟩` for `x` supported in `{0, …, N-1}` (the remaining terms of
the series vanish, since `J(x)` is supported where `x` is). -/
def tridiagPairing (p : ℝ) (am1 a0 a1 : ℂ) (N : ℕ) (x : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, tridiagApply am1 a0 a1 x n * dualC p (x n)

/-- The contribution of the edge `(n, n+1)`. -/
def edge (p : ℝ) (am1 a1 u v : ℂ) : ℂ := a1 * u * dualC p v + am1 * v * dualC p u

/-- Unit vectors of `ℓ_p(ℕ)` supported in `{0, …, N-1}`. -/
def UnitFin (p : ℝ) (N : ℕ) (x : ℕ → ℂ) : Prop :=
  (∀ n, N ≤ n → x n = 0) ∧ ∑ n ∈ Finset.range N, ‖x n‖ ^ p = 1

/-- The part of `W(T)` coming from finitely supported unit vectors. It is contained in `W(T)`, so
its closure is contained in `closure W(T) = W_e(T)` (Müller–Tomilov, §4.2 of arXiv:2606.22693).
Equality of the closures follows from the density of finitely supported vectors and continuity of
the pairing on the unit sphere; that step is not formalized here. -/
def toeplitzRangeFin (p : ℝ) (am1 a0 a1 : ℂ) : Set ℂ :=
  {z | ∃ N x, UnitFin p N x ∧ z = tridiagPairing p am1 a0 a1 N x}

/-- Finitely supported probability weights. -/
def ProbFin (N : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ w n) ∧ (∀ n, N ≤ n → w n = 0) ∧ ∑ n ∈ Finset.range N, w n = 1

/-- The local term `e^{-iψ} a₁ w₀^{1/p} w₁^{1-1/p} + e^{iψ} ā₋₁ w₁^{1/p} w₀^{1-1/p}`. -/
def supportTerm (p : ℝ) (am1 a1 : ℂ) (ψ w0 w1 : ℝ) : ℂ :=
  exp (-(ψ * I)) * a1 * ((w0 ^ (1 / p) * w1 ^ (1 - 1 / p) : ℝ) : ℂ)
    + exp (ψ * I) * starRingEnd ℂ am1 * ((w1 ^ (1 / p) * w0 ^ (1 - 1 / p) : ℝ) : ℂ)

/-- The variational functional `∑ₙ |e^{-iψ} a₁ wₙ^{1/p} wₙ₊₁^{1-1/p} + e^{iψ} ā₋₁ wₙ₊₁^{1/p} wₙ^{1-1/p}|`. -/
def supportSum (p : ℝ) (am1 a1 : ℂ) (ψ : ℝ) (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖supportTerm p am1 a1 ψ (w n) (w (n + 1))‖

lemma dualC_zero (p : ℝ) : dualC p 0 = 0 := by simp [dualC]

lemma rpow_mul_self_sub_two {p ρ : ℝ} (hp : 1 < p) (hρ : 0 ≤ ρ) : ρ * ρ ^ (p - 2) = ρ ^ (p - 1) := by
  rcases eq_or_lt_of_le hρ with h | h
  · subst h; rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [mul_comm, ← Real.rpow_add_one h.ne']; congr 1; ring

lemma mul_dualC {p : ℝ} (hp : 0 < p) (z : ℂ) : z * dualC p z = ((‖z‖ ^ p : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp [dualC, Real.zero_rpow hp.ne']
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold dualC
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← rpow_sub_two_mul_sq (p := p) hn]
  push_cast; ring

lemma sum_shiftR {p : ℝ} (a1 : ℂ) {N : ℕ} {x : ℕ → ℂ} (hx : ∀ n, N ≤ n → x n = 0) :
    ∑ n ∈ Finset.range N, a1 * shiftR x n * dualC p (x n)
      = ∑ n ∈ Finset.range N, a1 * x n * dualC p (x (n + 1)) := by
  cases N with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hx (k + 1) le_rfl, dualC_zero]
    simp [shiftR]

/-- **Direct expansion of the pairing** (Müller–Tomilov, proof of Theorem 4.2):
`⟨T x, J x⟩ = a₀ ∑ |xₙ|^p + ∑ₙ (a₁ xₙ x̄ₙ₊₁|xₙ₊₁|^{p-2} + a₋₁ xₙ₊₁ x̄ₙ |xₙ|^{p-2})`. -/
theorem tridiagPairing_eq {p : ℝ} (hp : 0 < p) (am1 a0 a1 : ℂ) {N : ℕ} {x : ℕ → ℂ}
    (hx : ∀ n, N ≤ n → x n = 0) :
    tridiagPairing p am1 a0 a1 N x
      = a0 * ((∑ n ∈ Finset.range N, ‖x n‖ ^ p : ℝ) : ℂ)
        + ∑ n ∈ Finset.range N, edge p am1 a1 (x n) (x (n + 1)) := by
  have h1 : tridiagPairing p am1 a0 a1 N x
      = ∑ n ∈ Finset.range N, am1 * x (n + 1) * dualC p (x n)
        + a0 * ∑ n ∈ Finset.range N, x n * dualC p (x n)
        + ∑ n ∈ Finset.range N, a1 * shiftR x n * dualC p (x n) := by
    unfold tridiagPairing tridiagApply
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [h1, sum_shiftR a1 hx]
  simp only [mul_dualC hp, edge, Finset.sum_add_distrib]
  push_cast
  ring

/-- The phase `z / |z|` (and `1` at `z = 0`). -/
def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / ((‖z‖ : ℝ) : ℂ)

lemma norm_phase (z : ℂ) : ‖phase z‖ = 1 := by
  unfold phase
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)]

lemma conj_phase_mul (z : ℂ) : starRingEnd ℂ (phase z) * z = ((‖z‖ : ℝ) : ℂ) := by
  unfold phase
  split_ifs with h
  · subst h; simp
  · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    field_simp
    push_cast; ring

lemma norm_mul_phase (z : ℂ) : ((‖z‖ : ℝ) : ℂ) * phase z = z := by
  unfold phase
  split_ifs with h
  · subst h; simp
  · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp

lemma conj_mul_self_of_norm_one {E : ℂ} (hE : ‖E‖ = 1) : starRingEnd ℂ E * E = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hE]; norm_num

/-- Polar form of an edge term. -/
theorem edge_polar {p : ℝ} (hp : 1 < p) (am1 a1 : ℂ) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    {E E' : ℂ} (hE : ‖E‖ = 1) (hE' : ‖E'‖ = 1) :
    edge p am1 a1 ((ρ : ℂ) * E) ((ρ' : ℂ) * E')
      = a1 * ((ρ * ρ' ^ (p - 1) : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ E * E')
        + am1 * ((ρ' * ρ ^ (p - 1) : ℝ) : ℂ) * (starRingEnd ℂ E * E') := by
  have hd : ∀ {σ : ℝ} {F : ℂ}, 0 ≤ σ → ‖F‖ = 1 →
      dualC p ((σ : ℂ) * F) = ((σ ^ (p - 1) : ℝ) : ℂ) * starRingEnd ℂ F := by
    intro σ F hσ hF
    unfold dualC
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ, hF, mul_one, map_mul,
      Complex.conj_ofReal, ← rpow_mul_self_sub_two hp hσ]
    push_cast; ring
  unfold edge
  rw [hd hρ' hE', hd hρ hE, map_mul, Complex.conj_conj]
  push_cast; ring

lemma conj_exp_neg (ψ : ℝ) : starRingEnd ℂ (exp (-(ψ * I))) = exp (ψ * I) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

/-- The real part of a rotated edge term, in terms of the local support term. -/
theorem re_rotated_edge (am1 a1 : ℂ) (ψ A B : ℝ) (η : ℂ) :
    (exp (-(ψ * I)) * (a1 * (A : ℂ) * starRingEnd ℂ η + am1 * (B : ℂ) * η)).re
      = (starRingEnd ℂ η * (exp (-(ψ * I)) * a1 * (A : ℂ)
          + exp (ψ * I) * starRingEnd ℂ am1 * (B : ℂ))).re := by
  have h : (exp (-(ψ * I)) * (am1 * (B : ℂ) * η)).re
      = (starRingEnd ℂ η * (exp (ψ * I) * starRingEnd ℂ am1 * (B : ℂ))).re := by
    rw [← Complex.conj_re]
    congr 1
    simp only [map_mul, conj_exp_neg, Complex.conj_ofReal]
    ring
  rw [mul_add, Complex.add_re, h, mul_add, Complex.add_re]
  congr 1
  congr 1
  ring

lemma rpow_rpow_inv' {p w : ℝ} (hp : 0 < p) (hw : 0 ≤ w) : (w ^ (1 / p)) ^ p = w := by
  rw [← Real.rpow_mul hw, one_div_mul_cancel hp.ne', Real.rpow_one]

lemma rpow_pow_inv {p ρ : ℝ} (hp : 0 < p) (hρ : 0 ≤ ρ) : (ρ ^ p) ^ (1 / p) = ρ := by
  rw [← Real.rpow_mul hρ, mul_one_div_cancel hp.ne', Real.rpow_one]

lemma rpow_pow_conj {p ρ : ℝ} (hp : 0 < p) (hρ : 0 ≤ ρ) : (ρ ^ p) ^ (1 - 1 / p) = ρ ^ (p - 1) := by
  rw [← Real.rpow_mul hρ]; congr 1; field_simp

lemma rpow_inv_pow_sub_one {p w : ℝ} (hp : 0 < p) (hw : 0 ≤ w) :
    (w ^ (1 / p)) ^ (p - 1) = w ^ (1 - 1 / p) := by
  rw [← Real.rpow_mul hw]; congr 1; field_simp

/-- Every finitely supported unit vector gives a value bounded by the variational functional of
its weights `wₙ = |xₙ|^p`. -/
theorem re_pairing_le {p : ℝ} (hp : 1 < p) (am1 a0 a1 : ℂ) (ψ : ℝ) {N : ℕ} {x : ℕ → ℂ}
    (hx : UnitFin p N x) :
    ProbFin N (fun n => ‖x n‖ ^ p) ∧
      (exp (-(ψ * I)) * (tridiagPairing p am1 a0 a1 N x - a0)).re
        ≤ supportSum p am1 a1 ψ N (fun n => ‖x n‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  refine ⟨⟨fun n => Real.rpow_nonneg (norm_nonneg _) _,
    fun n hn => show ‖x n‖ ^ p = 0 by rw [hx.1 n hn, norm_zero, Real.zero_rpow hp0.ne'], hx.2⟩, ?_⟩
  rw [tridiagPairing_eq hp0 am1 a0 a1 hx.1, hx.2, Complex.ofReal_one, mul_one, add_sub_cancel_left,
    Finset.mul_sum, Complex.re_sum]
  unfold supportSum
  refine Finset.sum_le_sum fun n _ => ?_
  have e1 := norm_mul_phase (x n)
  have e2 := norm_mul_phase (x (n + 1))
  rw [← e1, ← e2, edge_polar hp am1 a1 (norm_nonneg _) (norm_nonneg _) (norm_phase _)
    (norm_phase _), re_rotated_edge]
  refine le_trans (Complex.re_le_norm _) (le_of_eq ?_)
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj, norm_phase, norm_phase, one_mul,
    one_mul]
  unfold supportTerm
  dsimp only
  rw [rpow_pow_inv hp0 (norm_nonneg _), rpow_pow_inv hp0 (norm_nonneg _),
    rpow_pow_conj hp0 (norm_nonneg _), rpow_pow_conj hp0 (norm_nonneg _)]

/-- Conversely, every finitely supported probability vector of weights is realised, with all
edge phases optimal, by a unit vector. -/
theorem exists_pairing_eq {p : ℝ} (hp : 1 < p) (am1 a0 a1 : ℂ) (ψ : ℝ) {N : ℕ} {w : ℕ → ℝ}
    (hw : ProbFin N w) :
    ∃ x, UnitFin p N x ∧
      (exp (-(ψ * I)) * (tridiagPairing p am1 a0 a1 N x - a0)).re = supportSum p am1 a1 ψ N w := by
  have hp0 : 0 < p := by linarith
  set η : ℕ → ℂ := fun n => phase (supportTerm p am1 a1 ψ (w n) (w (n + 1))) with hη
  set E : ℕ → ℂ := fun n => ∏ k ∈ Finset.range n, η k with hE
  have hEn : ∀ n, ‖E n‖ = 1 := by
    intro n; rw [hE]; simp only [norm_prod, hη, norm_phase, Finset.prod_const_one]
  have hEs : ∀ n, starRingEnd ℂ (E n) * E (n + 1) = η n := by
    intro n
    simp only [hE, Finset.prod_range_succ]
    rw [← mul_assoc, conj_mul_self_of_norm_one (hEn n), one_mul]
  set x : ℕ → ℂ := fun n => ((w n ^ (1 / p) : ℝ) : ℂ) * E n with hx
  have hxN : ∀ n, N ≤ n → x n = 0 := by
    intro n hn; simp [hx, hw.2.1 n hn, Real.zero_rpow (inv_pos.mpr hp0).ne']
  have hxn : ∀ n, ‖x n‖ ^ p = w n := by
    intro n
    rw [hx]; dsimp only
    rw [norm_mul, hEn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (hw.1 n) _), rpow_rpow_inv' hp0 (hw.1 n)]
  refine ⟨x, ⟨hxN, by simp only [hxn]; exact hw.2.2⟩, ?_⟩
  rw [tridiagPairing_eq hp0 am1 a0 a1 hxN]
  simp only [hxn]
  rw [hw.2.2, Complex.ofReal_one, mul_one, add_sub_cancel_left, Finset.mul_sum, Complex.re_sum]
  unfold supportSum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hx]; dsimp only
  rw [edge_polar hp am1 a1 (Real.rpow_nonneg (hw.1 n) _) (Real.rpow_nonneg (hw.1 (n + 1)) _)
    (hEn n) (hEn (n + 1)), hEs, re_rotated_edge,
    rpow_inv_pow_sub_one hp0 (hw.1 _), rpow_inv_pow_sub_one hp0 (hw.1 _)]
  have : exp (-(ψ * I)) * a1 * (((w n ^ (1 / p) * w (n + 1) ^ (1 - 1 / p)) : ℝ) : ℂ)
      + exp (ψ * I) * starRingEnd ℂ am1 * (((w (n + 1) ^ (1 / p) * w n ^ (1 - 1 / p)) : ℝ) : ℂ)
      = supportTerm p am1 a1 ψ (w n) (w (n + 1)) := rfl
  rw [this, hη]; dsimp only
  rw [conj_phase_mul, Complex.ofReal_re]

/-- **Variational formula for the support function** of the spatial numerical range of an
unequal-coefficient tridiagonal Toeplitz operator `T = a₋₁ S_L + a₀ I + a₁ S_R` on `ℓ_p(ℕ)`,
over vectors supported in `{0, …, N-1}`: for every direction `ψ` and every bound `c`,
`Re(e^{-iψ}(⟨Tx, Jx⟩ - a₀)) ≤ c` for all such unit vectors if and only if
`∑ₙ |e^{-iψ} a₁ wₙ^{1/p} wₙ₊₁^{1-1/p} + e^{iψ} ā₋₁ wₙ₊₁^{1/p} wₙ^{1-1/p}| ≤ c` for all
probability weights `w` supported there. In other words, the two suprema coincide. The edge phases
`θₙ = φₙ₊₁ - φₙ` along the half-line are independent, which is what makes the formula exact. -/
theorem tridiag_support_eq {p : ℝ} (hp : 1 < p) (am1 a0 a1 : ℂ) (ψ : ℝ) (N : ℕ) (c : ℝ) :
    (∀ x, UnitFin p N x → (exp (-(ψ * I)) * (tridiagPairing p am1 a0 a1 N x - a0)).re ≤ c)
      ↔ (∀ w, ProbFin N w → supportSum p am1 a1 ψ N w ≤ c) := by
  constructor
  · intro h w hw
    obtain ⟨x, hx, hxe⟩ := exists_pairing_eq hp am1 a0 a1 ψ hw
    rw [← hxe]; exact h x hx
  · intro h x hx
    obtain ⟨hw, hle⟩ := re_pairing_le hp am1 a0 a1 ψ hx
    exact le_trans hle (h _ hw)

/-! ### The right shift: the upper bound of Theorem 4.2 is not attained -/

/-- `∑ wₙ^{1/p} wₙ₊₁^{1-1/p} ≤ 1` for probability weights (weighted AM–GM). -/
theorem sum_geom_le_one {p : ℝ} (hp : 1 < p) {N : ℕ} {w : ℕ → ℝ} (hw : ProbFin N w) :
    ∑ n ∈ Finset.range N, w n ^ (1 / p) * w (n + 1) ^ (1 - 1 / p) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ 1 / p := by positivity
  have hb : 0 ≤ 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  have hshift : ∑ n ∈ Finset.range N, w (n + 1) ≤ 1 := by
    have h := Finset.sum_range_succ' w N
    rw [Finset.sum_range_succ, hw.2.1 N le_rfl, add_zero, hw.2.2] at h
    linarith [hw.1 0]
  calc ∑ n ∈ Finset.range N, w n ^ (1 / p) * w (n + 1) ^ (1 - 1 / p)
      ≤ ∑ n ∈ Finset.range N, (1 / p * w n + (1 - 1 / p) * w (n + 1)) :=
        Finset.sum_le_sum fun n _ =>
          Real.geom_mean_le_arith_mean2_weighted ha hb (hw.1 n) (hw.1 (n + 1)) (by ring)
    _ = 1 / p * ∑ n ∈ Finset.range N, w n + (1 - 1 / p) * ∑ n ∈ Finset.range N, w (n + 1) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 1 / p * 1 + (1 - 1 / p) * 1 := by
        rw [hw.2.2]; gcongr
    _ = 1 := by ring

lemma exp_neg_arg_mul (z : ℂ) : exp (-((Complex.arg z : ℂ) * I)) * z = ((‖z‖ : ℝ) : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  calc exp (-((Complex.arg z : ℂ) * I)) * z
      = exp (-((Complex.arg z : ℂ) * I)) * (((‖z‖ : ℝ) : ℂ) * exp ((Complex.arg z : ℂ) * I)) := by
        rw [h]
    _ = ((‖z‖ : ℝ) : ℂ) := by
        rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- For the right shift `S_R` every value `⟨S_R x, J x⟩` on finitely supported unit vectors has
modulus at most `1`. -/
theorem shift_range_subset_closedBall {p : ℝ} (hp : 1 < p) :
    closure (toeplitzRangeFin p 0 0 1) ⊆ Metric.closedBall 0 1 := by
  refine (Metric.isClosed_closedBall).closure_subset_iff.2 ?_
  rintro z ⟨N, x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsup : ∀ w, ProbFin N w → supportSum p 0 1 (Complex.arg (tridiagPairing p 0 0 1 N x)) N w ≤ 1 := by
    intro w hw
    refine le_trans (le_of_eq ?_) (sum_geom_le_one hp hw)
    unfold supportSum supportTerm
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_zero, mul_zero, zero_mul, add_zero, mul_one, norm_mul, Complex.norm_exp,
      Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    simp only [mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw.1 n) _) (Real.rpow_nonneg (hw.1 _) _))
  have := (tridiag_support_eq hp 0 0 1 _ N 1).2 hsup x hx
  rwa [sub_zero, exp_neg_arg_mul, Complex.ofReal_re] at this

/-- The ellipse family `𝓔_p(a₁, a₋₁)` of Müller–Tomilov (§4.2 of arXiv:2606.22693). -/
def ellipseSetE (p : ℝ) (a1 am1 : ℂ) : Set ℂ :=
  {z | ∃ r s θ : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r ^ p + s ^ p = 1 ∧
    z = a1 * (r * s ^ (p - 1) : ℝ) * exp (-(θ * I)) + am1 * (s * r ^ (p - 1) : ℝ) * exp (θ * I)}

/-- `2 α^α (1-α)^{1-α} > 1` for `α ∈ (0,1)`, `α ≠ 1/2` (binary entropy is `< log 2`). -/
theorem two_mul_entropy_gt_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (h2 : α ≠ 1 / 2) :
    1 < 2 * (α ^ α * (1 - α) ^ (1 - α)) := by
  have hb : Real.binEntropy α < Real.log 2 := Real.binEntropy_lt_log_two.2 (by
    rw [ne_eq, ← one_div]; exact h2)
  have h1α : 0 < 1 - α := by linarith
  have heq : α ^ α * (1 - α) ^ (1 - α) = Real.exp (-Real.binEntropy α) := by
    rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h1α, ← Real.exp_add, Real.binEntropy]
    congr 1; rw [Real.log_inv, Real.log_inv]; ring
  rw [heq]
  have : Real.exp (-Real.log 2) < Real.exp (-Real.binEntropy α) := Real.exp_lt_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
  linarith

/-- **The upper bound of Theorem 4.2 of arXiv:2606.22693 is strict for the right shift.** For
`1 < p`, `p ≠ 2`, the closure of the values of `⟨S_R x, J x⟩` on finitely supported unit vectors
lies in the closed unit disc, whereas `2 𝓔_p(1, 0)` contains a point of modulus
`2 p^{-1/p} (1 - 1/p)^{1-1/p} > 1`. -/
theorem tridiag_upper_bound_strict_gap {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    closure (toeplitzRangeFin p 0 0 1) ⊆ Metric.closedBall 0 1 ∧
      ∃ z ∈ ellipseSetE p 1 0, 1 < ‖(2 : ℂ) * z‖ := by
  refine ⟨shift_range_subset_closedBall hp, ?_⟩
  have hp0 : 0 < p := by linarith
  set α : ℝ := 1 / p with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα, div_lt_one hp0]; exact hp
  have hα2 : α ≠ 1 / 2 := by
    intro h; apply hp2
    have : p = 1 / α := by rw [hα]; field_simp
    rw [this, h]; norm_num
  set r : ℝ := α ^ (1 / p)
  set s : ℝ := (1 - α) ^ (1 / p)
  have hr : 0 ≤ r := Real.rpow_nonneg hα0.le _
  have hs : 0 ≤ s := Real.rpow_nonneg (by linarith) _
  refine ⟨1 * (r * s ^ (p - 1) : ℝ) * exp (-((0 : ℝ) * I)) + 0 * (s * r ^ (p - 1) : ℝ) * exp ((0 : ℝ) * I),
    ⟨r, s, 0, hr, hs, ?_, rfl⟩, ?_⟩
  · rw [rpow_rpow_inv' hp0 hα0.le, rpow_rpow_inv' hp0 (by linarith)]; ring
  · have hrs : r * s ^ (p - 1) = α ^ α * (1 - α) ^ (1 - α) := by
      rw [rpow_inv_pow_sub_one hp0 (by linarith)]
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, one_mul,
      zero_mul, add_zero]
    rw [show (2 : ℂ) * ((r * s ^ (p - 1) : ℝ) : ℂ) = ((2 * (r * s ^ (p - 1)) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, hrs, abs_of_pos (by positivity)]
    exact two_mul_entropy_gt_one hα0 hα1 hα2

/-! ### Transverse thickening beyond the spectral ellipse -/

lemma sum_range_two_mul (f : ℕ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), f n = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma sum_range_two_mul_real (f : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), f n = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- The `2`-periodic phase-flipped witness `M^{-1/p}(u^{1/p}, i v^{1/p}, u^{1/p}, i v^{1/p}, …)`
with `M = m + 1` periods. -/
def periodicWitness (p u v : ℝ) (m : ℕ) (n : ℕ) : ℂ :=
  if n < 2 * (m + 1) then
    (if n % 2 = 0 then (((m + 1 : ℝ) ^ (-(1 / p)) * u ^ (1 / p) : ℝ) : ℂ)
      else (((m + 1 : ℝ) ^ (-(1 / p)) * v ^ (1 / p) : ℝ) : ℂ) * I)
  else 0

/-- The exact value of the pairing on the periodic witness. -/
theorem pairing_periodicWitness {p : ℝ} (hp : 1 < p) (am1 a0 a1 : ℂ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) (m : ℕ) :
    UnitFin p (2 * (m + 1)) (periodicWitness p u v m) ∧
      tridiagPairing p am1 a0 a1 (2 * (m + 1)) (periodicWitness p u v m)
        = a0 + I * (a1 + am1) * ((v ^ (1 / p) * u ^ (1 - 1 / p) - u ^ (1 / p) * v ^ (1 - 1 / p) : ℝ) : ℂ)
          - I * (a1 * ((v ^ (1 / p) * u ^ (1 - 1 / p) : ℝ) : ℂ)
              - am1 * ((u ^ (1 / p) * v ^ (1 - 1 / p) : ℝ) : ℂ)) / ((m + 1 : ℝ) : ℂ) := by
  have hp0 : 0 < p := by linarith
  set M : ℝ := m + 1 with hM
  have hM0 : 0 < M := by positivity
  set c : ℝ := M ^ (-(1 / p)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hM0 _
  have hcp : c ^ p = M⁻¹ := by
    rw [hc, ← Real.rpow_mul hM0.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
  set r : ℝ := c * u ^ (1 / p) with hr
  set s : ℝ := c * v ^ (1 / p) with hs
  have hr0 : 0 ≤ r := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hxe : ∀ k, k < m + 1 → periodicWitness p u v m (2 * k) = (r : ℂ) * 1 := by
    intro k hk
    unfold periodicWitness
    have h1 : 2 * k < 2 * (m + 1) := by omega
    have h2 : 2 * k % 2 = 0 := by omega
    simp only [h1, h2, ↓reduceIte, hr, hc, hM]; push_cast; ring
  have hxo : ∀ k, k < m + 1 → periodicWitness p u v m (2 * k + 1) = (s : ℂ) * I := by
    intro k hk
    unfold periodicWitness
    have h1 : 2 * k + 1 < 2 * (m + 1) := by omega
    have h2 : ¬ (2 * k + 1) % 2 = 0 := by omega
    simp only [h1, h2, ↓reduceIte, hs, hc, hM]
  have hxz : ∀ n, 2 * (m + 1) ≤ n → periodicWitness p u v m n = 0 := by
    intro n hn; simp [periodicWitness, show ¬ n < 2 * (m + 1) by omega]
  have hrp : r ^ p = u / M := by
    rw [hr, Real.mul_rpow hc0.le (Real.rpow_nonneg hu _), hcp, rpow_rpow_inv' hp0 hu]; ring
  have hsp : s ^ p = v / M := by
    rw [hs, Real.mul_rpow hc0.le (Real.rpow_nonneg hv _), hcp, rpow_rpow_inv' hp0 hv]; ring
  have hnormsum : ∑ n ∈ Finset.range (2 * (m + 1)), ‖periodicWitness p u v m n‖ ^ p = 1 := by
    rw [sum_range_two_mul_real]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [hxe k (Finset.mem_range.1 hk), hxo k (Finset.mem_range.1 hk)]]
    simp only [mul_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0, abs_of_nonneg hs0, hrp, hsp, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [← add_div, huv, hM]; push_cast; field_simp
  refine ⟨⟨hxz, hnormsum⟩, ?_⟩
  -- the edge values
  have hη1 : starRingEnd ℂ 1 * I = I := by simp
  have hη2 : starRingEnd ℂ I * 1 = -I := by simp
  have e1 : edge p am1 a1 ((r : ℂ) * 1) ((s : ℂ) * I)
      = a1 * ((r * s ^ (p - 1) : ℝ) : ℂ) * (-I) + am1 * ((s * r ^ (p - 1) : ℝ) : ℂ) * I := by
    rw [edge_polar hp am1 a1 hr0 hs0 (by simp) Complex.norm_I, hη1, Complex.conj_I]
  have e2 : edge p am1 a1 ((s : ℂ) * I) ((r : ℂ) * 1)
      = a1 * ((s * r ^ (p - 1) : ℝ) : ℂ) * I + am1 * ((r * s ^ (p - 1) : ℝ) : ℂ) * (-I) := by
    rw [edge_polar hp am1 a1 hs0 hr0 Complex.norm_I (by simp), hη2, map_neg, Complex.conj_I, neg_neg]
  have e3 : edge p am1 a1 ((s : ℂ) * I) 0 = 0 := by simp [edge, dualC_zero]
  -- `M · r s^{p-1}` and `M · s r^{p-1}`
  have hA : r * s ^ (p - 1) = u ^ (1 / p) * v ^ (1 - 1 / p) / M := by
    rw [hr, hs, Real.mul_rpow hc0.le (Real.rpow_nonneg hv _), rpow_inv_pow_sub_one hp0 hv]
    have : c * c ^ (p - 1) = M⁻¹ := by
      rw [← hcp, mul_comm, ← Real.rpow_add_one hc0.ne']; norm_num
    rw [show c * u ^ (1 / p) * (c ^ (p - 1) * v ^ (1 - 1 / p)) = (c * c ^ (p - 1)) * (u ^ (1 / p) * v ^ (1 - 1 / p)) by ring, this, inv_mul_eq_div]
  have hB : s * r ^ (p - 1) = v ^ (1 / p) * u ^ (1 - 1 / p) / M := by
    rw [hr, hs, Real.mul_rpow hc0.le (Real.rpow_nonneg hu _), rpow_inv_pow_sub_one hp0 hu]
    have : c * c ^ (p - 1) = M⁻¹ := by
      rw [← hcp, mul_comm, ← Real.rpow_add_one hc0.ne']; norm_num
    rw [show c * v ^ (1 / p) * (c ^ (p - 1) * u ^ (1 - 1 / p)) = (c * c ^ (p - 1)) * (v ^ (1 / p) * u ^ (1 - 1 / p)) by ring, this, inv_mul_eq_div]
  rw [tridiagPairing_eq hp0 am1 a0 a1 hxz, hnormsum, Complex.ofReal_one, mul_one,
    sum_range_two_mul]
  have hsum : ∑ k ∈ Finset.range (m + 1),
      (edge p am1 a1 (periodicWitness p u v m (2 * k)) (periodicWitness p u v m (2 * k + 1))
        + edge p am1 a1 (periodicWitness p u v m (2 * k + 1)) (periodicWitness p u v m (2 * k + 1 + 1)))
      = ((m + 1 : ℕ) : ℂ) * edge p am1 a1 ((r : ℂ) * 1) ((s : ℂ) * I)
        + (m : ℂ) * edge p am1 a1 ((s : ℂ) * I) ((r : ℂ) * 1) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_congr rfl fun k hk => by
        rw [hxe k (Finset.mem_range.1 hk), hxo k (Finset.mem_range.1 hk)]]
      simp
    · rw [Finset.sum_range_succ, hxo m (by omega), hxz _ (by omega), e3, add_zero]
      rw [Finset.sum_congr rfl fun k hk => by
        have hk' := Finset.mem_range.1 hk
        rw [hxo k (by omega), show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hxe (k + 1) (by omega)]]
      simp
  rw [hsum, e1, e2, hA, hB]
  have hMc : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  rw [hM] at hMc ⊢
  push_cast at hMc ⊢
  field_simp
  ring

/-- **The periodic witness converges**: `a₀ + i(a₁ + a₋₁) δ_p(u, v)` lies in the closure of the
values on finitely supported unit vectors, where
`δ_p(u, v) = v^{1/p} u^{1-1/p} - u^{1/p} v^{1-1/p}`. -/
theorem periodic_point_mem_closure {p : ℝ} (hp : 1 < p) (am1 a0 a1 : ℂ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) :
    a0 + I * (a1 + am1) * ((v ^ (1 / p) * u ^ (1 - 1 / p) - u ^ (1 / p) * v ^ (1 - 1 / p) : ℝ) : ℂ)
      ∈ closure (toeplitzRangeFin p am1 a0 a1) := by
  set K : ℂ := I * (a1 * ((v ^ (1 / p) * u ^ (1 - 1 / p) : ℝ) : ℂ)
    - am1 * ((u ^ (1 / p) * v ^ (1 - 1 / p) : ℝ) : ℂ))
  set z : ℂ := a0 + I * (a1 + am1) * ((v ^ (1 / p) * u ^ (1 - 1 / p) - u ^ (1 / p) * v ^ (1 - 1 / p) : ℝ) : ℂ)
  have hlim : Tendsto (fun m : ℕ => z - K / ((m + 1 : ℝ) : ℂ)) atTop (𝓝 z) := by
    have h0 : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun m : ℕ => K * ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using h0.const_mul K
    have h2 := (tendsto_const_nhds (x := z)).sub h1
    rw [sub_zero] at h2
    refine h2.congr fun m => ?_
    push_cast; ring
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun m => ?_)
  obtain ⟨hunit, hval⟩ := pairing_periodicWitness hp am1 a0 a1 hu hv huv m
  exact ⟨_, _, hunit, hval.symm⟩

/-- The spectral ellipse `Δ_T = conv{a₀ + a₁ e^{-it} + a₋₁ e^{it}}` of Proposition 4.3 of arXiv:2606.22693. -/
def spectralEllipse (am1 a0 a1 : ℂ) : Set ℂ :=
  convexHull ℝ {z | ∃ t : ℝ, z = a0 + a1 * exp (-(t * I)) + am1 * exp (t * I)}

/-- For real `0 ≤ a₋₁ ≤ a₁` the spectral ellipse has vertical semi-axis `a₁ - a₋₁`. -/
theorem spectralEllipse_im_le (a0 : ℂ) {a1 am1 : ℝ} (h : am1 ≤ a1) :
    ∀ z ∈ spectralEllipse am1 a0 a1, |(z - a0).im| ≤ a1 - am1 := by
  have hconv : Convex ℝ {z : ℂ | |(z - a0).im| ≤ a1 - am1} := by
    intro z hz y hy α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq] at hz hy ⊢
    have : (α • z + β • y - a0).im = α * (z - a0).im + β * (y - a0).im := by
      have : α • z + β • y - a0 = α • (z - a0) + β • (y - a0) := by
        rw [show α • z + β • y - a0 = α • z + β • y - (α + β) • a0 by rw [hαβ, one_smul],
          add_smul, smul_sub, smul_sub]; abel
      rw [this]; simp [Complex.real_smul]
    rw [this]
    calc |α * (z - a0).im + β * (y - a0).im| ≤ α * |(z - a0).im| + β * |(y - a0).im| := by
          refine le_trans (abs_add_le _ _) (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ ≤ α * (a1 - am1) + β * (a1 - am1) := by gcongr
      _ = a1 - am1 := by rw [← add_mul, hαβ, one_mul]
  refine convexHull_min ?_ hconv
  rintro z ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have : ((a1 : ℂ) * exp (-(t * I)) + (am1 : ℂ) * exp (t * I)).im = (am1 - a1) * Real.sin t := by
    rw [show -((t : ℂ) * I) = ((-t : ℝ) : ℂ) * I by push_cast; ring, Complex.add_im, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  rw [show a0 + ↑a1 * exp (-(↑t * I)) + ↑am1 * exp (↑t * I) - a0
      = ↑a1 * exp (-(↑t * I)) + ↑am1 * exp (↑t * I) by ring, this, abs_mul,
    abs_of_nonpos (by linarith)]
  nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]

/-- **Strict transverse thickening beyond the spectral ellipse.** Let `0 ≤ a₋₁ ≤ a₁` be real,
`u, v ≥ 0`, `u + v = 1`, and `δ = v^{1/p} u^{1-1/p} - u^{1/p} v^{1-1/p}`. If
`a₁ - a₋₁ < (a₁ + a₋₁) |δ|`, then `W_e(T) ⊇ closure W_fin(T)` contains a point whose imaginary
displacement from `a₀` strictly exceeds that of every point of the spectral ellipse `Δ_T`. -/
theorem tridiag_strict_thickening_beyond_ellipse {p : ℝ} (hp : 1 < p) (a0 : ℂ) {a1 am1 : ℝ}
    (h0 : 0 ≤ am1) (h1 : am1 ≤ a1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hcond : a1 - am1 < (a1 + am1) * |v ^ (1 / p) * u ^ (1 - 1 / p) - u ^ (1 / p) * v ^ (1 - 1 / p)|) :
    ∃ z ∈ closure (toeplitzRangeFin p am1 a0 a1),
      ∀ y ∈ spectralEllipse am1 a0 a1, |(y - a0).im| < |(z - a0).im| := by
  refine ⟨_, periodic_point_mem_closure hp am1 a0 a1 hu hv huv, fun y hy => ?_⟩
  refine lt_of_le_of_lt (spectralEllipse_im_le a0 h1 y hy) ?_
  set D : ℝ := v ^ (1 / p) * u ^ (1 - 1 / p) - u ^ (1 / p) * v ^ (1 - 1 / p) with hD
  have hz : (a0 + I * ((a1 : ℂ) + am1) * (D : ℂ) - a0).im = (a1 + am1) * D := by
    simp [Complex.mul_im, Complex.mul_re]
  rw [hz, abs_mul, abs_of_nonneg (by linarith)]
  exact hcond

/-- The condition of `tridiag_strict_thickening_beyond_ellipse` in ratio form. -/
theorem thickening_condition_iff {a1 am1 d : ℝ} (ha : 0 < a1) (hd : 0 ≤ d) :
    a1 - am1 < (a1 + am1) * d ↔ (1 - d) / (1 + d) < am1 / a1 := by
  rw [div_lt_div_iff₀ (by linarith) ha]
  constructor <;> intro h <;> nlinarith

/-- `δ_p(u, v) ≠ 0` for some `u, v > 0`, `u + v = 1`, as soon as `p ≠ 2`. -/
theorem exists_delta_ne_zero {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v = 1 ∧
      0 < |v ^ (1 / p) * u ^ (1 - 1 / p) - u ^ (1 / p) * v ^ (1 - 1 / p)| := by
  have hp0 : 0 < p := by linarith
  refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, abs_pos.2 ?_⟩
  set e : ℝ := 1 - 2 / p with he
  have he0 : e ≠ 0 := by
    rw [he]; intro h; apply hp2; field_simp at h; linarith
  have hsplit : ∀ w : ℝ, 0 < w → w ^ (1 - 1 / p) = w ^ (1 / p) * w ^ e := by
    intro w hw; rw [← Real.rpow_add hw]; congr 1; rw [he]; ring
  rw [hsplit _ (by norm_num), hsplit _ (by norm_num)]
  have hfac : (2 / 3 : ℝ) ^ (1 / p) * ((1 / 3 : ℝ) ^ (1 / p) * (1 / 3 : ℝ) ^ e)
      - (1 / 3 : ℝ) ^ (1 / p) * ((2 / 3 : ℝ) ^ (1 / p) * (2 / 3 : ℝ) ^ e)
      = (1 / 3 : ℝ) ^ (1 / p) * (2 / 3 : ℝ) ^ (1 / p) * ((1 / 3 : ℝ) ^ e - (2 / 3 : ℝ) ^ e) := by
    ring
  rw [hfac]
  refine mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (sub_ne_zero.2 ?_)
  intro h
  have := congrArg (fun t => t ^ (1 / e)) h
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_one_div_cancel he0,
    Real.rpow_one, Real.rpow_one] at this
  norm_num at this

/-- The strict thickening is not vacuous: for every `p ≠ 2` and `a₁ > 0` there are
`0 < a₋₁ < a₁` and `u, v` satisfying its hypotheses. -/
theorem tridiag_thickening_nonvacuous {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {a1 : ℝ} (ha : 0 < a1) :
    ∃ am1 u v : ℝ, 0 < am1 ∧ am1 < a1 ∧ 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧
      a1 - am1 < (a1 + am1) * |v ^ (1 / p) * u ^ (1 - 1 / p) - u ^ (1 / p) * v ^ (1 - 1 / p)| := by
  obtain ⟨u, v, hu, hv, huv, hd⟩ := exists_delta_ne_zero hp hp2
  set d := |v ^ (1 / p) * u ^ (1 - 1 / p) - u ^ (1 / p) * v ^ (1 - 1 / p)|
  refine ⟨a1 / (1 + d), u, v, by positivity, ?_, hu.le, hv.le, huv, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · have h1d : 0 < 1 + d := by positivity
    rw [show a1 - a1 / (1 + d) = a1 * d / (1 + d) by field_simp; ring,
      show (a1 + a1 / (1 + d)) * d = a1 * d * (2 + d) / (1 + d) by field_simp; ring]
    rw [div_lt_div_iff_of_pos_right h1d]
    nlinarith [mul_pos ha hd]

end

end LpShiftYoungEulerLagrange.LpSpatialNumericalRange

/-! ## The Banach-space numerical range on `WithLp p (Fin 2 → ℂ)` -/

open Real Complex Set Filter Topology
open scoped ENNReal

namespace LpShiftYoungEulerLagrange.LpSpatialNumericalRange

section Lumer

/-- The numerical range of an operator on a normed space, in the form used by Müller and Tomilov
(arXiv:2606.22693, §1.1): `W(T) = {⟨T x, x*⟩ : (x, x*) ∈ Π(X)}`, where
`Π(X) = {(x, x*) ∈ X × X* : ‖x‖ = ‖x*‖ = 1 = ⟨x, x*⟩}`. -/
def lumerNumericalRange (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : Set ℂ :=
  {z | ∃ (x : X) (f : StrongDual ℂ X), ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ f x = 1 ∧ z = f (T x)}

/-- Derivative at `t = 0` of `t ↦ ‖z + t w‖ ^ p` for `1 < p`. -/
theorem hasDerivAt_norm_add_mul_rpow {p : ℝ} (hp : 1 < p) (z w : ℂ) :
    HasDerivAt (fun t : ℝ => ‖z + (t : ℂ) * w‖ ^ p) (p * (w * dualC p z).re) 0 := by
  have hp0 : 0 < p := by linarith
  by_cases hz : z = 0
  · subst hz
    simp only [zero_add, dualC_zero, mul_zero, Complex.zero_re]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hfun : ∀ t : ℝ, t⁻¹ • (‖((0 + t : ℝ) : ℂ) * w‖ ^ p - ‖((0 : ℝ) : ℂ) * w‖ ^ p)
        = t⁻¹ * (|t| ^ p * ‖w‖ ^ p) := by
      intro t
      rw [smul_eq_mul, zero_add, Complex.ofReal_zero, zero_mul, norm_zero,
        Real.zero_rpow hp0.ne', sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    simp only [hfun]
    have hb : ∀ t : ℝ, ‖t⁻¹ * (|t| ^ p * ‖w‖ ^ p)‖ ≤ |t| ^ (p - 1) * ‖w‖ ^ p := by
      intro t
      rcases eq_or_ne t 0 with rfl | ht
      · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · have hta : 0 < |t| := abs_pos.2 ht
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) p), Real.rpow_sub hta, Real.rpow_one]
        apply le_of_eq
        field_simp
    refine squeeze_zero_norm hb ?_
    have hc : Continuous fun t : ℝ => |t| ^ (p - 1) * ‖w‖ ^ p :=
      (continuous_abs.rpow_const fun _ => Or.inr (by linarith)).mul continuous_const
    have h0 := hc.tendsto 0
    simp only [abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · set R : ℝ := (w * starRingEnd ℂ z).re
    let Q : ℝ → ℝ := fun t => ‖z‖ ^ 2 + 2 * t * R + t ^ 2 * ‖w‖ ^ 2
    have hQ : ∀ t : ℝ, ‖z + (t : ℂ) * w‖ ^ 2 = Q t := by
      intro t
      simp only [Q, R, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have hfun : (fun t : ℝ => ‖z + (t : ℂ) * w‖ ^ p) = fun t => Q t ^ (p / 2) := by
      funext t
      rw [← hQ t, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      ring_nf
    have hQd : HasDerivAt Q (2 * R) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * R)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖w‖ ^ 2))
      have h2 := h1.const_add (‖z‖ ^ 2)
      convert h2 using 1
      · funext t; simp only [Q, id, Pi.add_apply]; ring
      · simp
    have hQ0 : Q 0 = ‖z‖ ^ 2 := by simp [Q]
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hQ0ne : Q 0 ≠ 0 := by rw [hQ0]; positivity
    have hd := hQd.rpow_const (p := p / 2) (Or.inl hQ0ne)
    rw [hfun]
    convert hd using 1
    rw [hQ0, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    simp only [dualC, R]
    rw [show ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 by push_cast; ring]
    rw [show w * (starRingEnd ℂ z * ((‖z‖ ^ (p - 2) : ℝ) : ℂ))
        = (w * starRingEnd ℂ z) * ((‖z‖ ^ (p - 2) : ℝ) : ℂ) by ring, Complex.re_mul_ofReal]
    ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in

lemma toReal_pos_of_one_lt (hp1 : 1 < p) (hpt : p ≠ ⊤) : 1 < p.toReal := by
  have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  simpa using this

omit [Fact (1 ≤ p)] in
lemma norm_withLp_two (hp : 0 < p.toReal) (x : WithLp p (Fin 2 → ℂ)) :
    ‖x‖ = (‖x.ofLp 0‖ ^ p.toReal + ‖x.ofLp 1‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hp, Fin.sum_univ_two]

omit [Fact (1 ≤ p)] in
lemma norm_withLp_two_eq_one_iff (hp : 0 < p.toReal) (x : WithLp p (Fin 2 → ℂ)) :
    ‖x‖ = 1 ↔ ‖x.ofLp 0‖ ^ p.toReal + ‖x.ofLp 1‖ ^ p.toReal = 1 := by
  rw [norm_withLp_two hp]
  have hS : 0 ≤ ‖x.ofLp 0‖ ^ p.toReal + ‖x.ofLp 1‖ ^ p.toReal := by positivity
  constructor
  · intro h
    have := congrArg (fun s => s ^ p.toReal) h
    simp only [Real.one_rpow] at this
    rwa [← Real.rpow_mul hS, one_div_mul_cancel hp.ne', Real.rpow_one] at this
  · intro h; rw [h, Real.one_rpow]

/-- The duality map of `ℓ_p^2`: `J(x)(y) = ∑ⱼ yⱼ x̄ⱼ |xⱼ|^{p-2}`. -/
noncomputable def dualityMap (x : WithLp p (Fin 2 → ℂ)) : StrongDual ℂ (WithLp p (Fin 2 → ℂ)) :=
  dualC p.toReal (x.ofLp 0) • PiLp.proj (𝕜 := ℂ) p (fun _ : Fin 2 => ℂ) 0
    + dualC p.toReal (x.ofLp 1) • PiLp.proj (𝕜 := ℂ) p (fun _ : Fin 2 => ℂ) 1

omit [Fact (1 ≤ p)] in
lemma dualityMap_apply (x y : WithLp p (Fin 2 → ℂ)) :
    dualityMap x y = y.ofLp 0 * dualC p.toReal (x.ofLp 0) + y.ofLp 1 * dualC p.toReal (x.ofLp 1) := by
  simp [dualityMap, mul_comm]

/-- **Uniqueness of the norming functional on `ℓ_p^2`.** If `‖x‖ = 1`, `‖f‖ ≤ 1` and `f x = 1`,
then `f` is the duality map `J(x)`. The proof compares `Re f(x + t h) ≤ ‖x + t h‖` with the
derivative of the norm at `t = 0`. -/
theorem eq_dualityMap_of_norming (hp1 : 1 < p) (hpt : p ≠ ⊤) {x : WithLp p (Fin 2 → ℂ)}
    (hx : ‖x‖ = 1) (f : StrongDual ℂ (WithLp p (Fin 2 → ℂ))) (hf : ‖f‖ ≤ 1) (hfx : f x = 1) :
    f = dualityMap x := by
  have hpr := toReal_pos_of_one_lt hp1 hpt
  have hp0 : 0 < p.toReal := by linarith
  have hS1 : ‖x.ofLp 0‖ ^ p.toReal + ‖x.ofLp 1‖ ^ p.toReal = 1 :=
    (norm_withLp_two_eq_one_iff hp0 x).1 hx
  -- the real parts agree
  have hre : ∀ h : WithLp p (Fin 2 → ℂ), (f h).re = (dualityMap x h).re := by
    intro h
    set S : ℝ → ℝ := fun t => ‖x.ofLp 0 + (t : ℂ) * h.ofLp 0‖ ^ p.toReal
      + ‖x.ofLp 1 + (t : ℂ) * h.ofLp 1‖ ^ p.toReal
    have hSd : HasDerivAt S (p.toReal * (h.ofLp 0 * dualC p.toReal (x.ofLp 0)).re
        + p.toReal * (h.ofLp 1 * dualC p.toReal (x.ofLp 1)).re) 0 :=
      (hasDerivAt_norm_add_mul_rpow hpr _ _).add (hasDerivAt_norm_add_mul_rpow hpr _ _)
    have hS0 : S 0 = 1 := by simp [S, hS1]
    have hN : HasDerivAt (fun t => S t ^ (1 / p.toReal)) ((dualityMap x h).re) 0 := by
      have := hSd.rpow_const (p := 1 / p.toReal) (Or.inl (by rw [hS0]; norm_num))
      convert this using 1
      rw [hS0, Real.one_rpow, mul_one, dualityMap_apply, Complex.add_re]
      field_simp
    have hnorm : ∀ t : ℝ, ‖x + (t : ℂ) • h‖ = S t ^ (1 / p.toReal) := by
      intro t
      rw [norm_withLp_two hp0]
      simp [S]
    have hlin : HasDerivAt (fun t : ℝ => 1 + t * (f h).re) (f h).re 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f h).re).const_add 1
    have hmin : IsLocalMin (fun t => S t ^ (1 / p.toReal) - (1 + t * (f h).re)) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only
      rw [hS0, Real.one_rpow, zero_mul, add_zero, sub_self, sub_nonneg, ← hnorm t]
      have hval : f (x + (t : ℂ) • h) = 1 + (t : ℂ) * f h := by
        rw [map_add, map_smul, hfx, smul_eq_mul]
      have hre' : (f (x + (t : ℂ) • h)).re = 1 + t * (f h).re := by
        rw [hval]; simp
      calc 1 + t * (f h).re = (f (x + (t : ℂ) • h)).re := hre'.symm
        _ ≤ ‖f (x + (t : ℂ) • h)‖ := Complex.re_le_norm _
        _ ≤ ‖f‖ * ‖x + (t : ℂ) • h‖ := f.le_opNorm _
        _ ≤ 1 * ‖x + (t : ℂ) • h‖ := by gcongr
        _ = ‖x + (t : ℂ) • h‖ := one_mul _
    have := hmin.hasDerivAt_eq_zero (hN.sub hlin)
    linarith
  ext h
  apply Complex.ext (hre h)
  have h1 := hre (Complex.I • h)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re] at h1
  simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h1
  linarith

/-- The duality map is a norming functional of every unit vector. -/
theorem dualityMap_norming (hp1 : 1 < p) (hpt : p ≠ ⊤) {x : WithLp p (Fin 2 → ℂ)}
    (hx : ‖x‖ = 1) : ‖dualityMap x‖ = 1 ∧ dualityMap x x = 1 := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector ℂ x (by rw [hx]; exact one_ne_zero)
  have hgx1 : g x = 1 := by rw [hgx, hx]; simp
  have := eq_dualityMap_of_norming hp1 hpt hx g hg.le hgx1
  subst this
  exact ⟨hg, hgx1⟩

/-- **Every unit vector of `ℓ_p^2`, `1 < p < ∞`, has exactly one norming functional**, namely
`y ↦ ∑ⱼ yⱼ x̄ⱼ |xⱼ|^{p-2}`. -/
theorem existsUnique_norming_functional (hp1 : 1 < p) (hpt : p ≠ ⊤) {x : WithLp p (Fin 2 → ℂ)}
    (hx : ‖x‖ = 1) :
    ∃! f : StrongDual ℂ (WithLp p (Fin 2 → ℂ)), ‖f‖ = 1 ∧ f x = 1 := by
  refine ⟨dualityMap x, dualityMap_norming hp1 hpt hx, fun f hf => ?_⟩
  exact eq_dualityMap_of_norming hp1 hpt hx f hf.1.le hf.2

/-- The `i`-th standard unit vector of `ℓ_p^2`. -/
def unitVec (i : Fin 2) : WithLp p (Fin 2 → ℂ) := WithLp.toLp p (Pi.single i 1)

omit [Fact (1 ≤ p)] in
lemma eq_unitVec_comb (x : WithLp p (Fin 2 → ℂ)) :
    x = x.ofLp 0 • (unitVec 0 : WithLp p (Fin 2 → ℂ)) + x.ofLp 1 • unitVec 1 := by
  ext i
  fin_cases i <;> simp [unitVec]

omit [Fact (1 ≤ p)] in
lemma apply_ofLp (T : WithLp p (Fin 2 → ℂ) →L[ℂ] WithLp p (Fin 2 → ℂ))
    (x : WithLp p (Fin 2 → ℂ)) (i : Fin 2) :
    (T x).ofLp i = (T (unitVec 0)).ofLp i * x.ofLp 0 + (T (unitVec 1)).ofLp i * x.ofLp 1 := by
  conv_lhs => rw [eq_unitVec_comb x]
  simp [mul_comm]

/-- **The Banach-space numerical range of `T ∈ L(ℓ_p^2)` is the spatial numerical range.**
Here `a, b, c, d` are the matrix entries of `T` in the standard basis. -/
theorem lumerNumericalRange_eq_spatialRange (hp1 : 1 < p) (hpt : p ≠ ⊤)
    (T : WithLp p (Fin 2 → ℂ) →L[ℂ] WithLp p (Fin 2 → ℂ)) :
    lumerNumericalRange (WithLp p (Fin 2 → ℂ)) T
      = spatialRange p.toReal ((T (unitVec 0)).ofLp 0) ((T (unitVec 1)).ofLp 0)
          ((T (unitVec 0)).ofLp 1) ((T (unitVec 1)).ofLp 1) := by
  have hpr := toReal_pos_of_one_lt hp1 hpt
  have hp0 : 0 < p.toReal := by linarith
  have hpair : ∀ x : WithLp p (Fin 2 → ℂ), dualityMap x (T x)
      = pairing2 p.toReal ((T (unitVec 0)).ofLp 0) ((T (unitVec 1)).ofLp 0)
          ((T (unitVec 0)).ofLp 1) ((T (unitVec 1)).ofLp 1) (x.ofLp 0) (x.ofLp 1) := by
    intro x
    rw [dualityMap_apply, apply_ofLp T x 0, apply_ofLp T x 1]
    simp only [pairing2, dualC]
    ring
  ext z
  constructor
  · rintro ⟨x, f, hx, hf, hfx, rfl⟩
    have := eq_dualityMap_of_norming hp1 hpt hx f hf.le hfx
    subst this
    exact ⟨x.ofLp 0, x.ofLp 1, (norm_withLp_two_eq_one_iff hp0 x).1 hx, hpair x⟩
  · rintro ⟨x₁, x₂, hx, rfl⟩
    set x : WithLp p (Fin 2 → ℂ) := WithLp.toLp p ![x₁, x₂]
    have hx1 : ‖x‖ = 1 := (norm_withLp_two_eq_one_iff hp0 x).2 (by simpa [x] using hx)
    obtain ⟨hJ, hJx⟩ := dualityMap_norming hp1 hpt hx1
    refine ⟨x, dualityMap x, hx1, hJ, hJx, ?_⟩
    rw [hpair x]
    simp [x]

/-- **Müller–Tomilov problem on `ℓ_p^2`, in standard Mathlib types.** Müller and Tomilov
(arXiv:2606.22693, §2.3, after Remark 2.9) write: "We do not know whether $W(T)$ is star-shaped for every
$T \in \mathcal L(\ell_p^2).$" For `1 < p < ∞` and every operator `T` on
`WithLp p (Fin 2 → ℂ)`, the numerical range
`W(T) = {f (T x) : ‖x‖ = 1, ‖f‖ = 1, f x = 1}` is star-convex with respect to one of its points. -/
theorem muller_tomilov_piLp2_lumer_starConvex (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (T : WithLp p (Fin 2 → ℂ) →L[ℂ] WithLp p (Fin 2 → ℂ)) :
    ∃ z₀ ∈ lumerNumericalRange (WithLp p (Fin 2 → ℂ)) T,
      StarConvex ℝ z₀ (lumerNumericalRange (WithLp p (Fin 2 → ℂ)) T) := by
  rw [lumerNumericalRange_eq_spatialRange hp1 hp_top]
  obtain ⟨z₀, h0, hstar⟩ := spatialRange_star_shaped (toReal_pos_of_one_lt hp1 hp_top)
    ((T (unitVec 0)).ofLp 0) ((T (unitVec 1)).ofLp 0) ((T (unitVec 0)).ofLp 1)
    ((T (unitVec 1)).ofLp 1)
  refine ⟨z₀, h0, fun z hz a b ha hb hab => ?_⟩
  have := hstar z hz b ⟨hb, by linarith⟩
  rw [show a = 1 - b by linarith]
  simpa [Complex.real_smul] using this

end Lumer

end LpShiftYoungEulerLagrange.LpSpatialNumericalRange

open Real Complex Set

namespace LpShiftYoungEulerLagrange.LpSpatialNumericalRange

section ChiralCycle

/-- The edge summand of the support functional of Remark 4.8 (arXiv:2606.22693) at
`(p, a₁, a₋₁, ψ) = (4, 1, 1/2, π/2)`: `f(u, v) = |u^{1/4} v^{3/4} - ½ v^{1/4} u^{3/4}|`. -/
noncomputable def chiralEdge (u v : ℝ) : ℝ :=
  |u ^ (1 / 4 : ℝ) * v ^ (3 / 4 : ℝ) - 1 / 2 * (v ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ))|

/-- `chiralEdge` is the modulus of the local term `supportTerm` of `tridiag_support_eq` with
`p = 4`, `a₁ = 1`, `a₋₁ = 1/2`, `ψ = π/2`. -/
theorem norm_supportTerm_eq_chiralEdge (u v : ℝ) :
    ‖supportTerm 4 (1 / 2) 1 (π / 2) u v‖ = chiralEdge u v := by
  have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hI1 : exp (-((π / 2 : ℝ) : ℂ) * I) = -I := by
    rw [neg_mul, Complex.exp_neg, ← Complex.cos_add_sin_I]
    push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
  have hI2 : exp (((π / 2 : ℝ) : ℂ) * I) = I := by
    rw [← Complex.cos_add_sin_I]; push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
  unfold supportTerm chiralEdge
  rw [show (1 / (4 : ℝ)) = 1 / 4 from rfl, h34]
  have e1 : exp (-((π / 2 : ℝ) * I)) = -I := by rw [← hI1]; push_cast; ring_nf
  have e2 : exp ((π / 2 : ℝ) * I) = I := hI2
  rw [e1, e2, map_div₀, map_one, map_ofNat]
  set X : ℝ := u ^ (1 / 4 : ℝ) * v ^ (3 / 4 : ℝ)
  set Y : ℝ := v ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ)
  have : -I * 1 * (X : ℂ) + I * (1 / 2) * (Y : ℂ) = -I * ((X - 1 / 2 * Y : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma rpow_three_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (4 : ℕ)) ^ (3 / 4 : ℝ) = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- **The two-periodic bound.** For `u, v ≥ 0` with `u + v = 1`,
`f(u, v) + f(v, u) ≤ 3√2/8`. -/
theorem two_periodic_unequal_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    chiralEdge u v + chiralEdge v u ≤ 3 * Real.sqrt 2 / 8 := by
  set x := u ^ (1 / 4 : ℝ) with hxdef
  set y := v ^ (1 / 4 : ℝ) with hydef
  have hx : 0 ≤ x := Real.rpow_nonneg hu _
  have hy : 0 ≤ y := Real.rpow_nonneg hv _
  have hux : u = x ^ 4 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have hvy : v = y ^ 4 := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
  have hu3 : u ^ (3 / 4 : ℝ) = x ^ 3 := by rw [hux, rpow_three_quarter_pow_four hx]
  have hv3 : v ^ (3 / 4 : ℝ) = y ^ 3 := by rw [hvy, rpow_three_quarter_pow_four hy]
  have h1 : x ^ 4 + y ^ 4 = 1 := by rw [← hux, ← hvy, huv]
  unfold chiralEdge
  rw [hu3, hv3, ← hxdef, ← hydef]
  set A := x * y ^ 3 - 1 / 2 * (y * x ^ 3)
  set B := y * x ^ 3 - 1 / 2 * (x * y ^ 3)
  set c := 3 * Real.sqrt 2 / 8
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = 9 / 32 := by
    simp only [c]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set P := x * y
  have hP0 : 0 ≤ P := mul_nonneg hx hy
  have hP2 : 2 * P ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have hsum : (A + B) ^ 2 ≤ c ^ 2 := by
    have : (A + B) ^ 2 = P ^ 2 * (1 + 2 * P ^ 2) / 4 := by
      simp only [A, B, P]; nlinarith [h1]
    rw [this, hc2]; nlinarith [sq_nonneg P]
  have hdiff : (A - B) ^ 2 ≤ c ^ 2 := by
    have : (A - B) ^ 2 = 9 / 4 * (P ^ 2 * (1 - 2 * P ^ 2)) := by
      simp only [A, B, P]; nlinarith [h1]
    rw [this, hc2]; nlinarith [sq_nonneg (P ^ 2 - 1 / 4)]
  have b1 := abs_le_of_sq_le_sq' hsum hc0
  have b2 := abs_le_of_sq_le_sq' hdiff hc0
  rcases abs_cases A with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases abs_cases B with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
    rw [ha, hb] <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- The edge value on fourth powers: `f(q⁴/K, r⁴/K) = |q r³ - ½ r q³| / K`. -/
theorem chiralEdge_fourth_powers {q r K : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hK : 0 < K) :
    chiralEdge (q ^ 4 / K) (r ^ 4 / K) = |q * r ^ 3 - 1 / 2 * (r * q ^ 3)| / K := by
  set s := K ^ (1 / 4 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hK _
  have hs4 : s ^ 4 = K := by
    simp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]
    norm_num
  have hq' : q ^ 4 / K = (q / s) ^ (4 : ℕ) := by rw [div_pow, hs4]
  have hr' : r ^ 4 / K = (r / s) ^ (4 : ℕ) := by rw [div_pow, hs4]
  unfold chiralEdge
  rw [hq', hr', rpow_quarter_pow_four (div_nonneg hq hs.le), rpow_quarter_pow_four (div_nonneg hr hs.le),
    rpow_three_quarter_pow_four (div_nonneg hq hs.le),
    rpow_three_quarter_pow_four (div_nonneg hr hs.le), ← hs4]
  rw [show q / s * (r / s) ^ 3 - 1 / 2 * (r / s * (q / s) ^ 3)
      = (q * r ^ 3 - 1 / 2 * (r * q ^ 3)) / s ^ 4 by field_simp]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 4)]

/-- The weights of the directed chiral `4`-cycle `(3, 4, 6, 8)`: `wᵢ = qᵢ⁴ / 5729`. -/
noncomputable def chiralWeights : Fin 4 → ℝ := ![3 ^ 4 / 5729, 4 ^ 4 / 5729, 6 ^ 4 / 5729, 8 ^ 4 / 5729]

theorem chiralWeights_sum : ∑ i, chiralWeights i = 1 := by
  simp [chiralWeights, Fin.sum_univ_four]; norm_num

/-- **The chiral `4`-cycle exceeds every two-periodic block.** The cycle sum
`∑ᵢ f(wᵢ, wᵢ₊₁)` of the weights `(3⁴, 4⁴, 6⁴, 8⁴)/5729` equals `210/337`, which exceeds the
two-periodic bound `3√2/8`. -/
theorem chiral_four_cycle_beats_two_periodic :
    ∑ i : Fin 4, chiralEdge (chiralWeights i) (chiralWeights (i + 1)) = 210 / 337 ∧
      3 * Real.sqrt 2 / 8 < 210 / 337 := by
  have K : (0 : ℝ) < 5729 := by norm_num
  have e := fun q r (hq : (0 : ℝ) ≤ q) (hr : (0 : ℝ) ≤ r) => chiralEdge_fourth_powers hq hr K
  refine ⟨?_, ?_⟩
  · have w0 : chiralWeights 0 = 3 ^ 4 / 5729 := rfl
    have w1 : chiralWeights 1 = 4 ^ 4 / 5729 := rfl
    have w2 : chiralWeights 2 = 6 ^ 4 / 5729 := rfl
    have w3 : chiralWeights 3 = 8 ^ 4 / 5729 := rfl
    rw [Fin.sum_univ_four, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl, w0, w1, w2, w3]
    rw [e 3 4 (by norm_num) (by norm_num), e 4 6 (by norm_num) (by norm_num),
      e 6 8 (by norm_num) (by norm_num), e 8 3 (by norm_num) (by norm_num)]
    norm_num [abs_of_pos, abs_of_neg]
  · have h : (3 * Real.sqrt 2 / 8) ^ 2 < (210 / 337 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h

/-- Eight-site weights repeating the chiral cycle twice: `(3⁴, 4⁴, 6⁴, 8⁴, 3⁴, 4⁴, 6⁴, 8⁴)/11458`. -/
noncomputable def chiralChain : ℕ → ℝ
  | 0 => 3 ^ 4 / 11458
  | 1 => 4 ^ 4 / 11458
  | 2 => 6 ^ 4 / 11458
  | 3 => 8 ^ 4 / 11458
  | 4 => 3 ^ 4 / 11458
  | 5 => 4 ^ 4 / 11458
  | 6 => 6 ^ 4 / 11458
  | 7 => 8 ^ 4 / 11458
  | _ => 0

theorem chiralChain_probFin : ProbFin 8 chiralChain := by
  refine ⟨fun n => ?_, fun n hn => ?_, ?_⟩
  · rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp [chiralChain] <;> positivity
  · rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals first | omega | rfl
  · simp [Finset.sum_range_succ, chiralChain]; norm_num

/-- **The support functional exceeds the two-periodic bound on an explicit eight-site chain.**
For `(p, a₁, a₋₁, ψ) = (4, 1, 1/2, π/2)` the variational functional of `tridiag_support_eq`
takes the value `3294/5729 > 3√2/8` on `chiralChain`. -/
theorem chiral_chain_exceeds_two_periodic :
    supportSum 4 (1 / 2) 1 (π / 2) 8 chiralChain = 3294 / 5729 ∧
      3 * Real.sqrt 2 / 8 < 3294 / 5729 := by
  have K : (0 : ℝ) < 11458 := by norm_num
  have e := fun q r (hq : (0 : ℝ) ≤ q) (hr : (0 : ℝ) ≤ r) => chiralEdge_fourth_powers hq hr K
  refine ⟨?_, ?_⟩
  · unfold supportSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      norm_supportTerm_eq_chiralEdge]
    have z8 : chiralChain 8 = 0 ^ 4 / 11458 := by simp [chiralChain]
    simp only [chiralChain] at z8 ⊢
    rw [show (0 : ℝ) = 0 ^ 4 / 11458 by norm_num]
    rw [e 3 4 (by norm_num) (by norm_num), e 4 6 (by norm_num) (by norm_num),
      e 6 8 (by norm_num) (by norm_num), e 8 3 (by norm_num) (by norm_num),
      e 8 0 (by norm_num) (by norm_num)]
    norm_num [abs_of_pos, abs_of_neg]
  · have h : (3 * Real.sqrt 2 / 8) ^ 2 < (3294 / 5729 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h

/-- Consequently, for every diagonal coefficient `a₀`, some unit vector of `ℓ_4` supported in
`{0, …, 7}` gives a rotated pairing `Re(e^{-iπ/2}(⟨T x, J x⟩ - a₀)) > 3√2/8` for
`T = ½ S_L + a₀ I + S_R`. -/
theorem exists_unit_pairing_exceeds_two_periodic (a0 : ℂ) :
    ∃ x, UnitFin 4 8 x ∧
      3 * Real.sqrt 2 / 8 < (exp (-((π / 2 : ℝ) * I)) * (tridiagPairing 4 (1 / 2) a0 1 8 x - a0)).re := by
  by_contra hcon
  push Not at hcon
  have h := (tridiag_support_eq (p := 4) (by norm_num) (1 / 2) a0 1 (π / 2) 8
    (3 * Real.sqrt 2 / 8)).1 hcon chiralChain chiralChain_probFin
  rw [chiral_chain_exceeds_two_periodic.1] at h
  linarith [chiral_chain_exceeds_two_periodic.2]


/-- At an interior stationary point of the two-periodic sum, `t = √(v/u)` is a root of
`t² - 4t + 1`; the two roots are `2 ± √3`. -/
theorem two_periodic_stationary_root (t : ℝ) (ht : t = 2 + Real.sqrt 3 ∨ t = 2 - Real.sqrt 3) :
    t ^ 2 - 4 * t + 1 = 0 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases ht with rfl | rfl <;> nlinarith [h]

/-- The corresponding stationary ratios `v/u = (2 ± √3)² = 7 ± 4√3`. -/
theorem two_periodic_stationary_ratio :
    (2 + Real.sqrt 3) ^ 2 = 7 + 4 * Real.sqrt 3 ∧ (2 - Real.sqrt 3) ^ 2 = 7 - 4 * Real.sqrt 3 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [h]

/-- The two stationary ratios are reciprocal: `(7 + 4√3)(7 - 4√3) = 1`. -/
theorem two_periodic_stationary_ratios_reciprocal :
    (7 + 4 * Real.sqrt 3) * (7 - 4 * Real.sqrt 3) = 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h]

end ChiralCycle

end LpShiftYoungEulerLagrange.LpSpatialNumericalRange
