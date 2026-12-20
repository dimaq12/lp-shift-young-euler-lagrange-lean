/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import LpShiftYoungEulerLagrange.LpSpatialNumericalRange
import LpShiftYoungEulerLagrange.YoungBoostedShift
import LpShiftYoungEulerLagrange.ShiftVonNeumann
import LpShiftYoungEulerLagrange.EulerLagrangeSubProduct

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The weighted-shift Crouzeix bound on `ℓ_p` and the Young interval

This module assembles the window inequality of `EulerLagrangeSubProduct`, the discrete-Parseval
and Sz.-Nagy–Foiaş von Neumann bound of `ShiftVonNeumann`, and the boosted Young inclusions of
`YoungBoostedShift` into the polynomial functional calculus bound on `ℓ_p^n` (`1 < p < ∞`,
`q = p/(p-1)`):

* **Item 1** (`opNormLe_of_opNormLe_two`): elementary `ℓ_p`/`ℓ_2` operator-norm comparison
  `‖B‖_{p→p} ≤ n^{|1/p - 1/2|} ‖B‖_{2→2}` without Riesz–Thorin interpolation.
* **Item 2** (`closedBall_subset_spatialRangeN`): path-based inclusion of the closed disc of radius
  `F p n w y` inside the spatial numerical range `W_p(S_w)`.
* **Item 3** (`isGreatest_norm_spatialRangeN`): identification of the spatial numerical radius of a
  nonnegative weighted shift with the maximum of `F p n w` on `Sphere p n`.
* **Item 4** (`shiftMat_eq_diag_conj`, `prefMax_sup_div_inf_le`): prefix-maximum diagonal
  similarity `S_w = D (r • S_w̃) D⁻¹` with contractive rescaled weights `0 < w̃ ≤ 1` and condition
  number at most `p^{1/p} q^{1/q}`.
* **Item 5** (`opNormLe_matPoly_shiftMat`, `opNormLe_matPoly_shiftMat_two`): the weighted-shift
  spatial Crouzeix bound `‖f(S_w)‖_{p→p} ≤ p^{1/p} q^{1/q} n^{|1/p - 1/2|} sup_{W_p(S_w)} |f|`.
* **Item 6** (`spatialRangeN_shiftMat_two_eq_closedBall`, `crouzeix_two_affine`): the `2 × 2`
  window `w 0 = p^{1/p} q^{1/q}`, its exact unit-disc numerical range, and affine sharpness.
* **Item 7** (`young_interval`, `young_interval_right_eq_two`): the algebraic interval
  `1 < m^{1/m} ≤ p^{1/p} q^{1/q} ≤ 2` (`m = min p q`).
-/

open Finset Real Complex
open scoped Matrix
open LpShiftYoungEulerLagrange.LpSpatialNumericalRange
open LpShiftYoungEulerLagrange.YoungBoostedShift
open LpShiftYoungEulerLagrange.ShiftVonNeumann
open LpShiftYoungEulerLagrange.EulerLagrangeSubProduct

namespace LpShiftYoungEulerLagrange.AsymptoticShiftInterval

/-! ## The `ℓ_p` norm of a finite vector and the `ℓ_p → ℓ_p` operator bound

The finite `ℓ_p` norm `lpNorm`, the operator-bound predicate `OpNormLe` and their elementary
API (`OpNormLe.mono`, `OpNormLe.mul`, `OpNormLe.add`, `OpNormLe.smul`, `opNormLe_one`,
`opNormLe_diagonal`, `lpNorm_smul`, `lpNorm_add_le`, …) are defined once, in the companion module
`LpShiftYoungEulerLagrange.ShiftVonNeumann`, which is opened above. -/

/-! ## Item 1: the `ℓ_p`/`ℓ_2` comparison of operator norms

Riesz–Thorin interpolation is **not** available in Mathlib and is **not needed**: the two
elementary comparisons `‖x‖_r ≤ ‖x‖_p` (for `p ≤ r`) and
`‖x‖_p ≤ (card ι)^{1/p-1/r} ‖x‖_r` give the bound `‖B‖_{p→p} ≤ n^{|1/p-1/2|} ‖B‖_{2→2}`
directly. -/

section Comparison

variable {ι : Type*} [Fintype ι]

lemma rpow_sub_one_mul_self' {t b : ℝ} (ht : 1 ≤ t) (hb : 0 ≤ b) : b ^ (t - 1) * b = b ^ t := by
  rcases hb.lt_or_eq with h | h
  · exact rpow_sub_one_mul_self h t
  · rw [← h, mul_zero, Real.zero_rpow (by linarith)]

/-- Superadditivity of `t`-th powers for `t ≥ 1`: `∑ b_j^t ≤ (∑ b_j)^t`. -/
lemma sum_rpow_le_rpow_sum (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) {t : ℝ} (ht : 1 ≤ t) :
    ∑ j, b j ^ t ≤ (∑ j, b j) ^ t := by
  have hT : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb j
  have key : ∀ j ∈ (Finset.univ : Finset ι), b j ^ t ≤ (∑ k, b k) ^ (t - 1) * b j := by
    intro j _
    have hle : b j ≤ ∑ k, b k := Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ j)
    calc b j ^ t = b j ^ (t - 1) * b j := (rpow_sub_one_mul_self' ht (hb j)).symm
      _ ≤ (∑ k, b k) ^ (t - 1) * b j :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hb j) hle (by linarith)) (hb j)
  calc ∑ j, b j ^ t ≤ ∑ j, (∑ k, b k) ^ (t - 1) * b j := Finset.sum_le_sum key
    _ = (∑ k, b k) ^ (t - 1) * ∑ j, b j := by rw [← Finset.mul_sum]
    _ = (∑ k, b k) ^ t := rpow_sub_one_mul_self' ht hT

/-- **Nesting of the `ℓ_p` norms**: `‖x‖_r ≤ ‖x‖_p` for `0 < p ≤ r`. -/
theorem lpNorm_le_lpNorm {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) (x : ι → ℂ) :
    lpNorm r x ≤ lpNorm p x := by
  have hr : 0 < r := lt_of_lt_of_le hp hpr
  have hp0 : p ≠ 0 := hp.ne'
  have hr0 : r ≠ 0 := hr.ne'
  have hsum : ∑ j, ‖x j‖ ^ r ≤ (∑ j, ‖x j‖ ^ p) ^ (r / p) := by
    have h := sum_rpow_le_rpow_sum (fun j => ‖x j‖ ^ p)
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _) ((one_le_div hp).2 hpr)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    have hexp : p * (r / p) = r := by field_simp
    rw [← Real.rpow_mul (norm_nonneg (x j)), hexp]
  simp only [lpNorm_def]
  have hfin : r / p * (1 / r) = 1 / p := by field_simp
  calc (∑ j, ‖x j‖ ^ r) ^ (1 / r) ≤ ((∑ j, ‖x j‖ ^ p) ^ (r / p)) ^ (1 / r) :=
        Real.rpow_le_rpow (sum_rpow_nonneg r x) hsum (by positivity)
    _ = (∑ j, ‖x j‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (sum_rpow_nonneg p x), hfin]

/-- **The reverse `ℓ_p` comparison**: `‖x‖_p ≤ (card ι)^{1/p - 1/r} ‖x‖_r` for `0 < p ≤ r`,
by the weighted Hölder inequality with constant weights. -/
theorem lpNorm_le_card_rpow_mul_lpNorm {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) (x : ι → ℂ) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / r) * lpNorm r x := by
  have hr : 0 < r := lt_of_lt_of_le hp hpr
  have hp0 : p ≠ 0 := hp.ne'
  have hr0 : r ≠ 0 := hr.ne'
  have hpow : ∀ j : ι, (‖x j‖ ^ p) ^ (r / p) = ‖x j‖ ^ r := fun j => by
    have hexp : p * (r / p) = r := by field_simp
    rw [← Real.rpow_mul (norm_nonneg (x j)), hexp]
  have hmain : (∑ j, ‖x j‖ ^ p)
      ≤ (Fintype.card ι : ℝ) ^ (1 - p / r) * (∑ j, ‖x j‖ ^ r) ^ (p / r) := by
    have hA := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.univ : Finset ι)
      ((one_le_div hp).2 hpr) (fun _ : ι => (1 : ℝ)) (fun j : ι => ‖x j‖ ^ p)
      (fun _ => zero_le_one) (fun j => Real.rpow_nonneg (norm_nonneg _) _)
    have e1 : ∑ j : ι, (1 : ℝ) * ‖x j‖ ^ p = ∑ j, ‖x j‖ ^ p :=
      Finset.sum_congr rfl fun j _ => one_mul _
    have e2 : ∑ _j : ι, (1 : ℝ) = (Fintype.card ι : ℝ) := by simp
    have e3 : ∑ j : ι, (1 : ℝ) * (‖x j‖ ^ p) ^ (r / p) = ∑ j, ‖x j‖ ^ r :=
      Finset.sum_congr rfl fun j _ => by rw [one_mul, hpow j]
    have e4 : (r / p)⁻¹ = p / r := inv_div _ _
    rw [e1, e2, e3, e4] at hA
    exact hA
  have hNn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have f1 : (1 - p / r) * (1 / p) = 1 / p - 1 / r := by field_simp
  have f2 : p / r * (1 / p) = 1 / r := by field_simp
  simp only [lpNorm_def]
  calc (∑ j, ‖x j‖ ^ p) ^ (1 / p)
      ≤ ((Fintype.card ι : ℝ) ^ (1 - p / r) * (∑ j, ‖x j‖ ^ r) ^ (p / r)) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_rpow_nonneg p x) hmain (by positivity)
    _ = (Fintype.card ι : ℝ) ^ (1 / p - 1 / r) * (∑ j, ‖x j‖ ^ r) ^ (1 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hNn _)
            (Real.rpow_nonneg (sum_rpow_nonneg r x) _),
          ← Real.rpow_mul hNn, ← Real.rpow_mul (sum_rpow_nonneg r x), f1, f2]

/-- **Item 1.  The `ℓ_p`/`ℓ_2` operator-norm comparison.**  For a matrix `B` over a finite index
type `ι` of cardinality `n`, an `ℓ_2 → ℓ_2` bound `c` yields the `ℓ_p → ℓ_p` bound
`n^{|1/p - 1/2|} · c` for every `1 < p`.  (Proved directly from the two elementary `ℓ_p`
comparisons; Riesz–Thorin is neither available nor needed.) -/
theorem opNormLe_of_opNormLe_two {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) {B : Matrix ι ι ℂ}
    (hB : OpNormLe 2 B c) :
    OpNormLe p B ((Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * c) := by
  have hp0 : (0 : ℝ) < p := by linarith
  intro x
  rcases le_total p 2 with h2 | h2
  · have hge : (0 : ℝ) ≤ 1 / p - 1 / 2 := by
      have := one_div_le_one_div_of_le hp0 h2
      linarith
    rw [abs_of_nonneg hge]
    calc lpNorm p (B *ᵥ x)
        ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * lpNorm 2 (B *ᵥ x) :=
          lpNorm_le_card_rpow_mul_lpNorm hp0 h2 (B *ᵥ x)
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * (c * lpNorm 2 x) :=
          mul_le_mul_of_nonneg_left (hB x) (by positivity)
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * (c * lpNorm p x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (lpNorm_le_lpNorm hp0 h2 x) hc) (by positivity)
      _ = (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * c * lpNorm p x := by ring
  · have hge : (0 : ℝ) ≤ 1 / 2 - 1 / p := by
      have := one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) h2
      linarith
    rw [abs_of_nonpos (by linarith), neg_sub]
    calc lpNorm p (B *ᵥ x) ≤ lpNorm 2 (B *ᵥ x) :=
          lpNorm_le_lpNorm (by norm_num) h2 (B *ᵥ x)
      _ ≤ c * lpNorm 2 x := hB x
      _ ≤ c * ((Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p) * lpNorm p x) :=
          mul_le_mul_of_nonneg_left (lpNorm_le_card_rpow_mul_lpNorm (by norm_num) h2 x) hc
      _ = (Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p) * c * lpNorm p x := by ring

end Comparison

/-! ## The truncated weighted shift as an `ℓ_p` contraction -/

section ShiftNorm

/-- The `ℓ_p → ℓ_p` norm of `shiftMat n w` is bounded by any bound on the *effective* weights
`w j`, `j + 1 < n` (the only ones that appear in the matrix). -/
theorem opNormLe_shiftMat {p : ℝ} (hp : 0 < p) (n : ℕ) (w : ℕ → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j, j + 1 < n → |w j| ≤ M) : OpNormLe p (shiftMat n w) M := by
  intro x
  have key : ∑ i, ‖((shiftMat n w) *ᵥ x) i‖ ^ p ≤ M ^ p * ∑ i, ‖x i‖ ^ p := by
    rw [← sum_ext0_rpow p n ((shiftMat n w) *ᵥ x), ← sum_ext0_rpow p n x]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ' (fun k => ‖ext0 (m + 1) ((shiftMat (m + 1) w) *ᵥ x) k‖ ^ p) m]
      have hzero : ‖ext0 (m + 1) ((shiftMat (m + 1) w) *ᵥ x) 0‖ ^ p = 0 := by
        rw [ext0_of_lt _ (by omega), shiftMat_mulVec_zero _ _ _ _ rfl, norm_zero,
          Real.zero_rpow hp.ne']
      rw [hzero, add_zero]
      have hterm : ∀ k ∈ Finset.range m,
          ‖ext0 (m + 1) ((shiftMat (m + 1) w) *ᵥ x) (k + 1)‖ ^ p
            ≤ M ^ p * ‖ext0 (m + 1) x k‖ ^ p := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [ext0_of_lt _ (by omega), shiftMat_mulVec_succ _ _ _ _ k rfl, norm_mul,
          Complex.norm_real, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hM k (by omega)) hp.le)
          (Real.rpow_nonneg (norm_nonneg _) _)
      calc ∑ k ∈ Finset.range m, ‖ext0 (m + 1) ((shiftMat (m + 1) w) *ᵥ x) (k + 1)‖ ^ p
          ≤ ∑ k ∈ Finset.range m, M ^ p * ‖ext0 (m + 1) x k‖ ^ p :=
            Finset.sum_le_sum hterm
        _ = M ^ p * ∑ k ∈ Finset.range m, ‖ext0 (m + 1) x k‖ ^ p := by rw [Finset.mul_sum]
        _ ≤ M ^ p * ∑ k ∈ Finset.range (m + 1), ‖ext0 (m + 1) x k‖ ^ p := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM0 _)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            intro i hi
            simp only [Finset.mem_range] at hi ⊢
            omega
  calc lpNorm p ((shiftMat n w) *ᵥ x) ≤ (M ^ p * ∑ i, ‖x i‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_rpow_nonneg p _) key (by positivity)
    _ = M * lpNorm p x := by
        rw [Real.mul_rpow (Real.rpow_nonneg hM0 _) (sum_rpow_nonneg p x),
          rpow_rpow_one_div hp hM0, lpNorm_def]

end ShiftNorm

/-! ## Item 3: the numerical radius is the nonnegative maximum

`|⟨S_w x, x^*⟩| ≤ ∑_j w_j |x_j| |x_{j+1}|^{p-1}` with equality for nonnegative `x`; so the
supremum of `|pairingN|` over the complex `ℓ_p` unit sphere equals `F p n w` at the nonnegative
maximiser. -/

section NumericalRadius

/-- `dualC` at a nonnegative real argument. -/
lemma dualC_ofReal {p : ℝ} (hp : 1 < p) {s : ℝ} (hs : 0 ≤ s) :
    dualC p ((s : ℝ) : ℂ) = ((s ^ (p - 1) : ℝ) : ℂ) := by
  rw [dualC, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    ← Complex.ofReal_mul, rpow_mul_self_sub_two hp hs]

/-- A nonnegative sequence supported in `[0, n)`, read as a complex vector on `Fin n`. -/
def embed (n : ℕ) (y : ℕ → ℝ) : Fin n → ℂ := fun i => ((y (i : ℕ) : ℝ) : ℂ)

lemma ext0_embed {n : ℕ} {y : ℕ → ℝ} (hy : ∀ k, n ≤ k → y k = 0) (k : ℕ) :
    ext0 n (embed n y) k = ((y k : ℝ) : ℂ) := by
  by_cases h : k < n
  · rw [ext0_of_lt _ h]; rfl
  · rw [ext0_of_le _ (Nat.not_lt.1 h), hy k (Nat.not_lt.1 h), Complex.ofReal_zero]

lemma norm_embed {n : ℕ} {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (i : Fin n) :
    ‖embed n y i‖ = y (i : ℕ) := by
  rw [embed, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy _)]

lemma sum_rpow_embed {p : ℝ} {n : ℕ} {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) :
    ∑ j, ‖embed n y j‖ ^ p = ∑ k ∈ Finset.range n, y k ^ p := by
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => y k ^ p) n]
  exact Finset.sum_congr rfl fun j _ => by rw [norm_embed hy j]

/-- `F` is nonnegative at nonnegative data. -/
lemma F_nonneg {p : ℝ} {m : ℕ} {w y : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (hy : ∀ k, 0 ≤ y k) :
    0 ≤ F p m w y :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (hw k) (hy k)) (Real.rpow_nonneg (hy _) _)

/-- The edge sum over `range n` equals the window functional `F` over `range (n-1)`: the top term
is annihilated by the truncation. -/
lemma sum_range_eq_F {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℝ) {g : ℕ → ℝ}
    (hg : ∀ k, n ≤ k → g k = 0) :
    ∑ j ∈ Finset.range n, w j * g j * g (j + 1) ^ (p - 1) = F p n w g := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [F]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [F, Nat.add_sub_cancel, Finset.sum_range_succ, hg (m + 1) le_rfl,
      Real.zero_rpow (by linarith), mul_zero, add_zero]

/-- The absolute edge sum equals `F` when the weights are nonnegative. -/
lemma edge_sum_eq_F {p : ℝ} (hp : 1 < p) (n : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (g : ℕ → ℝ) (hg : ∀ k, n ≤ k → g k = 0) :
    ∑ j ∈ Finset.range n, |w j| * g j * g (j + 1) ^ (p - 1) = F p n w g := by
  have habs : ∀ j : ℕ, |w j| = w j := fun j => abs_of_nonneg (hw j)
  simp only [habs]
  exact sum_range_eq_F hp n w hg

/-- **Item 3, the equality half.**  At a nonnegative vector the spatial pairing of the weighted
shift is exactly the (real) window functional `F`. -/
theorem pairingN_shiftMat_embed {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℝ) {y : ℕ → ℝ}
    (hy0 : ∀ k, 0 ≤ y k) (hyn : ∀ k, n ≤ k → y k = 0) :
    pairingN p (shiftMat n w) (embed n y) = ((F p n w y : ℝ) : ℂ) := by
  rw [pairingN_shiftMat]
  have hterm : ∀ j ∈ Finset.range n,
      ((w j : ℝ) : ℂ) * ext0 n (embed n y) j * dualC p (ext0 n (embed n y) (j + 1))
        = ((w j * y j * y (j + 1) ^ (p - 1) : ℝ) : ℂ) := by
    intro j _
    rw [ext0_embed hyn, ext0_embed hyn, dualC_ofReal hp (hy0 (j + 1))]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, sum_range_eq_F hp n w hyn]

/-- **Item 3.**  The numerical radius of `shiftMat n w` for nonnegative weights equals the
maximum of `F p n w` over the nonnegative `ℓ_p` sphere: the set of moduli of the spatial pairing
over the complex unit sphere has greatest element `F p n w y` at any maximiser `y`. -/
theorem isGreatest_norm_spatialRangeN {p : ℝ} (hp : 1 < p) {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) {y : ℕ → ℝ} (hy : y ∈ Sphere p n)
    (hmax : IsMaxOn (F p n w) (Sphere p n) y) :
    IsGreatest ((fun z : ℂ => ‖z‖) '' spatialRangeN p (shiftMat n w)) (F p n w y) := by
  obtain ⟨hy0, hyn, hy1⟩ := hy
  constructor
  · refine ⟨pairingN p (shiftMat n w) (embed n y), ⟨embed n y, ?_, rfl⟩, ?_⟩
    · rw [sum_rpow_embed hy0]; exact hy1
    · show ‖pairingN p (shiftMat n w) (embed n y)‖ = F p n w y
      rw [pairingN_shiftMat_embed hp n w hy0 hyn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (F_nonneg hw hy0)]
  · rintro t ⟨z, ⟨x, hx1, rfl⟩, rfl⟩
    have hmemSphere : (fun k => ‖ext0 n x k‖) ∈ Sphere p n := by
      refine ⟨fun k => norm_nonneg _, fun k hk => ?_, ?_⟩
      · show ‖ext0 n x k‖ = 0
        rw [ext0_of_le _ hk, norm_zero]
      · show ∑ i ∈ Finset.range n, ‖ext0 n x i‖ ^ p = 1
        rw [sum_ext0_rpow p n x]; exact hx1
    calc ‖pairingN p (shiftMat n w) x‖
        ≤ ∑ j ∈ Finset.range n, |w j| * ‖ext0 n x j‖ * ‖ext0 n x (j + 1)‖ ^ (p - 1) :=
          norm_pairingN_le_edge_sum hp n w x
      _ = F p n w (fun k => ‖ext0 n x k‖) :=
          edge_sum_eq_F hp n hw _ (fun k hk => by rw [ext0_of_le _ hk, norm_zero])
      _ ≤ F p n w y := isMaxOn_iff.mp hmax _ hmemSphere

end NumericalRadius

/-! ## Item 2: the closed disc of radius `r` sits inside the spatial numerical range

The three ingredients are: `0 ∈ W` (take `x = e₀`); invariance of `W` under conjugation by a
diagonal unimodular matrix (circular symmetry); and — in place of a connectedness argument —
an **explicit continuous path** on the nonnegative `ℓ_p` sphere from `e₀` to the maximiser,
along which the modulus sweeps `[0, r]` by the intermediate value theorem. -/

section Disc

/-- `0` belongs to the spatial numerical range of any truncated weighted shift. -/
theorem zero_mem_spatialRangeN_shiftMat {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n)
    (w : ℕ → ℝ) : (0 : ℂ) ∈ spatialRangeN p (shiftMat n w) := by
  refine ⟨e0 n hn, ?_, ?_⟩
  · have hco : ∀ i : Fin n, ‖e0 n hn i‖ ^ p = if (i : ℕ) = 0 then (1 : ℝ) else 0 := by
      intro i
      rw [e0_apply n hn i]
      split_ifs with h
      · simp
      · simp [Real.zero_rpow hp.ne']
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hco i),
      Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · norm_num
    · intro b _ hb
      have hb0 : ¬ ((b : ℕ) = 0) := fun h => hb (Fin.val_injective h)
      simp [hb0]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · rw [pairingN_shiftMat]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have hz : ext0 n (e0 n hn) (j + 1) = 0 := by rw [ext0_e0 n hn (j + 1)]; simp
    rw [hz, dualC_zero, mul_zero]

/-- `dualC` is equivariant under multiplication by a unimodular scalar. -/
lemma dualC_unit_mul {p : ℝ} {v c : ℂ} (hc : ‖c‖ = 1) :
    dualC p (c * v) = (starRingEnd ℂ) c * dualC p v := by
  rw [dualC, dualC, map_mul, norm_mul, hc, one_mul]
  ring

/-- **Circular symmetry of the spatial numerical range of a weighted shift.**  Conjugating by the
diagonal unimodular matrix `diag(1, ū, ū², …)` rotates the pairing by `u`. -/
theorem spatialRangeN_shiftMat_rotate {p : ℝ} (n : ℕ) (w : ℕ → ℝ) {u : ℂ} (hu : ‖u‖ = 1)
    {z : ℂ} (hz : z ∈ spatialRangeN p (shiftMat n w)) :
    u * z ∈ spatialRangeN p (shiftMat n w) := by
  obtain ⟨x, hx1, rfl⟩ := hz
  have hcu : ‖(starRingEnd ℂ) u‖ = 1 := by simpa using hu
  have hmul : (starRingEnd ℂ) u * u = 1 := by
    rw [mul_comm ((starRingEnd ℂ) u) u, Complex.mul_conj', hu]
    norm_num
  refine ⟨fun i => ((starRingEnd ℂ) u) ^ (i : ℕ) * x i, ?_, ?_⟩
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hx1
    rw [norm_mul, norm_pow, hcu, one_pow, one_mul]
  · have hext : ∀ k : ℕ, ext0 n (fun i : Fin n => ((starRingEnd ℂ) u) ^ (i : ℕ) * x i) k
        = ((starRingEnd ℂ) u) ^ k * ext0 n x k := by
      intro k
      by_cases h : k < n
      · rw [ext0_of_lt _ h, ext0_of_lt _ h]
      · rw [ext0_of_le _ (Nat.not_lt.1 h), ext0_of_le _ (Nat.not_lt.1 h), mul_zero]
    rw [pairingN_shiftMat, pairingN_shiftMat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconj : (starRingEnd ℂ) (((starRingEnd ℂ) u) ^ (j + 1)) = u ^ (j + 1) := by
      rw [map_pow, Complex.conj_conj]
    have hpow : ((starRingEnd ℂ) u) ^ j * u ^ (j + 1) = u := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, hmul, one_pow, one_mul]
    rw [hext, hext, dualC_unit_mul (by rw [norm_pow, hcu, one_pow]), hconj]
    refine Eq.symm ?_
    calc ((w j : ℝ) : ℂ) * (((starRingEnd ℂ) u) ^ j * ext0 n x j)
          * (u ^ (j + 1) * dualC p (ext0 n x (j + 1)))
        = (((starRingEnd ℂ) u) ^ j * u ^ (j + 1))
            * (((w j : ℝ) : ℂ) * ext0 n x j * dualC p (ext0 n x (j + 1))) := by ring
      _ = u * (((w j : ℝ) : ℂ) * ext0 n x j * dualC p (ext0 n x (j + 1))) := by rw [hpow]

/-- The explicit path on the nonnegative `ℓ_p` sphere from `e₀` (at `s = 0`) to `y` (at `s = 1`):
`pathVec p y s k = ((1-s)·[k = 0] + s·y_k^p)^{1/p}`. -/
noncomputable def pathVec (p : ℝ) (y : ℕ → ℝ) (s : ℝ) : ℕ → ℝ :=
  fun k => ((1 - s) * (if k = 0 then 1 else 0) + s * y k ^ p) ^ (1 / p)

lemma pathVec_base_nonneg {p : ℝ} {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (k : ℕ) :
    0 ≤ (1 - s) * (if k = 0 then (1 : ℝ) else 0) + s * y k ^ p := by
  have h1 : 0 ≤ (1 - s) * (if k = 0 then (1 : ℝ) else 0) := by
    refine mul_nonneg (by linarith) ?_
    split_ifs <;> norm_num
  have h2 : 0 ≤ s * y k ^ p := mul_nonneg hs0 (Real.rpow_nonneg (hy k) _)
  linarith

lemma pathVec_nonneg {p : ℝ} {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (k : ℕ) : 0 ≤ pathVec p y s k :=
  Real.rpow_nonneg (pathVec_base_nonneg hy hs0 hs1 k) _

lemma pathVec_rpow {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (k : ℕ) :
    pathVec p y s k ^ p = (1 - s) * (if k = 0 then (1 : ℝ) else 0) + s * y k ^ p := by
  rw [pathVec, rpow_rpow_inv' (by linarith : (0:ℝ) < p) (pathVec_base_nonneg hy hs0 hs1 k)]

lemma pathVec_zero {p : ℝ} (hp : 1 < p) (y : ℕ → ℝ) (k : ℕ) :
    pathVec p y 0 k = if k = 0 then (1 : ℝ) else 0 := by
  have hbase : (1 - (0 : ℝ)) * (if k = 0 then (1 : ℝ) else 0) + 0 * y k ^ p
      = (if k = 0 then (1 : ℝ) else 0) := by ring
  rw [pathVec, hbase]
  split_ifs with h
  · exact Real.one_rpow _
  · exact Real.zero_rpow (by positivity)

lemma pathVec_one {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (k : ℕ) :
    pathVec p y 1 k = y k := by
  have hbase : (1 - (1 : ℝ)) * (if k = 0 then (1 : ℝ) else 0) + 1 * y k ^ p = y k ^ p := by ring
  rw [pathVec, hbase, rpow_p_rpow_inv hp (hy k)]

lemma continuous_pathVec_coord {p : ℝ} (hp : 1 < p) (y : ℕ → ℝ) (k : ℕ) :
    Continuous fun s : ℝ => pathVec p y s k := by
  have h1 : Continuous fun s : ℝ =>
      (1 - s) * (if k = 0 then (1 : ℝ) else 0) + s * y k ^ p :=
    ((continuous_const.sub continuous_id').mul continuous_const).add
      (continuous_id'.mul continuous_const)
  exact (EulerLagrangeSubProduct.continuous_rpow_const
    (by positivity : (0:ℝ) ≤ 1 / p)).comp h1

lemma continuous_F_pathVec {p : ℝ} (hp : 1 < p) (n : ℕ) (w y : ℕ → ℝ) :
    Continuous fun s : ℝ => F p n w (pathVec p y s) := by
  show Continuous fun s : ℝ =>
    ∑ k ∈ Finset.range (n - 1), w k * pathVec p y s k * pathVec p y s (k + 1) ^ (p - 1)
  refine continuous_finsetSum _ fun k _ => ?_
  exact (continuous_const.mul (continuous_pathVec_coord hp y k)).mul
    ((EulerLagrangeSubProduct.continuous_rpow_const (by linarith : (0:ℝ) ≤ p - 1)).comp
      (continuous_pathVec_coord hp y (k + 1)))

lemma pathVec_mem_sphere {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 0 < n) {y : ℕ → ℝ}
    (hy : y ∈ Sphere p n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pathVec p y s ∈ Sphere p n := by
  obtain ⟨hy0, hyn, hy1⟩ := hy
  refine ⟨fun k => pathVec_nonneg hy0 hs0 hs1 k, fun k hk => ?_, ?_⟩
  · have hk0 : k ≠ 0 := by omega
    have hbase : (1 - s) * (if k = 0 then (1 : ℝ) else 0) + s * y k ^ p = 0 := by
      rw [hyn k hk, Real.zero_rpow (show p ≠ 0 by linarith)]
      split_ifs with h
      · exact absurd h hk0
      · ring
    rw [pathVec, hbase, Real.zero_rpow (show (1 : ℝ) / p ≠ 0 by positivity)]
  · rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.range n) => pathVec_rpow hp hy0 hs0 hs1 k),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy1]
    have hone : ∑ k ∈ Finset.range n, (if k = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · norm_num
      · intro b _ hb; simp [hb]
      · intro hb; exact absurd (Finset.mem_range.2 hn) hb
    rw [hone]
    ring

/-- **Item 2.**  For nonnegative weights the closed disc of radius `F p n w y` (`y` any point of
the nonnegative `ℓ_p` sphere — in particular the maximiser, where the radius is the numerical
radius by Item 3) is contained in the spatial numerical range of `shiftMat n w`.

No connectedness argument is needed: the explicit path `pathVec` joins `e₀` to `y` inside the
nonnegative sphere, the intermediate value theorem attains every modulus in `[0, F p n w y]`
along it, and `spatialRangeN_shiftMat_rotate` fills the disc by rotation. -/
theorem closedBall_subset_spatialRangeN {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 0 < n) {w : ℕ → ℝ}
    {y : ℕ → ℝ} (hy : y ∈ Sphere p n) :
    Metric.closedBall (0 : ℂ) (F p n w y) ⊆ spatialRangeN p (shiftMat n w) := by
  intro ζ hζ
  have hzeta : ‖ζ‖ ≤ F p n w y := by simpa using hζ
  have hcont : ContinuousOn (fun s : ℝ => F p n w (pathVec p y s)) (Set.Icc 0 1) :=
    (continuous_F_pathVec hp n w y).continuousOn
  have h0 : F p n w (pathVec p y 0) = 0 := by
    rw [F]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hv : pathVec p y 0 (k + 1) = 0 := by
      simpa using pathVec_zero hp y (k + 1)
    rw [hv, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero]
  have h1 : F p n w (pathVec p y 1) = F p n w y := by
    rw [F, F]
    exact Finset.sum_congr rfl fun k _ => by
      rw [pathVec_one hp hy.1 k, pathVec_one hp hy.1 (k + 1)]
  obtain ⟨s, hs, hsval⟩ :
      ‖ζ‖ ∈ (fun s : ℝ => F p n w (pathVec p y s)) '' Set.Icc 0 1 := by
    have hiv := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcont
    rw [h0, h1] at hiv
    exact hiv ⟨norm_nonneg _, hzeta⟩
  have hsval' : F p n w (pathVec p y s) = ‖ζ‖ := hsval
  have hmem : ((‖ζ‖ : ℝ) : ℂ) ∈ spatialRangeN p (shiftMat n w) := by
    have hps := pathVec_mem_sphere hp hn hy hs.1 hs.2
    refine ⟨embed n (pathVec p y s), ?_, ?_⟩
    · rw [sum_rpow_embed hps.1]; exact hps.2.2
    · rw [pairingN_shiftMat_embed hp n w hps.1 hps.2.1, hsval']
  have hrot := spatialRangeN_shiftMat_rotate n w (norm_phase ζ) hmem
  have hfix : phase ζ * ((‖ζ‖ : ℝ) : ℂ) = ζ := by rw [mul_comm]; exact norm_mul_phase ζ
  rwa [hfix] at hrot

end Disc

/-! ## Item 4: the prefix-maximum diagonal similarity

Let `r > 0` be the Lagrange multiplier of the Euler–Lagrange system — equivalently, by Item 3,
the numerical radius of `S_w` — and set

`L j = max_{0 ≤ i ≤ j} ∏_{l=i}^{j-1} (w l / r)`,  the empty product (at `i = j`) being `1`.

Then `1 ≤ L j` and, by `subProduct_le`, `L j ≤ p^{1/p} q^{1/q}` for `j ≤ m - 1`; moreover
`(w j / r) · L j ≤ L (j+1)` by construction.  Hence the conjugated weights
`w̃ j = (w j / r) · L j / L (j+1)` lie in `(0, 1]` and

`S_w = D · (r • S_w̃) · D⁻¹`,  `D = diag (L 0, …, L (n-1))`,

whose `ℓ_p` condition number is `max_j L j / min_j L j ≤ p^{1/p} q^{1/q}`: the minimum is at
least the empty product `1`, so the whole condition number is carried by the upper bound. -/

section PrefixMax

variable {p : ℝ} {m : ℕ} {w x : ℕ → ℝ} {r : ℝ}

/-- `1 ≤ p^{1/p} · q^{1/q}` for every `p > 1`. -/
lemma one_le_rpow_mul_rpow_conj (hp : 1 < p) : 1 ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) := by
  have h1 : (1 : ℝ) ≤ p ^ (1 / p) := Real.one_le_rpow hp.le (one_div_p_nonneg hp)
  have h2 : (1 : ℝ) ≤ qOf p ^ (1 / qOf p) :=
    Real.one_le_rpow (one_lt_qOf hp).le (one_div_qOf_nonneg hp)
  nlinarith

/-- The window sub-product `∏_{l=i}^{j-1} (w l / r)`; empty, hence `1`, when `j ≤ i`. -/
noncomputable def subProd (w : ℕ → ℝ) (r : ℝ) (i j : ℕ) : ℝ := ∏ l ∈ Finset.Ico i j, w l / r

lemma subProd_self (w : ℕ → ℝ) (r : ℝ) (j : ℕ) : subProd w r j j = 1 := by
  rw [subProd, Finset.Ico_self, Finset.prod_empty]

lemma subProd_succ_right (w : ℕ → ℝ) (r : ℝ) {i j : ℕ} (hij : i ≤ j) :
    subProd w r i (j + 1) = w j / r * subProd w r i j := by
  rw [subProd, subProd, Finset.prod_Ico_succ_top hij, mul_comm]

/-- The prefix maximum `L j = max_{0 ≤ i ≤ j} ∏_{l=i}^{j-1} (w l / r)`. -/
noncomputable def prefMax (w : ℕ → ℝ) (r : ℝ) (j : ℕ) : ℝ :=
  (Finset.range (j + 1)).sup' ⟨j, Finset.self_mem_range_succ j⟩ fun i => subProd w r i j

lemma prefMax_def (w : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    prefMax w r j
      = (Finset.range (j + 1)).sup' ⟨j, Finset.self_mem_range_succ j⟩
          (fun i => subProd w r i j) := rfl

/-- **Item 4, the lower bound** `1 ≤ L j`: the empty product sits in the family. -/
theorem one_le_prefMax (w : ℕ → ℝ) (r : ℝ) (j : ℕ) : 1 ≤ prefMax w r j := by
  rw [prefMax_def]
  refine Finset.le_sup'_of_le _ (Finset.self_mem_range_succ j) ?_
  rw [subProd_self]

lemma prefMax_pos (w : ℕ → ℝ) (r : ℝ) (j : ℕ) : 0 < prefMax w r j :=
  lt_of_lt_of_le zero_lt_one (one_le_prefMax w r j)

lemma prefMax_ne_zero (w : ℕ → ℝ) (r : ℝ) (j : ℕ) : prefMax w r j ≠ 0 :=
  (prefMax_pos w r j).ne'

/-- **Item 4, the upper bound** `L j ≤ p^{1/p} q^{1/q}`, straight from `subProduct_le`. -/
theorem prefMax_le (hs : Stationary p m w x r) {j : ℕ} (hjm : j ≤ m - 1) :
    prefMax w r j ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) := by
  rw [prefMax_def]
  refine Finset.sup'_le _ _ fun i hi => ?_
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with h | h
  · subst h
    rw [subProd_self]
    exact one_le_rpow_mul_rpow_conj hs.one_lt_p
  · exact subProduct_le hs h hjm

/-- **Item 4, the recursion** `(w j / r) · L j ≤ L (j+1)`. -/
theorem mul_prefMax_le_prefMax_succ (w : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    w j / r * prefMax w r j ≤ prefMax w r (j + 1) := by
  obtain ⟨i, hi, hval⟩ := Finset.exists_mem_eq_sup'
    (⟨j, Finset.self_mem_range_succ j⟩ : (Finset.range (j + 1)).Nonempty)
    (fun i => subProd w r i j)
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hL : prefMax w r j = subProd w r i j := hval
  rw [hL, ← subProd_succ_right w r hij, prefMax_def]
  refine Finset.le_sup'_of_le _ (show i ∈ Finset.range (j + 1 + 1) by
    simp only [Finset.mem_range]; omega) le_rfl

/-- The conjugated weights `w̃ j = (w j / r) · L j / L (j+1)`. -/
noncomputable def wTilde (w : ℕ → ℝ) (r : ℝ) : ℕ → ℝ :=
  fun j => w j / r * (prefMax w r j / prefMax w r (j + 1))

/-- **Item 4.**  The conjugated weights are positive. -/
theorem wTilde_pos {w : ℕ → ℝ} {r : ℝ} (hr : 0 < r) {j : ℕ} (hwj : 0 < w j) :
    0 < wTilde w r j :=
  mul_pos (div_pos hwj hr) (div_pos (prefMax_pos w r j) (prefMax_pos w r (j + 1)))

/-- **Item 4.**  The conjugated weights are at most `1`: this is exactly the recursion. -/
theorem wTilde_le_one (w : ℕ → ℝ) (r : ℝ) (j : ℕ) : wTilde w r j ≤ 1 := by
  rw [wTilde, ← mul_div_assoc]
  exact (div_le_one (prefMax_pos w r (j + 1))).2 (mul_prefMax_le_prefMax_succ w r j)

/-- The similarity `D = diag (L 0, …, L (n-1))`. -/
noncomputable def prefDiag (w : ℕ → ℝ) (r : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => ((prefMax w r (i : ℕ) : ℝ) : ℂ)

/-- Its inverse `D⁻¹ = diag (1 / L 0, …, 1 / L (n-1))`. -/
noncomputable def prefDiagInv (w : ℕ → ℝ) (r : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => (((prefMax w r (i : ℕ))⁻¹ : ℝ) : ℂ)

lemma prefDiag_mul_prefDiagInv (w : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    prefDiag w r n * prefDiagInv w r n = 1 := by
  rw [prefDiag, prefDiagInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (prefMax_ne_zero w r (i : ℕ)), Complex.ofReal_one]

lemma prefDiagInv_mul_prefDiag (w : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    prefDiagInv w r n * prefDiag w r n = 1 := by
  rw [prefDiag, prefDiagInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (prefMax_ne_zero w r (i : ℕ)), Complex.ofReal_one]

/-- **Item 4, the similarity.**  `S_w = D · (r • S_w̃) · D⁻¹`. -/
theorem shiftMat_eq_diag_conj (n : ℕ) (w : ℕ → ℝ) {r : ℝ} (hr : 0 < r) :
    shiftMat n w
      = prefDiag w r n * ((r : ℂ) • shiftMat n (wTilde w r)) * prefDiagInv w r n := by
  ext i j
  simp only [prefDiag, prefDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, shiftMat_apply, smul_eq_mul]
  split_ifs with h
  · have key : prefMax w r (i : ℕ) * (r * wTilde w r (j : ℕ)) * (prefMax w r (j : ℕ))⁻¹
        = w (j : ℕ) := by
      rw [← h, wTilde]
      have h1 := prefMax_ne_zero w r ((j : ℕ) + 1)
      have h2 := prefMax_ne_zero w r (j : ℕ)
      have h3 := hr.ne'
      field_simp
    rw [← key]
    push_cast
    ring
  · ring

/-- **Item 4, the condition number.**  `max_j L j / min_j L j ≤ p^{1/p} q^{1/q}` over any window
`[0, n)` with `n ≤ m`: the denominator is at least `1`, so the bound is `prefMax_le`. -/
theorem prefMax_sup_div_inf_le (hs : Stationary p m w x r) {n : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    ((Finset.range n).sup' (Finset.nonempty_range_iff.2 hn.ne') (prefMax w r))
        / ((Finset.range n).inf' (Finset.nonempty_range_iff.2 hn.ne') (prefMax w r))
      ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) := by
  have hinf : (1 : ℝ) ≤ (Finset.range n).inf' (Finset.nonempty_range_iff.2 hn.ne') (prefMax w r) :=
    Finset.le_inf' _ _ fun b _ => one_le_prefMax w r b
  have hsup : (Finset.range n).sup' (Finset.nonempty_range_iff.2 hn.ne') (prefMax w r)
      ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) :=
    Finset.sup'_le _ _ fun b hb => prefMax_le hs (by
      have := Finset.mem_range.mp hb; omega)
  have hK : (0 : ℝ) ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) :=
    le_trans zero_le_one (one_le_rpow_mul_rpow_conj hs.one_lt_p)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end PrefixMax

/-! ## Polynomial evaluation at a matrix

Mathlib has no von Neumann inequality.  The single-operator bound used below is proved from
scratch in the companion module `LpShiftYoungEulerLagrange.ShiftVonNeumann`, for the truncated
weighted shift only — which is all this development needs — by discrete Parseval together with
the Sz.-Nagy–Foiaş `C_{·0}` model.  All that is left here is the notation `matPoly` for the
evaluation of a polynomial at a matrix, and the observation that only the weights `w j` with
`j + 1 < n` occur in `shiftMat n w`. -/

/-- Only the weights `w j` with `j + 1 < n` enter `shiftMat n w`:  the entry `(i, j)` is nonzero
only when `j + 1 = i`, and then `j + 1 < n` because `i : Fin n`. -/
lemma shiftMat_congr (n : ℕ) {w w' : ℕ → ℝ} (h : ∀ j, j + 1 < n → w j = w' j) :
    shiftMat n w = shiftMat n w' := by
  ext i j
  simp only [shiftMat_apply]
  rcases Nat.lt_or_ge ((j : ℕ) + 1) n with hj | hj
  · rw [h _ hj]
  · have hji : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by
      intro e
      have hi : (i : ℕ) < n := i.isLt
      omega
    simp [hji]

section Euclid

variable {n : ℕ}

/-- Evaluation of the polynomial `∑_{k < d} c_k X^k` at a matrix. -/
noncomputable def matPoly (c : ℕ → ℂ) (d : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := ∑ k ∈ Finset.range d, c k • B ^ k

end Euclid

/-! ## Item 5: the weighted-shift Crouzeix bound

The assembly.  With `r` the numerical radius (Item 3) and `w̃` the conjugated weights (Item 4):

* `0 < w̃ j ≤ 1`, so von Neumann for the truncated weighted shift
  (`opNormLe_two_poly_smul_shiftMat_of_le_one` of `ShiftVonNeumann`) gives
  `‖f(r • S_w̃)‖_{2→2} ≤ sup_{|z| ≤ r} |f|`;
* `opNormLe_of_opNormLe_two` converts this to `ℓ_p` at the cost `n^{|1/p - 1/2|}` (Item 1);
* conjugating back by `D` costs the condition number `p^{1/p} q^{1/q}` (Item 4);
* `closedBall_subset_spatialRangeN` (Item 2) replaces `sup_{|z| ≤ r} |f|` by the supremum of
  `|f|` over the spatial numerical range.

The resulting constant `p^{1/p} q^{1/q} · n^{|1/p - 1/2|}` — and in particular the dimension-free
factor `p^{1/p} q^{1/q} ≤ 2` — replaces the constant `e ≈ 2.71828` of the prior literature. -/

section Crouzeix

/-- Conjugation commutes with polynomial evaluation. -/
lemma matPoly_conj {n : ℕ} (c : ℕ → ℂ) (d : ℕ) {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (M : Matrix (Fin n) (Fin n) ℂ) :
    matPoly c d (P * M * Q) = P * matPoly c d M * Q := by
  have hpow : ∀ k : ℕ, (P * M * Q) ^ k = P * M ^ k * Q := by
    intro k
    induction k with
    | zero => simp [hPQ]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc P * M ^ k * Q * (P * M * Q) = P * M ^ k * (Q * P) * M * Q := by
            simp only [mul_assoc]
        _ = P * (M ^ k * M) * Q := by
            rw [hQP]
            simp only [mul_assoc, mul_one]
  rw [matPoly, matPoly, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpow k, Matrix.mul_smul, Matrix.smul_mul]

/-- **Item 5.  The weighted-shift Crouzeix bound on `ℓ_p`.**  For every `n ≥ 2`, every `1 < p`,
all strictly positive weights `w`, every maximiser `y` of the window functional `F p n w` on the
nonnegative `ℓ_p` sphere and every polynomial `f = ∑_{k<d} c_k X^k`,

`‖f(S_w)‖_{p→p} ≤ p^{1/p} · q^{1/q} · n^{|1/p - 1/2|} · sup_{z ∈ W_p(S_w)} |f(z)|`,

where `W_p(S_w) = spatialRangeN p (shiftMat n w)` is the spatial numerical range.  The hypothesis
`hS` is the supremum of `|f|` over `W_p(S_w)`, supplied as an upper bound. -/
theorem opNormLe_matPoly_shiftMat {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) {w : ℕ → ℝ}
    (hw : ∀ k, k + 1 < n → 0 < w k) {y : ℕ → ℝ} (hy : y ∈ Sphere p n)
    (hmax : IsMaxOn (F p n w) (Sphere p n) y) (d : ℕ) (c : ℕ → ℂ) {Sup : ℝ}
    (hS : ∀ z ∈ spatialRangeN p (shiftMat n w), ‖∑ k ∈ Finset.range d, c k * z ^ k‖ ≤ Sup) :
    OpNormLe p (matPoly c d (shiftMat n w))
      (p ^ (1 / p) * qOf p ^ (1 / qOf p) * (n : ℝ) ^ |1 / p - 1 / 2| * Sup) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hst : Stationary p n w y (F p n w y) :=
    stationary_of_maximiser hp hn hw hy hmax (maximiser_coord_pos hp hn hw hy hmax)
  set r : ℝ := F p n w y with hrdef
  have hr0 : 0 < r := hst.r_pos
  have hK0 : (0 : ℝ) ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) :=
    le_trans zero_le_one (one_le_rpow_mul_rpow_conj hp)
  have hSup0 : (0 : ℝ) ≤ Sup :=
    le_trans (norm_nonneg _) (hS 0 (zero_mem_spatialRangeN_shiftMat hp0 (by omega) w))
  -- Item 2: the sup over the numerical range dominates the sup over the disc of radius `r`.
  have hball : ∀ z : ℂ, ‖z‖ ≤ r → ‖∑ k ∈ Finset.range d, c k * z ^ k‖ ≤ Sup := fun z hz =>
    hS z (closedBall_subset_spatialRangeN (w := w) hp (by omega) hy (by simpa using hz))
  -- Item 4: the conjugated weights lie in `(0, 1]` at every index that `shiftMat n` sees.  The
  -- hypothesis `hw` constrains `w k` only for `k + 1 < n`, so `wTilde w r` is first replaced by
  -- the sequence that agrees with it there and is `1` elsewhere; by `shiftMat_congr` this does
  -- not change the matrix, and it is now in `(0, 1]` at *every* index, as the von Neumann bound
  -- of `ShiftVonNeumann` requires.
  obtain ⟨wTr, hTr0, hTr1, hTrmat⟩ :
      ∃ wTr : ℕ → ℝ, (∀ j, 0 < wTr j) ∧ (∀ j, wTr j ≤ 1) ∧
        shiftMat n (wTilde w r) = shiftMat n wTr := by
    refine ⟨fun j => if j + 1 < n then wTilde w r j else 1, fun j => ?_, fun j => ?_, ?_⟩
    · by_cases hj : j + 1 < n
      · simpa [hj] using wTilde_pos hr0 (hw j hj)
      · simp [hj]
    · by_cases hj : j + 1 < n
      · simpa [hj] using wTilde_le_one w r j
      · simp [hj]
    · exact shiftMat_congr n fun j hj => by simp [hj]
  -- von Neumann at radius `r`, then the `ℓ_p`/`ℓ_2` comparison of Item 1.
  have h2 : OpNormLe 2 (matPoly c d ((r : ℂ) • shiftMat n (wTilde w r))) Sup := by
    rw [matPoly, hTrmat]
    exact opNormLe_two_poly_smul_shiftMat_of_le_one n d wTr hTr0 hTr1 c hr0.le hball
  have hpp : OpNormLe p (matPoly c d ((r : ℂ) • shiftMat n (wTilde w r)))
      ((n : ℝ) ^ |1 / p - 1 / 2| * Sup) := by
    have h := opNormLe_of_opNormLe_two hp hSup0 h2
    rwa [Fintype.card_fin] at h
  -- Item 4: the diagonal conjugation, of condition number at most `p^{1/p} q^{1/q}`.
  have hD : OpNormLe p (prefDiag w r n) (p ^ (1 / p) * qOf p ^ (1 / qOf p)) := by
    refine opNormLe_diagonal hp0 _ hK0 fun j => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (prefMax_pos w r (j : ℕ))]
    exact prefMax_le hst (by have := j.isLt; omega)
  have hDi : OpNormLe p (prefDiagInv w r n) 1 := by
    refine opNormLe_diagonal hp0 _ zero_le_one fun j => ?_
    have hLpos := prefMax_pos w r (j : ℕ)
    have hL := one_le_prefMax w r (j : ℕ)
    have hinv : (prefMax w r (j : ℕ))⁻¹ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hL (le_of_lt (inv_pos.2 hLpos))
      rwa [mul_one, inv_mul_cancel₀ hLpos.ne'] at h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hLpos)]
    exact hinv
  have hconj : matPoly c d (shiftMat n w)
      = prefDiag w r n * matPoly c d ((r : ℂ) • shiftMat n (wTilde w r))
          * prefDiagInv w r n := by
    conv_lhs => rw [shiftMat_eq_diag_conj n w hr0]
    exact matPoly_conj c d (prefDiag_mul_prefDiagInv w r n) (prefDiagInv_mul_prefDiag w r n) _
  rw [hconj]
  refine (OpNormLe.mul (OpNormLe.mul hD hpp hK0) hDi
    (mul_nonneg hK0 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hSup0))).mono ?_
  exact le_of_eq (by ring)

/-- **Item 5, with the universal constant `2`.**  Since `p^{1/p} q^{1/q} ≤ 2` for every `p > 1`
(`rpow_self_mul_rpow_conj_le_two`), the same bound holds with `2` in place of
`p^{1/p} q^{1/q}`. -/
theorem opNormLe_matPoly_shiftMat_two {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) {w : ℕ → ℝ}
    (hw : ∀ k, k + 1 < n → 0 < w k) {y : ℕ → ℝ} (hy : y ∈ Sphere p n)
    (hmax : IsMaxOn (F p n w) (Sphere p n) y) (d : ℕ) (c : ℕ → ℂ) {Sup : ℝ}
    (hS : ∀ z ∈ spatialRangeN p (shiftMat n w), ‖∑ k ∈ Finset.range d, c k * z ^ k‖ ≤ Sup) :
    OpNormLe p (matPoly c d (shiftMat n w)) (2 * (n : ℝ) ^ |1 / p - 1 / 2| * Sup) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hSup0 : (0 : ℝ) ≤ Sup :=
    le_trans (norm_nonneg _) (hS 0 (zero_mem_spatialRangeN_shiftMat hp0 (by omega) w))
  refine (opNormLe_matPoly_shiftMat hp hn hw hy hmax d c hS).mono ?_
  have hcard : (0 : ℝ) ≤ (n : ℝ) ^ |1 / p - 1 / 2| := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hK := rpow_self_mul_rpow_conj_le_two hp
  have hstep : p ^ (1 / p) * qOf p ^ (1 / qOf p) * (n : ℝ) ^ |1 / p - 1 / 2|
      ≤ 2 * (n : ℝ) ^ |1 / p - 1 / 2| := mul_le_mul_of_nonneg_right hK hcard
  exact mul_le_mul_of_nonneg_right hstep hSup0

end Crouzeix

/-! ## Item 6: the `2 × 2` window

For `n = 2` and the single weight `w 0 = p^{1/p} q^{1/q}` the spatial numerical range is
*exactly* the closed unit disc (`subProduct_bound_sharp` gives the maximum value `1` of `F`, and
Items 2–3 turn that into both inclusions), while `‖S_w e_0‖_p = w 0` against `‖e_0‖_p = 1`.  So
the Crouzeix ratio of `S_w` is **at least** `p^{1/p} q^{1/q}`, attained already at `f(z) = z`:
`le_of_crouzeix_bound_two` says that no constant below `p^{1/p} q^{1/q}` can work.

Note that Item 5's own bound reads `p^{1/p} q^{1/q} · 2^{|1/p-1/2|}` at `n = 2`, which is
strictly larger; the lower bound here is therefore a separate argument, not a corollary.

**Affine vs. general polynomials on the `2 × 2` window.**

1. Since `S_w` is nilpotent of order two, `f(S_w) = f(0) • I + f'(0) • S_w` and
   `‖f(S_w)‖_{p→p} ≤ |f(0)| + |f'(0)| · w 0 ≤ w 0 · (|f(0)| + |f'(0)|)` whenever `w 0 ≥ 1`.
   For *affine* polynomials `f(z) = a₀ + a₁ z`, aligning the two phases on the unit circle gives
   `|a₀| + |a₁| ≤ sup_{|z| ≤ 1} |f(z)|`, yielding the matching upper bound
   `opNormLe_affine_shiftMat_two`.  For polynomials of degree at least two, however,
   `|f(0)| + |f'(0)|` can exceed `sup_{|z| ≤ 1} |f|`: Schwarz–Pick gives
   `|f'(0)| ≤ 1 - |f(0)|^2` for `sup_{|z| ≤ 1} |f| ≤ 1`, allowing `|f(0)| + |f'(0)|` to reach `5/4`.
2. Consequently, over *all* polynomials the Crouzeix ratio of `S_{(w_0)}` with
   `w 0 = p^{1/p} q^{1/q}` strictly exceeds `p^{1/p} q^{1/q}` when `p` is close to `1`: taking
   degree-`N` Taylor truncations of the Blaschke factor `(z + 1/2)/(1 + z/2)` (whose supremum
   on the closed unit disc tends to `1`), one has `f(0) = 1/2` and `f'(0) = 3/4`, so
   `‖f(S_w)‖_{p→p} ≥ ((1/2)^p + (3 w_0 / 4)^p)^{1/p}`, which tends to `5/4 > 1` as `p → 1⁺`
   (where `w 0 = p^{1/p} q^{1/q} → 1`).  We therefore prove the general-polynomial lower bound
   `p^{1/p} q^{1/q}` together with the matching upper bound for affine polynomials.

Note also that `‖a₀ I + a₁ w_0 E‖_{p→p} ≤ |a₀| + |a₁| w_0` is *strict*
whenever `a₀ a₁ ≠ 0` (at `p = 2`, `a₀ = a₁ = 1`, `w_0 = 2` the norm is `1 + √2`, not `3`). -/

section TwoByTwo

/-- The `ℓ_p` mass of the first basis vector. -/
lemma sum_rpow_e0 {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    ∑ j, ‖e0 n hn j‖ ^ p = 1 := by
  have hco : ∀ i : Fin n, ‖e0 n hn i‖ ^ p = if (i : ℕ) = 0 then (1 : ℝ) else 0 := by
    intro i
    rw [e0_apply n hn i]
    split_ifs with h
    · simp
    · simp [Real.zero_rpow hp.ne']
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hco i),
    Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · norm_num
  · intro b _ hb
    have hb0 : ¬ ((b : ℕ) = 0) := fun h => hb (Fin.val_injective h)
    simp [hb0]
  · intro hb; exact absurd (Finset.mem_univ _) hb

lemma lpNorm_e0 {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) : lpNorm p (e0 n hn) = 1 :=
  lpNorm_eq_one_of_sum (sum_rpow_e0 hp hn)

/-- `‖S_w e_0‖_p = |w 0|`: the first column of a truncated weighted shift. -/
lemma lpNorm_shiftMat_mulVec_e0 {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) (h2 : 2 ≤ n)
    (w : ℕ → ℝ) : lpNorm p (shiftMat n w *ᵥ e0 n hn) = |w 0| := by
  have hsum : ∑ i, ‖(shiftMat n w *ᵥ e0 n hn) i‖ ^ p = |w 0| ^ p := by
    rw [Finset.sum_eq_single (⟨1, h2⟩ : Fin n)]
    · rw [shiftMat_mulVec_succ n w _ (⟨1, h2⟩ : Fin n) 0 rfl, ext0_e0 n hn 0]
      simp [Complex.norm_real, Real.norm_eq_abs]
    · intro b _ hb
      have hb1 : (b : ℕ) ≠ 1 := fun h => hb (Fin.val_injective h)
      rcases Nat.eq_zero_or_pos (b : ℕ) with h | h
      · rw [shiftMat_mulVec_zero n w _ b h, norm_zero, Real.zero_rpow hp.ne']
      · obtain ⟨k, hk⟩ : ∃ k, (b : ℕ) = k + 1 := ⟨(b : ℕ) - 1, by omega⟩
        have hk0 : k ≠ 0 := by omega
        rw [shiftMat_mulVec_succ n w _ b k hk, ext0_e0 n hn k]
        simp [hk0, Real.zero_rpow hp.ne']
    · intro hb; exact absurd (Finset.mem_univ _) hb
  rw [lpNorm_def, hsum, rpow_rpow_one_div hp (abs_nonneg _)]

/-- **Item 6, the exact numerical range.**  For `n = 2` and `w 0 = p^{1/p} q^{1/q}` the spatial
numerical range of `shiftMat 2 w` is exactly the closed unit disc. -/
theorem spatialRangeN_shiftMat_two_eq_closedBall {p : ℝ} (hp : 1 < p) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw0 : w 0 = p ^ (1 / p) * qOf p ^ (1 / qOf p)) :
    spatialRangeN p (shiftMat 2 w) = Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨hmem, hmax, hval, -⟩ := subProduct_bound_sharp (w := w) hp hw0
  refine Set.Subset.antisymm (fun z hz => ?_) ?_
  · have hg := isGreatest_norm_spatialRangeN hp hw hmem hmax
    rw [hval] at hg
    simpa using hg.2 ⟨z, hz, rfl⟩
  · rw [← hval]
    exact closedBall_subset_spatialRangeN (w := w) hp (by norm_num) hmem

/-- **Item 6, the lower half.**  For `n = 2` and `w 0 = p^{1/p} q^{1/q}`, every constant `C` for
which the Crouzeix bound `‖f(S_w)‖_{p→p} ≤ C · sup_{W_p(S_w)} |f|` holds for all polynomials
satisfies `C ≥ p^{1/p} q^{1/q}`.  Witness: `f(z) = z`, `‖S_w e_0‖_p = w 0`, `‖e_0‖_p = 1`, and
`sup_{|z| ≤ 1} |z| = 1` because the numerical range is the closed unit disc. -/
theorem le_of_crouzeix_bound_two {p : ℝ} (hp : 1 < p) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hw0 : w 0 = p ^ (1 / p) * qOf p ^ (1 / qOf p)) {C : ℝ}
    (hC : ∀ (d : ℕ) (c : ℕ → ℂ) (Sup : ℝ),
        (∀ z ∈ spatialRangeN p (shiftMat 2 w), ‖∑ k ∈ Finset.range d, c k * z ^ k‖ ≤ Sup) →
        OpNormLe p (matPoly c d (shiftMat 2 w)) (C * Sup)) :
    p ^ (1 / p) * qOf p ^ (1 / qOf p) ≤ C := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hrange := spatialRangeN_shiftMat_two_eq_closedBall hp hw hw0
  have hpoly : matPoly (fun k => if k = 1 then (1 : ℂ) else 0) 2 (shiftMat 2 w)
      = shiftMat 2 w := by
    rw [matPoly]
    simp
  have hbound : ∀ z ∈ spatialRangeN p (shiftMat 2 w),
      ‖∑ k ∈ Finset.range 2, (if k = 1 then (1 : ℂ) else 0) * z ^ k‖ ≤ 1 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by
      rw [hrange] at hz
      simpa using hz
    have hid : ∑ k ∈ Finset.range 2, (if k = 1 then (1 : ℂ) else 0) * z ^ k = z := by
      simp
    rw [hid]
    exact hz1
  have hop := hC 2 _ 1 hbound
  rw [hpoly] at hop
  have h := hop (e0 2 (by norm_num))
  rw [lpNorm_shiftMat_mulVec_e0 hp0 (by norm_num) le_rfl w, lpNorm_e0 hp0, mul_one, mul_one,
    abs_of_nonneg (hw 0), hw0] at h
  exact h

/-- For an affine polynomial, `|a₀| + |a₁| ≤ sup_{|z| ≤ 1} |a₀ + a₁ z|`: evaluate at the
unimodular point `phase a₀ · conj (phase a₁)`, where the two terms align. -/
lemma norm_add_norm_le_of_affine_bound {a₀ a₁ : ℂ} {Sup : ℝ}
    (hS : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖a₀ + a₁ * z‖ ≤ Sup) : ‖a₀‖ + ‖a₁‖ ≤ Sup := by
  have hcc : phase a₁ * (starRingEnd ℂ) (phase a₁) = 1 := by
    rw [Complex.mul_conj', norm_phase]
    norm_num
  have h0 : ((‖a₀‖ : ℝ) : ℂ) * phase a₀ = a₀ := norm_mul_phase a₀
  have h1 : ((‖a₁‖ : ℝ) : ℂ) * phase a₁ = a₁ := norm_mul_phase a₁
  have hun : ‖phase a₀ * (starRingEnd ℂ) (phase a₁)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, norm_phase, norm_phase]
    norm_num
  have key : a₀ + a₁ * (phase a₀ * (starRingEnd ℂ) (phase a₁))
      = ((‖a₀‖ + ‖a₁‖ : ℝ) : ℂ) * phase a₀ := by
    rw [Complex.ofReal_add]
    linear_combination (-1 : ℂ) * h0
      - (phase a₀ * (starRingEnd ℂ) (phase a₁)) * h1
      + (((‖a₁‖ : ℝ) : ℂ) * phase a₀) * hcc
  have hnorm : ‖a₀ + a₁ * (phase a₀ * (starRingEnd ℂ) (phase a₁))‖ = ‖a₀‖ + ‖a₁‖ := by
    rw [key, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [← hnorm]
  exact hS _ hun.le

/-- The `2 × 2` truncated weighted shift is nilpotent of order two. -/
lemma sq_shiftMat_two (w : ℕ → ℝ) : (shiftMat 2 w) ^ 2 = 0 := by
  ext i j
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [shiftMat_apply]

lemma pow_shiftMat_two (w : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) : (shiftMat 2 w) ^ k = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, k = 2 + l := ⟨k - 2, by omega⟩
  rw [pow_add, sq_shiftMat_two, zero_mul]

/-- **Nilpotency kills every higher term**: on the `2 × 2` window a polynomial acts through its
value and derivative at `0` only. -/
theorem matPoly_shiftMat_two (c : ℕ → ℂ) {d : ℕ} (hd : 2 ≤ d) (w : ℕ → ℝ) :
    matPoly c d (shiftMat 2 w)
      = c 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c 1 • shiftMat 2 w := by
  have hzero : ∀ k ∈ Finset.range d, k ∉ Finset.range 2 → c k • (shiftMat 2 w) ^ k = 0 := by
    intro k _ hk
    have h2k : 2 ≤ k := Nat.not_lt.mp fun h => hk (Finset.mem_range.2 h)
    rw [pow_shiftMat_two w h2k, smul_zero]
  rw [matPoly, ← Finset.sum_subset (Finset.range_subset_range.2 hd) hzero]
  simp [Finset.sum_range_succ]

/-- **Item 6, the upper half, for affine polynomials.**  If `w 0 ≥ 1` then for every affine
`f(z) = a₀ + a₁ z` with `sup_{|z| ≤ 1} |f| ≤ Sup`,
`‖f(S_w)‖_{p→p} ≤ |a₀| + |a₁| · w 0 ≤ w 0 · Sup`.  Only the inequality is claimed: the first
bound is strict whenever `a₀ a₁ ≠ 0`. -/
theorem opNormLe_affine_shiftMat_two {p : ℝ} (hp : 1 < p) {w : ℕ → ℝ} (hw0 : 1 ≤ w 0)
    (a₀ a₁ : ℂ) {Sup : ℝ} (hS : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖a₀ + a₁ * z‖ ≤ Sup) :
    OpNormLe p (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + a₁ • shiftMat 2 w) (w 0 * Sup) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : OpNormLe p (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ‖a₀‖ :=
    (OpNormLe.smul hp0 a₀ opNormLe_one).mono (le_of_eq (mul_one _))
  have hshift : OpNormLe p (shiftMat 2 w) (w 0) :=
    opNormLe_shiftMat hp0 2 w (by linarith) fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact le_of_eq (abs_of_nonneg (by linarith : (0 : ℝ) ≤ w 0))
  have h2 : OpNormLe p (a₁ • shiftMat 2 w) (‖a₁‖ * w 0) := OpNormLe.smul hp0 a₁ hshift
  refine (OpNormLe.add hp.le h1 h2).mono ?_
  have hsum : ‖a₀‖ + ‖a₁‖ ≤ Sup := norm_add_norm_le_of_affine_bound hS
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w 0)
      (by linarith : (0 : ℝ) ≤ Sup - ‖a₀‖ - ‖a₁‖),
    mul_nonneg (by linarith : (0 : ℝ) ≤ w 0 - 1) (norm_nonneg a₀)]

/-- **Item 6, the affine Crouzeix ratio at `n = 2`, both halves.**  For `n = 2` and
`w 0 = p^{1/p} q^{1/q}`: the numerical range is the closed unit disc; the constant
`p^{1/p} q^{1/q}` is forced from below by `f(z) = z`; and it is achieved from above for every
affine polynomial. -/
theorem crouzeix_two_affine {p : ℝ} (hp : 1 < p) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hw0 : w 0 = p ^ (1 / p) * qOf p ^ (1 / qOf p)) :
    spatialRangeN p (shiftMat 2 w) = Metric.closedBall (0 : ℂ) 1
      ∧ lpNorm p (e0 2 (by norm_num)) = 1
      ∧ lpNorm p (shiftMat 2 w *ᵥ e0 2 (by norm_num))
          = p ^ (1 / p) * qOf p ^ (1 / qOf p)
      ∧ ∀ (a₀ a₁ : ℂ) (Sup : ℝ), (∀ z : ℂ, ‖z‖ ≤ 1 → ‖a₀ + a₁ * z‖ ≤ Sup) →
          OpNormLe p (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + a₁ • shiftMat 2 w)
            (p ^ (1 / p) * qOf p ^ (1 / qOf p) * Sup) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hw1 : 1 ≤ w 0 := by rw [hw0]; exact one_le_rpow_mul_rpow_conj hp
  refine ⟨spatialRangeN_shiftMat_two_eq_closedBall hp hw hw0, lpNorm_e0 hp0 (by norm_num), ?_,
    fun a₀ a₁ Sup hS => ?_⟩
  · rw [lpNorm_shiftMat_mulVec_e0 hp0 (by norm_num) le_rfl w, abs_of_nonneg (hw 0), hw0]
  · rw [← hw0]
    exact opNormLe_affine_shiftMat_two hp hw1 a₀ a₁ hS

end TwoByTwo

/-! ## Item 7: the Young interval -/

section Interval

/-- **Item 7.  The interval theorem.**  For every `p > 1`,
`1 < m^{1/m} ≤ p^{1/p} · q^{1/q} ≤ 2`, where `m = min p q` is the boost exponent, `q = p/(p-1)`.
The left end is `one_lt_boostFactor`, the middle `boostFactor_le_mul`, the right end
`rpow_self_mul_rpow_conj_le_two`; the right end is an equality exactly at `p = q = 2`
(`young_interval_right_eq_two`). -/
theorem young_interval {p : ℝ} (hp : 1 < p) :
    1 < boostFactor p ∧ boostFactor p ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p)
      ∧ p ^ (1 / p) * qOf p ^ (1 / qOf p) ≤ 2 :=
  ⟨one_lt_boostFactor hp, boostFactor_le_mul hp, rpow_self_mul_rpow_conj_le_two hp⟩

/-- **Item 7, the right end is attained exactly at `p = 2`.** -/
theorem young_interval_right_eq_two :
    (2 : ℝ) ^ (1 / (2 : ℝ)) * qOf 2 ^ (1 / qOf 2) = 2 :=
  rpow_self_mul_rpow_conj_two

end Interval

/-! ## Summary of the seven items

**Item 1** (`lpNorm_le_lpNorm`, `lpNorm_le_card_rpow_mul_lpNorm`, `opNormLe_of_opNormLe_two`).
The `ℓ_p`/`ℓ_2` comparison of operator norms, `‖B‖_{p→p} ≤ n^{|1/p-1/2|} ‖B‖_{2→2}`, proved from
the two elementary `ℓ_p` nesting inequalities.  Riesz–Thorin is absent from Mathlib and is not
needed.

**Item 2** (`zero_mem_spatialRangeN_shiftMat`, `spatialRangeN_shiftMat_rotate`, `pathVec`,
`closedBall_subset_spatialRangeN`).  The closed disc of radius `F p n w y` sits inside the
spatial numerical range of `shiftMat n w`, by an explicit path on the nonnegative sphere plus
circular symmetry — no connectedness argument.

**Item 3** (`pairingN_shiftMat_embed`, `isGreatest_norm_spatialRangeN`).  The numerical radius is
the nonnegative maximum of the window functional `F p n w`.

**Item 4** (`one_le_prefMax`, `prefMax_le`, `mul_prefMax_le_prefMax_succ`, `wTilde_pos`,
`wTilde_le_one`, `shiftMat_eq_diag_conj`, `prefMax_sup_div_inf_le`).  The prefix-maximum diagonal
similarity `S_w = D (r • S_w̃) D⁻¹` with `0 < w̃ ≤ 1` and condition number at most
`p^{1/p} q^{1/q}`.

**Item 5** (`opNormLe_matPoly_shiftMat`, `opNormLe_matPoly_shiftMat_two`).  The weighted-shift
Crouzeix bound

`‖f(S_w)‖_{p→p} ≤ p^{1/p} q^{1/q} · n^{|1/p - 1/2|} · sup_{z ∈ W_p(S_w)} |f(z)|`,

and the same with the universal constant `2`.  The dimension-free factor `p^{1/p} q^{1/q} ≤ 2`
replaces the constant `e ≈ 2.71828` of the prior literature.  Von Neumann's inequality enters
through `ShiftVonNeumann.opNormLe_two_poly_smul_shiftMat_of_le_one`, proved there from scratch
for the truncated weighted shift, Mathlib having no von Neumann inequality.

**Item 6** (`spatialRangeN_shiftMat_two_eq_closedBall`, `le_of_crouzeix_bound_two`,
`matPoly_shiftMat_two`, `opNormLe_affine_shiftMat_two`, `crouzeix_two_affine`).  The `2 × 2`
window with `w 0 = p^{1/p} q^{1/q}`: the numerical range is exactly the closed unit disc and no
Crouzeix constant below `p^{1/p} q^{1/q}` is admissible; the matching upper bound is proved for
affine polynomials; for general polynomials of degree at least two, Blaschke truncations give
strictly larger ratios when `p` is close to `1`.

**Item 7** (`young_interval`, `young_interval_right_eq_two`).  The interval
`1 < m^{1/m} ≤ p^{1/p} q^{1/q} ≤ 2`, `m = min p q`, with equality at the right end exactly at
`p = 2`.  The companion module `LpShiftYoungEulerLagrange.TaperedChirpAsymptotics` establishes the
matching asymptotic lower bound `m^{1/m} ≤ Λ_ws(p)` and strict non-extremality of the unweighted
truncated shift. -/

end LpShiftYoungEulerLagrange.AsymptoticShiftInterval
