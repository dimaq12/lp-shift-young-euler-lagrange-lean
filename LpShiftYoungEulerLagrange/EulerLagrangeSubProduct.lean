/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Euler–Lagrange window sub-product inequality and its sharpness

Fix `1 < p` and let `q = p/(p-1)` (`qOf p`).  For a window of length `m ≥ 2` and positive
weights `w 0, …, w (m-2)` consider the functional

`F p m w x = ∑_{k < m-1} w k * x k * (x (k+1)) ^ (p-1)`

on the nonnegative part of the `ℓ^p` unit sphere of `ℝ^m`, realised here inside `ℕ → ℝ` as
the nonnegative sequences supported in the window `[0, m)` of `ℓ^p` norm one.  The maximum
`r` of `F` exists and is positive, and every coordinate of a maximiser is strictly positive.
At such a maximiser the Euler–Lagrange equations hold with Lagrange multiplier equal to `r`
itself, and the partition-of-unity coefficients

`u k = w k * x k * (x (k+1))^(p-1) / (p * r * (x k)^p)`,
`v k = w k * x k * (x (k+1))^(p-1) / (q * r * (x (k+1))^p)`

satisfy `u 0 = 1`, `v (m-2) = 1`, `u k + v (k-1) = 1`, together with the exponent
cancellation `(p * u k)^(1/p) * (q * v k)^(1/q) = w k / r`.  Weighted AM–GM then gives the
sub-product bound

`∏_{k = i}^{j-1} (w k / r) ≤ p^(1/p) * q^(1/q) ≤ 2`,

with `p^(1/p) * q^(1/q) = 2` at `p = 2`, and the constant `p^(1/p) * q^(1/q)` is already
attained for `m = 2`, so it cannot be lowered.

Everything here is proved outright from `1 < p` and positivity of the weights.
In particular, strict positivity of every coordinate of a maximiser (`maximiser_coord_pos`) is
established unconditionally by an explicit mass-redistribution perturbation on the sphere.

## Main results

* `exists_isMaxOn_sphere`, `max_value_pos`, `maximiser_coord_pos` (item 1).
* `Stationary`, `stationary_of_maximiser`, `stationary_zero`, `stationary_mid`,
  `stationary_last` (item 2).
* `uCoef_zero`, `vCoef_last`, `uCoef_add_vCoef_pred`, `vCoef_add_uCoef_succ`,
  `uCoef_pos`, `uCoef_le_one`, `vCoef_pos`, `vCoef_le_one` (item 3).
* `rpow_uCoef_mul_rpow_vCoef` (item 4).
* `subProduct_le` (item 5).
* `rpow_self_mul_rpow_conj_le_two`, `rpow_self_mul_rpow_conj_two` (item 6).
* `subProduct_bound_sharp` (item 7): exact attainment at `M = 2`, for every weight.
* `subProduct_bound_sharp_of_three_le`: exact attainment at **every** window length `M ≥ 3`, by the
  two-sidedly boosted window `(p^(1/p), 1, …, 1, q^(1/q))`, whose numerical radius is exactly `1`.
  Supporting: `boostedWeight`, `boostedPoint`, `young_edge`, `boosted_bound_sum`,
  `F_boostedWeight_le_one`, `boostedPoint_mem`, `F_boostedPoint`.  The theorem also returns the
  `Stationary` datum at the extremal point, so it says that the bound of `subProduct_le` is met
  with equality on the same hypothesis, not that some unrelated product equals the constant.
  At `M = 3` the extremal weight ratio is the closed form `q^(1/q) / p^(1/p)`.

The constant `p^(1/p) q^(1/q)` is therefore sharp at every window length, not only at `M ≤ 3`.
Uniqueness of the extremal window is **not** proved here: it would need the equality case of
`Real.geom_mean_le_arith_mean2_weighted`, which the proofs above deliberately avoid.
-/

namespace LpShiftYoungEulerLagrange
namespace EulerLagrangeSubProduct

open Finset

noncomputable section

/-! ## The conjugate exponent -/

/-- The conjugate exponent `q = p / (p - 1)`. -/
def qOf (p : ℝ) : ℝ := p / (p - 1)

variable {p : ℝ}

lemma qOf_pos (hp : 1 < p) : 0 < qOf p := div_pos (by linarith) (by linarith)

lemma one_lt_qOf (hp : 1 < p) : 1 < qOf p := by
  rw [qOf, lt_div_iff₀ (show (0:ℝ) < p - 1 from sub_pos.mpr hp)]
  linarith

lemma one_div_qOf : 1 / qOf p = (p - 1) / p := by
  rw [qOf, one_div_div]

lemma one_div_qOf_nonneg (hp : 1 < p) : 0 ≤ 1 / qOf p :=
  le_of_lt (by rw [one_div_qOf]; exact div_pos (by linarith) (by linarith))

lemma one_div_p_nonneg (hp : 1 < p) : 0 ≤ 1 / p :=
  le_of_lt (div_pos one_pos (by linarith))

lemma inv_p_add_inv_qOf (hp : 1 < p) : 1 / p + 1 / qOf p = 1 := by
  have hpne : p ≠ 0 := by linarith
  rw [one_div_qOf, ← add_div, show (1:ℝ) + (p - 1) = p by ring, div_self hpne]

/-! ## Elementary `rpow` helpers -/

lemma rpow_mul_self {a : ℝ} (ha : 0 < a) (c : ℝ) : a ^ c * a = a ^ (c + 1) := by
  have h := (Real.rpow_add ha c 1).symm
  rwa [Real.rpow_one] at h

lemma self_mul_rpow {a : ℝ} (ha : 0 < a) (c : ℝ) : a * a ^ c = a ^ (c + 1) := by
  rw [mul_comm]; exact rpow_mul_self ha c

lemma rpow_sub_one_mul_self {a : ℝ} (ha : 0 < a) (c : ℝ) : a ^ (c - 1) * a = a ^ c := by
  rw [rpow_mul_self ha, sub_add_cancel]

lemma continuous_rpow_const {c : ℝ} (hc : 0 ≤ c) : Continuous fun t : ℝ => t ^ c :=
  continuous_iff_continuousAt.2 fun t => Real.continuousAt_rpow_const t c (Or.inr hc)

lemma rpow_p_rpow_inv (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) : (a ^ p) ^ (1 / p) = a := by
  rw [← Real.rpow_mul ha, mul_one_div, div_self (by linarith : p ≠ 0), Real.rpow_one]

lemma rpow_inv_rpow_p (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / p)) ^ p = a := by
  rw [← Real.rpow_mul ha, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]

lemma rpow_p_rpow_inv_qOf (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ p) ^ (1 / qOf p) = a ^ (p - 1) := by
  rw [← Real.rpow_mul ha, one_div_qOf,
    show p * ((p - 1) / p) = p - 1 by field_simp]

/-! ## The sphere and the functional -/

/-- The nonnegative part of the `ℓ^p` unit sphere of the window `[0, m)`, realised inside
`ℕ → ℝ` as the nonnegative sequences supported in `[0, m)` of `ℓ^p` norm one. -/
def Sphere (p : ℝ) (m : ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, m ≤ i → x i = 0) ∧ ∑ i ∈ range m, x i ^ p = 1}

/-- The Euler–Lagrange window functional
`F p m w x = ∑_{k < m-1} w k * x k * (x (k+1)) ^ (p-1)`. -/
def F (p : ℝ) (m : ℕ) (w x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (m - 1), w k * x k * x (k + 1) ^ (p - 1)

variable {m : ℕ} {w x : ℕ → ℝ}

lemma continuous_F (hp : 1 < p) : Continuous (F p m w) := by
  show Continuous fun y : ℕ → ℝ => ∑ k ∈ range (m - 1), w k * y k * y (k + 1) ^ (p - 1)
  refine continuous_finsetSum _ fun k _ => ?_
  exact (continuous_const.mul (continuous_apply k)).mul
    ((continuous_rpow_const (by linarith : (0:ℝ) ≤ p - 1)).comp (continuous_apply (k + 1)))

lemma sphere_le_one (hp : 1 < p) (hx : x ∈ Sphere p m) (i : ℕ) : x i ≤ 1 := by
  obtain ⟨h0, hsupp, hsum⟩ := hx
  by_cases hi : i < m
  · rcases le_or_gt (x i) 1 with h | hlt
    · exact h
    · exfalso
      have h1 : (1:ℝ) < x i ^ p := by
        have h := Real.rpow_lt_rpow zero_le_one hlt (by linarith : (0:ℝ) < p)
        rwa [Real.one_rpow] at h
      have h2 : x i ^ p ≤ ∑ j ∈ range m, x j ^ p :=
        Finset.single_le_sum (f := fun j => x j ^ p)
          (fun j _ => Real.rpow_nonneg (h0 j) p) (mem_range.2 hi)
      rw [hsum] at h2
      linarith
  · rw [hsupp i (by omega)]; norm_num

lemma isClosed_sphere (hp : 1 < p) : IsClosed (Sphere p m) := by
  have h1 : IsClosed {y : ℕ → ℝ | ∀ i, 0 ≤ y i} := by
    have he : {y : ℕ → ℝ | ∀ i, 0 ≤ y i} = ⋂ i, {y : ℕ → ℝ | 0 ≤ y i} := by
      ext y; simp
    rw [he]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {y : ℕ → ℝ | ∀ i, m ≤ i → y i = 0} := by
    have he : {y : ℕ → ℝ | ∀ i, m ≤ i → y i = 0} = ⋂ i, {y : ℕ → ℝ | m ≤ i → y i = 0} := by
      ext y; simp
    rw [he]
    refine isClosed_iInter fun i => ?_
    by_cases hi : m ≤ i
    · have he2 : {y : ℕ → ℝ | m ≤ i → y i = 0} = {y : ℕ → ℝ | y i = 0} := by
        ext y; simp [hi]
      rw [he2]
      exact isClosed_eq (continuous_apply i) continuous_const
    · have he2 : {y : ℕ → ℝ | m ≤ i → y i = 0} = Set.univ := by
        ext y; simp [hi]
      rw [he2]; exact isClosed_univ
  have h3 : IsClosed {y : ℕ → ℝ | ∑ i ∈ range m, y i ^ p = 1} := by
    refine isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun i _ =>
      (continuous_rpow_const (by linarith : (0:ℝ) ≤ p)).comp (continuous_apply i)
  have he : Sphere p m = {y : ℕ → ℝ | ∀ i, 0 ≤ y i} ∩
      ({y : ℕ → ℝ | ∀ i, m ≤ i → y i = 0} ∩ {y : ℕ → ℝ | ∑ i ∈ range m, y i ^ p = 1}) := rfl
  rw [he]
  exact h1.inter (h2.inter h3)

lemma isCompact_sphere (hp : 1 < p) : IsCompact (Sphere p m) :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : ℕ => isCompact_Icc)
    (isClosed_sphere hp) fun _y hy i _ => ⟨hy.1 i, sphere_le_one hp hy i⟩

/-- The uniform point of the window. -/
def unif (p : ℝ) (m : ℕ) : ℕ → ℝ := fun i => if i < m then ((m : ℝ)⁻¹) ^ (1 / p) else 0

lemma unif_mem (hp : 1 < p) (hm : 2 ≤ m) : unif p m ∈ Sphere p m := by
  have hmR : (0:ℝ) < (m : ℝ) := by
    have h : (0:ℕ) < m := by omega
    exact_mod_cast h
  have hmpos : (0:ℝ) < (m : ℝ)⁻¹ := by positivity
  refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
  · simp only [unif]
    by_cases h : i < m
    · rw [ite_eq_left h]; exact Real.rpow_nonneg hmpos.le _
    · rw [ite_eq_right h]
  · simp only [unif]; rw [ite_eq_right (by omega)]
  · have hterm : ∀ i ∈ range m, unif p m i ^ p = (m : ℝ)⁻¹ := by
      intro i hi
      rw [mem_range] at hi
      have h : unif p m i = ((m : ℝ)⁻¹) ^ (1 / p) := by
        simp only [unif]; rw [ite_eq_left hi]
      rw [h, rpow_inv_rpow_p hp hmpos.le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_range, nsmul_eq_mul]
    field_simp

lemma F_unif (hp : 1 < p) (hm : 2 ≤ m) :
    F p m w (unif p m) = (∑ k ∈ range (m - 1), w k) * (m : ℝ)⁻¹ := by
  have hmR : (0:ℝ) < (m : ℝ) := by
    have h : (0:ℕ) < m := by omega
    exact_mod_cast h
  have hmpos : (0:ℝ) < (m : ℝ)⁻¹ := by positivity
  have hc : (0:ℝ) < ((m : ℝ)⁻¹) ^ (1 / p) := Real.rpow_pos_of_pos hmpos _
  rw [F, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have e1 : unif p m k = ((m : ℝ)⁻¹) ^ (1 / p) := by
    simp only [unif]; rw [ite_eq_left (show k < m by omega)]
  have e2 : unif p m (k + 1) = ((m : ℝ)⁻¹) ^ (1 / p) := by
    simp only [unif]; rw [ite_eq_left (show k + 1 < m by omega)]
  rw [e1, e2, mul_assoc, self_mul_rpow hc, sub_add_cancel, rpow_inv_rpow_p hp hmpos.le]

/-- **Item 1 (existence).**  `F` attains its maximum on the nonnegative part of the `ℓ^p`
unit sphere, which is compact. -/
theorem exists_isMaxOn_sphere (hp : 1 < p) (hm : 2 ≤ m) :
    ∃ y ∈ Sphere p m, IsMaxOn (F p m w) (Sphere p m) y :=
  (isCompact_sphere hp).exists_isMaxOn ⟨unif p m, unif_mem hp hm⟩ (continuous_F hp).continuousOn

/-- **Item 1 (positivity of the maximum).**  The maximum of `F` is strictly positive: the
uniform point of the window already has positive value. -/
theorem max_value_pos (hp : 1 < p) (hm : 2 ≤ m) (hw : ∀ k, k + 1 < m → 0 < w k)
    (hmax : IsMaxOn (F p m w) (Sphere p m) x) : 0 < F p m w x := by
  have hmR : (0:ℝ) < (m : ℝ) := by
    have h : (0:ℕ) < m := by omega
    exact_mod_cast h
  have hmpos : (0:ℝ) < (m : ℝ)⁻¹ := by positivity
  have hsum : 0 < ∑ k ∈ range (m - 1), w k := by
    refine Finset.sum_pos (fun k hk => ?_) ⟨0, mem_range.2 (by omega)⟩
    rw [mem_range] at hk
    exact hw k (by omega)
  have h1 : F p m w (unif p m) ≤ F p m w x := hmax (unif_mem hp hm)
  rw [F_unif hp hm] at h1
  have h2 := mul_pos hsum hmpos
  linarith

/-! ## The gradient of `F` -/

/-- Contribution to `∂F/∂xₙ` of the summand `k = n` of `F`. -/
def gradA (p : ℝ) (m : ℕ) (w x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n + 1 < m then w n * x (n + 1) ^ (p - 1) else 0

/-- Contribution to `∂F/∂xₙ` of the summand `k = n - 1` of `F`. -/
def gradB (p : ℝ) (m : ℕ) (w x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 0 < n ∧ n < m then (p - 1) * (w (n - 1) * x (n - 1) * x n ^ (p - 2)) else 0

/-- The normalised gradient `(1/p) • ∇F`; its `n`-th component is the left-hand side of the
`n`-th Euler–Lagrange equation. -/
def gradEL (p : ℝ) (m : ℕ) (w x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / p) * (gradA p m w x n + gradB p m w x n)

/-- The regrouping identity underlying both the derivative computation and Euler's identity. -/
lemma sum_gradA_add_gradB_mul (hm : 1 ≤ m) (d : ℕ → ℝ) :
    ∑ n ∈ range m, (gradA p m w x n + gradB p m w x n) * d n
      = ∑ k ∈ range (m - 1), ((w k * x (k + 1) ^ (p - 1)) * d k
          + ((p - 1) * (w k * x k * x (k + 1) ^ (p - 2))) * d (k + 1)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hsplit : ∀ n : ℕ, (gradA p (m' + 1) w x n + gradB p (m' + 1) w x n) * d n
      = gradA p (m' + 1) w x n * d n + gradB p (m' + 1) w x n * d n := fun n => add_mul _ _ _
  rw [Finset.sum_congr rfl fun n _ => hsplit n, Finset.sum_add_distrib]
  have hA : ∑ n ∈ range (m' + 1), gradA p (m' + 1) w x n * d n
      = ∑ k ∈ range m', (w k * x (k + 1) ^ (p - 1)) * d k := by
    rw [Finset.sum_range_succ]
    have hlast : gradA p (m' + 1) w x m' = 0 := by
      simp only [gradA]; rw [ite_eq_right (by omega)]
    rw [hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have h : gradA p (m' + 1) w x k = w k * x (k + 1) ^ (p - 1) := by
      simp only [gradA]; rw [ite_eq_left (by omega)]
    rw [h]
  have hB : ∑ n ∈ range (m' + 1), gradB p (m' + 1) w x n * d n
      = ∑ k ∈ range m', ((p - 1) * (w k * x k * x (k + 1) ^ (p - 2))) * d (k + 1) := by
    rw [Finset.sum_range_succ']
    have hzero : gradB p (m' + 1) w x 0 = 0 := by
      simp only [gradB]; rw [ite_eq_right (by omega)]
    rw [hzero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have h : gradB p (m' + 1) w x (k + 1)
        = (p - 1) * (w k * x k * x (k + 1) ^ (p - 2)) := by
      simp only [gradB]
      rw [ite_eq_left (by omega)]
      norm_num
    rw [h]
  rw [hA, hB, ← Finset.sum_add_distrib]

/-- **Euler's identity.** `∑ₙ xₙ · (∇F)ₙ / p = F`: the two homogeneity degrees `1` and
`p-1` add up to `p`, so `F + (p-1) F = p F`. -/
lemma sum_gradEL_mul_self (hp : 1 < p) (hm : 2 ≤ m) (hpos : ∀ n, n < m → 0 < x n) :
    ∑ n ∈ range m, gradEL p m w x n * x n = F p m w x := by
  have key : ∑ n ∈ range m, (gradA p m w x n + gradB p m w x n) * x n = p * F p m w x := by
    rw [sum_gradA_add_gradB_mul (by omega) x, F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hx1 : 0 < x (k + 1) := hpos (k + 1) (by omega)
    have e : x (k + 1) ^ (p - 2) * x (k + 1) = x (k + 1) ^ (p - 1) := by
      rw [rpow_mul_self hx1, show p - 2 + 1 = p - 1 by ring]
    calc w k * x (k + 1) ^ (p - 1) * x k
          + (p - 1) * (w k * x k * x (k + 1) ^ (p - 2)) * x (k + 1)
        = w k * x k * x (k + 1) ^ (p - 1)
          + (p - 1) * (w k * x k * (x (k + 1) ^ (p - 2) * x (k + 1))) := by ring
      _ = p * (w k * x k * x (k + 1) ^ (p - 1)) := by rw [e]; ring
  calc ∑ n ∈ range m, gradEL p m w x n * x n
      = (1 / p) * ∑ n ∈ range m, (gradA p m w x n + gradB p m w x n) * x n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [gradEL]; ring
    _ = F p m w x := by
        rw [key]
        field_simp

/-! ## The admissible perturbation and the Euler–Lagrange equations -/

/-- Move `t` units of `ℓ^p`-mass from coordinate `j` into coordinate `i`. -/
def pert (p : ℝ) (x : ℕ → ℝ) (i j : ℕ) (t : ℝ) : ℕ → ℝ := fun k =>
  if k = i then (x i ^ p + t) ^ (1 / p)
  else if k = j then (x j ^ p - t) ^ (1 / p) else x k

lemma pert_zero (hp : 1 < p) (hx0 : ∀ k, 0 ≤ x k) (i j : ℕ) : pert p x i j 0 = x := by
  funext k
  simp only [pert]
  by_cases hki : k = i
  · rw [ite_eq_left hki, add_zero, rpow_p_rpow_inv hp (hx0 i), hki]
  · rw [ite_eq_right hki]
    by_cases hkj : k = j
    · rw [ite_eq_left hkj, sub_zero, rpow_p_rpow_inv hp (hx0 j), hkj]
    · rw [ite_eq_right hkj]

lemma pert_mem (hp : 1 < p) (hx : x ∈ Sphere p m) {i j : ℕ} (hij : i ≠ j) (him : i < m)
    (hjm : j < m) {t : ℝ} (ht1 : 0 ≤ x i ^ p + t) (ht2 : 0 ≤ x j ^ p - t) :
    pert p x i j t ∈ Sphere p m := by
  obtain ⟨h0, hsupp, hsum⟩ := hx
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · simp only [pert]
    by_cases hki : k = i
    · rw [ite_eq_left hki]; exact Real.rpow_nonneg ht1 _
    · rw [ite_eq_right hki]
      by_cases hkj : k = j
      · rw [ite_eq_left hkj]; exact Real.rpow_nonneg ht2 _
      · rw [ite_eq_right hkj]; exact h0 k
  · simp only [pert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hsupp k hk
  · have hterm : ∀ k ∈ range m, pert p x i j t k ^ p
        = x k ^ p + (if k = i then t else 0) - (if k = j then t else 0) := by
      intro k _
      simp only [pert]
      by_cases hki : k = i
      · have hkj : ¬ k = j := by rw [hki]; exact hij
        rw [ite_eq_left hki, ite_eq_left hki, ite_eq_right hkj, rpow_inv_rpow_p hp ht1, hki,
          sub_zero]
      · rw [ite_eq_right hki, ite_eq_right hki]
        by_cases hkj : k = j
        · rw [ite_eq_left hkj, ite_eq_left hkj, add_zero, rpow_inv_rpow_p hp ht2, hkj]
        · rw [ite_eq_right hkj, ite_eq_right hkj, sub_zero, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum,
      Finset.sum_ite_eq' (range m) i (fun _ => t), Finset.sum_ite_eq' (range m) j (fun _ => t)]
    rw [ite_eq_left (mem_range.2 him), ite_eq_left (mem_range.2 hjm)]
    ring

/-- The derivative at `t = 0` of the `n`-th coordinate of `pert p x i j t`. -/
def pertDeriv (p : ℝ) (x : ℕ → ℝ) (i j : ℕ) (n : ℕ) : ℝ :=
  (if n = i then (1 / p) * x i ^ (1 - p) else 0) - (if n = j then (1 / p) * x j ^ (1 - p) else 0)

lemma hasDerivAt_pert_coord (hp : 1 < p) {i j : ℕ} (hij : i ≠ j) (hxi : 0 < x i)
    (hxj : 0 < x j) (n : ℕ) :
    HasDerivAt (fun t => pert p x i j t n) (pertDeriv p x i j n) 0 := by
  have hp0 : p ≠ 0 := by linarith
  have hpow : ∀ a : ℝ, 0 < a → (a ^ p) ^ (1 / p - 1) = a ^ (1 - p) := by
    intro a ha
    rw [← Real.rpow_mul ha.le, show p * (1 / p - 1) = 1 - p by field_simp]
  by_cases hni : n = i
  · have hnj : ¬ n = j := by rw [hni]; exact hij
    have hfun : (fun t : ℝ => pert p x i j t n) = fun t : ℝ => (x i ^ p + t) ^ (1 / p) := by
      funext t; simp only [pert]; rw [ite_eq_left hni]
    have hval : pertDeriv p x i j n = 1 * (1 / p) * (x i ^ p + (0:ℝ)) ^ (1 / p - 1) := by
      rw [pertDeriv, ite_eq_left hni, ite_eq_right hnj, sub_zero, add_zero, hpow (x i) hxi]
      ring
    rw [hfun, hval]
    have hbase : HasDerivAt (fun t : ℝ => x i ^ p + t) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_add (x i ^ p)
    exact hbase.rpow_const
      (Or.inl (by rw [add_zero]; exact ne_of_gt (Real.rpow_pos_of_pos hxi p)))
  · by_cases hnj : n = j
    · have hfun : (fun t : ℝ => pert p x i j t n) = fun t : ℝ => (x j ^ p - t) ^ (1 / p) := by
        funext t; simp only [pert]; rw [ite_eq_right hni, ite_eq_left hnj]
      have hval : pertDeriv p x i j n = -1 * (1 / p) * (x j ^ p - (0:ℝ)) ^ (1 / p - 1) := by
        rw [pertDeriv, ite_eq_right hni, ite_eq_left hnj, zero_sub, sub_zero, hpow (x j) hxj]
        ring
      rw [hfun, hval]
      have hbase : HasDerivAt (fun t : ℝ => x j ^ p - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_sub (x j ^ p)
      exact hbase.rpow_const
        (Or.inl (by rw [sub_zero]; exact ne_of_gt (Real.rpow_pos_of_pos hxj p)))
    · have hfun : (fun t : ℝ => pert p x i j t n) = fun _ : ℝ => x n := by
        funext t; simp only [pert]; rw [ite_eq_right hni, ite_eq_right hnj]
      have hval : pertDeriv p x i j n = 0 := by
        rw [pertDeriv, ite_eq_right hni, ite_eq_right hnj, sub_zero]
      rw [hfun, hval]
      exact hasDerivAt_const _ _

lemma hasDerivAt_F_pert (hp : 1 < p) (hm : 2 ≤ m) (hx0 : ∀ k, 0 ≤ x k)
    (hpos : ∀ n, n < m → 0 < x n) {i j : ℕ} (hij : i ≠ j) (him : i < m) (hjm : j < m) :
    HasDerivAt (fun t => F p m w (pert p x i j t))
      (∑ n ∈ range m, (gradA p m w x n + gradB p m w x n) * pertDeriv p x i j n) 0 := by
  have hxi : 0 < x i := hpos i him
  have hxj : 0 < x j := hpos j hjm
  have hz : ∀ n, pert p x i j 0 n = x n := fun n => congrFun (pert_zero hp hx0 i j) n
  have hterm : ∀ k ∈ range (m - 1),
      HasDerivAt (fun t => w k * pert p x i j t k * pert p x i j t (k + 1) ^ (p - 1))
        ((w k * x (k + 1) ^ (p - 1)) * pertDeriv p x i j k
          + ((p - 1) * (w k * x k * x (k + 1) ^ (p - 2))) * pertDeriv p x i j (k + 1)) 0 := by
    intro k hk
    rw [mem_range] at hk
    have hxk1 : 0 < x (k + 1) := hpos (k + 1) (by omega)
    have hc : HasDerivAt (fun t => w k * pert p x i j t k) (w k * pertDeriv p x i j k) 0 :=
      (hasDerivAt_pert_coord hp hij hxi hxj k).const_mul (w k)
    have hbase := hasDerivAt_pert_coord (p := p) (x := x) hp hij hxi hxj (k + 1)
    have hd := hbase.rpow_const (p := p - 1)
      (Or.inl (by rw [hz]; exact ne_of_gt hxk1))
    have hmul := hc.mul hd
    simp only [hz] at hmul
    have hval : (w k * x (k + 1) ^ (p - 1)) * pertDeriv p x i j k
          + ((p - 1) * (w k * x k * x (k + 1) ^ (p - 2))) * pertDeriv p x i j (k + 1)
        = (w k * pertDeriv p x i j k) * x (k + 1) ^ (p - 1)
          + (w k * x k) * (pertDeriv p x i j (k + 1) * (p - 1) * x (k + 1) ^ (p - 1 - 1)) := by
      rw [show p - 1 - 1 = p - 2 by ring]; ring
    rw [hval]
    exact hmul
  have hsum := HasDerivAt.sum hterm
  have hfun : (fun t => F p m w (pert p x i j t))
      = ∑ k ∈ range (m - 1), fun t : ℝ =>
          w k * pert p x i j t k * pert p x i j t (k + 1) ^ (p - 1) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [hfun, sum_gradA_add_gradB_mul (by omega) (pertDeriv p x i j)]
  exact hsum

lemma isLocalMax_F_pert (hp : 1 < p) (hx : x ∈ Sphere p m)
    (hmax : IsMaxOn (F p m w) (Sphere p m) x) {i j : ℕ} (hij : i ≠ j) (him : i < m)
    (hjm : j < m) (hxi : 0 < x i) (hxj : 0 < x j) :
    IsLocalMax (fun t => F p m w (pert p x i j t)) 0 := by
  have hεpos : 0 < min (x i ^ p) (x j ^ p) :=
    lt_min (Real.rpow_pos_of_pos hxi p) (Real.rpow_pos_of_pos hxj p)
  show ∀ᶠ t in nhds (0:ℝ), F p m w (pert p x i j t) ≤ F p m w (pert p x i j 0)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hεpos] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at ht
  have hmin1 : min (x i ^ p) (x j ^ p) ≤ x i ^ p := min_le_left _ _
  have hmin2 : min (x i ^ p) (x j ^ p) ≤ x j ^ p := min_le_right _ _
  have h1 : 0 ≤ x i ^ p + t := by linarith [ht.1]
  have h2 : 0 ≤ x j ^ p - t := by linarith [ht.2]
  have hle := hmax (pert_mem hp hx hij him hjm h1 h2)
  rwa [pert_zero hp hx.1 i j]

/-- All the rescaled gradient components agree: this is the Lagrange-multiplier relation. -/
lemma gradEL_mul_rpow_eq (hp : 1 < p) (hm : 2 ≤ m) (hx : x ∈ Sphere p m)
    (hmax : IsMaxOn (F p m w) (Sphere p m) x) (hpos : ∀ n, n < m → 0 < x n)
    {i j : ℕ} (him : i < m) (hjm : j < m) :
    gradEL p m w x i * x i ^ (1 - p) = gradEL p m w x j * x j ^ (1 - p) := by
  rcases eq_or_ne i j with h | hij
  · rw [h]
  have hxi : 0 < x i := hpos i him
  have hxj : 0 < x j := hpos j hjm
  have hderiv := hasDerivAt_F_pert (w := w) hp hm hx.1 hpos hij him hjm
  have hlm := isLocalMax_F_pert hp hx hmax hij him hjm hxi hxj
  have hzero := hlm.hasDerivAt_eq_zero hderiv
  have e : ∀ n, (gradA p m w x n + gradB p m w x n) * pertDeriv p x i j n
      = (if n = i then (gradA p m w x n + gradB p m w x n) * ((1 / p) * x i ^ (1 - p)) else 0)
        - (if n = j then (gradA p m w x n + gradB p m w x n) * ((1 / p) * x j ^ (1 - p))
            else 0) := by
    intro n
    rw [pertDeriv, mul_sub]
    by_cases h1 : n = i
    · have h2 : ¬ n = j := by rw [h1]; exact hij
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, ite_eq_right h1, mul_zero]
      by_cases h2 : n = j
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2, mul_zero]
  rw [Finset.sum_congr rfl fun n _ => e n, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' (range m) i
      (fun n => (gradA p m w x n + gradB p m w x n) * ((1 / p) * x i ^ (1 - p))),
    Finset.sum_ite_eq' (range m) j
      (fun n => (gradA p m w x n + gradB p m w x n) * ((1 / p) * x j ^ (1 - p))),
    ite_eq_left (mem_range.2 him), ite_eq_left (mem_range.2 hjm)] at hzero
  have hsub := sub_eq_zero.mp hzero
  rw [gradEL, gradEL]
  linear_combination hsub

/-- Bundled Euler–Lagrange data at an interior maximiser: the window length, the positivity
of the weights and of the coordinates, the positivity of the multiplier `r`, and the
Euler–Lagrange equations themselves. -/
structure Stationary (p : ℝ) (m : ℕ) (w x : ℕ → ℝ) (r : ℝ) : Prop where
  one_lt_p : 1 < p
  two_le_m : 2 ≤ m
  weight_pos : ∀ k, k + 1 < m → 0 < w k
  coord_pos : ∀ n, n < m → 0 < x n
  r_pos : 0 < r
  eqn : ∀ n, n < m → gradEL p m w x n = r * x n ^ (p - 1)

/-- **Item 2.**  At an interior maximiser the Euler–Lagrange equations hold with Lagrange
multiplier equal to the maximum value `r = F x` itself. -/
theorem stationary_of_maximiser (hp : 1 < p) (hm : 2 ≤ m) (hw : ∀ k, k + 1 < m → 0 < w k)
    (hx : x ∈ Sphere p m) (hmax : IsMaxOn (F p m w) (Sphere p m) x)
    (hpos : ∀ n, n < m → 0 < x n) : Stationary p m w x (F p m w x) := by
  refine ⟨hp, hm, hw, hpos, max_value_pos hp hm hw hmax, ?_⟩
  obtain ⟨μ, hall⟩ : ∃ μ, ∀ n, n < m → gradEL p m w x n = μ * x n ^ (p - 1) := by
    refine ⟨gradEL p m w x 0 * x 0 ^ (1 - p), fun n hn => ?_⟩
    have h := gradEL_mul_rpow_eq hp hm hx hmax hpos hn (show 0 < m by omega)
    have hxn := hpos n hn
    have hcancel : x n ^ (1 - p) * x n ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hxn, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
    calc gradEL p m w x n = gradEL p m w x n * (x n ^ (1 - p) * x n ^ (p - 1)) := by
          rw [hcancel, mul_one]
      _ = (gradEL p m w x n * x n ^ (1 - p)) * x n ^ (p - 1) := by ring
      _ = gradEL p m w x 0 * x 0 ^ (1 - p) * x n ^ (p - 1) := by rw [h]
  have hstep : ∀ n ∈ range m, gradEL p m w x n * x n = μ * x n ^ p := by
    intro n hn
    rw [mem_range] at hn
    rw [hall n hn, mul_assoc, rpow_sub_one_mul_self (hpos n hn)]
  have hμ : μ = F p m w x := by
    have h : ∑ n ∈ range m, gradEL p m w x n * x n = μ := by
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hx.2.2, mul_one]
    rw [← h, sum_gradEL_mul_self (w := w) hp hm hpos]
  intro n hn
  rw [hall n hn, hμ]

/-- **Item 2, first equation.** -/
theorem stationary_zero {r : ℝ} (hs : Stationary p m w x r) :
    (1 / p) * w 0 * x 1 ^ (p - 1) = r * x 0 ^ (p - 1) := by
  have hm := hs.two_le_m
  have h := hs.eqn 0 (by omega)
  have hA : gradA p m w x 0 = w 0 * x 1 ^ (p - 1) := by
    simp only [gradA, Nat.zero_add]
    rw [ite_eq_left (by omega)]
  have hB : gradB p m w x 0 = 0 := by
    simp only [gradB]; rw [ite_eq_right (by omega)]
  rw [gradEL, hA, hB, add_zero] at h
  rw [← h]; ring

/-- **Item 2, interior equations.** -/
theorem stationary_mid {r : ℝ} (hs : Stationary p m w x r) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ m - 2) :
    (1 / p) * w k * x (k + 1) ^ (p - 1)
      + (1 / qOf p) * w (k - 1) * x (k - 1) * x k ^ (p - 2) = r * x k ^ (p - 1) := by
  have hm := hs.two_le_m
  have h := hs.eqn k (by omega)
  have hA : gradA p m w x k = w k * x (k + 1) ^ (p - 1) := by
    simp only [gradA]; rw [ite_eq_left (by omega)]
  have hB : gradB p m w x k = (p - 1) * (w (k - 1) * x (k - 1) * x k ^ (p - 2)) := by
    simp only [gradB]; rw [ite_eq_left (by omega)]
  rw [gradEL, hA, hB] at h
  rw [one_div_qOf, ← h]
  ring

/-- **Item 2, last equation.** -/
theorem stationary_last {r : ℝ} (hs : Stationary p m w x r) :
    (1 / qOf p) * w (m - 2) * x (m - 2) * x (m - 1) ^ (p - 2) = r * x (m - 1) ^ (p - 1) := by
  have hm := hs.two_le_m
  have h := hs.eqn (m - 1) (by omega)
  have hA : gradA p m w x (m - 1) = 0 := by
    simp only [gradA]; rw [ite_eq_right (by omega)]
  have hB : gradB p m w x (m - 1)
      = (p - 1) * (w (m - 2) * x (m - 2) * x (m - 1) ^ (p - 2)) := by
    simp only [gradB]
    rw [ite_eq_left (by omega), show m - 1 - 1 = m - 2 by omega]
  rw [gradEL, hA, hB, zero_add] at h
  rw [one_div_qOf, ← h]
  ring

/-! ## The partition of unity -/

/-- `u k = w k * x k * (x (k+1))^(p-1) / (p * r * (x k)^p)`. -/
def uCoef (p : ℝ) (w x : ℕ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  w k * x k * x (k + 1) ^ (p - 1) / (p * r * x k ^ p)

/-- `v k = w k * x k * (x (k+1))^(p-1) / (q * r * (x (k+1))^p)`. -/
def vCoef (p : ℝ) (w x : ℕ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  w k * x k * x (k + 1) ^ (p - 1) / (qOf p * r * x (k + 1) ^ p)

section Coefs

variable {r : ℝ}

lemma uCoef_pos (hs : Stationary p m w x r) {k : ℕ} (hk : k + 1 < m) :
    0 < uCoef p w x r k := by
  have hp := hs.one_lt_p
  have hxk := hs.coord_pos k (by omega)
  have hxk1 := hs.coord_pos (k + 1) hk
  refine div_pos ?_ ?_
  · exact mul_pos (mul_pos (hs.weight_pos k hk) hxk) (Real.rpow_pos_of_pos hxk1 _)
  · exact mul_pos (mul_pos (by linarith) hs.r_pos) (Real.rpow_pos_of_pos hxk _)

lemma vCoef_pos (hs : Stationary p m w x r) {k : ℕ} (hk : k + 1 < m) :
    0 < vCoef p w x r k := by
  have hp := hs.one_lt_p
  have hxk := hs.coord_pos k (by omega)
  have hxk1 := hs.coord_pos (k + 1) hk
  refine div_pos ?_ ?_
  · exact mul_pos (mul_pos (hs.weight_pos k hk) hxk) (Real.rpow_pos_of_pos hxk1 _)
  · exact mul_pos (mul_pos (qOf_pos hp) hs.r_pos) (Real.rpow_pos_of_pos hxk1 _)

/-- **Item 3, `u 0 = 1`.** -/
theorem uCoef_zero (hs : Stationary p m w x r) : uCoef p w x r 0 = 1 := by
  have hp := hs.one_lt_p
  have hm := hs.two_le_m
  have hpne : p ≠ 0 := by linarith
  have hx0 : 0 < x 0 := hs.coord_pos 0 (by omega)
  have hden : p * r * x 0 ^ p ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by linarith) hs.r_pos) (Real.rpow_pos_of_pos hx0 _))
  have h := stationary_zero hs
  have h2 : w 0 * x 1 ^ (p - 1) = p * (r * x 0 ^ (p - 1)) := by
    rw [← h]; field_simp
  rw [uCoef, div_eq_one_iff_eq hden]
  calc w 0 * x 0 * x 1 ^ (p - 1) = x 0 * (w 0 * x 1 ^ (p - 1)) := by ring
    _ = x 0 * (p * (r * x 0 ^ (p - 1))) := by rw [h2]
    _ = p * r * (x 0 ^ (p - 1) * x 0) := by ring
    _ = p * r * x 0 ^ p := by rw [rpow_sub_one_mul_self hx0]

/-- **Item 3, `v (m-2) = 1`.** -/
theorem vCoef_last (hs : Stationary p m w x r) : vCoef p w x r (m - 2) = 1 := by
  have hp := hs.one_lt_p
  have hm := hs.two_le_m
  have hq := qOf_pos hp
  have hqne : qOf p ≠ 0 := ne_of_gt hq
  have hx1 : 0 < x (m - 1) := hs.coord_pos (m - 1) (by omega)
  have hidx : m - 2 + 1 = m - 1 := by omega
  have hden : qOf p * r * x (m - 1) ^ p ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos hq hs.r_pos) (Real.rpow_pos_of_pos hx1 _))
  have h := stationary_last hs
  have h2 : w (m - 2) * x (m - 2) * x (m - 1) ^ (p - 2)
      = qOf p * (r * x (m - 1) ^ (p - 1)) := by
    rw [← h]; field_simp
  have e1 : x (m - 1) ^ (p - 2) * x (m - 1) = x (m - 1) ^ (p - 1) := by
    rw [rpow_mul_self hx1, show p - 2 + 1 = p - 1 by ring]
  have e2 : x (m - 1) ^ (p - 1) * x (m - 1) = x (m - 1) ^ p := rpow_sub_one_mul_self hx1 p
  rw [vCoef, hidx, div_eq_one_iff_eq hden]
  calc w (m - 2) * x (m - 2) * x (m - 1) ^ (p - 1)
      = (w (m - 2) * x (m - 2) * x (m - 1) ^ (p - 2)) * x (m - 1) := by
        linear_combination (-(w (m - 2) * x (m - 2))) * e1
    _ = qOf p * (r * x (m - 1) ^ (p - 1)) * x (m - 1) := by rw [h2]
    _ = qOf p * r * (x (m - 1) ^ (p - 1) * x (m - 1)) := by ring
    _ = qOf p * r * x (m - 1) ^ p := by rw [e2]

/-- **Item 3, `u k + v (k-1) = 1`.** -/
theorem uCoef_add_vCoef_pred (hs : Stationary p m w x r) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ m - 2) : uCoef p w x r k + vCoef p w x r (k - 1) = 1 := by
  have hp := hs.one_lt_p
  have hm := hs.two_le_m
  have hq := qOf_pos hp
  have hpne : p ≠ 0 := by linarith
  have hqne : qOf p ≠ 0 := ne_of_gt hq
  have hrne : r ≠ 0 := ne_of_gt hs.r_pos
  have hxk : 0 < x k := hs.coord_pos k (by omega)
  have hxk1 : 0 < x (k + 1) := hs.coord_pos (k + 1) (by omega)
  have hxkp : x k ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hxk _)
  have hrx : r * x k ^ p ≠ 0 := mul_ne_zero hrne hxkp
  have hidx : k - 1 + 1 = k := by omega
  have e1 : x k ^ (p - 2) * x k = x k ^ (p - 1) := by
    rw [rpow_mul_self hxk, show p - 2 + 1 = p - 1 by ring]
  have e2 : x k ^ (p - 1) * x k = x k ^ p := rpow_sub_one_mul_self hxk p
  have hmid := stationary_mid hs hk1 hk2
  have key : (1 / p) * (w k * x k * x (k + 1) ^ (p - 1))
      + (1 / qOf p) * (w (k - 1) * x (k - 1) * x k ^ (p - 1)) = r * x k ^ p := by
    linear_combination (x k) * hmid - (1 / qOf p) * (w (k - 1) * x (k - 1)) * e1 + r * e2
  have hu : uCoef p w x r k = (1 / p) * (w k * x k * x (k + 1) ^ (p - 1)) / (r * x k ^ p) := by
    rw [uCoef]; field_simp
  have hv : vCoef p w x r (k - 1)
      = (1 / qOf p) * (w (k - 1) * x (k - 1) * x k ^ (p - 1)) / (r * x k ^ p) := by
    rw [vCoef, hidx]; field_simp
  rw [hu, hv, ← add_div, key, div_self hrx]

/-- The shifted form of the partition of unity: `v k + u (k+1) = 1`. -/
theorem vCoef_add_uCoef_succ (hs : Stationary p m w x r) {k : ℕ} (hk : k + 2 ≤ m - 1) :
    vCoef p w x r k + uCoef p w x r (k + 1) = 1 := by
  have hm := hs.two_le_m
  have h := uCoef_add_vCoef_pred hs (k := k + 1) (by omega) (by omega)
  rw [show k + 1 - 1 = k by omega] at h
  linarith

/-- **Item 3, `u k ≤ 1`.** -/
theorem uCoef_le_one (hs : Stationary p m w x r) {k : ℕ} (hk : k + 1 < m) :
    uCoef p w x r k ≤ 1 := by
  have hm := hs.two_le_m
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0, uCoef_zero hs]
  · have h := uCoef_add_vCoef_pred hs (k := k) hk0 (by omega)
    have hv : 0 < vCoef p w x r (k - 1) := vCoef_pos hs (by omega)
    linarith

/-- **Item 3, `v k ≤ 1`.** -/
theorem vCoef_le_one (hs : Stationary p m w x r) {k : ℕ} (hk : k + 1 < m) :
    vCoef p w x r k ≤ 1 := by
  have hm := hs.two_le_m
  rcases eq_or_lt_of_le (show k + 1 ≤ m - 1 by omega) with he | hlt
  · have hkm : k = m - 2 := by omega
    rw [hkm, vCoef_last hs]
  · have h := vCoef_add_uCoef_succ hs (k := k) (by omega)
    have hu : 0 < uCoef p w x r (k + 1) := uCoef_pos hs (by omega)
    linarith

/-! ## The exponent cancellation -/

/-- **Item 4.**  The heart of the matter: the `x k` exponent `-(p-1)/p + 1/q` and the
`x (k+1)` exponent `(p-1)/p - 1/q` both vanish because `(p-1)/p = 1/q`. -/
theorem rpow_uCoef_mul_rpow_vCoef (hs : Stationary p m w x r) {k : ℕ} (hk : k + 1 < m) :
    (p * uCoef p w x r k) ^ (1 / p) * (qOf p * vCoef p w x r k) ^ (1 / qOf p) = w k / r := by
  have hp := hs.one_lt_p
  have hq := qOf_pos hp
  have hpne : p ≠ 0 := by linarith
  have hqne : qOf p ≠ 0 := ne_of_gt hq
  have hrne : r ≠ 0 := ne_of_gt hs.r_pos
  have hxk : 0 < x k := hs.coord_pos k (by omega)
  have hxk1 : 0 < x (k + 1) := hs.coord_pos (k + 1) hk
  have hwk : 0 < w k := hs.weight_pos k hk
  have hxkp : x k ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hxk _)
  have hxk1p : x (k + 1) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hxk1 _)
  have hTpos : 0 < w k * x k * x (k + 1) ^ (p - 1) / r :=
    div_pos (mul_pos (mul_pos hwk hxk) (Real.rpow_pos_of_pos hxk1 _)) hs.r_pos
  have hu : p * uCoef p w x r k = (w k * x k * x (k + 1) ^ (p - 1) / r) / x k ^ p := by
    rw [uCoef]; field_simp
  have hv : qOf p * vCoef p w x r k
      = (w k * x k * x (k + 1) ^ (p - 1) / r) / x (k + 1) ^ p := by
    rw [vCoef]; field_simp
  have hBne : x k * x (k + 1) ^ (p - 1) ≠ 0 :=
    ne_of_gt (mul_pos hxk (Real.rpow_pos_of_pos hxk1 _))
  rw [hu, hv, Real.div_rpow hTpos.le (Real.rpow_nonneg hxk.le p),
    Real.div_rpow hTpos.le (Real.rpow_nonneg hxk1.le p),
    rpow_p_rpow_inv hp hxk.le, rpow_p_rpow_inv_qOf hp hxk1.le,
    div_mul_div_comm, ← Real.rpow_add hTpos, inv_p_add_inv_qOf hp, Real.rpow_one,
    div_div, mul_comm r (x k * x (k + 1) ^ (p - 1)), ← div_div, mul_assoc, mul_div_assoc,
    div_self hBne, mul_one]

end Coefs

/-! ## The sub-product bound -/

section SubProduct

variable {r : ℝ}

lemma subProduct_le_aux (hs : Stationary p m w x r) (i : ℕ) :
    ∀ j, i + 1 ≤ j → j ≤ m - 1 →
      ∏ k ∈ Finset.Ico i j, (w k / r)
        ≤ (p * uCoef p w x r i) ^ (1 / p)
            * (qOf p * vCoef p w x r (j - 1)) ^ (1 / qOf p) := by
  have hp := hs.one_lt_p
  have hm := hs.two_le_m
  have hq := qOf_pos hp
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro hjm
    rw [Nat.Ico_succ_singleton, Finset.prod_singleton, Nat.add_sub_cancel]
    exact le_of_eq (rpow_uCoef_mul_rpow_vCoef hs (by omega)).symm
  | succ j hj ih =>
    intro hjm
    have hj1 : j ≤ m - 1 := by omega
    have hjlt : j + 1 < m := by omega
    have hupos : 0 < p * uCoef p w x r i :=
      mul_pos (by linarith) (uCoef_pos hs (by omega))
    have hvpos : 0 < qOf p * vCoef p w x r (j - 1) :=
      mul_pos hq (vCoef_pos hs (by omega))
    have hupos' : 0 < p * uCoef p w x r j := mul_pos (by linarith) (uCoef_pos hs (by omega))
    have hvpos' : 0 < qOf p * vCoef p w x r j := mul_pos hq (vCoef_pos hs (by omega))
    have hbracket : (qOf p * vCoef p w x r (j - 1)) ^ (1 / qOf p)
        * (p * uCoef p w x r j) ^ (1 / p) ≤ 1 := by
      have hamgm := Real.geom_mean_le_arith_mean2_weighted (one_div_qOf_nonneg hp)
        (one_div_p_nonneg hp) hvpos.le hupos'.le
        (by rw [add_comm]; exact inv_p_add_inv_qOf hp)
      have hpart := uCoef_add_vCoef_pred hs (k := j) (by omega) (by omega)
      calc (qOf p * vCoef p w x r (j - 1)) ^ (1 / qOf p) * (p * uCoef p w x r j) ^ (1 / p)
          ≤ (1 / qOf p) * (qOf p * vCoef p w x r (j - 1))
            + (1 / p) * (p * uCoef p w x r j) := hamgm
        _ = vCoef p w x r (j - 1) + uCoef p w x r j := by field_simp
        _ = 1 := by linarith
    have h1 : 0 ≤ (p * uCoef p w x r i) ^ (1 / p) := Real.rpow_nonneg hupos.le _
    have h2 : 0 ≤ (qOf p * vCoef p w x r j) ^ (1 / qOf p) := Real.rpow_nonneg hvpos'.le _
    calc ∏ k ∈ Finset.Ico i (j + 1), (w k / r)
        = (∏ k ∈ Finset.Ico i j, (w k / r)) * (w j / r) :=
          Finset.prod_Ico_succ_top (by omega) _
      _ ≤ ((p * uCoef p w x r i) ^ (1 / p) * (qOf p * vCoef p w x r (j - 1)) ^ (1 / qOf p))
            * ((p * uCoef p w x r j) ^ (1 / p) * (qOf p * vCoef p w x r j) ^ (1 / qOf p)) := by
          refine mul_le_mul (ih hj1) (le_of_eq (rpow_uCoef_mul_rpow_vCoef hs hjlt).symm)
            (div_nonneg (hs.weight_pos j hjlt).le hs.r_pos.le) ?_
          exact mul_nonneg h1 (Real.rpow_nonneg hvpos.le _)
      _ = (p * uCoef p w x r i) ^ (1 / p)
            * (((qOf p * vCoef p w x r (j - 1)) ^ (1 / qOf p)
              * (p * uCoef p w x r j) ^ (1 / p)) * (qOf p * vCoef p w x r j) ^ (1 / qOf p)) := by
          ring
      _ ≤ (p * uCoef p w x r i) ^ (1 / p) * (1 * (qOf p * vCoef p w x r j) ^ (1 / qOf p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbracket h2) h1
      _ = (p * uCoef p w x r i) ^ (1 / p)
            * (qOf p * vCoef p w x r (j + 1 - 1)) ^ (1 / qOf p) := by
          rw [one_mul, Nat.add_sub_cancel]

/-- **Item 5.**  The Euler–Lagrange window sub-product inequality. -/
theorem subProduct_le (hs : Stationary p m w x r) {i j : ℕ} (hij : i < j) (hjm : j ≤ m - 1) :
    ∏ k ∈ Finset.Ico i j, (w k / r) ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) := by
  have hp := hs.one_lt_p
  have hm := hs.two_le_m
  have hq := qOf_pos hp
  refine (subProduct_le_aux hs i j hij hjm).trans ?_
  have hui : 0 < uCoef p w x r i := uCoef_pos hs (by omega)
  have hvj : 0 < vCoef p w x r (j - 1) := vCoef_pos hs (by omega)
  have h1 : (p * uCoef p w x r i) ^ (1 / p) ≤ p ^ (1 / p) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (one_div_p_nonneg hp)
    nlinarith [uCoef_le_one hs (show i + 1 < m by omega)]
  have h2 : (qOf p * vCoef p w x r (j - 1)) ^ (1 / qOf p) ≤ qOf p ^ (1 / qOf p) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (one_div_qOf_nonneg hp)
    nlinarith [vCoef_le_one hs (show j - 1 + 1 < m by omega)]
  refine mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) ?_
  exact Real.rpow_nonneg (by linarith) _

end SubProduct

/-! ## `p^(1/p) * q^(1/q) ≤ 2` -/

/-- **Item 6.**  Weighted AM–GM with weights `1/p, 1/q` applied to the values `p, q`. -/
theorem rpow_self_mul_rpow_conj_le_two (hp : 1 < p) :
    p ^ (1 / p) * qOf p ^ (1 / qOf p) ≤ 2 := by
  have hq := qOf_pos hp
  have h := Real.geom_mean_le_arith_mean2_weighted (one_div_p_nonneg hp)
    (one_div_qOf_nonneg hp) (by linarith : (0:ℝ) ≤ p) hq.le (inv_p_add_inv_qOf hp)
  have e1 : (1 / p) * p = 1 := one_div_mul_cancel (by linarith)
  have e2 : (1 / qOf p) * qOf p = 1 := one_div_mul_cancel (ne_of_gt hq)
  rw [e1, e2] at h
  linarith

/-- **Item 6, equality at `p = 2`.** -/
theorem rpow_self_mul_rpow_conj_two :
    (2:ℝ) ^ (1 / (2:ℝ)) * qOf 2 ^ (1 / qOf 2) = 2 := by
  have hq : qOf (2:ℝ) = 2 := by rw [qOf]; norm_num
  rw [hq, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show (1:ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-! ## Positivity of the coordinates of a maximiser -/

/-- Put mass `δ` into the coordinate `z` and rescale all the others. -/
def fill (p : ℝ) (x : ℕ → ℝ) (z : ℕ) (δ : ℝ) : ℕ → ℝ :=
  fun k => if k = z then δ else (1 - δ ^ p) ^ (1 / p) * x k

lemma fill_nonneg (hx0 : ∀ k, 0 ≤ x k) {z : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ^ p ≤ 1)
    (k : ℕ) : 0 ≤ fill p x z δ k := by
  simp only [fill]
  by_cases hk : k = z
  · rw [ite_eq_left hk]; exact hδ0
  · rw [ite_eq_right hk]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (hx0 k)

lemma fill_mem (hp : 1 < p) (hx : x ∈ Sphere p m) {z : ℕ} (hz : z < m) (hxz : x z = 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ^ p ≤ 1) : fill p x z δ ∈ Sphere p m := by
  obtain ⟨h0, hsupp, hsum⟩ := hx
  have hlam0 : (0:ℝ) ≤ 1 - δ ^ p := by linarith
  have hlamp : ((1 - δ ^ p) ^ (1 / p)) ^ p = 1 - δ ^ p := rpow_inv_rpow_p hp hlam0
  refine ⟨fill_nonneg h0 hδ0 hδ1, fun k hk => ?_, ?_⟩
  · simp only [fill]
    rw [ite_eq_right (by omega), hsupp k hk, mul_zero]
  · have hterm : ∀ k ∈ range m, fill p x z δ k ^ p
        = (1 - δ ^ p) * x k ^ p + (if k = z then δ ^ p else 0) := by
      intro k _
      simp only [fill]
      by_cases hk : k = z
      · rw [ite_eq_left hk, ite_eq_left hk, hk, hxz,
          Real.zero_rpow (by linarith : p ≠ 0), mul_zero, zero_add]
      · rw [ite_eq_right hk, ite_eq_right hk, add_zero,
          Real.mul_rpow (Real.rpow_nonneg hlam0 _) (h0 k), hlamp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one,
      Finset.sum_ite_eq' (range m) z (fun _ => δ ^ p), ite_eq_left (mem_range.2 hz)]
    ring

/-- The key lower bound: `F` of the filled point exceeds `(1 - δ^p) F x` by at least the
single summand indexed by `k₀`. -/
lemma F_fill_sub_ge (hp : 1 < p) (hx : x ∈ Sphere p m) (hw : ∀ k, k + 1 < m → 0 ≤ w k)
    {z : ℕ} (hxz : x z = 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ^ p < 1)
    {k₀ : ℕ} (hk₀ : k₀ < m - 1) :
    w k₀ * fill p x z δ k₀ * fill p x z δ (k₀ + 1) ^ (p - 1)
        - (1 - δ ^ p) * (w k₀ * x k₀ * x (k₀ + 1) ^ (p - 1))
      ≤ F p m w (fill p x z δ) - (1 - δ ^ p) * F p m w x := by
  obtain ⟨h0, hsupp, hsum⟩ := hx
  have hlam0 : (0:ℝ) < 1 - δ ^ p := by linarith
  have hlampos : (0:ℝ) < (1 - δ ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hlam0 _
  have hlamp : ((1 - δ ^ p) ^ (1 / p)) ^ p = 1 - δ ^ p := rpow_inv_rpow_p hp hlam0.le
  have hfn := fill_nonneg (p := p) (x := x) (z := z) h0 hδ0 hδ1.le
  have hg : ∀ k ∈ range (m - 1), 0 ≤ (fun k => w k * fill p x z δ k
      * fill p x z δ (k + 1) ^ (p - 1)
      - (1 - δ ^ p) * (w k * x k * x (k + 1) ^ (p - 1))) k := by
    intro k hk
    rw [mem_range] at hk
    have hwk : 0 ≤ w k := hw k (by omega)
    by_cases hkz : k = z
    · have hxk : x k = 0 := by rw [hkz]; exact hxz
      have hfk : fill p x z δ k = δ := by simp only [fill]; rw [ite_eq_left hkz]
      simp only
      rw [hxk, hfk, mul_zero, zero_mul, mul_zero, sub_zero]
      exact mul_nonneg (mul_nonneg hwk hδ0) (Real.rpow_nonneg (hfn (k + 1)) _)
    · by_cases hk1z : k + 1 = z
      · have hxk1 : x (k + 1) = 0 := by rw [hk1z]; exact hxz
        have hfk1 : fill p x z δ (k + 1) = δ := by
          simp only [fill]; rw [ite_eq_left hk1z]
        simp only
        rw [hxk1, hfk1, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero, mul_zero, sub_zero]
        exact mul_nonneg (mul_nonneg hwk (hfn k)) (Real.rpow_nonneg hδ0 _)
      · have hfk : fill p x z δ k = (1 - δ ^ p) ^ (1 / p) * x k := by
          simp only [fill]; rw [ite_eq_right hkz]
        have hfk1 : fill p x z δ (k + 1) = (1 - δ ^ p) ^ (1 / p) * x (k + 1) := by
          simp only [fill]; rw [ite_eq_right hk1z]
        simp only
        rw [hfk, hfk1, Real.mul_rpow hlampos.le (h0 (k + 1))]
        have e : (1 - δ ^ p) ^ (1 / p) * ((1 - δ ^ p) ^ (1 / p)) ^ (p - 1) = 1 - δ ^ p := by
          rw [self_mul_rpow hlampos, sub_add_cancel, hlamp]
        have hrw : w k * ((1 - δ ^ p) ^ (1 / p) * x k)
              * (((1 - δ ^ p) ^ (1 / p)) ^ (p - 1) * x (k + 1) ^ (p - 1))
            = ((1 - δ ^ p) ^ (1 / p) * ((1 - δ ^ p) ^ (1 / p)) ^ (p - 1))
              * (w k * x k * x (k + 1) ^ (p - 1)) := by ring
        rw [hrw, e, sub_self]
  have hsplit : F p m w (fill p x z δ) - (1 - δ ^ p) * F p m w x
      = ∑ k ∈ range (m - 1), (w k * fill p x z δ k * fill p x z δ (k + 1) ^ (p - 1)
          - (1 - δ ^ p) * (w k * x k * x (k + 1) ^ (p - 1))) := by
    rw [F, F, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsplit]
  exact Finset.single_le_sum hg (mem_range.2 hk₀)

/-- No maximiser has a zero coordinate immediately to the left of a positive one. -/
lemma not_max_of_zero_left (hp : 1 < p) (hm : 2 ≤ m) (hw : ∀ k, k + 1 < m → 0 < w k)
    (hx : x ∈ Sphere p m) (hmax : IsMaxOn (F p m w) (Sphere p m) x)
    {a : ℕ} (ha : a + 1 < m) (hxa : x a = 0) (hxa1 : 0 < x (a + 1)) : False := by
  have hr : 0 < F p m w x := max_value_pos hp hm hw hmax
  set r := F p m w x with hrdef
  have hrne : r ≠ 0 := ne_of_gt hr
  have hwa : 0 < w a := hw a ha
  have hC : 0 < w a * x (a + 1) ^ (p - 1) := mul_pos hwa (Real.rpow_pos_of_pos hxa1 _)
  set C := w a * x (a + 1) ^ (p - 1) with hCdef
  set d0 : ℝ := (C / (2 * r)) ^ (1 / (p - 1)) with hd0def
  have hd0 : 0 < d0 := Real.rpow_pos_of_pos (div_pos hC (by linarith)) _
  have hd0pow : d0 ^ (p - 1) = C / (2 * r) := by
    rw [hd0def, ← Real.rpow_mul (le_of_lt (div_pos hC (by linarith))),
      one_div_mul_cancel (by linarith : p - 1 ≠ 0), Real.rpow_one]
  set δ := min ((1 / 2 : ℝ) ^ (1 / p)) (d0 / 2) with hδdef
  have hδpos : 0 < δ := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
  have hδle : δ ≤ (1 / 2 : ℝ) ^ (1 / p) := min_le_left _ _
  have hδd0 : δ ≤ d0 / 2 := min_le_right _ _
  have hδp : δ ^ p ≤ 1 / 2 := by
    have h := Real.rpow_le_rpow hδpos.le hδle (by linarith : (0:ℝ) ≤ p)
    rwa [rpow_inv_rpow_p hp (by norm_num : (0:ℝ) ≤ 1 / 2)] at h
  have hδp1 : δ ^ p < 1 := by linarith
  have hlam0 : (0:ℝ) < 1 - δ ^ p := by linarith
  have hlampos : (0:ℝ) < (1 - δ ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hlam0 _
  have hlamp : ((1 - δ ^ p) ^ (1 / p)) ^ p = 1 - δ ^ p := rpow_inv_rpow_p hp hlam0.le
  have hlamle : (1 - δ ^ p) ^ (1 / p) ≤ 1 :=
    Real.rpow_le_one hlam0.le (by linarith [Real.rpow_nonneg hδpos.le p]) (one_div_p_nonneg hp)
  have hlamhalf : (1:ℝ) / 2 ≤ ((1 - δ ^ p) ^ (1 / p)) ^ (p - 1) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hlampos hlamle (by linarith : p - 1 ≤ p)
    rw [hlamp] at h
    linarith
  have hmem := fill_mem hp hx (show a < m by omega) hxa hδpos.le (by linarith)
  have hle : F p m w (fill p x a δ) ≤ r := hmax hmem
  have hfa : fill p x a δ a = δ := by simp [fill]
  have hfa1 : fill p x a δ (a + 1) = (1 - δ ^ p) ^ (1 / p) * x (a + 1) := by
    simp only [fill]; rw [ite_eq_right (by omega)]
  have hge := F_fill_sub_ge (w := w) hp hx (fun k hk => (hw k hk).le) hxa hδpos.le hδp1
    (show a < m - 1 by omega)
  rw [hfa, hfa1, hxa, mul_zero, zero_mul, mul_zero, sub_zero,
    Real.mul_rpow hlampos.le hxa1.le] at hge
  have hkey : C * δ * ((1 - δ ^ p) ^ (1 / p)) ^ (p - 1) ≤ δ ^ p * r := by
    have e : w a * δ * (((1 - δ ^ p) ^ (1 / p)) ^ (p - 1) * x (a + 1) ^ (p - 1))
        = C * δ * ((1 - δ ^ p) ^ (1 / p)) ^ (p - 1) := by rw [hCdef]; ring
    rw [e] at hge
    nlinarith [hge, hle]
  have hhalf : C * δ * (1 / 2) ≤ C * δ * ((1 - δ ^ p) ^ (1 / p)) ^ (p - 1) := by
    have hCδ : 0 < C * δ := mul_pos hC hδpos
    nlinarith [hlamhalf]
  have esplit : δ ^ (p - 1) * δ = δ ^ p := rpow_sub_one_mul_self hδpos p
  have hstep : δ ^ p * r = (δ ^ (p - 1) * r) * δ := by linear_combination (-r) * esplit
  have h1 : (C * (1 / 2)) * δ ≤ (δ ^ (p - 1) * r) * δ := by
    have h0' := le_trans hhalf hkey
    rw [hstep] at h0'
    linarith
  have hfin : C / 2 ≤ δ ^ (p - 1) * r := by
    have h := le_of_mul_le_mul_right h1 hδpos
    linarith
  have hlt : δ ^ (p - 1) < d0 ^ (p - 1) :=
    Real.rpow_lt_rpow hδpos.le (by linarith) (by linarith)
  rw [hd0pow] at hlt
  have hmul : δ ^ (p - 1) * r < C / (2 * r) * r := mul_lt_mul_of_pos_right hlt hr
  have heq : C / (2 * r) * r = C / 2 := by
    rw [div_mul_eq_mul_div, mul_comm (2:ℝ) r, ← div_div, mul_div_assoc, div_self hrne, mul_one]
  rw [heq] at hmul
  linarith

/-- No maximiser has a zero coordinate immediately to the right of a positive one. -/
lemma not_max_of_zero_right (hp : 1 < p) (hm : 2 ≤ m) (hw : ∀ k, k + 1 < m → 0 < w k)
    (hx : x ∈ Sphere p m) (hmax : IsMaxOn (F p m w) (Sphere p m) x)
    {a : ℕ} (ha : a + 1 < m) (hxa : 0 < x a) (hxa1 : x (a + 1) = 0) : False := by
  have hr : 0 < F p m w x := max_value_pos hp hm hw hmax
  set r := F p m w x with hrdef
  have hrne : r ≠ 0 := ne_of_gt hr
  have hwa : 0 < w a := hw a ha
  set C := w a * x a with hCdef
  have hC : 0 < C := mul_pos hwa hxa
  set δ := min ((1 / 2 : ℝ) ^ (1 / p)) (C / (4 * r)) with hδdef
  have hδpos : 0 < δ :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) _) (div_pos hC (by linarith))
  have hδle : δ ≤ (1 / 2 : ℝ) ^ (1 / p) := min_le_left _ _
  have hδC : δ ≤ C / (4 * r) := min_le_right _ _
  have hδp : δ ^ p ≤ 1 / 2 := by
    have h := Real.rpow_le_rpow hδpos.le hδle (by linarith : (0:ℝ) ≤ p)
    rwa [rpow_inv_rpow_p hp (by norm_num : (0:ℝ) ≤ 1 / 2)] at h
  have hδp1 : δ ^ p < 1 := by linarith
  have hlam0 : (0:ℝ) < 1 - δ ^ p := by linarith
  have hlampos : (0:ℝ) < (1 - δ ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hlam0 _
  have hlamp : ((1 - δ ^ p) ^ (1 / p)) ^ p = 1 - δ ^ p := rpow_inv_rpow_p hp hlam0.le
  have hlamhalf : (1:ℝ) / 2 ≤ (1 - δ ^ p) ^ (1 / p) := by
    rcases le_or_gt ((1:ℝ) / 2) ((1 - δ ^ p) ^ (1 / p)) with h | hcon
    · exact h
    · exfalso
      have h1 : ((1 - δ ^ p) ^ (1 / p)) ^ p < ((1:ℝ) / 2) ^ p :=
        Real.rpow_lt_rpow hlampos.le hcon (by linarith)
      have h2 : ((1:ℝ) / 2) ^ p ≤ (1:ℝ) / 2 := by
        have h := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num) (show (1:ℝ) ≤ p by linarith)
        rwa [Real.rpow_one] at h
      rw [hlamp] at h1
      linarith
  have hmem := fill_mem hp hx (show a + 1 < m by omega) hxa1 hδpos.le (by linarith)
  have hle : F p m w (fill p x (a + 1) δ) ≤ r := hmax hmem
  have hfa : fill p x (a + 1) δ a = (1 - δ ^ p) ^ (1 / p) * x a := by
    simp only [fill]; rw [ite_eq_right (by omega)]
  have hfa1 : fill p x (a + 1) δ (a + 1) = δ := by simp [fill]
  have hge := F_fill_sub_ge (w := w) hp hx (fun k hk => (hw k hk).le) hxa1 hδpos.le hδp1
    (show a < m - 1 by omega)
  rw [hfa, hfa1, hxa1, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero, mul_zero,
    sub_zero] at hge
  have hkey : C * (1 - δ ^ p) ^ (1 / p) * δ ^ (p - 1) ≤ δ ^ p * r := by
    have e : w a * ((1 - δ ^ p) ^ (1 / p) * x a) * δ ^ (p - 1)
        = C * (1 - δ ^ p) ^ (1 / p) * δ ^ (p - 1) := by rw [hCdef]; ring
    rw [e] at hge
    nlinarith [hge, hle]
  have hδpowpos : 0 < δ ^ (p - 1) := Real.rpow_pos_of_pos hδpos _
  have esplit : δ ^ (p - 1) * δ = δ ^ p := rpow_sub_one_mul_self hδpos p
  have hstep : δ ^ p * r = (δ * r) * δ ^ (p - 1) := by linear_combination (-r) * esplit
  have h1 : (C * (1 - δ ^ p) ^ (1 / p)) * δ ^ (p - 1) ≤ (δ * r) * δ ^ (p - 1) := by
    rw [hstep] at hkey
    linarith
  have hfin : C * (1 - δ ^ p) ^ (1 / p) ≤ δ * r := le_of_mul_le_mul_right h1 hδpowpos
  have h2 : C / 2 ≤ C * (1 - δ ^ p) ^ (1 / p) := by nlinarith [hlamhalf, hC]
  have h4 : δ * r ≤ (C / (4 * r)) * r := mul_le_mul_of_nonneg_right hδC hr.le
  have h5 : (C / (4 * r)) * r = C / 4 := by
    rw [div_mul_eq_mul_div, mul_comm (4:ℝ) r, ← div_div, mul_div_assoc, div_self hrne, mul_one]
  rw [h5] at h4
  linarith

/-- **Item 1 (interior maximiser).**  Every coordinate of a maximiser is strictly positive
whenever all the weights are positive.  The proof is by an explicit improving perturbation:
moving a little `ℓ^p`-mass into a vanishing coordinate from a positive neighbour gains
`δ^1` or `δ^(p-1)` while costing only `δ^p`, and `p > 1`. -/
theorem maximiser_coord_pos (hp : 1 < p) (hm : 2 ≤ m) (hw : ∀ k, k + 1 < m → 0 < w k)
    (hx : x ∈ Sphere p m) (hmax : IsMaxOn (F p m w) (Sphere p m) x) :
    ∀ n, n < m → 0 < x n := by
  obtain ⟨h0, hsupp, hsum⟩ := hx
  have hxmem : x ∈ Sphere p m := ⟨h0, hsupp, hsum⟩
  have hadj : ∀ a, a + 1 < m → (x a = 0 ↔ x (a + 1) = 0) := by
    intro a ha
    constructor
    · intro h
      rcases eq_or_lt_of_le (h0 (a + 1)) with he | hlt
      · exact he.symm
      · exact (not_max_of_zero_left hp hm hw hxmem hmax ha h hlt).elim
    · intro h
      rcases eq_or_lt_of_le (h0 a) with he | hlt
      · exact he.symm
      · exact (not_max_of_zero_right hp hm hw hxmem hmax ha hlt h).elim
  have hall : ∀ n, n < m → (x n = 0 ↔ x 0 = 0) := by
    intro n
    induction n with
    | zero => intro _; exact Iff.rfl
    | succ n ih =>
      intro hn
      rw [← hadj n (by omega)]
      exact ih (by omega)
  intro n hn
  rcases eq_or_lt_of_le (h0 n) with he | hlt
  · exfalso
    have hz0 : x 0 = 0 := (hall n hn).mp he.symm
    have hzero : ∀ k ∈ range m, x k ^ p = 0 := by
      intro k hk
      rw [mem_range] at hk
      rw [(hall k hk).mpr hz0, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  · exact hlt

/-- Putting items 1 and 2 together: a maximiser exists, is interior, and satisfies the
Euler–Lagrange equations with multiplier its own value. -/
theorem exists_stationary (hp : 1 < p) (hm : 2 ≤ m) (hw : ∀ k, k + 1 < m → 0 < w k) :
    ∃ y ∈ Sphere p m, IsMaxOn (F p m w) (Sphere p m) y ∧
      Stationary p m w y (F p m w y) := by
  obtain ⟨y, hy, hmax⟩ := exists_isMaxOn_sphere (w := w) hp hm
  exact ⟨y, hy, hmax, stationary_of_maximiser hp hm hw hy hmax
    (maximiser_coord_pos hp hm hw hy hmax)⟩

/-! ## Sharpness of the constant -/

lemma F_two (y : ℕ → ℝ) : F p 2 w y = w 0 * y 0 * y 1 ^ (p - 1) := by
  rw [F]
  norm_num

/-- The maximiser for the window of length two:
`x 0 = (1/p)^(1/p)`, `x 1 = (1/q)^(1/p)`. -/
def sharpPoint (p : ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then (1 / p) ^ (1 / p) else if k = 1 then (1 / qOf p) ^ (1 / p) else 0

lemma sharpPoint_zero : sharpPoint p 0 = (1 / p) ^ (1 / p) := by
  simp [sharpPoint]

lemma sharpPoint_one : sharpPoint p 1 = (1 / qOf p) ^ (1 / p) := by
  simp [sharpPoint]

lemma sharpPoint_mem (hp : 1 < p) : sharpPoint p ∈ Sphere p 2 := by
  have hq := qOf_pos hp
  have hp0 : (0:ℝ) < 1 / p := div_pos one_pos (by linarith)
  have hq0 : (0:ℝ) < 1 / qOf p := div_pos one_pos hq
  refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
  · simp only [sharpPoint]
    by_cases h0 : i = 0
    · rw [ite_eq_left h0]; exact Real.rpow_nonneg hp0.le _
    · rw [ite_eq_right h0]
      by_cases h1 : i = 1
      · rw [ite_eq_left h1]; exact Real.rpow_nonneg hq0.le _
      · rw [ite_eq_right h1]
  · simp only [sharpPoint]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      sharpPoint_zero, sharpPoint_one, rpow_inv_rpow_p hp hp0.le, rpow_inv_rpow_p hp hq0.le]
    exact inv_p_add_inv_qOf hp

lemma F_sharpPoint (hp : 1 < p) :
    F p 2 w (sharpPoint p) = w 0 * ((1 / p) ^ (1 / p) * (1 / qOf p) ^ (1 / qOf p)) := by
  have hq := qOf_pos hp
  have hq0 : (0:ℝ) < 1 / qOf p := div_pos one_pos hq
  have ee : ((1 / qOf p) ^ (1 / p)) ^ (p - 1) = (1 / qOf p) ^ (1 / qOf p) := by
    rw [← Real.rpow_mul hq0.le, one_div_qOf, show 1 / p * (p - 1) = (p - 1) / p by ring]
  rw [F_two, sharpPoint_zero, sharpPoint_one, ee]
  ring

lemma F_le_one_of_sharp_weight (hp : 1 < p) (hw0 : w 0 = p ^ (1 / p) * qOf p ^ (1 / qOf p))
    {y : ℕ → ℝ} (hy : y ∈ Sphere p 2) : F p 2 w y ≤ 1 := by
  obtain ⟨h0, hsupp, hsum⟩ := hy
  have hq := qOf_pos hp
  have hssum : y 0 ^ p + y 1 ^ p = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
    exact hsum
  have hs0 : 0 ≤ y 0 ^ p := Real.rpow_nonneg (h0 0) p
  have hs1 : 0 ≤ y 1 ^ p := Real.rpow_nonneg (h0 1) p
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (one_div_p_nonneg hp)
    (one_div_qOf_nonneg hp) (mul_nonneg hs0 (by linarith : (0:ℝ) ≤ p))
    (mul_nonneg hs1 hq.le) (inv_p_add_inv_qOf hp)
  have e1 : (1 / p) * (y 0 ^ p * p) + (1 / qOf p) * (y 1 ^ p * qOf p)
      = y 0 ^ p + y 1 ^ p := by
    field_simp
  rw [e1, hssum] at hamgm
  rw [Real.mul_rpow hs0 (by linarith : (0:ℝ) ≤ p), Real.mul_rpow hs1 hq.le] at hamgm
  have hA : (y 0 ^ p) ^ (1 / p) = y 0 := rpow_p_rpow_inv hp (h0 0)
  have hB : (y 1 ^ p) ^ (1 / qOf p) = y 1 ^ (p - 1) := rpow_p_rpow_inv_qOf hp (h0 1)
  rw [hA, hB] at hamgm
  rw [F_two, hw0]
  nlinarith [hamgm]

/-- **Item 7 (sharpness).**  For `m = 2` and the single weight
`w 0 = p^(1/p) * q^(1/q)` the maximum of `F` equals `1`, so the sub-product
`∏_{k ∈ [0,1)} (w k / r)` equals `p^(1/p) * q^(1/q)`: the constant in `subProduct_le`
cannot be lowered. -/
theorem subProduct_bound_sharp (hp : 1 < p)
    (hw0 : w 0 = p ^ (1 / p) * qOf p ^ (1 / qOf p)) :
    sharpPoint p ∈ Sphere p 2 ∧ IsMaxOn (F p 2 w) (Sphere p 2) (sharpPoint p) ∧
      F p 2 w (sharpPoint p) = 1 ∧
      ∏ k ∈ Finset.Ico 0 1, (w k / F p 2 w (sharpPoint p))
        = p ^ (1 / p) * qOf p ^ (1 / qOf p) := by
  have hq := qOf_pos hp
  have hp0 : (0:ℝ) < 1 / p := div_pos one_pos (by linarith)
  have hq0 : (0:ℝ) < 1 / qOf p := div_pos one_pos hq
  have hval : F p 2 w (sharpPoint p) = 1 := by
    rw [F_sharpPoint hp, hw0]
    have e1 : p ^ (1 / p) * (1 / p) ^ (1 / p) = 1 := by
      rw [← Real.mul_rpow (by linarith) hp0.le, mul_one_div, div_self (by linarith : p ≠ 0),
        Real.one_rpow]
    have e2 : qOf p ^ (1 / qOf p) * (1 / qOf p) ^ (1 / qOf p) = 1 := by
      rw [← Real.mul_rpow hq.le hq0.le, mul_one_div, div_self (ne_of_gt hq), Real.one_rpow]
    calc p ^ (1 / p) * qOf p ^ (1 / qOf p)
            * ((1 / p) ^ (1 / p) * (1 / qOf p) ^ (1 / qOf p))
        = (p ^ (1 / p) * (1 / p) ^ (1 / p))
            * (qOf p ^ (1 / qOf p) * (1 / qOf p) ^ (1 / qOf p)) := by ring
      _ = 1 := by rw [e1, e2]; norm_num
  have hIco : Finset.Ico (0:ℕ) 1 = {0} := by
    ext k; simp
  refine ⟨sharpPoint_mem hp, ?_, hval, ?_⟩
  · intro y hy
    rw [Set.mem_ofPred_eq, hval]
    exact F_le_one_of_sharp_weight hp hw0 hy
  · rw [hval, hIco, Finset.prod_singleton, div_one, hw0]

/-! ## Sharpness of the constant for every window length `M ≥ 3`

A numerical search is easily fooled here: the optimum is a two-sided boost sitting at the
two ends of the window, and an optimiser that starts in the middle reports that
`p^(1/p) * q^(1/q)` is only approached.  It is in fact attained exactly, for every window
length `M ≥ 3`, by the *two-sidedly boosted window*

`w 0 = p^(1/p)`,  `w k = 1` for `1 ≤ k ≤ M - 3`,  `w (M-2) = q^(1/q)`

(at `M = 3` this is just the pair `(p^(1/p), q^(1/q))`, with no middle block), whose
maximiser is the explicit point

`y 0 = ((1/p)/(M-1))^(1/p)`,  `y k = (1/(M-1))^(1/p)` for `1 ≤ k ≤ M - 2`,
`y (M-1) = ((1/q)/(M-1))^(1/p)`.

The whole argument is Young's inequality applied edge by edge: once as an inequality, to
bound `F` by `1` on the entire nonnegative sphere, and once in its equality case, at the
explicit point.  No calculus and no stationarity theory enters the proof; `Stationary`
appears only in the final conclusion, to connect the example to `subProduct_le`.

* Step 1 is `F_boostedWeight_le_one`.
* Step 2 is `boostedPoint_mem` together with `F_boostedPoint`.
* Step 3 is `subProduct_bound_sharp_of_three_le`.
-/

/-- The two-sidedly boosted window of length `M`: `w 0 = p^(1/p)`, `w k = 1` for
`1 ≤ k ≤ M - 3`, and `w (M-2) = q^(1/q)`.  It is written as a product of two indicator
powers, which makes positivity immediate and lets a single instance of Young's inequality
cover all the edges at once. -/
def boostedWeight (p : ℝ) (M : ℕ) (k : ℕ) : ℝ :=
  (if k = 0 then p else 1) ^ (1 / p) * (if k = M - 2 then qOf p else 1) ^ (1 / qOf p)

lemma boostedWeight_pos (hp : 1 < p) {M : ℕ} (k : ℕ) : 0 < boostedWeight p M k := by
  have hq := qOf_pos hp
  rw [boostedWeight]
  refine mul_pos (Real.rpow_pos_of_pos ?_ _) (Real.rpow_pos_of_pos ?_ _)
  · split_ifs
    · linarith
    · norm_num
  · split_ifs
    · exact hq
    · norm_num

/-- The first weight of the boosted window is `p^(1/p)`. -/
lemma boostedWeight_zero {M : ℕ} (hM : 3 ≤ M) : boostedWeight p M 0 = p ^ (1 / p) := by
  have h : ¬ ((0:ℕ) = M - 2) := by omega
  rw [boostedWeight, ite_eq_left (show (0:ℕ) = 0 from rfl), ite_eq_right h, Real.one_rpow,
    mul_one]

/-- The last weight of the boosted window is `q^(1/q)`. -/
lemma boostedWeight_last {M : ℕ} (hM : 3 ≤ M) :
    boostedWeight p M (M - 2) = qOf p ^ (1 / qOf p) := by
  have h : ¬ (M - 2 = 0) := by omega
  rw [boostedWeight, ite_eq_right h, ite_eq_left (show M - 2 = M - 2 from rfl),
    Real.one_rpow, one_mul]

/-- Every interior weight of the boosted window is `1`. -/
lemma boostedWeight_mid {M : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ M) :
    boostedWeight p M k = 1 := by
  have h0 : ¬ (k = 0) := by omega
  have h2 : ¬ (k = M - 2) := by omega
  rw [boostedWeight, ite_eq_right h0, ite_eq_right h2, Real.one_rpow, Real.one_rpow,
    one_mul]

/-- One edge of Young's inequality, in the single form of which all the edges of the
boosted window are instances: the two values are `c * a^p` and `d * b^p` and the two
weights are `1/p` and `1/q`.  Taking `(c, d) = (p, 1)` gives the boosted first edge,
`(c, d) = (1, 1)` an interior edge and `(c, d) = (1, q)` the boosted last edge. -/
lemma young_edge (hp : 1 < p) {c d a b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    c ^ (1 / p) * d ^ (1 / qOf p) * a * b ^ (p - 1)
      ≤ 1 / p * c * a ^ p + 1 / qOf p * d * b ^ p := by
  have hq := qOf_pos hp
  have hap : (0:ℝ) ≤ a ^ p := Real.rpow_nonneg ha p
  have hbp : (0:ℝ) ≤ b ^ p := Real.rpow_nonneg hb p
  have h := Real.geom_mean_le_arith_mean2_weighted (one_div_p_nonneg hp)
    (one_div_qOf_nonneg hp) (mul_nonneg hc hap) (mul_nonneg hd hbp) (inv_p_add_inv_qOf hp)
  rw [Real.mul_rpow hc hap, Real.mul_rpow hd hbp, rpow_p_rpow_inv hp ha,
    rpow_p_rpow_inv_qOf hp hb] at h
  calc c ^ (1 / p) * d ^ (1 / qOf p) * a * b ^ (p - 1)
      = c ^ (1 / p) * a * (d ^ (1 / qOf p) * b ^ (p - 1)) := by ring
    _ ≤ 1 / p * (c * a ^ p) + 1 / qOf p * (d * b ^ p) := h
    _ = 1 / p * c * a ^ p + 1 / qOf p * d * b ^ p := by ring

/-- Summing the `M - 1` Young bounds of `young_edge` along the boosted window produces
exactly the `ℓ^p` norm: the coefficient of `(y 0)^p` is `1/p + 1/q = 1` because the first
edge is boosted, the coefficient of `(y (M-1))^p` is `1/q + 1/p = 1` because the last edge
is boosted, and every interior `(y k)^p` picks up `1/q` from the edge on its left and
`1/p` from the edge on its right. -/
lemma boosted_bound_sum (hp : 1 < p) {M : ℕ} (hM : 3 ≤ M) (s : ℕ → ℝ) :
    ∑ k ∈ range (M - 1), (1 / p * (if k = 0 then p else 1) * s k
        + 1 / qOf p * (if k = M - 2 then qOf p else 1) * s (k + 1))
      = ∑ j ∈ range M, s j := by
  have hq := qOf_pos hp
  have hpq := inv_p_add_inv_qOf hp
  have ep : 1 / p * p = 1 := one_div_mul_cancel (by linarith : p ≠ 0)
  have eq2 : 1 / qOf p * qOf p = 1 := one_div_mul_cancel (ne_of_gt hq)
  have hterm : ∀ k ∈ range (M - 1),
      (1 / p * (if k = 0 then p else 1) * s k
        + 1 / qOf p * (if k = M - 2 then qOf p else 1) * s (k + 1))
      = (1 / p * s k + 1 / qOf p * s (k + 1))
        + ((if k = 0 then 1 / qOf p * s 0 else 0)
          + (if k = M - 2 then 1 / p * s (M - 1) else 0)) := by
    intro k hk
    rw [mem_range] at hk
    have hA : 1 / p * (if k = 0 then p else 1) * s k
        = 1 / p * s k + (if k = 0 then 1 / qOf p * s 0 else 0) := by
      by_cases h : k = 0
      · rw [ite_eq_left h, ite_eq_left h, h]
        calc 1 / p * p * s 0 = s 0 := by rw [ep, one_mul]
          _ = (1 / p + 1 / qOf p) * s 0 := by rw [hpq, one_mul]
          _ = 1 / p * s 0 + 1 / qOf p * s 0 := by ring
      · rw [ite_eq_right h, ite_eq_right h, mul_one, add_zero]
    have hB : 1 / qOf p * (if k = M - 2 then qOf p else 1) * s (k + 1)
        = 1 / qOf p * s (k + 1) + (if k = M - 2 then 1 / p * s (M - 1) else 0) := by
      by_cases h : k = M - 2
      · have hk1 : k + 1 = M - 1 := by omega
        rw [ite_eq_left h, ite_eq_left h, hk1]
        calc 1 / qOf p * qOf p * s (M - 1) = s (M - 1) := by rw [eq2, one_mul]
          _ = (1 / p + 1 / qOf p) * s (M - 1) := by rw [hpq, one_mul]
          _ = 1 / qOf p * s (M - 1) + 1 / p * s (M - 1) := by ring
      · rw [ite_eq_right h, ite_eq_right h, mul_one, add_zero]
    rw [hA, hB]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq' (range (M - 1)) 0 (fun _ => 1 / qOf p * s 0),
    Finset.sum_ite_eq' (range (M - 1)) (M - 2) (fun _ => 1 / p * s (M - 1)),
    ite_eq_left (mem_range.2 (show 0 < M - 1 by omega)),
    ite_eq_left (mem_range.2 (show M - 2 < M - 1 by omega))]
  have hMs : M - 1 + 1 = M := by omega
  have h1 := Finset.sum_range_succ s (M - 1)
  have h2 := Finset.sum_range_succ' s (M - 1)
  rw [hMs] at h1 h2
  linear_combination (-(1 / p)) * h1 - (1 / qOf p) * h2 + (∑ j ∈ range M, s j) * hpq

/-- **Step 1.**  For the boosted window the functional `F` is bounded by `1` on the whole
nonnegative part of the `ℓ^p` unit sphere.  This is Young's inequality edge by edge. -/
theorem F_boostedWeight_le_one (hp : 1 < p) {M : ℕ} (hM : 3 ≤ M) {y : ℕ → ℝ}
    (hy : y ∈ Sphere p M) : F p M (boostedWeight p M) y ≤ 1 := by
  have hq := qOf_pos hp
  obtain ⟨h0, hsupp, hsum⟩ := hy
  have hedge : ∀ k ∈ range (M - 1),
      boostedWeight p M k * y k * y (k + 1) ^ (p - 1)
        ≤ 1 / p * (if k = 0 then p else 1) * y k ^ p
          + 1 / qOf p * (if k = M - 2 then qOf p else 1) * y (k + 1) ^ p := by
    intro k _
    have hc : (0:ℝ) ≤ (if k = 0 then p else 1) := by
      split_ifs
      · linarith
      · norm_num
    have hd : (0:ℝ) ≤ (if k = M - 2 then qOf p else 1) := by
      split_ifs
      · exact hq.le
      · norm_num
    rw [boostedWeight]
    exact young_edge hp hc hd (h0 k) (h0 (k + 1))
  calc F p M (boostedWeight p M) y
      ≤ ∑ k ∈ range (M - 1), (1 / p * (if k = 0 then p else 1) * y k ^ p
          + 1 / qOf p * (if k = M - 2 then qOf p else 1) * y (k + 1) ^ p) := by
        rw [F]
        exact Finset.sum_le_sum hedge
    _ = ∑ j ∈ range M, y j ^ p := boosted_bound_sum hp hM _
    _ = 1 := hsum

/-- The extremal point of the boosted window of length `M`:
`y 0 = ((1/p)/(M-1))^(1/p)`, `y k = (1/(M-1))^(1/p)` for `1 ≤ k ≤ M - 2`, and
`y (M-1) = ((1/q)/(M-1))^(1/p)`. -/
def boostedPoint (p : ℝ) (M : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then (1 / p * ((M : ℝ) - 1)⁻¹) ^ (1 / p)
  else if k = M - 1 then (1 / qOf p * ((M : ℝ) - 1)⁻¹) ^ (1 / p)
  else if k < M then (((M : ℝ) - 1)⁻¹) ^ (1 / p)
  else 0

lemma boostedPoint_zero {M : ℕ} :
    boostedPoint p M 0 = (1 / p * ((M : ℝ) - 1)⁻¹) ^ (1 / p) := by
  rw [boostedPoint, ite_eq_left (show (0:ℕ) = 0 from rfl)]

lemma boostedPoint_last {M : ℕ} (hM : 3 ≤ M) :
    boostedPoint p M (M - 1) = (1 / qOf p * ((M : ℝ) - 1)⁻¹) ^ (1 / p) := by
  have h : ¬ (M - 1 = 0) := by omega
  rw [boostedPoint, ite_eq_right h, ite_eq_left (show M - 1 = M - 1 from rfl)]

lemma boostedPoint_mid {M : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < M) :
    boostedPoint p M k = (((M : ℝ) - 1)⁻¹) ^ (1 / p) := by
  have h0 : ¬ (k = 0) := by omega
  have h1 : ¬ (k = M - 1) := by omega
  rw [boostedPoint, ite_eq_right h0, ite_eq_right h1,
    ite_eq_left (show k < M by omega)]

lemma boostedPoint_nonneg (hp : 1 < p) {M : ℕ} (hM : 3 ≤ M) (k : ℕ) :
    0 ≤ boostedPoint p M k := by
  have hMR : (3:ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hL : (0:ℝ) ≤ ((M : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  rw [boostedPoint]
  split_ifs
  · exact Real.rpow_nonneg (mul_nonneg (one_div_p_nonneg hp) hL) _
  · exact Real.rpow_nonneg (mul_nonneg (one_div_qOf_nonneg hp) hL) _
  · exact Real.rpow_nonneg hL _
  · exact le_refl 0

/-- **Step 2, the sphere.**  The extremal point lies on the nonnegative `ℓ^p` unit sphere:
its `ℓ^p` mass is `(1/p + (M - 2) + 1/q)/(M - 1) = 1`. -/
theorem boostedPoint_mem (hp : 1 < p) {M : ℕ} (hM : 3 ≤ M) :
    boostedPoint p M ∈ Sphere p M := by
  have hq := qOf_pos hp
  have hMR : (3:ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (0:ℝ) < (M : ℝ) - 1 := by linarith
  have hL : (0:ℝ) < ((M : ℝ) - 1)⁻¹ := inv_pos.2 hM1
  refine ⟨boostedPoint_nonneg hp hM, fun i hi => ?_, ?_⟩
  · have h0 : ¬ (i = 0) := by omega
    have h1 : ¬ (i = M - 1) := by omega
    have h2 : ¬ (i < M) := by omega
    rw [boostedPoint, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
  · have hzero : boostedPoint p M 0 ^ p = 1 / p * ((M : ℝ) - 1)⁻¹ := by
      rw [boostedPoint_zero, rpow_inv_rpow_p hp (mul_nonneg (one_div_p_nonneg hp) hL.le)]
    have hlast : boostedPoint p M (M - 1) ^ p = 1 / qOf p * ((M : ℝ) - 1)⁻¹ := by
      rw [boostedPoint_last hM,
        rpow_inv_rpow_p hp (mul_nonneg (one_div_qOf_nonneg hp) hL.le)]
    have hmid : ∀ k ∈ range (M - 2), boostedPoint p M (k + 1) ^ p = ((M : ℝ) - 1)⁻¹ := by
      intro k hk
      rw [mem_range] at hk
      rw [boostedPoint_mid (by omega) (by omega), rpow_inv_rpow_p hp hL.le]
    have hcast : (((M - 2 : ℕ)) : ℝ) = (M : ℝ) - 2 := by
      rw [Nat.cast_sub (show 2 ≤ M by omega)]
      norm_num
    have hMs : M - 1 + 1 = M := by omega
    have hMs2 : M - 2 + 1 = M - 1 := by omega
    have h1 := Finset.sum_range_succ (fun j => boostedPoint p M j ^ p) (M - 1)
    have h2 := Finset.sum_range_succ' (fun j => boostedPoint p M j ^ p) (M - 2)
    rw [hMs] at h1
    rw [hMs2] at h2
    rw [h1, h2, Finset.sum_congr rfl hmid, Finset.sum_const, card_range, nsmul_eq_mul,
      hcast, hzero, hlast]
    have e : ((M : ℝ) - 1) * ((M : ℝ) - 1)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hM1)
    linear_combination ((M : ℝ) - 1)⁻¹ * inv_p_add_inv_qOf hp + e

/-- The equality case of Young's inequality, in the exact shape in which every edge of the
boosted window realises it.  With `c * α = 1` and `d * β = 1` the two Young values
`c * ((α L)^(1/p))^p = L` and `d * ((β L)^(1/p))^p = L` coincide, which is precisely the
condition `a^p = b^q` for equality in `a * b ≤ a^p/p + b^q/q`; the computation below is
that coincidence, carried out directly. -/
lemma boosted_term (hp : 1 < p) {c d α β L a b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hcα : c * α = 1) (hdβ : d * β = 1)
    (ha : a = (α * L) ^ (1 / p)) (hb : b = (β * L) ^ (1 / p)) :
    c ^ (1 / p) * d ^ (1 / qOf p) * a * b ^ (p - 1) = L := by
  have hq := qOf_pos hp
  have hαL : (0:ℝ) ≤ α * L := mul_nonneg hα hL.le
  have hβL : (0:ℝ) ≤ β * L := mul_nonneg hβ hL.le
  have hbb : ((β * L) ^ (1 / p)) ^ (p - 1) = (β * L) ^ (1 / qOf p) := by
    rw [← Real.rpow_mul hβL, one_div_qOf, show 1 / p * (p - 1) = (p - 1) / p by ring]
  rw [ha, hb, hbb]
  calc c ^ (1 / p) * d ^ (1 / qOf p) * (α * L) ^ (1 / p) * (β * L) ^ (1 / qOf p)
      = (c * (α * L)) ^ (1 / p) * (d * (β * L)) ^ (1 / qOf p) := by
        rw [Real.mul_rpow hc hαL, Real.mul_rpow hd hβL]
        ring
    _ = L ^ (1 / p) * L ^ (1 / qOf p) := by
        rw [show c * (α * L) = c * α * L by ring, show d * (β * L) = d * β * L by ring,
          hcα, hdβ, one_mul]
    _ = L := by rw [← Real.rpow_add hL, inv_p_add_inv_qOf hp, Real.rpow_one]

/-- **Step 2, the value.**  At the extremal point every one of the `M - 1` edges of the
boosted window contributes exactly `1/(M-1)`, so `F = 1`: Young's inequality is an equality
at each edge. -/
theorem F_boostedPoint (hp : 1 < p) {M : ℕ} (hM : 3 ≤ M) :
    F p M (boostedWeight p M) (boostedPoint p M) = 1 := by
  have hq := qOf_pos hp
  have hpne : p ≠ 0 := by linarith
  have hqne : qOf p ≠ 0 := ne_of_gt hq
  have hMR : (3:ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (0:ℝ) < (M : ℝ) - 1 := by linarith
  have hL : (0:ℝ) < ((M : ℝ) - 1)⁻¹ := inv_pos.2 hM1
  have hterm : ∀ k ∈ range (M - 1),
      boostedWeight p M k * boostedPoint p M k * boostedPoint p M (k + 1) ^ (p - 1)
        = ((M : ℝ) - 1)⁻¹ := by
    intro k hk
    rw [mem_range] at hk
    rw [boostedWeight]
    by_cases h0 : k = 0
    · have hne : ¬ (k = M - 2) := by omega
      rw [ite_eq_left h0, ite_eq_right hne]
      refine boosted_term (c := p) (d := 1) (α := 1 / p) (β := 1) hp
        (by linarith) zero_le_one (one_div_p_nonneg hp) zero_le_one hL (by field_simp)
        (by norm_num) ?_ ?_
      · rw [h0]
        exact boostedPoint_zero
      · rw [one_mul, h0]
        exact boostedPoint_mid (by omega) (by omega)
    · by_cases h2 : k = M - 2
      · have hk1 : k + 1 = M - 1 := by omega
        rw [ite_eq_right h0, ite_eq_left h2]
        refine boosted_term (c := 1) (d := qOf p) (α := 1) (β := 1 / qOf p) hp
          zero_le_one hq.le zero_le_one (one_div_qOf_nonneg hp) hL (by norm_num)
          (by field_simp) ?_ ?_
        · rw [one_mul]
          exact boostedPoint_mid (by omega) (by omega)
        · rw [hk1]
          exact boostedPoint_last hM
      · rw [ite_eq_right h0, ite_eq_right h2]
        refine boosted_term (c := 1) (d := 1) (α := 1) (β := 1) hp
          zero_le_one zero_le_one zero_le_one zero_le_one hL (by norm_num)
          (by norm_num) ?_ ?_
        · rw [one_mul]
          exact boostedPoint_mid (by omega) (by omega)
        · rw [one_mul]
          exact boostedPoint_mid (by omega) (by omega)
  have hcast : (((M - 1 : ℕ)) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
  rw [F, Finset.sum_congr rfl hterm, Finset.sum_const, card_range, nsmul_eq_mul, hcast,
    mul_inv_cancel₀ (ne_of_gt hM1)]

/-- **Step 3: the constant `p^(1/p) * q^(1/q)` is attained for every `M ≥ 3`.**

For `M ≥ 3` nodes and the two-sidedly boosted window `boostedWeight p M` the maximum of `F`
on the nonnegative part of the `ℓ^p` unit sphere is exactly `1`, attained at the explicit
point `boostedPoint p M`; consequently the Euler–Lagrange data `Stationary` holds with
multiplier `r = 1`, and the full window sub-product

`∏_{k ∈ [0, M-1)} (w k / r) = p^(1/p) * 1 * ⋯ * 1 * q^(1/q) = p^(1/p) * q^(1/q)`

meets the bound of `subProduct_le` with equality.  So the constant of `subProduct_le` is
attained — not merely approached — for every window length `M ≥ 3`, exactly as it already
was for `M = 2` in `subProduct_bound_sharp`.

Everything here is proved outright; there is no hypothesis standing in for a missing
proof. -/
theorem subProduct_bound_sharp_of_three_le (hp : 1 < p) {M : ℕ} (hM : 3 ≤ M) :
    boostedPoint p M ∈ Sphere p M ∧
      IsMaxOn (F p M (boostedWeight p M)) (Sphere p M) (boostedPoint p M) ∧
      F p M (boostedWeight p M) (boostedPoint p M) = 1 ∧
      Stationary p M (boostedWeight p M) (boostedPoint p M) 1 ∧
      ∏ k ∈ Finset.Ico 0 (M - 1),
          (boostedWeight p M k / F p M (boostedWeight p M) (boostedPoint p M))
        = p ^ (1 / p) * qOf p ^ (1 / qOf p) := by
  have hq := qOf_pos hp
  have hmem := boostedPoint_mem hp hM
  have hval := F_boostedPoint hp hM
  have hmax : IsMaxOn (F p M (boostedWeight p M)) (Sphere p M) (boostedPoint p M) := by
    intro y hy
    rw [Set.mem_ofPred_eq, hval]
    exact F_boostedWeight_le_one hp hM hy
  have hwpos : ∀ k, k + 1 < M → 0 < boostedWeight p M k := fun k _ => boostedWeight_pos hp k
  have hstat : Stationary p M (boostedWeight p M) (boostedPoint p M) 1 := by
    have h := stationary_of_maximiser hp (by omega) hwpos hmem hmax
      (maximiser_coord_pos hp (by omega) hwpos hmem hmax)
    rwa [hval] at h
  refine ⟨hmem, hmax, hval, hstat, ?_⟩
  have hone : ∀ k ∈ range (M - 1), boostedWeight p M k / (1:ℝ)
      = (if k = 0 then p ^ (1 / p) else 1)
        * (if k = M - 2 then qOf p ^ (1 / qOf p) else 1) := by
    intro k _
    rw [div_one, boostedWeight]
    congr 1
    · by_cases h : k = 0
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Real.one_rpow]
    · by_cases h : k = M - 2
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Real.one_rpow]
  rw [hval, ← Finset.range_eq_Ico, Finset.prod_congr rfl hone, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' (range (M - 1)) 0 (fun _ => p ^ (1 / p)),
    Finset.prod_ite_eq' (range (M - 1)) (M - 2) (fun _ => qOf p ^ (1 / qOf p)),
    ite_eq_left (mem_range.2 (show 0 < M - 1 by omega)),
    ite_eq_left (mem_range.2 (show M - 2 < M - 1 by omega))]

end

end EulerLagrangeSubProduct
end LpShiftYoungEulerLagrange
