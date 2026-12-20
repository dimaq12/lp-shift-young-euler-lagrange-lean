/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LpShiftYoungEulerLagrange.LpSpatialNumericalRange

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Young's inequality for boosted truncated weighted shifts on `ℓ_p^n`

Fix `1 < p < ∞` and let `q = p/(p-1)` be the Hölder conjugate exponent.  For a weight sequence
`w : ℕ → ℝ` the *truncated weighted forward shift* `S_w` on `ℓ_p^n` is the `n × n` matrix with
`S_w e_j = w j • e_{j+1}` for `j + 1 < n` and `S_w e_{n-1} = 0`; see `shiftMat`.

This file proves four things about the two *boosted* weight sequences

* `boostFirstW p = (p^{1/p}, 1, 1, …)` and
* `boostLastW q n = (1, …, 1, q^{1/q})`  (the boost sits on the weight `w_{n-2}`),

all with respect to the spatial numerical range `spatialRangeN` of
`LpShiftYoungEulerLagrange.LpSpatialNumericalRange`, i.e. the set
`W(T) = {⟨T x, J x⟩ : ∑_j |x_j|^p = 1}` with `J x = (dualC p (x_j))_j`,
`dualC p z = z̄ |z|^{p-2}`.

## Main results

1. `norm_pairingN_boostFirst_le`, `spatialRangeN_boostFirst_subset_closedBall`:
   **the boosted-first Young inclusion.**  For `w = (p^{1/p}, 1, 1, …)` and every `x` with
   `∑_{j<n} |x_j|^p = 1` one has `|⟨S_w x, J x⟩| ≤ 1`, hence
   `W(S_w) ⊆ closedBall 0 1`.  The proof is Young's inequality termwise
   (`young_edge_boost_first`, `young_edge`) followed by the coefficient count
   `boostFirst_edge_sum_le`: the coefficient of `|x_0|^p` is `1`, of each `|x_j|^p` with
   `1 ≤ j ≤ n-2` is `1/q + 1/p = 1`, and of `|x_{n-1}|^p` is `1/q ≤ 1`.
2. `norm_pairingN_boostLast_le`, `spatialRangeN_boostLast_subset_closedBall`: **the dual,
   boosted-last inclusion**, with the boosted term handled by `young_edge_boost_last`
   (`|x_{n-2}| · (q^{1/q} |x_{n-1}|^{p-1}) ≤ (1/p)|x_{n-2}|^p + |x_{n-1}|^p`) and the
   coefficient count `boostLast_edge_sum_le`.  The two counts are *not* related by a one-line
   duality in this formalisation and are carried out separately.
3. `boostFirst_pow_mulVec_e0`, `boostFirst_column_eq_smul`, `boostFirst_poly_column`:
   **exact entry amplification.**  `S_w^k e_0 = p^{1/p} • e_k` for every `k ≥ 1`, hence for every
   polynomial `f` with zero constant term `f(S_w) e_0 = p^{1/p} • f(S_1) e_0`, where `S_1` is the
   unweighted truncated shift (`unitShiftMat`).  Stated as an identity on the first column.
4. `one_lt_boostFactor`, `boostFactor_le_mul`: **the boost factor exceeds one.**  With
   `m = min p q` one has `1 < m^{1/m}` and `m^{1/m} ≤ p^{1/p} · q^{1/q}`.

## Positivity of the boost excess at all `1 < p < ∞`

Because `m = min p q` lies in `(1, 2]` for every `p > 1` (see `one_lt_boostExp` and
`boostExp_le_two`), the inequality `1 < m^{1/m}` holds for *every* `1 < p < ∞` without needing
`p ≠ 2`: at `p = 2` one has `m = 2` and `m^{1/m} = √2 > 1`.  In the companion module
`LpShiftYoungEulerLagrange.TaperedChirpAsymptotics`, these boosted weights are paired with a
shifted Gaussian-tapered quadratic chirp to prove the asymptotic lower bound `m^{1/m} ≤ Λ_ws(p)`
and strict non-extremality of the unweighted truncated shift.
-/

open Real Complex
open LpShiftYoungEulerLagrange.LpSpatialNumericalRange

namespace LpShiftYoungEulerLagrange.YoungBoostedShift

noncomputable section

/-! ### The truncated weighted shift as a matrix -/

/-- Zero-extension of a vector on `Fin n` to a sequence indexed by `ℕ`. -/
def ext0 (n : ℕ) (x : Fin n → ℂ) : ℕ → ℂ := fun k => if h : k < n then x ⟨k, h⟩ else 0

@[simp] lemma ext0_coe {n : ℕ} (x : Fin n → ℂ) (i : Fin n) : ext0 n x (i : ℕ) = x i := by
  simp [ext0, i.isLt]

lemma ext0_of_le {n k : ℕ} (x : Fin n → ℂ) (h : n ≤ k) : ext0 n x k = 0 := by
  simp [ext0, Nat.not_lt.2 h]

lemma ext0_of_lt {n k : ℕ} (x : Fin n → ℂ) (h : k < n) : ext0 n x k = x ⟨k, h⟩ := by
  simp [ext0, h]

/-- The `n × n` truncated weighted forward shift: `e_j ↦ w j • e_{j+1}`, and `e_{n-1} ↦ 0`. -/
def shiftMat (n : ℕ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (j : ℕ) + 1 = (i : ℕ) then ((w j : ℝ) : ℂ) else 0

@[simp] lemma shiftMat_apply (n : ℕ) (w : ℕ → ℝ) (i j : Fin n) :
    shiftMat n w i j = if (j : ℕ) + 1 = (i : ℕ) then ((w j : ℝ) : ℂ) else 0 := rfl

/-- The unweighted truncated shift `S_1` on `ℓ_p^n`. -/
def unitShiftMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := shiftMat n (fun _ => 1)

lemma shiftMat_mulVec_eq (n : ℕ) (w : ℕ → ℝ) (v : Fin n → ℂ) (i : Fin n) :
    (shiftMat n w).mulVec v i
      = ∑ j : Fin n, (if (j : ℕ) + 1 = (i : ℕ) then ((w j : ℝ) : ℂ) else 0) * v j := by
  simp [Matrix.mulVec, dotProduct]

/-- The first row of a truncated weighted shift is zero. -/
lemma shiftMat_mulVec_zero (n : ℕ) (w : ℕ → ℝ) (v : Fin n → ℂ) (i : Fin n) (hi : (i : ℕ) = 0) :
    (shiftMat n w).mulVec v i = 0 := by
  rw [shiftMat_mulVec_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
  simp [this]

/-- Row `m + 1` of a truncated weighted shift picks out `w m · v m`. -/
lemma shiftMat_mulVec_succ (n : ℕ) (w : ℕ → ℝ) (v : Fin n → ℂ) (i : Fin n) (m : ℕ)
    (hi : (i : ℕ) = m + 1) :
    (shiftMat n w).mulVec v i = ((w m : ℝ) : ℂ) * ext0 n v m := by
  rw [shiftMat_mulVec_eq]
  have h1 : ∀ j : Fin n,
      (if (j : ℕ) + 1 = (i : ℕ) then ((w j : ℝ) : ℂ) else 0) * v j
        = (fun k : ℕ => if k = m then ((w k : ℝ) : ℂ) * ext0 n v k else 0) (j : ℕ) := by
    intro j
    by_cases hj : (j : ℕ) = m
    · have hv : ext0 n v m = v j := by rw [← hj, ext0_coe]
      simp [hj, hi, hv]
    · have : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
      simp [hj, this]
  rw [Finset.sum_congr rfl fun j _ => h1 j,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => if k = m then ((w k : ℝ) : ℂ) * ext0 n v k else 0) n,
    Finset.sum_ite_eq' (Finset.range n) m (fun k : ℕ => ((w k : ℝ) : ℂ) * ext0 n v k)]
  by_cases hm : m < n
  · simp [Finset.mem_range, hm]
  · have : ext0 n v m = 0 := ext0_of_le v (Nat.not_lt.1 hm)
    simp [Finset.mem_range, hm, this]

/-! ### The pairing of a truncated weighted shift -/

lemma norm_dualC {p : ℝ} (hp : 1 < p) (z : ℂ) : ‖dualC p z‖ = ‖z‖ ^ (p - 1) := by
  have h1 : ‖starRingEnd ℂ z‖ = ‖z‖ := by simp
  rw [dualC, norm_mul, h1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
    rpow_mul_self_sub_two hp (norm_nonneg z)]

/-- The spatial pairing of a truncated weighted shift is the "edge sum"
`∑_j w_j x_j · dualC p (x_{j+1})`. -/
theorem pairingN_shiftMat (p : ℝ) (n : ℕ) (w : ℕ → ℝ) (x : Fin n → ℂ) :
    pairingN p (shiftMat n w) x
      = ∑ j ∈ Finset.range n, ((w j : ℝ) : ℂ) * ext0 n x j * dualC p (ext0 n x (j + 1)) := by
  have h1 : pairingN p (shiftMat n w) x
      = ∑ i : Fin n, ∑ j : Fin n,
          (if (j : ℕ) + 1 = (i : ℕ) then ((w j : ℝ) : ℂ) else 0) * x j * dualC p (x i) := by
    unfold pairingN
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shiftMat_mulVec_eq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dualC]
    ring
  rw [h1, Finset.sum_comm]
  have h2 : ∀ j : Fin n,
      (∑ i : Fin n, (if (j : ℕ) + 1 = (i : ℕ) then ((w j : ℝ) : ℂ) else 0) * x j * dualC p (x i))
        = (fun k : ℕ => ((w k : ℝ) : ℂ) * ext0 n x k * dualC p (ext0 n x (k + 1))) (j : ℕ) := by
    intro j
    have h3 : ∀ i : Fin n,
        (if (j : ℕ) + 1 = (i : ℕ) then ((w j : ℝ) : ℂ) else 0) * x j * dualC p (x i)
          = (fun k : ℕ => if (j : ℕ) + 1 = k then
              ((w j : ℝ) : ℂ) * ext0 n x (j : ℕ) * dualC p (ext0 n x k) else 0) (i : ℕ) := by
      intro i
      by_cases hi : (j : ℕ) + 1 = (i : ℕ)
      · have : ext0 n x (i : ℕ) = x i := ext0_coe x i
        simp [hi, this, ext0_coe]
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => h3 i,
      Fin.sum_univ_eq_sum_range (fun k : ℕ => if (j : ℕ) + 1 = k then
        ((w j : ℝ) : ℂ) * ext0 n x (j : ℕ) * dualC p (ext0 n x k) else 0) n,
      Finset.sum_ite_eq (Finset.range n) ((j : ℕ) + 1)
        (fun k : ℕ => ((w j : ℝ) : ℂ) * ext0 n x (j : ℕ) * dualC p (ext0 n x k))]
    by_cases hj : (j : ℕ) + 1 < n
    · simp [Finset.mem_range, hj]
    · have h4 : ext0 n x ((j : ℕ) + 1) = 0 := ext0_of_le x (Nat.not_lt.1 hj)
      simp [Finset.mem_range, hj, h4, dualC_zero]
  rw [Finset.sum_congr rfl fun j _ => h2 j,
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ => ((w k : ℝ) : ℂ) * ext0 n x k * dualC p (ext0 n x (k + 1))) n]

/-- The modulus of the pairing is bounded by the absolute edge sum. -/
theorem norm_pairingN_le_edge_sum {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℝ) (x : Fin n → ℂ) :
    ‖pairingN p (shiftMat n w) x‖
      ≤ ∑ j ∈ Finset.range n, |w j| * ‖ext0 n x j‖ * ‖ext0 n x (j + 1)‖ ^ (p - 1) := by
  rw [pairingN_shiftMat]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, norm_mul, norm_dualC hp, Complex.norm_real, Real.norm_eq_abs]

/-- The `ℓ_p`-mass of a vector equals the mass of its zero-extension. -/
lemma sum_ext0_rpow (p : ℝ) (n : ℕ) (x : Fin n → ℂ) :
    ∑ j ∈ Finset.range n, ‖ext0 n x j‖ ^ p = ∑ j, ‖x j‖ ^ p := by
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ‖ext0 n x k‖ ^ p) n]
  exact Finset.sum_congr rfl fun j _ => by rw [ext0_coe]

/-! ### Young's inequality for a single edge -/

section Young

variable {p q : ℝ}

/-- `(p^{1/p})^p = p`. -/
lemma rpow_inv_self (hp : 0 < p) : (p ^ (1 / p)) ^ p = p := rpow_rpow_inv' hp hp.le

/-- The unboosted edge estimate `a b^{p-1} ≤ a^p/p + b^p/q`. -/
lemma young_edge (hpq : p.HolderConjugate q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ (p - 1) ≤ a ^ p / p + b ^ p / q := by
  have h := Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hb (p - 1)) hpq
  rwa [← Real.rpow_mul hb, hpq.sub_one_mul_conj] at h

/-- The boosted-first edge estimate
`p^{1/p} a b^{p-1} = (p^{1/p} a)(b^{p/q}) ≤ (p^{1/p}a)^p/p + (b^{p/q})^q/q = a^p + b^p/q`. -/
lemma young_edge_boost_first (hpq : p.HolderConjugate q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p ^ (1 / p) * a * b ^ (p - 1) ≤ a ^ p + b ^ p / q := by
  have hp0 : (0 : ℝ) < p := hpq.pos
  have hq0 : (0 : ℝ) < q := hpq.symm.pos
  have hA : (0 : ℝ) ≤ p ^ (1 / p) * a := mul_nonneg (Real.rpow_nonneg hp0.le _) ha
  have h := Real.young_inequality_of_nonneg hA (Real.rpow_nonneg hb (p - 1)) hpq
  rw [← Real.rpow_mul hb, hpq.sub_one_mul_conj,
    Real.mul_rpow (Real.rpow_nonneg hp0.le _) ha, rpow_inv_self hp0] at h
  have hfin : p * a ^ p / p + b ^ p / q = a ^ p + b ^ p / q := by
    field_simp
  linarith

/-- The boosted-last edge estimate
`a (q^{1/q} b^{p-1}) ≤ a^p/p + (q^{1/q} b^{p/q})^q/q = a^p/p + b^p`. -/
lemma young_edge_boost_last (hpq : p.HolderConjugate q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q ^ (1 / q) * a * b ^ (p - 1) ≤ a ^ p / p + b ^ p := by
  have hp0 : (0 : ℝ) < p := hpq.pos
  have hq0 : (0 : ℝ) < q := hpq.symm.pos
  have hB : (0 : ℝ) ≤ q ^ (1 / q) * b ^ (p - 1) :=
    mul_nonneg (Real.rpow_nonneg hq0.le _) (Real.rpow_nonneg hb _)
  have h := Real.young_inequality_of_nonneg ha hB hpq
  rw [Real.mul_rpow (Real.rpow_nonneg hq0.le _) (Real.rpow_nonneg hb _), rpow_inv_self hq0,
    ← Real.rpow_mul hb, hpq.sub_one_mul_conj] at h
  have hswap : q ^ (1 / q) * a * b ^ (p - 1) = a * (q ^ (1 / q) * b ^ (p - 1)) := by ring
  have hfin : a ^ p / p + q * b ^ p / q = a ^ p / p + b ^ p := by field_simp
  rw [hswap]
  linarith

end Young

/-! ### The boosted weight sequences -/

/-- The boosted-first weight sequence `(p^{1/p}, 1, 1, …)`. -/
def boostFirstW (p : ℝ) : ℕ → ℝ := fun j => if j = 0 then p ^ (1 / p) else 1

/-- The boosted-last weight sequence `(1, …, 1, q^{1/q})` for size `n`: the boost sits on the
weight `w_{n-2}`, the last weight that is not annihilated by the truncation. -/
def boostLastW (q : ℝ) (n : ℕ) : ℕ → ℝ := fun j => if j + 2 = n then q ^ (1 / q) else 1

@[simp] lemma boostFirstW_zero (p : ℝ) : boostFirstW p 0 = p ^ (1 / p) := by simp [boostFirstW]

lemma boostFirstW_of_ne (p : ℝ) {j : ℕ} (hj : j ≠ 0) : boostFirstW p j = 1 := by
  simp [boostFirstW, hj]

lemma boostLastW_self (q : ℝ) (k : ℕ) : boostLastW q (k + 2) k = q ^ (1 / q) := by
  simp [boostLastW]

lemma boostLastW_of_ne (q : ℝ) {n j : ℕ} (hj : j + 2 ≠ n) : boostLastW q n j = 1 := by
  simp [boostLastW, hj]

/-! ### The coefficient counts -/

/-- Index-shift identity for sums over `Finset.range`. -/
lemma sum_range_shift (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.range n, f j + f n - f 0 := by
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  linarith

section Count

variable {p q : ℝ}

/-- **Coefficient count for the boosted-first weight.**  For every nonnegative sequence `g`
vanishing at `n`, the boosted edge sum is bounded by the `ℓ_p`-mass: the coefficient of `g_0^p`
is `1/p + 1/q = 1`, of each `g_j^p` with `1 ≤ j ≤ n-1` is `1/p + 1/q = 1`, and the extra term
`g_n^p/q` vanishes. -/
theorem boostFirst_edge_sum_le (hpq : p.HolderConjugate q) (n : ℕ) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, boostFirstW p j * g j * g (j + 1) ^ (p - 1)
      ≤ ∑ j ∈ Finset.range n, g j ^ p := by
  have hp0 : (0 : ℝ) < p := hpq.pos
  have hq0 : (0 : ℝ) < q := hpq.symm.pos
  have hdiv : ∀ t : ℝ, t / p + t / q = t := by
    intro t
    have h : t / p + t / q = t * (p⁻¹ + q⁻¹) := by ring
    rw [h, hpq.inv_add_inv_eq_one, mul_one]
  have key : ∀ j : ℕ, boostFirstW p j * g j * g (j + 1) ^ (p - 1)
      ≤ g j ^ p / p + g (j + 1) ^ p / q + (if j = 0 then g 0 ^ p / q else 0) := by
    intro j
    rcases eq_or_ne j 0 with hj | hj
    · subst hj
      have hif : (if (0 : ℕ) = 0 then g 0 ^ p / q else 0) = g 0 ^ p / q := by simp
      rw [hif, boostFirstW_zero]
      have h := young_edge_boost_first hpq (hg 0) (hg 1)
      have h2 : g 0 ^ p / p + g 0 ^ p / q = g 0 ^ p := hdiv _
      linarith
    · have hif : (if j = 0 then g 0 ^ p / q else 0) = 0 := by simp [hj]
      rw [hif, add_zero, boostFirstW_of_ne p hj, one_mul]
      exact young_edge hpq (hg j) (hg (j + 1))
  refine (Finset.sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hmem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.2 hn
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ j ∈ Finset.range n, g j ^ p / p = (∑ j ∈ Finset.range n, g j ^ p) / p :=
    (Finset.sum_div _ _ _).symm
  have e2 : ∑ j ∈ Finset.range n, g (j + 1) ^ p / q
      = (∑ j ∈ Finset.range n, g (j + 1) ^ p) / q := (Finset.sum_div _ _ _).symm
  have e3 : ∑ j ∈ Finset.range n, (if j = 0 then g 0 ^ p / q else 0) = g 0 ^ p / q := by
    rw [Finset.sum_ite_eq' (Finset.range n) 0 (fun _ : ℕ => g 0 ^ p / q)]
    simp [hmem]
  have e4 : ∑ j ∈ Finset.range n, g (j + 1) ^ p
      = (∑ j ∈ Finset.range n, g j ^ p) + g n ^ p - g 0 ^ p :=
    sum_range_shift n (fun k => g k ^ p)
  have hgn0 : g n ^ p = 0 := by rw [hgn, Real.zero_rpow hp0.ne']
  rw [e1, e2, e3, e4, hgn0]
  have hfin : (∑ j ∈ Finset.range n, g j ^ p) / p
      + ((∑ j ∈ Finset.range n, g j ^ p) + 0 - g 0 ^ p) / q + g 0 ^ p / q
      = (∑ j ∈ Finset.range n, g j ^ p) / p + (∑ j ∈ Finset.range n, g j ^ p) / q := by
    field_simp
    ring
  rw [hfin, hdiv]

/-- **Coefficient count for the boosted-last weight.**  For every nonnegative sequence `g`
vanishing from `n` on, the boosted edge sum is bounded by the `ℓ_p`-mass; in fact it is at most
`(∑ g_j^p) - g_0^p/q`. -/
theorem boostLast_edge_sum_le (hpq : p.HolderConjugate q) (n : ℕ) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hgn : ∀ k, n ≤ k → g k = 0) :
    ∑ j ∈ Finset.range n, boostLastW q n j * g j * g (j + 1) ^ (p - 1)
      ≤ ∑ j ∈ Finset.range n, g j ^ p := by
  have hp0 : (0 : ℝ) < p := hpq.pos
  have hq0 : (0 : ℝ) < q := hpq.symm.pos
  have hp1 : (0 : ℝ) < p - 1 := hpq.sub_one_pos
  have hdiv : ∀ t : ℝ, t / p + t / q = t := by
    intro t
    have h : t / p + t / q = t * (p⁻¹ + q⁻¹) := by ring
    rw [h, hpq.inv_add_inv_eq_one, mul_one]
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · have h1 : g 1 = 0 := hgn 1 le_rfl
      rw [Finset.sum_range_one, Finset.sum_range_one, h1, Real.zero_rpow hp1.ne', mul_zero]
      exact Real.rpow_nonneg (hg 0) p
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hg0 : (0 : ℝ) ≤ g 0 ^ p := Real.rpow_nonneg (hg 0) p
  have hFk1 : boostLastW q (k + 2) (k + 1) * g (k + 1) * g (k + 1 + 1) ^ (p - 1) = 0 := by
    have h : g (k + 1 + 1) = 0 := hgn _ (by omega)
    rw [h, Real.zero_rpow hp1.ne', mul_zero]
  have hFk : boostLastW q (k + 2) k * g k * g (k + 1) ^ (p - 1) ≤ g k ^ p / p + g (k + 1) ^ p := by
    rw [boostLastW_self]
    exact young_edge_boost_last hpq (hg k) (hg (k + 1))
  have hhead : ∑ j ∈ Finset.range k, boostLastW q (k + 2) j * g j * g (j + 1) ^ (p - 1)
      ≤ ∑ j ∈ Finset.range k, (g j ^ p / p + g (j + 1) ^ p / q) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j + 2 ≠ k + 2 := by
      have := Finset.mem_range.1 hj
      omega
    rw [boostLastW_of_ne q hjk, one_mul]
    exact young_edge hpq (hg j) (hg (j + 1))
  have hcount : ∑ j ∈ Finset.range k, (g j ^ p / p + g (j + 1) ^ p / q)
      = (∑ j ∈ Finset.range k, g j ^ p) / p
        + ((∑ j ∈ Finset.range k, g j ^ p) + g k ^ p - g 0 ^ p) / q := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
      sum_range_shift k (fun m => g m ^ p)]
  have hmass := hdiv ((∑ j ∈ Finset.range k, g j ^ p) + g k ^ p)
  have hpos : (0 : ℝ) ≤ g 0 ^ p / q := div_nonneg hg0 hq0.le
  -- `linarith` only understands division by numerals, so we align the atoms by hand.
  have hexp : (∑ j ∈ Finset.range k, g j ^ p) / p
        + ((∑ j ∈ Finset.range k, g j ^ p) + g k ^ p - g 0 ^ p) / q
        + (g k ^ p / p + g (k + 1) ^ p)
      = ((∑ j ∈ Finset.range k, g j ^ p) + g k ^ p) / p
        + ((∑ j ∈ Finset.range k, g j ^ p) + g k ^ p) / q
        - g 0 ^ p / q + g (k + 1) ^ p := by
    field_simp
    ring
  simp only [Finset.sum_range_succ]
  linarith

end Count

/-! ### Item 1: the boosted-first Young inclusion -/

/-- **The boosted-first Young inclusion, pointwise.**  For `w = (p^{1/p}, 1, 1, …)` and every `x`
on the `ℓ_p`-sphere of `ℂ^n`, `|⟨S_w x, J x⟩| ≤ 1`. -/
theorem norm_pairingN_boostFirst_le {p : ℝ} (hp : 1 < p) (n : ℕ) (x : Fin n → ℂ)
    (hx : ∑ j, ‖x j‖ ^ p = 1) :
    ‖pairingN p (shiftMat n (boostFirstW p)) x‖ ≤ 1 := by
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hgn : ‖ext0 n x n‖ = 0 := by rw [ext0_of_le x le_rfl, norm_zero]
  have habs : ∀ j : ℕ, |boostFirstW p j| = boostFirstW p j := by
    intro j
    rcases eq_or_ne j 0 with h | h
    · subst h
      rw [boostFirstW_zero]
      exact abs_of_nonneg (Real.rpow_nonneg hp0.le _)
    · rw [boostFirstW_of_ne p h]
      norm_num
  calc ‖pairingN p (shiftMat n (boostFirstW p)) x‖
      ≤ ∑ j ∈ Finset.range n,
          |boostFirstW p j| * ‖ext0 n x j‖ * ‖ext0 n x (j + 1)‖ ^ (p - 1) :=
        norm_pairingN_le_edge_sum hp n _ x
    _ = ∑ j ∈ Finset.range n,
          boostFirstW p j * ‖ext0 n x j‖ * ‖ext0 n x (j + 1)‖ ^ (p - 1) :=
        Finset.sum_congr rfl fun j _ => by rw [habs j]
    _ ≤ ∑ j ∈ Finset.range n, ‖ext0 n x j‖ ^ p :=
        boostFirst_edge_sum_le hpq n (fun k => ‖ext0 n x k‖) (fun _ => norm_nonneg _) hgn
    _ = 1 := by rw [sum_ext0_rpow p n x]; exact hx

/-- **The boosted-first Young inclusion.**  For `w = (p^{1/p}, 1, 1, …)` the spatial numerical
range of the truncated weighted shift on `ℓ_p^n` is contained in the closed unit disc. -/
theorem spatialRangeN_boostFirst_subset_closedBall {p : ℝ} (hp : 1 < p) (n : ℕ) :
    spatialRangeN p (shiftMat n (boostFirstW p)) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  rintro z ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_pairingN_boostFirst_le hp n x hx

/-! ### Item 2: the dual, boosted-last inclusion -/

/-- **The boosted-last Young inclusion, pointwise.**  For `w = (1, …, 1, q^{1/q})`, `q = p/(p-1)`,
and every `x` on the `ℓ_p`-sphere of `ℂ^n`, `|⟨S_w x, J x⟩| ≤ 1`. -/
theorem norm_pairingN_boostLast_le {p : ℝ} (hp : 1 < p) (n : ℕ) (x : Fin n → ℂ)
    (hx : ∑ j, ‖x j‖ ^ p = 1) :
    ‖pairingN p (shiftMat n (boostLastW (p / (p - 1)) n)) x‖ ≤ 1 := by
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp
  have hq0 : (0 : ℝ) < p / (p - 1) := div_pos hp0 (by linarith)
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hgn : ∀ k, n ≤ k → ‖ext0 n x k‖ = 0 := by
    intro k hk
    rw [ext0_of_le x hk, norm_zero]
  have habs : ∀ j : ℕ, |boostLastW (p / (p - 1)) n j| = boostLastW (p / (p - 1)) n j := by
    intro j
    by_cases h : j + 2 = n
    · have : boostLastW (p / (p - 1)) n j = (p / (p - 1)) ^ (1 / (p / (p - 1))) := by
        simp [boostLastW, h]
      rw [this]
      exact abs_of_nonneg (Real.rpow_nonneg hq0.le _)
    · rw [boostLastW_of_ne _ h]
      norm_num
  calc ‖pairingN p (shiftMat n (boostLastW (p / (p - 1)) n)) x‖
      ≤ ∑ j ∈ Finset.range n,
          |boostLastW (p / (p - 1)) n j| * ‖ext0 n x j‖ * ‖ext0 n x (j + 1)‖ ^ (p - 1) :=
        norm_pairingN_le_edge_sum hp n _ x
    _ = ∑ j ∈ Finset.range n,
          boostLastW (p / (p - 1)) n j * ‖ext0 n x j‖ * ‖ext0 n x (j + 1)‖ ^ (p - 1) :=
        Finset.sum_congr rfl fun j _ => by rw [habs j]
    _ ≤ ∑ j ∈ Finset.range n, ‖ext0 n x j‖ ^ p :=
        boostLast_edge_sum_le hpq n (fun k => ‖ext0 n x k‖) (fun _ => norm_nonneg _) hgn
    _ = 1 := by rw [sum_ext0_rpow p n x]; exact hx

/-- **The dual, boosted-last Young inclusion.**  For `w = (1, …, 1, q^{1/q})` the spatial
numerical range of the truncated weighted shift on `ℓ_p^n` is contained in the closed unit disc. -/
theorem spatialRangeN_boostLast_subset_closedBall {p : ℝ} (hp : 1 < p) (n : ℕ) :
    spatialRangeN p (shiftMat n (boostLastW (p / (p - 1)) n)) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  rintro z ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_pairingN_boostLast_le hp n x hx

/-! ### Item 3: exact entry amplification -/

/-- The first standard basis vector of `ℂ^n`. -/
def e0 (n : ℕ) (hn : 0 < n) : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1

lemma ext0_e0 (n : ℕ) (hn : 0 < n) (k : ℕ) :
    ext0 n (e0 n hn) k = if k = 0 then 1 else 0 := by
  by_cases h : k < n
  · rw [ext0_of_lt _ h, e0]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hne : (⟨k, h⟩ : Fin n) ≠ ⟨0, hn⟩ := by
        simp only [ne_eq, Fin.mk.injEq]
        omega
      rw [Pi.single_eq_of_ne hne]
      simp [hk]
  · have hk0 : k ≠ 0 := by omega
    rw [ext0_of_le _ (Nat.not_lt.1 h)]
    simp [hk0]

lemma e0_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    e0 n hn i = if (i : ℕ) = 0 then 1 else 0 := by
  have := ext0_e0 n hn (i : ℕ)
  rwa [ext0_coe] at this

/-- **Exact entry amplification for the boosted-first weight.**  For every `k ≥ 1`,
`S_w^k e_0 = p^{1/p} • e_k`: the first step contributes the boost `p^{1/p}` and every later step
multiplies by `1`. -/
theorem boostFirst_pow_mulVec_e0 {p : ℝ} (n : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, 1 ≤ k → ∀ i : Fin n,
      ((shiftMat n (boostFirstW p)) ^ k).mulVec (e0 n hn) i
        = if (i : ℕ) = k then ((p ^ (1 / p) : ℝ) : ℂ) else 0 := by
  intro k
  induction k with
  | zero => intro hk; exact absurd hk (by omega)
  | succ m ih =>
    intro _ i
    rcases Nat.eq_zero_or_pos m with hm | hm
    · -- base case `k = 1`
      subst hm
      rw [pow_one]
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · rw [shiftMat_mulVec_zero n _ _ i hi, hi]
        simp
      · obtain ⟨r, hr⟩ : ∃ r, (i : ℕ) = r + 1 := ⟨(i : ℕ) - 1, by omega⟩
        rw [shiftMat_mulVec_succ n _ _ i r hr, ext0_e0, hr]
        by_cases hrr : r = 0
        · subst hrr
          simp
        · simp [hrr]
    · -- inductive step
      have hstep : ((shiftMat n (boostFirstW p)) ^ (m + 1)).mulVec (e0 n hn)
          = (shiftMat n (boostFirstW p)).mulVec
              (((shiftMat n (boostFirstW p)) ^ m).mulVec (e0 n hn)) := by
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      rw [hstep]
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · rw [shiftMat_mulVec_zero n _ _ i hi, hi]
        simp
      · obtain ⟨r, hr⟩ : ∃ r, (i : ℕ) = r + 1 := ⟨(i : ℕ) - 1, by omega⟩
        have hrn : r < n := by omega
        rw [shiftMat_mulVec_succ n _ _ i r hr, ext0_of_lt _ hrn, ih hm ⟨r, hrn⟩, hr]
        by_cases hrm : r = m
        · subst hrm
          rw [boostFirstW_of_ne p (by omega : r ≠ 0)]
          simp
        · simp [hrm]

lemma unitShiftMat_mulVec_zero (n : ℕ) (v : Fin n → ℂ) (i : Fin n) (hi : (i : ℕ) = 0) :
    (unitShiftMat n).mulVec v i = 0 := shiftMat_mulVec_zero n _ v i hi

lemma unitShiftMat_mulVec_succ (n : ℕ) (v : Fin n → ℂ) (i : Fin n) (m : ℕ)
    (hi : (i : ℕ) = m + 1) : (unitShiftMat n).mulVec v i = ext0 n v m := by
  rw [unitShiftMat, shiftMat_mulVec_succ n _ v i m hi]
  norm_num

/-- The unweighted truncated shift sends `e_0` to `e_k` in `k` steps. -/
theorem unitShift_pow_mulVec_e0 (n : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, ∀ i : Fin n,
      ((unitShiftMat n) ^ k).mulVec (e0 n hn) i = if (i : ℕ) = k then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro i
    rw [pow_zero, Matrix.one_mulVec, e0_apply]
  | succ m ih =>
    intro i
    have hstep : ((unitShiftMat n) ^ (m + 1)).mulVec (e0 n hn)
        = (unitShiftMat n).mulVec (((unitShiftMat n) ^ m).mulVec (e0 n hn)) := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [hstep]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [unitShiftMat_mulVec_zero n _ i hi, hi]
      simp
    · obtain ⟨r, hr⟩ : ∃ r, (i : ℕ) = r + 1 := ⟨(i : ℕ) - 1, by omega⟩
      have hrn : r < n := by omega
      rw [unitShiftMat_mulVec_succ n _ i r hr, ext0_of_lt _ hrn, ih ⟨r, hrn⟩, hr]
      by_cases hrm : r = m
      · subst hrm
        simp
      · simp [hrm]

/-- **Item 3, first column form.**  `S_w^k e_0 = p^{1/p} • S_1^k e_0` for every `k ≥ 1`. -/
theorem boostFirst_column_eq_smul {p : ℝ} (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) :
    ((shiftMat n (boostFirstW p)) ^ k).mulVec (e0 n hn)
      = ((p ^ (1 / p) : ℝ) : ℂ) • ((unitShiftMat n) ^ k).mulVec (e0 n hn) := by
  funext i
  rw [boostFirst_pow_mulVec_e0 n hn k hk i, Pi.smul_apply, unitShift_pow_mulVec_e0 n hn k i]
  by_cases h : (i : ℕ) = k <;> simp [h]

/-- **Item 3, polynomial form.**  For a polynomial `f = ∑_{k<d} c_k X^{k+1}` with zero constant
term, `f(S_w) e_0 = p^{1/p} • f(S_1) e_0`. -/
theorem boostFirst_poly_column {p : ℝ} (n : ℕ) (hn : 0 < n) (d : ℕ) (c : ℕ → ℂ) :
    (∑ k ∈ Finset.range d, c k • (shiftMat n (boostFirstW p)) ^ (k + 1)).mulVec (e0 n hn)
      = ((p ^ (1 / p) : ℝ) : ℂ) •
          (∑ k ∈ Finset.range d, c k • (unitShiftMat n) ^ (k + 1)).mulVec (e0 n hn) := by
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec,
    boostFirst_column_eq_smul n hn (k + 1) (Nat.le_add_left 1 k), smul_comm]

/-! ### Item 4: the boost factor is strictly larger than one -/

/-- The boost exponent `m = min p q`, `q = p/(p-1)`. -/
def boostExp (p : ℝ) : ℝ := min p (p / (p - 1))

/-- The boost factor `m^{1/m}`. -/
def boostFactor (p : ℝ) : ℝ := boostExp p ^ (1 / boostExp p)

lemma one_lt_conjExponent {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) :=
  (one_lt_div (by linarith : (0 : ℝ) < p - 1)).2 (by linarith)

lemma one_lt_boostExp {p : ℝ} (hp : 1 < p) : 1 < boostExp p :=
  lt_min hp (one_lt_conjExponent hp)

/-- `m = min p q` always lies in `(1, 2]`: if `p ≤ 2` then `min p q ≤ p ≤ 2`, and if `2 < p` then
`q = p/(p-1) < 2`. -/
lemma boostExp_le_two {p : ℝ} (hp : 1 < p) : boostExp p ≤ 2 := by
  have h0 : (0 : ℝ) < p - 1 := sub_pos.2 hp
  rcases le_or_gt p 2 with h | h
  · exact le_trans (min_le_left _ _) h
  · refine le_trans (min_le_right _ _) ?_
    rw [div_le_iff₀ h0]
    linarith

/-- **Item 4.**  `1 < m^{1/m}` for `m = min p q`, with no side condition on `p`.  In particular
the frequently quoted restriction `p ≠ 2` is unnecessary: `m ∈ (1, 2]` always, and at `m = 2` the
value of `m^{1/m}` is `√2 > 1`. -/
theorem one_lt_boostFactor {p : ℝ} (hp : 1 < p) : 1 < boostFactor p := by
  have hm : 1 < boostExp p := one_lt_boostExp hp
  have hm0 : (0 : ℝ) < boostExp p := lt_trans zero_lt_one hm
  rw [boostFactor, Real.one_lt_rpow_iff_of_pos hm0]
  exact Or.inl ⟨hm, by positivity⟩

/-- **Item 4, ordering of the two ends.**  `m^{1/m} ≤ p^{1/p} · q^{1/q}`. -/
theorem boostFactor_le_mul {p : ℝ} (hp : 1 < p) :
    boostFactor p ≤ p ^ (1 / p) * (p / (p - 1)) ^ (1 / (p / (p - 1))) := by
  have hq : 1 < p / (p - 1) := one_lt_conjExponent hp
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp
  have hq0 : (0 : ℝ) < p / (p - 1) := lt_trans zero_lt_one hq
  have hpf : (1 : ℝ) ≤ p ^ (1 / p) := Real.one_le_rpow hp.le (by positivity)
  have hqf : (1 : ℝ) ≤ (p / (p - 1)) ^ (1 / (p / (p - 1))) := Real.one_le_rpow hq.le (by positivity)
  rcases le_total p (p / (p - 1)) with h | h
  · have hmin : boostExp p = p := min_eq_left h
    rw [boostFactor, hmin]
    calc p ^ (1 / p) = p ^ (1 / p) * 1 := (mul_one _).symm
      _ ≤ p ^ (1 / p) * (p / (p - 1)) ^ (1 / (p / (p - 1))) := by
          exact mul_le_mul_of_nonneg_left hqf (by positivity)
  · have hmin : boostExp p = p / (p - 1) := min_eq_right h
    rw [boostFactor, hmin]
    calc (p / (p - 1)) ^ (1 / (p / (p - 1)))
        = 1 * (p / (p - 1)) ^ (1 / (p / (p - 1))) := (one_mul _).symm
      _ ≤ p ^ (1 / p) * (p / (p - 1)) ^ (1 / (p / (p - 1))) := by
          exact mul_le_mul_of_nonneg_right hpf (by positivity)

end

end LpShiftYoungEulerLagrange.YoungBoostedShift
