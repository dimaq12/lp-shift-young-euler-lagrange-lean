/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import LpShiftYoungEulerLagrange.LpSpatialNumericalRange
import LpShiftYoungEulerLagrange.YoungBoostedShift
import LpShiftYoungEulerLagrange.ShiftVonNeumann
import LpShiftYoungEulerLagrange.EulerLagrangeSubProduct
import LpShiftYoungEulerLagrange.AsymptoticShiftInterval

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Asymptotic Crouzeix constants for unweighted and boosted shifts on `ℓ_p^n`

Fix `1 < p < ∞`, let `q = p/(p-1)` be the Hölder conjugate exponent, put `α_p = |1/p - 1/2|`,
and let `m = min(p, q) ∈ (1, 2]` so that `m^{1/m} = boostFactor p > 1`.  For an `n × n` matrix `T`
let `C^W(T)` (`crouzeixConst p T`) be the least constant `K ≥ 0` such that
`‖f(T)‖_{p→p} ≤ K sup_{z ∈ W_p(T)} |f(z)|` holds for every polynomial `f`.

The module `AsymptoticShiftInterval` establishes the uniform upper bound
`C^W(S_w) ≤ p^{1/p} q^{1/q} n^{α_p} ≤ 2 n^{α_p}` for every truncated weighted shift `S_w` with
positive weights.  Here we supply the matching asymptotic analysis for both the unweighted shift
`S_n = unitShiftMat n` and the Young-boosted shifts of `YoungBoostedShift`, closing the two-sided
asymptotic interval and proving strict non-extremality of the unweighted shift at every `1 < p < ∞`:

1. **Exact asymptotic constant `1` for the unweighted truncated shift `S_n`:**
   * Upper bound (`hasCrouzeixBound_unitShiftMat_cos`, `crouzeixConst_unitShiftMat_le`): evaluating
     the window functional `F` on the normalised sine vector `s_j = sin(π(j+1)/(n+1))^{2/p}` places
     the closed disc of radius `cos(π/(n+1))` inside `W_p(S_n)` directly via
     `closedBall_subset_spatialRangeN`, and conjugating by `diag(cos(π/(n+1))^{-j})` yields
     `C^W(S_n) ≤ (cos(π/(n+1)))^{-(n-1)} n^{α_p}` with `(cos(π/(n+1)))^{-(n-1)} → 1`
     (`tendsto_cos_inv_pow_one`).
   * Lower bound (`unitShift_crouzeix_ge_chirpLower`, `tendsto_unitShift_crouzeix_ratio_one`):
     testing a Gaussian-tapered quadratic chirp (`chirpPoly`) against `e_0` (for `p ≤ 2`, via
     Hölder) and against reversed unimodular phases in the last row (for `p ≥ 2`) gives
     `C^W(S_n) ≥ (1 - o(1)) n^{α_p}`, whence `n^{-α_p} C^W(S_n) → 1`.

2. **Asymptotic lower bound `m^{1/m}` for Young-boosted shifts and strict non-extremality of `S_n`:**
   * Taking the zero-constant-term shifted chirp `z · chirpPoly(z)` on `ℂ^N` (`N = d + 1`) and
     pairing it with `boostFirstW p = (p^{1/p}, 1, …, 1)` when `1 < p ≤ 2` and with
     `boostLastW q N = (1, …, 1, q^{1/q})` when `p > 2` keeps `W_p(S_w) ⊆ closedBall 0 1` while
     amplifying the active column or last row by the exact factor `m^{1/m}` (`boostFactor_mul_coeff_sum_le`).
   * Consequently `N^{-α_p} C^W(S_{wBoost p N}) ≥ boostedChirpLower p N → m^{1/m}`
     (`le_crouzeixConst_wBoost`, `tendsto_boostedChirpLower`), so for every `1 < p < ∞` (including
     `p = 2`, where `m^{1/m} = √2 > 1`) the unweighted shift is strictly non-extremal in large
     dimension (`eventually_unitShift_strictly_subextremal`).

3. **The two-sided Young–Euler–Lagrange interval for `Λ_ws(p)` (`lambdaWS_mem_young_interval`)
   and the exact Hilbert-space value `Λ_ws(2) = 2` (`lambdaWS_two_eq_two`):**
   With `shiftSupRatio p n = sup_{w > 0} n^{-α_p} C^W(S_w)` and
   `Λ_ws(p) = limsup_{n→∞} shiftSupRatio p n` (`lambdaWS p`), every `1 < p < ∞` satisfies
   `1 < m^{1/m} ≤ liminf_{n→∞} shiftSupRatio p n ≤ Λ_ws(p) ≤ p^{1/p} q^{1/q} ≤ 2`,
   with strict inequality `p^{1/p} q^{1/q} < 2` whenever `p ≠ 2`
   (`rpow_self_mul_rpow_conj_lt_two_of_ne`, `rpow_self_mul_rpow_conj_eq_two_iff`), and at `p = 2`
   one has `shiftSupRatio 2 n = 2` for every `n ≥ 2` (`shiftSupRatio_two_eq_two`) and hence
   `liminf_{n→∞} shiftSupRatio 2 n = Λ_ws(2) = 2` (`liminf_shiftSupRatio_two_eq_two`,
   `lambdaWS_two_eq_two`).
-/

open Finset Real Complex Set Polynomial Filter Topology
open scoped Matrix ComplexConjugate
open LpShiftYoungEulerLagrange.LpSpatialNumericalRange
open LpShiftYoungEulerLagrange.YoungBoostedShift
open LpShiftYoungEulerLagrange.ShiftVonNeumann
open LpShiftYoungEulerLagrange.EulerLagrangeSubProduct
open LpShiftYoungEulerLagrange.AsymptoticShiftInterval

namespace LpShiftYoungEulerLagrange.TaperedChirpAsymptotics

noncomputable section

/-! ## Admissible Crouzeix constants and the individual ratio `C^W(T)` -/

/-- `HasCrouzeixBound p T K` states that `‖f(T)‖_{p→p} ≤ K · Sup` for every polynomial
`f(z) = ∑_{k<d} c_k z^k` bounded in modulus by `Sup` on the spatial numerical range `W_p(T)`. -/
def HasCrouzeixBound (p : ℝ) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (K : ℝ) : Prop :=
  ∀ (d : ℕ) (c : ℕ → ℂ) (Sup : ℝ),
    (∀ z ∈ spatialRangeN p T, ‖∑ k ∈ Finset.range d, c k * z ^ k‖ ≤ Sup) →
    OpNormLe p (matPoly c d T) (K * Sup)

/-- The individual spatial Crouzeix constant `C^W(T)` on `ℓ_p^n`, defined as the infimum of all
nonnegative admissible constants `K`. -/
def crouzeixConst (p : ℝ) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ HasCrouzeixBound p T K}

theorem crouzeixConst_nonneg (p : ℝ) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ crouzeixConst p T :=
  Real.sInf_nonneg fun _ hK => hK.1

/-- Every truncated weighted shift with positive effective weights satisfies the Crouzeix bound
with constant `p^{1/p} q^{1/q} n^{|1/p - 1/2|}`. -/
theorem hasCrouzeixBound_shiftMat {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) {w : ℕ → ℝ}
    (hw : ∀ k, k + 1 < n → 0 < w k) :
    HasCrouzeixBound p (shiftMat n w)
      (p ^ (1 / p) * qOf p ^ (1 / qOf p) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  obtain ⟨y, hy, hmax⟩ := exists_isMaxOn_sphere (w := w) hp hn
  intro d c Sup hS
  exact opNormLe_matPoly_shiftMat hp hn hw hy hmax d c hS

theorem crouzeixConst_shiftMat_le {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) {w : ℕ → ℝ}
    (hw : ∀ k, k + 1 < n → 0 < w k) :
    crouzeixConst p (shiftMat n w)
      ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) * (n : ℝ) ^ |1 / p - 1 / 2| := by
  refine csInf_le ⟨0, fun _ hK => hK.1⟩ ⟨?_, hasCrouzeixBound_shiftMat hp hn hw⟩
  exact mul_nonneg (le_trans zero_le_one (one_le_rpow_mul_rpow_conj hp))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem crouzeixConst_shiftMat_le_two {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) {w : ℕ → ℝ}
    (hw : ∀ k, k + 1 < n → 0 < w k) :
    crouzeixConst p (shiftMat n w) ≤ 2 * (n : ℝ) ^ |1 / p - 1 / 2| :=
  (crouzeixConst_shiftMat_le hp hn hw).trans
    (mul_le_mul_of_nonneg_right (rpow_self_mul_rpow_conj_le_two hp)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-! ## The unweighted truncated shift: upper bound `(cos(π/(n+1)))^{-(n-1)} n^{|1/p-1/2|}` -/

/-- `s_j = sin(π(j+1)/(n+1))`. -/
def sineVec (n j : ℕ) : ℝ := Real.sin (((j : ℝ) + 1) * (π / ((n : ℝ) + 1)))

theorem sineVec_pos {n j : ℕ} (hj : j < n) : 0 < sineVec n j := by
  have hjn : (j : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 < n + 1)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc ((j : ℝ) + 1) * (π / ((n : ℝ) + 1)) < ((n : ℝ) + 1) * (π / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hjn (by positivity)
    _ = π := by field_simp

theorem sineVec_symm {n j : ℕ} (hj : j < n) : sineVec n (n - 1 - j) = sineVec n j := by
  have e : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have h : (((n - 1 - j : ℕ) : ℝ) + 1) * (π / ((n : ℝ) + 1))
      = π - ((j : ℝ) + 1) * (π / ((n : ℝ) + 1)) := by
    rw [e]; field_simp; ring
  rw [sineVec, h, Real.sin_pi_sub]
  rfl

/-- `∑_{j<n-1} s_j s_{j+1} = cos(π/(n+1)) ∑_{j<n} s_j²`. -/
theorem sum_sineVec_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n - 1), sineVec n j * sineVec n (j + 1)
      = Real.cos (π / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range n, sineVec n j ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set θ := π / (((m + 1 : ℕ) : ℝ) + 1) with hθ
  set S : ℕ → ℝ := fun k => Real.sin ((k : ℝ) * θ) with hS
  have hs : ∀ j, sineVec (m + 1) j = S (j + 1) := fun j => by
    simp only [sineVec, hS, hθ]; push_cast; ring_nf
  have key : ∀ j, S (j + 1) * (S j + S (j + 2)) = 2 * Real.cos θ * S (j + 1) ^ 2 := fun j => by
    have e1 : (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have e2 : ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    simp only [hS]
    rw [e1, e2, Real.sin_sub, Real.sin_add]
    ring
  have hS0 : S 0 = 0 := by simp [hS]
  have hSend : S (m + 2) = 0 := by
    simp only [hS]
    have : ((m + 2 : ℕ) : ℝ) * θ = π := by
      rw [hθ]; push_cast; field_simp; ring
    rw [this, Real.sin_pi]
  have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range (m + 1)) => key j)
  rw [← Finset.mul_sum] at hsum
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_range_succ' (fun j => S (j + 1) * S j), Finset.sum_range_succ
    (fun j => S (j + 1) * S (j + 2)), hS0, hSend] at hsum
  simp only [mul_zero, add_zero] at hsum
  simp_rw [hs]
  have hP : ∑ j ∈ Finset.range m, S (j + 1 + 1) * S (j + 1)
      = ∑ j ∈ Finset.range m, S (j + 1) * S (j + 1 + 1) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hP] at hsum
  have h2 : ∀ j, S (j + 2) = S (j + 1 + 1) := fun _ => rfl
  simp only [h2] at hsum
  linarith

/-- `u_j = s_j^{2/p}`. -/
def sinePow (p : ℝ) (n j : ℕ) : ℝ := sineVec n j ^ (2 / p)

/-- The unnormalised edge term `s_j^{2/p} (s_{j+1}^{2/p})^{p-1}`. -/
def pairTerm (p : ℝ) (n j : ℕ) : ℝ := sinePow p n j * sinePow p n (j + 1) ^ (p - 1)

/-- The value of the unit-weight window functional on the normalised sine vector. -/
def sineValue (p : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n - 1), pairTerm p n j) / ∑ j ∈ Finset.range n, sineVec n j ^ 2

theorem sinePow_pos {p : ℝ} {n j : ℕ} (hj : j < n) : 0 < sinePow p n j :=
  Real.rpow_pos_of_pos (sineVec_pos hj) _

theorem sinePow_rpow {p : ℝ} (hp : 0 < p) {n j : ℕ} (hj : j < n) :
    sinePow p n j ^ p = sineVec n j ^ 2 := by
  rw [sinePow, ← Real.rpow_mul (sineVec_pos hj).le, div_mul_cancel₀ _ hp.ne', Real.rpow_two]

theorem sum_sineVec_sq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ j ∈ Finset.range n, sineVec n j ^ 2 :=
  Finset.sum_pos (fun _ hj => pow_pos (sineVec_pos (Finset.mem_range.1 hj)) 2)
    ⟨0, Finset.mem_range.2 (by omega)⟩

/-- Symmetric pairing bound `2 s t ≤ u w^{p-1} + w u^{p-1}` for `u = s^{2/p}`, `w = t^{2/p}`. -/
theorem two_mul_le_pair {p s t : ℝ} (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) :
    2 * (s * t) ≤ (s ^ (2 / p)) * (t ^ (2 / p)) ^ (p - 1)
      + (t ^ (2 / p)) * (s ^ (2 / p)) ^ (p - 1) := by
  set u := s ^ (2 / p) with hu
  set w := t ^ (2 / p) with hw
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs _
  have hw0 : 0 < w := Real.rpow_pos_of_pos ht _
  have hup : u ^ p = s ^ 2 := by
    rw [hu, ← Real.rpow_mul hs.le, div_mul_cancel₀ _ hp.ne', Real.rpow_two]
  have hwp : w ^ p = t ^ 2 := by
    rw [hw, ← Real.rpow_mul ht.le, div_mul_cancel₀ _ hp.ne', Real.rpow_two]
  set X := u * w ^ (p - 1)
  set Y := w * u ^ (p - 1)
  have hXY : X * Y = (s * t) ^ 2 := by
    have h1 : u * u ^ (p - 1) = u ^ p := by rw [mul_comm]; exact rpow_sub_one_mul_self hu0 p
    have h2 : w * w ^ (p - 1) = w ^ p := by rw [mul_comm]; exact rpow_sub_one_mul_self hw0 p
    calc X * Y = (u * u ^ (p - 1)) * (w * w ^ (p - 1)) := by ring
      _ = (s * t) ^ 2 := by rw [h1, h2, hup, hwp]; ring
  have hsq : (2 * (s * t)) ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- `cos(π/(n+1)) ≤ sineValue p n` for `n ≥ 2` and `p > 0`. -/
theorem cos_le_sineValue {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (π / ((n : ℝ) + 1)) ≤ sineValue p n := by
  have hS0 := sum_sineVec_sq_pos (by omega : 1 ≤ n)
  rw [sineValue, le_div_iff₀ hS0, ← sum_sineVec_mul_succ (by omega : 1 ≤ n)]
  have hrefl := Finset.sum_range_reflect (pairTerm p n) (n - 1)
  have hpair : ∀ j ∈ Finset.range (n - 1),
      2 * (sineVec n j * sineVec n (j + 1)) ≤ pairTerm p n j + pairTerm p n (n - 1 - 1 - j) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have e1 : n - 1 - 1 - j = n - 1 - (j + 1) := by omega
    have e2 : n - 1 - 1 - j + 1 = n - 1 - j := by omega
    simp only [pairTerm, sinePow]
    rw [e2, e1, sineVec_symm (j := j + 1) (by omega), sineVec_symm (j := j) (by omega)]
    exact two_mul_le_pair hp (sineVec_pos (by omega)) (sineVec_pos (by omega))
  have h2 := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, hrefl, ← Finset.mul_sum] at h2
  linarith

theorem cos_pi_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.cos (π / ((n : ℝ) + 1)) := by
  have hpos : 0 < π / ((n : ℝ) + 1) := by positivity
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hpos], ?_⟩
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

/-- The normalised nonnegative sine vector on `Sphere p n`. -/
def sineSphere (p : ℝ) (n : ℕ) : ℕ → ℝ :=
  fun j => if j < n then (∑ m ∈ Finset.range n, sineVec n m ^ 2) ^ (-(1 / p)) * sinePow p n j else 0

theorem sineSphere_mem_sphere {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    sineSphere p n ∈ Sphere p n := by
  set Ssum := ∑ m ∈ Finset.range n, sineVec n m ^ 2 with hSsum
  have hS0 : 0 < Ssum := sum_sineVec_sq_pos hn
  set c := Ssum ^ (-(1 / p)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hS0 _
  have hcp : c ^ p = Ssum⁻¹ := by
    rw [hc, ← Real.rpow_mul hS0.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · simp only [sineSphere]
    split_ifs with h
    · exact mul_nonneg hc0.le (sinePow_pos h).le
    · exact le_rfl
  · simp [sineSphere, Nat.not_lt.2 hk]
  · calc ∑ k ∈ Finset.range n, sineSphere p n k ^ p
        = ∑ k ∈ Finset.range n, c ^ p * sineVec n k ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          simp only [sineSphere, ite_eq_left hk']
          rw [Real.mul_rpow hc0.le (sinePow_pos hk').le, sinePow_rpow hp hk']
      _ = 1 := by rw [← Finset.mul_sum, hcp, ← hSsum, inv_mul_cancel₀ hS0.ne']

theorem F_unit_sineSphere {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    F p n (fun _ => 1) (sineSphere p n) = sineValue p n := by
  set Ssum := ∑ m ∈ Finset.range n, sineVec n m ^ 2 with hSsum
  have hS0 : 0 < Ssum := sum_sineVec_sq_pos hn
  set c := Ssum ^ (-(1 / p)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hS0 _
  have hcp : c * c ^ (p - 1) = Ssum⁻¹ := by
    rw [mul_comm c, rpow_sub_one_mul_self hc0 p, hc, ← Real.rpow_mul hS0.le,
      show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
  rw [F, sineValue, ← hSsum, div_eq_inv_mul, ← hcp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : k + 1 < n := by have := Finset.mem_range.1 hk; omega
  have hk0 : k < n := by omega
  simp only [sineSphere, ite_eq_left hk0, ite_eq_left hk1, one_mul, pairTerm]
  rw [Real.mul_rpow hc0.le (sinePow_pos hk1).le]
  ring

/-- The closed disc of radius `cos(π/(n+1))` sits directly inside `W_p(S_n)` (without taking a
convex hull). -/
theorem closedBall_cos_subset_spatialRangeN_unitShift {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    Metric.closedBall (0 : ℂ) (Real.cos (π / ((n : ℝ) + 1)))
      ⊆ spatialRangeN p (unitShiftMat n) := by
  have hp0 : 0 < p := by linarith
  have hsub := closedBall_subset_spatialRangeN (w := fun _ => 1) hp (by omega : 0 < n)
    (sineSphere_mem_sphere hp0 (by omega : 1 ≤ n))
  rw [F_unit_sineSphere hp0 (by omega : 1 ≤ n)] at hsub
  exact (Metric.closedBall_subset_closedBall (cos_le_sineValue hp0 hn)).trans hsub

/-- Diagonal similarity matrix `diag(ρ^{-j})` scaling `unitShiftMat n` by `ρ`. -/
def cosDiag (ρ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => (((ρ⁻¹ ^ (i : ℕ) : ℝ)) : ℂ)

/-- Inverse diagonal similarity matrix `diag(ρ^j)`. -/
def cosDiagInv (ρ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => (((ρ ^ (i : ℕ) : ℝ)) : ℂ)

lemma cosDiag_mul_cosDiagInv {ρ : ℝ} (hρ : ρ ≠ 0) (n : ℕ) :
    cosDiag ρ n * cosDiagInv ρ n = 1 := by
  rw [cosDiag, cosDiagInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rw [← Complex.ofReal_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hρ), Complex.ofReal_one]

lemma cosDiagInv_mul_cosDiag {ρ : ℝ} (hρ : ρ ≠ 0) (n : ℕ) :
    cosDiagInv ρ n * cosDiag ρ n = 1 := by
  rw [cosDiag, cosDiagInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rw [← Complex.ofReal_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hρ), Complex.ofReal_one]

lemma unitShiftMat_eq_cosDiag_conj {ρ : ℝ} (hρ : ρ ≠ 0) (n : ℕ) :
    unitShiftMat n = cosDiag ρ n * ((ρ : ℂ) • unitShiftMat n) * cosDiagInv ρ n := by
  ext i j
  simp only [cosDiag, cosDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, unitShiftMat, shiftMat_apply, smul_eq_mul]
  split_ifs with h
  · have h1 : ρ⁻¹ ^ (i : ℕ) * (ρ * 1) * ρ ^ (j : ℕ) = 1 := by
      rw [← h, pow_succ, inv_pow]
      have : ρ ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hρ
      field_simp
    have h2 : (((ρ⁻¹ ^ (i : ℕ) * (ρ * 1) * ρ ^ (j : ℕ) : ℝ)) : ℂ) = 1 := by
      exact_mod_cast h1
    simpa using h2.symm
  · ring

/-- **Unweighted truncated shift upper bound:** for `n ≥ 2` and `1 < p < ∞`,
`‖f(S_n)‖_{p→p} ≤ (cos(π/(n+1)))^{-(n-1)} n^{|1/p-1/2|} sup_{z ∈ W_p(S_n)} |f(z)|`. -/
theorem hasCrouzeixBound_unitShiftMat_cos {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    HasCrouzeixBound p (unitShiftMat n)
      (((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  set ρ := Real.cos (π / ((n : ℝ) + 1)) with hρ
  have hρ0 : 0 < ρ := cos_pi_div_pos hn
  have hρ1 : ρ ≤ 1 := Real.cos_le_one _
  have hC0 : 0 ≤ ρ⁻¹ ^ (n - 1) := pow_nonneg (inv_nonneg.2 hρ0.le) _
  intro d c Sup hS
  have hSup0 : 0 ≤ Sup :=
    le_trans (norm_nonneg _) (hS 0 (zero_mem_spatialRangeN_shiftMat hp0 (by omega) (fun _ => 1)))
  have hball : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖∑ k ∈ Finset.range d, c k * z ^ k‖ ≤ Sup := fun z hz =>
    hS z (closedBall_cos_subset_spatialRangeN_unitShift hp hn (by simpa [← hρ] using hz))
  have h2 : OpNormLe 2 (matPoly c d ((ρ : ℂ) • unitShiftMat n)) Sup :=
    opNormLe_two_poly_smul_shiftMat n d (fun _ => 1) (fun _ => by norm_num) c hρ0.le hball
  have hpp : OpNormLe p (matPoly c d ((ρ : ℂ) • unitShiftMat n))
      ((n : ℝ) ^ |1 / p - 1 / 2| * Sup) := by
    have h := opNormLe_of_opNormLe_two hp hSup0 h2
    rwa [Fintype.card_fin] at h
  have hD : OpNormLe p (cosDiag ρ n) (ρ⁻¹ ^ (n - 1)) := by
    refine opNormLe_diagonal hp0 _ hC0 fun j => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 hρ0.le) _)]
    exact pow_le_pow_right₀ ((one_le_inv₀ hρ0).2 hρ1) (by have := j.isLt; omega)
  have hDi : OpNormLe p (cosDiagInv ρ n) 1 := by
    refine opNormLe_diagonal hp0 _ zero_le_one fun j => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hρ0.le _)]
    exact pow_le_one₀ hρ0.le hρ1
  have hconj : matPoly c d (unitShiftMat n)
      = cosDiag ρ n * matPoly c d ((ρ : ℂ) • unitShiftMat n) * cosDiagInv ρ n := by
    conv_lhs => rw [unitShiftMat_eq_cosDiag_conj hρ0.ne' n]
    exact matPoly_conj c d (cosDiag_mul_cosDiagInv hρ0.ne' n) (cosDiagInv_mul_cosDiag hρ0.ne' n) _
  rw [hconj]
  refine (OpNormLe.mul (OpNormLe.mul hD hpp hC0) hDi
    (mul_nonneg hC0 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hSup0))).mono ?_
  exact le_of_eq (by ring)

theorem crouzeixConst_unitShiftMat_le {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    crouzeixConst p (unitShiftMat n)
      ≤ ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) * (n : ℝ) ^ |1 / p - 1 / 2| := by
  refine csInf_le ⟨0, fun _ hK => hK.1⟩ ⟨?_, hasCrouzeixBound_unitShiftMat_cos hp hn⟩
  exact mul_nonneg (pow_nonneg (inv_nonneg.2 (cos_pi_div_pos hn).le) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `(cos(π/(n+1)))^{-(n-1)} → 1` as `n → ∞`. -/
theorem tendsto_cos_inv_pow_one :
    Tendsto (fun n : ℕ => ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ => 1 - π ^ 2 / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (π ^ 2 / 2)).const_sub 1
    simpa using this
  have h1 : Tendsto (fun n : ℕ => Real.cos (π / ((n : ℝ) + 1)) ^ (n - 1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      set θ := π / ((n : ℝ) + 1) with hθ
      have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hθ0 : 0 ≤ θ := by positivity
      have hθsq : θ ^ 2 / 2 ≤ 1 := by
        have hθ3 : θ ≤ π / 3 := by
          rw [hθ]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
        have h43 : θ ≤ 4 / 3 := by linarith [Real.pi_lt_four]
        nlinarith [hθ0, h43]
      have hbase : 0 ≤ 1 - θ ^ 2 / 2 := by linarith
      have hk : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        have : ((n - 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n + 1)
        simpa using this
      have hbern := one_add_mul_le_pow (a := -(θ ^ 2 / 2)) (by linarith) (n - 1)
      have hcmp : ((n - 1 : ℕ) : ℝ) * (θ ^ 2 / 2) ≤ π ^ 2 / 2 * (1 / ((n : ℝ) + 1)) := by
        have e : ((n - 1 : ℕ) : ℝ) * (θ ^ 2 / 2)
            = ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) * (π ^ 2 / 2 * (1 / ((n : ℝ) + 1))) := by
          rw [hθ]; field_simp
        rw [e]
        have hq : ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hN).2 hk
        have hpos : 0 ≤ π ^ 2 / 2 * (1 / ((n : ℝ) + 1)) := by positivity
        nlinarith
      calc 1 - π ^ 2 / 2 * (1 / ((n : ℝ) + 1)) ≤ 1 + ((n - 1 : ℕ) : ℝ) * -(θ ^ 2 / 2) := by
            linarith
        _ ≤ (1 + -(θ ^ 2 / 2)) ^ (n - 1) := hbern
        _ = (1 - θ ^ 2 / 2) ^ (n - 1) := by ring
        _ ≤ Real.cos θ ^ (n - 1) :=
            pow_le_pow_left₀ hbase Real.one_sub_sq_div_two_le_cos _
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact pow_le_one₀ (cos_pi_div_pos hn).le (Real.cos_le_one _)
  simp_rw [inv_pow]
  simpa using h1.inv₀ one_ne_zero

theorem one_le_cos_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) :=
  one_le_pow₀ ((one_le_inv₀ (cos_pi_div_pos hn)).2 (Real.cos_le_one _))

theorem one_sub_le_cos_pow {n : ℕ} (hn : 2 ≤ n) :
    1 - π ^ 2 / (2 * ((n : ℝ) + 1)) ≤ Real.cos (π / ((n : ℝ) + 1)) ^ (n - 1) := by
  set θ := π / ((n : ℝ) + 1) with hθ
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ0 : 0 ≤ θ := by positivity
  have hθsq : θ ^ 2 / 2 ≤ 1 := by
    have hθ3 : θ ≤ π / 3 := by
      rw [hθ]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have h43 : θ ≤ 4 / 3 := by linarith [Real.pi_lt_four]
    nlinarith [hθ0, h43]
  have hbase : 0 ≤ 1 - θ ^ 2 / 2 := by linarith
  have hk : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : ((n - 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n + 1)
    simpa using this
  have hbern := one_add_mul_le_pow (a := -(θ ^ 2 / 2)) (by linarith) (n - 1)
  have hcmp : ((n - 1 : ℕ) : ℝ) * (θ ^ 2 / 2) ≤ π ^ 2 / (2 * ((n : ℝ) + 1)) := by
    have e : ((n - 1 : ℕ) : ℝ) * (θ ^ 2 / 2)
        = ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) * (π ^ 2 / (2 * ((n : ℝ) + 1))) := by
      rw [hθ]; field_simp
    rw [e]
    have hq : ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hN).2 hk
    have hpos : 0 ≤ π ^ 2 / (2 * ((n : ℝ) + 1)) := by positivity
    nlinarith
  calc 1 - π ^ 2 / (2 * ((n : ℝ) + 1)) ≤ 1 + ((n - 1 : ℕ) : ℝ) * -(θ ^ 2 / 2) := by linarith
    _ ≤ (1 + -(θ ^ 2 / 2)) ^ (n - 1) := hbern
    _ = (1 - θ ^ 2 / 2) ^ (n - 1) := by ring
    _ ≤ Real.cos θ ^ (n - 1) := pow_le_pow_left₀ hbase Real.one_sub_sq_div_two_le_cos _

theorem one_sub_pi_sq_div_pos {n : ℕ} (hn : 4 ≤ n) : 0 < 1 - π ^ 2 / (2 * ((n : ℝ) + 1)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hpi : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [sub_pos, div_lt_one hN]
  linarith

theorem cos_inv_pow_le_explicit {n : ℕ} (hn : 4 ≤ n) :
    ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) ≤ (1 - π ^ 2 / (2 * ((n : ℝ) + 1)))⁻¹ := by
  rw [inv_pow]
  exact inv_anti₀ (one_sub_pi_sq_div_pos hn) (one_sub_le_cos_pow (by omega))

/-! ## Reduction to the Beller–Newman coefficient `ℓ¹` problem (unweighted and boosted) -/

/-- The spatial numerical range of `unitShiftMat n` lies in the closed unit disc. -/
theorem spatialRangeN_unitShift_subset_closedBall {p : ℝ} (hp : 1 < p) (n : ℕ) :
    spatialRangeN p (unitShiftMat n) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  rintro z ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq0 : 0 < p / (p - 1) := hpq.symm.pos
  have hgn : ‖ext0 n x n‖ = 0 := by rw [ext0_of_le x le_rfl, norm_zero]
  calc ‖pairingN p (unitShiftMat n) x‖
      ≤ ∑ j ∈ Finset.range n, |(1 : ℝ)| * ‖ext0 n x j‖ * ‖ext0 n x (j + 1)‖ ^ (p - 1) :=
        norm_pairingN_le_edge_sum hp n _ x
    _ = ∑ j ∈ Finset.range n, ‖ext0 n x j‖ * ‖ext0 n x (j + 1)‖ ^ (p - 1) := by simp
    _ ≤ ∑ j ∈ Finset.range n, (‖ext0 n x j‖ ^ p / p + ‖ext0 n x (j + 1)‖ ^ p / (p / (p - 1))) :=
        Finset.sum_le_sum fun j _ => YoungBoostedShift.young_edge hpq (norm_nonneg _) (norm_nonneg _)
    _ ≤ ∑ j ∈ Finset.range n, ‖ext0 n x j‖ ^ p := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          YoungBoostedShift.sum_range_shift n (fun k => ‖ext0 n x k‖ ^ p), hgn,
          Real.zero_rpow hp0.ne']
        set S := ∑ j ∈ Finset.range n, ‖ext0 n x j‖ ^ p
        have hg0 : 0 ≤ ‖ext0 n x 0‖ ^ p / (p / (p - 1)) :=
          div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le
        have hdiv : S / p + S / (p / (p - 1)) = S := by
          have h : S / p + S / (p / (p - 1)) = S * (p⁻¹ + (p / (p - 1))⁻¹) := by ring
          rw [h, hpq.inv_add_inv_eq_one, mul_one]
        have hsplit : S / p + (S + 0 - ‖ext0 n x 0‖ ^ p) / (p / (p - 1))
            = (S / p + S / (p / (p - 1))) - ‖ext0 n x 0‖ ^ p / (p / (p - 1)) := by ring
        linarith
    _ = 1 := by rw [sum_ext0_rpow p n x]; exact hx

lemma lpNorm_one_eq_sum {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    lpNorm 1 x = ∑ i, ‖x i‖ := by
  simp [lpNorm_def]

lemma norm_apply_le_lpNorm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) (x : ι → ℂ) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have h1 : ‖x i‖ ^ p ≤ ∑ j, ‖x j‖ ^ p :=
    Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (x j)) _) (Finset.mem_univ i)
  calc ‖x i‖ = (‖x i‖ ^ p) ^ (1 / p) := (rpow_rpow_one_div hp (norm_nonneg _)).symm
    _ ≤ (∑ j, ‖x j‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (by positivity)
    _ = lpNorm p x := rfl

/-- First column of `matPoly c N (unitShiftMat N)`: coordinate `i` equals `c i`. -/
lemma matPoly_unitShift_mulVec_e0 {N : ℕ} (hN : 0 < N) (c : ℕ → ℂ) (i : Fin N) :
    ((matPoly c N (unitShiftMat N)) *ᵥ e0 N hN) i = c (i : ℕ) := by
  rw [matPoly, Matrix.sum_mulVec, Finset.sum_apply]
  have hterm : ∀ k ∈ Finset.range N,
      ((c k • unitShiftMat N ^ k) *ᵥ e0 N hN) i = if k = (i : ℕ) then c k else 0 := by
    intro k _
    rw [Matrix.smul_mulVec, Pi.smul_apply, unitShift_pow_mulVec_e0 N hN k i, smul_eq_mul]
    by_cases h : (i : ℕ) = k
    · subst h; simp
    · have hk : k ≠ (i : ℕ) := fun e => h e.symm
      simp [h, hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) (i : ℕ) c,
    ite_eq_left (Finset.mem_range.2 i.isLt)]

/-- Last row of `(unitShiftMat N ^ k) *ᵥ x` for `k < N`. -/
lemma unitShift_pow_lastRow {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) (x : Fin N → ℂ) :
    ((unitShiftMat N ^ k) *ᵥ x) ⟨N - 1, by omega⟩ = x ⟨N - 1 - k, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, unitShiftMat_pow_apply]
  rw [Finset.sum_eq_single ⟨N - 1 - k, by omega⟩]
  · simp [show N - 1 - k + k = N - 1 by omega]
  · intro j _ hj
    have hne : (j : ℕ) ≠ N - 1 - k := fun e => hj (Fin.ext (by simpa using e))
    have : (j : ℕ) + k ≠ N - 1 := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Last row of `matPoly c N (unitShiftMat N) *ᵥ x`. -/
lemma matPoly_unitShift_lastRow {N : ℕ} (hN : 0 < N) (c : ℕ → ℂ) (x : Fin N → ℂ) :
    ((matPoly c N (unitShiftMat N)) *ᵥ x) ⟨N - 1, by omega⟩
      = ∑ k ∈ Finset.range N, c k * x ⟨N - 1 - k, by omega⟩ := by
  rw [matPoly, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    unitShift_pow_lastRow hN (Finset.mem_range.1 hk)]

/-- **Beller–Newman reduction for the unweighted shift `S_N`:** if `HasCrouzeixBound p S_N K`
holds (`K ≥ 0`) and `|∑_{k<N} c_k z^k| ≤ M` on the closed unit disc (`M ≥ 0`), then
`∑_{k<N} |c_k| ≤ K · M · N^{1/2 - |1/p - 1/2|}`. -/
theorem coeff_sum_le_of_hasCrouzeixBound_unitShift {p : ℝ} (hp : 1 < p) {N : ℕ} {K : ℝ}
    (hK : 0 ≤ K) (h : HasCrouzeixBound p (unitShiftMat N) K) (c : ℕ → ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range N, c k * z ^ k‖ ≤ M) :
    ∑ k ∈ Finset.range N, ‖c k‖ ≤ K * M * (N : ℝ) ^ (1 / 2 - |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  have hKM : 0 ≤ K * M := mul_nonneg hK hM0
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg hKM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hop : OpNormLe p (matPoly c N (unitShiftMat N)) (K * M) :=
    h N c M fun z hz => hM z (by simpa using spatialRangeN_unitShift_subset_closedBall hp N hz)
  rcases le_total p 2 with hp2 | hp2
  · -- `1 < p ≤ 2`: evaluate at `e_0` and compare `ℓ_1` with `ℓ_p`
    have hexp : 1 / 2 - |1 / p - 1 / 2| = 1 - 1 / p := by
      have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp0 hp2
      rw [abs_of_nonneg (by linarith)]; ring
    rw [hexp]
    set y := (matPoly c N (unitShiftMat N)) *ᵥ e0 N hN
    have hy : lpNorm p y ≤ K * M := by
      have h0 := hop (e0 N hN)
      rwa [lpNorm_e0 hp0 hN, mul_one] at h0
    have h1 : lpNorm 1 y ≤ (N : ℝ) ^ (1 / (1 : ℝ) - 1 / p) * lpNorm p y := by
      have := lpNorm_le_card_rpow_mul_lpNorm (ι := Fin N) zero_lt_one hp.le y
      rwa [Fintype.card_fin] at this
    have hsum : ∑ k ∈ Finset.range N, ‖c k‖ = lpNorm 1 y := by
      rw [lpNorm_one_eq_sum, ← Fin.sum_univ_eq_sum_range (fun k => ‖c k‖) N]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show y i = c (i : ℕ) from matPoly_unitShift_mulVec_e0 hN c i]
    rw [div_one] at h1
    rw [hsum]
    calc lpNorm 1 y ≤ (N : ℝ) ^ (1 - 1 / p) * lpNorm p y := h1
      _ ≤ (N : ℝ) ^ (1 - 1 / p) * (K * M) :=
          mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = K * M * (N : ℝ) ^ (1 - 1 / p) := by ring
  · -- `p ≥ 2`: test the last row against reversed unimodular phases
    have hexp : 1 / 2 - |1 / p - 1 / 2| = 1 / p := by
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
      rw [abs_of_nonpos (by linarith)]; ring
    rw [hexp]
    set x : Fin N → ℂ := fun j => conj (phase (c (N - 1 - (j : ℕ)))) with hx
    have hxp : lpNorm p x = (N : ℝ) ^ (1 / p) := by
      rw [lpNorm_def]
      have : ∀ j : Fin N, ‖x j‖ ^ p = 1 := fun j => by
        rw [hx, Complex.norm_conj, norm_phase, Real.one_rpow]
      simp [this]
    have hrow : ((matPoly c N (unitShiftMat N)) *ᵥ x) ⟨N - 1, by omega⟩
        = ((∑ k ∈ Finset.range N, ‖c k‖ : ℝ) : ℂ) := by
      rw [matPoly_unitShift_lastRow hN c x, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      simp only [hx, show N - 1 - (N - 1 - k) = k by omega]
      rw [mul_comm, conj_phase_mul]
    have hs0 : 0 ≤ ∑ k ∈ Finset.range N, ‖c k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hlast := norm_apply_le_lpNorm hp0 ((matPoly c N (unitShiftMat N)) *ᵥ x) ⟨N - 1, by omega⟩
    rw [hrow, Complex.norm_real, Real.norm_of_nonneg hs0] at hlast
    have hbx := hop x
    rw [hxp] at hbx
    exact hlast.trans hbx

/-- The orientation-selected Young-boosted weight sequence on `ℂ^N`:
`boostFirstW p = (p^{1/p}, 1, 1, …)` when `p ≤ 2`, and `boostLastW (p/(p-1)) N = (1, …, 1, q^{1/q})`
when `p > 2`. -/
def wBoost (p : ℝ) (N : ℕ) : ℕ → ℝ :=
  if p ≤ 2 then boostFirstW p else boostLastW (p / (p - 1)) N

theorem wBoost_pos {p : ℝ} (hp : 1 < p) (N k : ℕ) : 0 < wBoost p N k := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  unfold wBoost boostFirstW boostLastW
  split_ifs <;> positivity

theorem spatialRangeN_wBoost_subset_closedBall {p : ℝ} (hp : 1 < p) (N : ℕ) :
    spatialRangeN p (shiftMat N (wBoost p N)) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  unfold wBoost
  split_ifs
  · exact spatialRangeN_boostFirst_subset_closedBall hp N
  · exact spatialRangeN_boostLast_subset_closedBall hp N

/-- Shifted coefficient sequence representing `z · ∑_{k<d} c_k z^k` (zero constant term). -/
def shiftCoeff (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => c k

lemma sum_shiftCoeff_mul_pow (c : ℕ → ℂ) (d : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (d + 1), shiftCoeff c k * z ^ k
      = z * ∑ k ∈ Finset.range d, c k * z ^ k := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [shiftCoeff, zero_mul, add_zero, pow_succ']
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma matPoly_shiftCoeff {N : ℕ} (c : ℕ → ℂ) (d : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) :
    matPoly (shiftCoeff c) (d + 1) B = ∑ k ∈ Finset.range d, c k • B ^ (k + 1) := by
  rw [matPoly, Finset.sum_range_succ']
  simp [shiftCoeff]

/-- Every path of length `k ≥ 1` ending at row `N - 1` traverses the last edge `N - 2 → N - 1`
once and no other boosted edge, so its weight product under `boostLastW q N` is `q^{1/q}`. -/
lemma wprod_boostLast_lastRow (q : ℝ) {N j k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hjk : j + k = N - 1) :
    wprod (boostLastW q N) j k = q ^ (1 / q) := by
  rw [wprod_def, hjk]
  have hj : j ≤ N - 2 := by omega
  have htop : N - 1 = (N - 2) + 1 := by omega
  rw [htop, Finset.prod_Ico_succ_top hj]
  have h1 : ∏ l ∈ Finset.Ico j (N - 2), boostLastW q N l = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    have hl' := Finset.mem_Ico.1 hl
    exact boostLastW_of_ne q (by omega)
  have h2 : boostLastW q N (N - 2) = q ^ (1 / q) := by
    unfold boostLastW
    rw [ite_eq_left (by omega)]
  rw [h1, h2, one_mul]

/-- Last-row amplification for `boostLastW q N`: for `k ≥ 1` and `N ≥ 2`, the last row of
`(shiftMat N (boostLastW q N))^k` is `q^{1/q}` times the last row of `(unitShiftMat N)^k`. -/
theorem boostLast_pow_lastRow_eq (q : ℝ) {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (x : Fin N → ℂ) :
    ((shiftMat N (boostLastW q N) ^ k) *ᵥ x) ⟨N - 1, by omega⟩
      = ((q ^ (1 / q) : ℝ) : ℂ) * ((unitShiftMat N ^ k) *ᵥ x) ⟨N - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, shiftMat_pow_apply, unitShiftMat_pow_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (j : ℕ) + k = N - 1
  · simp only [ite_eq_left h, wprod_boostLast_lastRow q hN hk h, one_mul]
  · simp [ite_eq_right h]

/-- Polynomial last-row amplification for `boostLastW q (d + 1)` on `z · ∑_{k<d} c_k z^k`. -/
theorem boostLast_poly_lastRow (q : ℝ) {d : ℕ} (hd : 1 ≤ d) (c : ℕ → ℂ)
    (x : Fin (d + 1) → ℂ) :
    ((matPoly (shiftCoeff c) (d + 1) (shiftMat (d + 1) (boostLastW q (d + 1)))) *ᵥ x)
        ⟨d, by omega⟩
      = ((q ^ (1 / q) : ℝ) : ℂ) * ∑ k ∈ Finset.range d, c k * x ⟨d - 1 - k, by omega⟩ := by
  rw [matPoly_shiftCoeff, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hrow := boostLast_pow_lastRow_eq q (N := d + 1) (k := k + 1) (by omega) (by omega) x
  have hlast : (⟨(d + 1) - 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
    Fin.ext (by simp)
  rw [hlast] at hrow
  rw [hrow]
  have hu := unitShift_pow_lastRow (N := d + 1) (k := k + 1) (by omega) (by omega) x
  rw [hlast] at hu
  have hidx : (⟨(d + 1) - 1 - (k + 1), by omega⟩ : Fin (d + 1)) = ⟨d - 1 - k, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hidx] at hu
  rw [hu]
  ring

lemma boostFactor_eq_of_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    boostFactor p = p ^ (1 / p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hle : p ≤ p / (p - 1) := by
    rw [le_div_iff₀ hp1]; nlinarith
  simp [boostFactor, boostExp, min_eq_left hle]

lemma boostFactor_eq_of_two_lt {p : ℝ} (hp2 : 2 < p) :
    boostFactor p = (p / (p - 1)) ^ (1 / (p / (p - 1))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hle : p / (p - 1) ≤ p := by
    rw [div_le_iff₀ hp1]; nlinarith
  simp [boostFactor, boostExp, min_eq_right hle]

/-- **Boosted Beller–Newman reduction on dimension `d + 1`:** for every `1 < p < ∞` and `d ≥ 1`,
if `HasCrouzeixBound p (shiftMat (d + 1) (wBoost p (d + 1))) K` holds (`K ≥ 0`) and
`|∑_{k<d} c_k z^k| ≤ M` on `‖z‖ ≤ 1` (`M ≥ 0`), then
`boostFactor p · ∑_{k<d} |c_k| ≤ K · M · d^{1/2 - |1/p - 1/2|}`. -/
theorem boostFactor_mul_coeff_sum_le {p : ℝ} (hp : 1 < p) {d : ℕ} (hd : 1 ≤ d) {K : ℝ}
    (hK : 0 ≤ K) (h : HasCrouzeixBound p (shiftMat (d + 1) (wBoost p (d + 1))) K)
    (c : ℕ → ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range d, c k * z ^ k‖ ≤ M) :
    boostFactor p * ∑ k ∈ Finset.range d, ‖c k‖
      ≤ K * M * (d : ℝ) ^ (1 / 2 - |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  have hKM : 0 ≤ K * M := mul_nonneg hK hM0
  have hS : ∀ z ∈ spatialRangeN p (shiftMat (d + 1) (wBoost p (d + 1))),
      ‖∑ k ∈ Finset.range (d + 1), shiftCoeff c k * z ^ k‖ ≤ M := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by
      simpa using spatialRangeN_wBoost_subset_closedBall hp (d + 1) hz
    rw [sum_shiftCoeff_mul_pow, norm_mul]
    calc ‖z‖ * ‖∑ k ∈ Finset.range d, c k * z ^ k‖ ≤ 1 * M :=
          mul_le_mul hz1 (hM z hz1) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hop : OpNormLe p (matPoly (shiftCoeff c) (d + 1) (shiftMat (d + 1) (wBoost p (d + 1))))
      (K * M) := h (d + 1) (shiftCoeff c) M hS
  by_cases hp2 : p ≤ 2
  · -- `1 < p ≤ 2`: `wBoost = boostFirstW p`, evaluate at `e_0` and apply Hölder on `Fin d`
    have hexp : 1 / 2 - |1 / p - 1 / 2| = 1 - 1 / p := by
      have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp0 hp2
      rw [abs_of_nonneg (by linarith)]; ring
    rw [hexp, boostFactor_eq_of_le_two hp hp2]
    have hwB : wBoost p (d + 1) = boostFirstW p := ite_eq_left hp2
    rw [hwB] at hop
    have hN : 0 < d + 1 := by omega
    have hcol : (matPoly (shiftCoeff c) (d + 1) (shiftMat (d + 1) (boostFirstW p))) *ᵥ e0 (d + 1) hN
        = ((p ^ (1 / p) : ℝ) : ℂ) •
            ((matPoly (shiftCoeff c) (d + 1) (unitShiftMat (d + 1))) *ᵥ e0 (d + 1) hN) := by
      rw [matPoly_shiftCoeff, matPoly_shiftCoeff]
      exact boostFirst_poly_column (d + 1) hN d c
    set y := (matPoly (shiftCoeff c) (d + 1) (unitShiftMat (d + 1))) *ᵥ e0 (d + 1) hN
    set u : Fin d → ℂ := fun k => c (k : ℕ) with hu
    have hpf0 : 0 ≤ p ^ (1 / p) := Real.rpow_nonneg hp0.le _
    have hpy : p ^ (1 / p) * lpNorm p y ≤ K * M := by
      have h0 := hop (e0 (d + 1) hN)
      rw [hcol, lpNorm_smul hp0, Complex.norm_real, Real.norm_of_nonneg hpf0,
        lpNorm_e0 hp0 hN, mul_one] at h0
      exact h0
    have huy : lpNorm p u ≤ lpNorm p y := by
      have hsum : ∑ k : Fin d, ‖u k‖ ^ p ≤ ∑ i : Fin (d + 1), ‖y i‖ ^ p := by
        rw [Fin.sum_univ_succ]
        have hy_succ : ∀ k : Fin d, y k.succ = u k := fun k => by
          have := matPoly_unitShift_mulVec_e0 hN (shiftCoeff c) k.succ
          simpa [y, hu, shiftCoeff] using this
        simp_rw [hy_succ]
        linarith [Real.rpow_nonneg (norm_nonneg (y 0)) p]
      exact Real.rpow_le_rpow (sum_rpow_nonneg p u) hsum (by positivity)
    have h1 : lpNorm 1 u ≤ (d : ℝ) ^ (1 / (1 : ℝ) - 1 / p) * lpNorm p u := by
      have := lpNorm_le_card_rpow_mul_lpNorm (ι := Fin d) zero_lt_one hp.le u
      rwa [Fintype.card_fin] at this
    have hsum : ∑ k ∈ Finset.range d, ‖c k‖ = lpNorm 1 u := by
      rw [lpNorm_one_eq_sum, ← Fin.sum_univ_eq_sum_range (fun k => ‖c k‖) d]
    rw [div_one] at h1
    rw [hsum]
    calc p ^ (1 / p) * lpNorm 1 u
        ≤ p ^ (1 / p) * ((d : ℝ) ^ (1 - 1 / p) * lpNorm p u) :=
          mul_le_mul_of_nonneg_left h1 hpf0
      _ ≤ p ^ (1 / p) * ((d : ℝ) ^ (1 - 1 / p) * lpNorm p y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left huy (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hpf0
      _ = (d : ℝ) ^ (1 - 1 / p) * (p ^ (1 / p) * lpNorm p y) := by ring
      _ ≤ (d : ℝ) ^ (1 - 1 / p) * (K * M) :=
          mul_le_mul_of_nonneg_left hpy (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = K * M * (d : ℝ) ^ (1 - 1 / p) := by ring
  · -- `p > 2`: `wBoost = boostLastW (p/(p-1)) (d + 1)`, test last row on `Fin d` reversed phases
    have hp2' : 2 < p := lt_of_not_ge hp2
    have hexp : 1 / 2 - |1 / p - 1 / 2| = 1 / p := by
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2'.le
      rw [abs_of_nonpos (by linarith)]; ring
    rw [hexp, boostFactor_eq_of_two_lt hp2']
    set q := p / (p - 1) with hq
    have hq0 : 0 < q := div_pos hp0 (by linarith)
    have hqf0 : 0 ≤ q ^ (1 / q) := Real.rpow_nonneg hq0.le _
    have hwB : wBoost p (d + 1) = boostLastW q (d + 1) := ite_eq_right hp2
    rw [hwB] at hop
    set x : Fin (d + 1) → ℂ :=
      fun j => if (j : ℕ) < d then conj (phase (c (d - 1 - (j : ℕ)))) else 0 with hx
    have hxp : lpNorm p x = (d : ℝ) ^ (1 / p) := by
      rw [lpNorm_def, Fin.sum_univ_castSucc]
      have hhead : ∀ j : Fin d, ‖x j.castSucc‖ ^ p = 1 := fun j => by
        simp only [hx, Fin.val_castSucc, ite_eq_left j.isLt, Complex.norm_conj, norm_phase,
          Real.one_rpow]
      have htail : ‖x (Fin.last d)‖ ^ p = 0 := by
        simp [hx, Real.zero_rpow hp0.ne']
      simp [hhead, htail]
    have hrow :
        ((matPoly (shiftCoeff c) (d + 1) (shiftMat (d + 1) (boostLastW q (d + 1)))) *ᵥ x)
          ⟨d, by omega⟩
        = ((q ^ (1 / q) * ∑ k ∈ Finset.range d, ‖c k‖ : ℝ) : ℂ) := by
      rw [boostLast_poly_lastRow q hd c x, Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hlt : d - 1 - k < d := by omega
      simp only [hx, ite_eq_left hlt, show d - 1 - (d - 1 - k) = k by omega]
      rw [mul_comm, conj_phase_mul]
    have hs0 : 0 ≤ q ^ (1 / q) * ∑ k ∈ Finset.range d, ‖c k‖ :=
      mul_nonneg hqf0 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hlast := norm_apply_le_lpNorm hp0
      ((matPoly (shiftCoeff c) (d + 1) (shiftMat (d + 1) (boostLastW q (d + 1)))) *ᵥ x)
      ⟨d, by omega⟩
    rw [hrow, Complex.norm_real, Real.norm_of_nonneg hs0] at hlast
    have hbx := hop x
    rw [hxp] at hbx
    exact hlast.trans hbx

/-! ## Maximum modulus on a closed disc and Gaussian series -/

/-- Maximum modulus principle for a polynomial on a closed disc centred at `0`. -/
theorem norm_eval_le_of_norm_le {f : ℂ[X]} {R M : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f.eval z‖ ≤ M := by
  rcases eq_or_lt_of_le hR with h0 | h0
  · have : z = 0 := norm_le_zero_iff.1 (h0 ▸ hz)
    exact hf z (by simp [this, ← h0])
  · refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) R)
      (f := fun z => f.eval z) Metric.isBounded_ball (Polynomial.differentiable f).diffContOnCl
      (fun z hz => hf z ?_) ?_
    · rwa [frontier_ball _ h0.ne'] at hz
    · rw [closure_ball _ h0.ne']; simpa using hz

theorem summable_cexp_quad {α β : ℂ} (hα : α.re < 0) :
    Summable fun n : ℤ => cexp (α * (n : ℂ) ^ 2 + β * n) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have him : 0 < (α / (π * I)).im := by
    have : α / (π * I) = -I * α / π := by field_simp; ring_nf; simp [Complex.I_sq]
    rw [this, Complex.div_ofReal_im]
    simp only [neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
    exact div_pos (by linarith) Real.pi_pos
  have h := (summable_jacobiTheta₂_term_iff (β / (2 * π * I)) (α / (π * I))).2 him
  refine h.congr fun n => ?_
  rw [jacobiTheta₂_term]
  congr 1
  field_simp
  ring

theorem summable_quad {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Summable fun n : ℤ => cexp (-π * a * (n : ℂ) ^ 2 + 2 * π * b * n) := by
  have h : (-(π : ℂ) * a).re < 0 := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    linarith [mul_pos Real.pi_pos ha]
  exact (summable_cexp_quad (β := 2 * π * b) h).congr fun n => by ring_nf

theorem summable_rexp_quad {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable fun n : ℤ => rexp (-a * ((n : ℝ) - c) ^ 2) := by
  have h := (summable_cexp_quad (α := ((-a : ℝ) : ℂ)) (β := ((2 * a * c : ℝ) : ℂ))
    (by simp [ha])).norm
  have h2 := h.mul_left (rexp (-a * c ^ 2))
  refine h2.congr fun n => ?_
  have hc : ((-a : ℝ) : ℂ) * (n : ℂ) ^ 2 + ((2 * a * c : ℝ) : ℂ) * n
      = ((-a * (n : ℝ) ^ 2 + 2 * a * c * n : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_exp_ofReal, ← Real.exp_add]
  congr 1
  ring

/-- `Θ(t) = 1 + 2 e^{-t}/(1 - e^{-t})`, majorant for `θ(i t / π)` from
`norm_jacobiTheta_sub_one_le`. -/
def thetaMajorant (t : ℝ) : ℝ := 1 + 2 / (1 - rexp (-t)) * rexp (-t)

theorem thetaMajorant_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    thetaMajorant t ≤ thetaMajorant s := by
  unfold thetaMajorant
  have hv : rexp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have huv : rexp (-t) ≤ rexp (-s) := Real.exp_le_exp.2 (by linarith)
  have hu0 : 0 ≤ rexp (-t) := (Real.exp_pos _).le
  have h1 : 0 < 1 - rexp (-s) := by linarith
  have h2 : 2 / (1 - rexp (-t)) ≤ 2 / (1 - rexp (-s)) :=
    div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
  nlinarith [mul_le_mul h2 huv hu0 (div_nonneg (by norm_num) h1.le)]

theorem one_le_thetaMajorant {t : ℝ} (ht : 0 < t) : 1 ≤ thetaMajorant t := by
  unfold thetaMajorant
  have hv : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ 1 - rexp (-t))
  nlinarith [Real.exp_pos (-t)]

/-- Periodised Gaussian bound `∑_{x∈ℤ} e^{-A(x-c)²} ≤ √(π/A) Θ(π²/A)` via Poisson summation. -/
theorem tsum_rexp_shift_le {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ∑' x : ℤ, rexp (-A * ((x : ℝ) - c) ^ 2) ≤ Real.sqrt (π / A) * thetaMajorant (π ^ 2 / A) := by
  have hπ := Real.pi_pos
  set a : ℂ := ((A / π : ℝ) : ℂ) with ha_def
  set b : ℂ := ((A * c / π : ℝ) : ℂ) with hb_def
  have ha : 0 < a.re := by rw [ha_def, Complex.ofReal_re]; positivity
  have hP := Complex.tsum_exp_neg_quadratic ha b
  set S := ∑' x : ℤ, rexp (-A * ((x : ℝ) - c) ^ 2) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hL : ((S : ℝ) : ℂ) = cexp ((-(A * c ^ 2) : ℝ)) *
      ∑' x : ℤ, cexp (-π * a * (x : ℂ) ^ 2 + 2 * π * b * x) := by
    rw [hS, Complex.ofReal_tsum, ← tsum_mul_left]
    congr 1
    ext x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [ha_def, hb_def]
    push_cast
    field_simp
    ring
  rw [hP] at hL
  have hdual : ∀ m : ℤ, ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖
      = rexp (A * c ^ 2) * rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) := by
    intro m
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have h1 : -(π : ℂ) / a = ((-(π ^ 2 / A) : ℝ) : ℂ) := by
      rw [ha_def]; push_cast; field_simp
    rw [h1, Complex.re_ofReal_mul, hb_def]
    simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    field_simp
    ring
  have hsumG : Summable fun m : ℤ => rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) := by
    have := summable_rexp_quad (by positivity : 0 < π ^ 2 / A) 0
    simpa using this
  have hsumD : Summable fun m : ℤ => ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖ := by
    simp_rw [hdual]; exact hsumG.mul_left _
  have hnorm_a : ‖(1 : ℂ) / a ^ (1 / 2 : ℂ)‖ = Real.sqrt (π / A) := by
    rw [norm_div, norm_one, ha_def,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.ofReal_re,
      ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hA.le, Real.sqrt_div' _ hπ.le]
    field_simp
  have hθ : ∑' m : ℤ, rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) ≤ thetaMajorant (π ^ 2 / A) := by
    set τ : ℂ := I * ((π / A : ℝ) : ℂ) with hτ
    have hτim : τ.im = π / A := by simp [hτ]
    have hτ0 : 0 < τ.im := by rw [hτim]; positivity
    have heq : ((∑' m : ℤ, rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) : ℝ) : ℂ) = jacobiTheta τ := by
      rw [jacobiTheta, Complex.ofReal_tsum]
      congr 1
      ext m
      rw [Complex.ofReal_exp]
      congr 1
      rw [hτ, show (π : ℂ) * I * (m : ℂ) ^ 2 * (I * ((π / A : ℝ) : ℂ))
          = (π : ℂ) * (m : ℂ) ^ 2 * ((π / A : ℝ) : ℂ) * (I * I) by ring, Complex.I_mul_I]
      push_cast
      ring
    have hle := norm_jacobiTheta_sub_one_le hτ0
    rw [hτim, show -π * (π / A) = -(π ^ 2 / A) by ring] at hle
    set T := ∑' m : ℤ, rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2)
    have hT : T ≤ ‖jacobiTheta τ‖ := by
      rw [← heq, Complex.norm_real]; exact Real.le_norm_self T
    have h2 : ‖jacobiTheta τ‖ ≤ ‖jacobiTheta τ - 1‖ + 1 := by
      have := norm_add_le (jacobiTheta τ - 1) 1
      simpa using this
    unfold thetaMajorant
    linarith
  calc S = ‖((S : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    _ = rexp (-(A * c ^ 2)) * (Real.sqrt (π / A)
          * ‖∑' m : ℤ, cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖) := by
        rw [hL, norm_mul, norm_mul, Complex.norm_exp_ofReal, hnorm_a]
    _ ≤ rexp (-(A * c ^ 2)) * (Real.sqrt (π / A)
          * ∑' m : ℤ, ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖) := by
        gcongr
        exact norm_tsum_le_tsum_norm hsumD
    _ = Real.sqrt (π / A) * ∑' m : ℤ, rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) := by
        simp_rw [hdual]
        rw [tsum_mul_left, show ∀ x y z w : ℝ, x * (y * (z * w)) = y * w * (x * z) from
          fun x y z w => by ring, ← Real.exp_add]
        simp
    _ ≤ Real.sqrt (π / A) * thetaMajorant (π ^ 2 / A) := by gcongr

/-! ## The Gaussian-tapered quadratic chirp -/

theorem window_term_eq (ε : ℝ) (n j : ℕ) (hn : 0 < n) (θ : ℝ) (k : ℤ) :
    cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n + I * k * θ)
      = cexp ((-(π * ε * j ^ 2) : ℝ)) *
        cexp (-π * ((ε : ℂ) - I / n) * (k : ℂ) ^ 2
          + 2 * π * (((ε * j : ℝ) : ℂ) + I * ((θ / (2 * π) : ℝ) : ℂ)) * k) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem summable_window_term (ε : ℝ) (hε : 0 < ε) (n j : ℕ) (hn : 0 < n) (θ : ℝ) :
    Summable fun k : ℤ =>
      cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n + I * k * θ) := by
  have ha : 0 < ((ε : ℂ) - I / n).re := by
    simp [Complex.div_re]; exact hε
  simp_rw [window_term_eq ε n j hn θ]
  exact (summable_quad ha _).mul_left _

theorem dual_exponent_re {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (j : ℕ) (θ : ℝ) (m : ℤ) :
    (-(π : ℂ) / ((ε : ℂ) - I / n) *
        ((m : ℂ) + I * (((ε * j : ℝ) : ℂ) + I * ((θ / (2 * π) : ℝ) : ℂ))) ^ 2).re
      = π * ε * j ^ 2 - (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) *
          ((m : ℝ) * n - j - n * θ / (2 * π)) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < 1 + (n : ℝ) ^ 2 * ε ^ 2 := by positivity
  have hπ := Real.pi_pos
  have ha : ((ε : ℂ) - I / n) = (((ε : ℝ) : ℂ) + ((-1 / n : ℝ) : ℂ) * I) := by
    push_cast; ring
  have hn' : (n : ℝ) ≠ 0 := hn0.ne'
  have hX2 : (1 + (n : ℝ) ^ 2 * ε ^ 2) ≠ 0 := hD.ne'
  have hns : Complex.normSq (((ε : ℝ) : ℂ) + ((-1 / n : ℝ) : ℂ) * I)
      = (1 + (n : ℝ) ^ 2 * ε ^ 2) / (n : ℝ) ^ 2 := by
    rw [Complex.normSq_add_mul_I]; field_simp; ring
  rw [ha, div_eq_mul_inv (-(π : ℂ))]
  simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, hns,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.intCast_re,
    Complex.intCast_im, pow_two]
  field_simp
  ring

theorem norm_tsum_window_le {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (j : ℕ) (θ : ℝ) :
    ‖∑' k : ℤ, cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n
        + I * k * θ)‖
      ≤ Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) *
        ∑' m : ℤ, rexp (-(π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) *
          ((m : ℝ) * n - j - n * θ / (2 * π)) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set X := 1 + (n : ℝ) ^ 2 * ε ^ 2 with hX
  have hX0 : 0 < X := by positivity
  set a : ℂ := (ε : ℂ) - I / n with ha_def
  set b : ℂ := ((ε * j : ℝ) : ℂ) + I * ((θ / (2 * π) : ℝ) : ℂ) with hb_def
  have ha : 0 < a.re := by simp [ha_def, Complex.div_re]; exact hε
  simp_rw [window_term_eq ε n j hn θ]
  rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic ha b]
  have hdual : ∀ m : ℤ, ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖
      = rexp (π * ε * j ^ 2) * rexp (-(π * ε / X) * ((m : ℝ) * n - j - n * θ / (2 * π)) ^ 2) := by
    intro m
    rw [Complex.norm_exp, ← Real.exp_add, ha_def, hb_def, dual_exponent_re hε hn j θ m]
    congr 1
    rw [hX]
    ring
  have hsumD : Summable fun m : ℤ => ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖ := by
    simp_rw [hdual]
    refine Summable.mul_left _ ?_
    have := summable_rexp_quad (by positivity : 0 < π * ε / X * (n : ℝ) ^ 2)
      ((n * θ / (2 * π) + j) / n)
    refine this.congr fun m => ?_
    congr 1
    field_simp
    ring
  have hnorm_a : ‖(1 : ℂ) / a ^ (1 / 2 : ℂ)‖ = Real.sqrt n * X ^ (-(1 / 4 : ℝ)) := by
    have hna : ‖a‖ = Real.sqrt X / n := by
      have ha' : a = ((ε : ℝ) : ℂ) + ((-1 / n : ℝ) : ℂ) * I := by rw [ha_def]; push_cast; ring
      have hsq : Complex.normSq a = X / (n : ℝ) ^ 2 := by
        rw [ha', Complex.normSq_add_mul_I, hX]
        field_simp
        ring
      rw [Complex.norm_def, hsq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn0.le]
    rw [norm_div, norm_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real, hna, Real.div_rpow (Real.sqrt_nonneg _) hn0.le,
      Real.sqrt_eq_rpow X, ← Real.rpow_mul hX0.le, ← Real.sqrt_eq_rpow (n : ℝ),
      Real.rpow_neg hX0.le]
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    have : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    field_simp
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal, hnorm_a]
  calc rexp (-(π * ε * j ^ 2)) * (Real.sqrt n * X ^ (-(1 / 4 : ℝ)) *
        ‖∑' m : ℤ, cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖)
      ≤ rexp (-(π * ε * j ^ 2)) * (Real.sqrt n * X ^ (-(1 / 4 : ℝ)) *
        ∑' m : ℤ, ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖) := by
        gcongr
        exact norm_tsum_le_tsum_norm hsumD
    _ = _ := by
        simp_rw [hdual]
        rw [tsum_mul_left, show ∀ x y z w : ℝ, x * (y * (z * w)) = y * w * (x * z) from
          fun x y z w => by ring, ← Real.exp_add]
        simp

theorem sum_tsum_mul_add {n : ℕ} (hn : 0 < n) (f : ℤ → ℝ) (hf : Summable f) :
    ∑ j ∈ Finset.range n, ∑' q : ℤ, f (q * n + j) = ∑' x : ℤ, f x := by
  have : NeZero n := ⟨hn.ne'⟩
  set e := (Int.divModEquiv n).symm
  have hs : Summable fun p : ℤ × Fin n => f (e p) := e.summable_iff.2 hf
  have hs' : Summable fun p : Fin n × ℤ => f (e (p.2, p.1)) :=
    (Equiv.prodComm (Fin n) ℤ).summable_iff.2 hs
  rw [← e.tsum_eq f, ← (Equiv.prodComm (Fin n) ℤ).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.swap]
  rw [Summable.tsum_prod' hs' (fun _ => ?_), tsum_fintype,
    ← Fin.sum_univ_eq_sum_range (fun j => ∑' q : ℤ, f (q * n + j)) n]
  · rfl
  · exact hs'.comp_injective (fun _ _ h => by simpa using h)

/-- The Gaussian taper `w(k) = √ε ∑_{j<n} e^{-π ε (k-j)²}`. -/
def gaussWindow (n : ℕ) (ε : ℝ) (k : ℤ) : ℝ :=
  Real.sqrt ε * ∑ j ∈ Finset.range n, rexp (-(π * ε) * ((k : ℝ) - j) ^ 2)

/-- The tapered chirp coefficients `a_k = w(k) e^{π i k² / n}`. -/
def chirpCoeff (n : ℕ) (ε : ℝ) (k : ℤ) : ℂ :=
  (gaussWindow n ε k : ℂ) * cexp (π * I * (k : ℂ) ^ 2 / n)

/-- The sup-norm majorant `√n (1 + n²ε²)^{1/4} Θ(π/ε)`. -/
def chirpSupBound (n : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (1 / 4 : ℝ) * thetaMajorant (π / ε)

theorem gaussWindow_nonneg (n : ℕ) (ε : ℝ) (k : ℤ) : 0 ≤ gaussWindow n ε k :=
  mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem norm_chirpCoeff_mul (n : ℕ) (ε : ℝ) (k : ℤ) (θ : ℝ) :
    ‖chirpCoeff n ε k * cexp (I * k * θ)‖ = gaussWindow n ε k := by
  have h1 : ‖cexp (π * I * (k : ℂ) ^ 2 / n)‖ = 1 := by
    rw [show (π : ℂ) * I * (k : ℂ) ^ 2 / n = ((π * (k : ℝ) ^ 2 / n : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖cexp (I * k * θ)‖ = 1 := by
    rw [show I * (k : ℂ) * θ = (((k : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [chirpCoeff, norm_mul, norm_mul, h1, h2, Complex.norm_real,
    Real.norm_of_nonneg (gaussWindow_nonneg n ε k)]
  ring

theorem summable_gaussWindow (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (gaussWindow n ε) := by
  refine Summable.mul_left _ (summable_sum fun j _ => ?_)
  exact summable_rexp_quad (by positivity : 0 < π * ε) j

theorem chirp_term_eq (n : ℕ) (ε : ℝ) (k : ℤ) (θ : ℝ) :
    chirpCoeff n ε k * cexp (I * k * θ) = (Real.sqrt ε : ℂ) * ∑ j ∈ Finset.range n,
      cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n + I * k * θ) := by
  rw [chirpCoeff, gaussWindow]
  push_cast
  simp only [Complex.exp_add, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem norm_tsum_chirp_le_sum {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ‖∑' k : ℤ, chirpCoeff n ε k * cexp (I * k * θ)‖ ≤ Real.sqrt ε * ∑ j ∈ Finset.range n,
      ‖∑' k : ℤ, cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n
        + I * k * θ)‖ := by
  simp_rw [chirp_term_eq]
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)
  · intro j _
    exact summable_window_term ε hε n j hn θ

theorem sum_norm_window_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ∑ j ∈ Finset.range n, ‖∑' k : ℤ, cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2
        + π * I * (k : ℂ) ^ 2 / n + I * k * θ)‖
      ≤ Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) *
        ∑' x : ℤ, rexp (-(π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) *
          ((x : ℝ) - -(n * θ / (2 * π))) ^ 2) := by
  have hA : 0 < π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2) := by positivity
  have hfs := summable_rexp_quad hA (-(n * θ / (2 * π)))
  rw [← sum_tsum_mul_add hn _ hfs, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (norm_tsum_window_le hε hn j θ).trans (le_of_eq ?_)
  refine congrArg (fun S => Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) * S) ?_
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun q => ?_
  simp only [Equiv.neg_apply, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

/-- Sup norm of the full tapered chirp on the unit circle. -/
theorem norm_tsum_chirp_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ‖∑' k : ℤ, chirpCoeff n ε k * cexp (I * k * θ)‖ ≤ chirpSupBound n ε := by
  have hX0 : 0 < 1 + (n : ℝ) ^ 2 * ε ^ 2 := by positivity
  have hA0 : 0 < π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2) := by positivity
  have h1 := norm_tsum_chirp_le_sum hn hε θ
  have h2 := sum_norm_window_le hn hε θ
  have h3 := tsum_rexp_shift_le hA0 (-(n * θ / (2 * π)))
  have hθ : thetaMajorant (π ^ 2 / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2))) ≤ thetaMajorant (π / ε) := by
    refine thetaMajorant_anti (by positivity) ?_
    rw [show π ^ 2 / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) = π / ε * (1 + (n : ℝ) ^ 2 * ε ^ 2) by
      field_simp]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ((n : ℝ) * ε)])
  have hsq : Real.sqrt (π / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)))
      = Real.sqrt (1 + (n : ℝ) ^ 2 * ε ^ 2) / Real.sqrt ε := by
    rw [show π / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) = (1 + (n : ℝ) ^ 2 * ε ^ 2) / ε by
      field_simp, Real.sqrt_div' _ hε.le]
  have hpow : Real.sqrt (1 + (n : ℝ) ^ 2 * ε ^ 2) * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ))
      = (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0]; norm_num
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hT0 : 0 ≤ Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hX0.le _)
  calc ‖∑' k : ℤ, chirpCoeff n ε k * cexp (I * k * θ)‖
      ≤ Real.sqrt ε * (Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (π / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2))) *
            thetaMajorant (π ^ 2 / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2))))) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hT0))
          hse.le)
    _ ≤ Real.sqrt ε * (Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (π / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2))) * thetaMajorant (π / ε))) := by
        gcongr
    _ = chirpSupBound n ε := by
        have hse' : Real.sqrt ε ≠ 0 := hse.ne'
        rw [hsq, chirpSupBound, ← hpow]
        field_simp

/-! ## Truncation of the tapered chirp -/

theorem sum_range_shift_int {M : Type*} [AddCommMonoid M] (n L : ℕ) (g : ℤ → M) :
    ∑ i ∈ Finset.range (n + 2 * L), g ((i : ℤ) - L)
      = ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), g k := by
  refine Finset.sum_nbij' (fun i : ℕ => (i : ℤ) - L) (fun k : ℤ => (k + L).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢
    omega
  · intro _ _; simp
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intro _ _; rfl

/-- The truncated tapered chirp polynomial `∑_{i < n + 2L} a_{i - L} z^i`. -/
def chirpPoly (n L : ℕ) (ε : ℝ) : ℂ[X] :=
  ∑ i ∈ Finset.range (n + 2 * L), Polynomial.C (chirpCoeff n ε ((i : ℤ) - L)) * Polynomial.X ^ i

theorem chirpPoly_coeff (n L : ℕ) (ε : ℝ) (i : ℕ) :
    (chirpPoly n L ε).coeff i = if i < n + 2 * L then chirpCoeff n ε ((i : ℤ) - L) else 0 := by
  rw [chirpPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem chirpPoly_eval_eq_sum (n L : ℕ) (ε : ℝ) {d : ℕ} (hd : n + 2 * L ≤ d) (z : ℂ) :
    (chirpPoly n L ε).eval z = ∑ i ∈ Finset.range d, (chirpPoly n L ε).coeff i * z ^ i := by
  conv_lhs => rw [chirpPoly, Polynomial.eval_finsetSum]
  have hsub : ∑ i ∈ Finset.range (n + 2 * L), (chirpPoly n L ε).coeff i * z ^ i
      = ∑ i ∈ Finset.range d, (chirpPoly n L ε).coeff i * z ^ i := by
    refine Finset.sum_subset (Finset.range_subset_range.2 hd) fun i _ hi => ?_
    have hlt : ¬ i < n + 2 * L := by simpa using hi
    simp [chirpPoly_coeff, ite_eq_right hlt]
  rw [← hsub]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < n + 2 * L := Finset.mem_range.1 hi
  simp [chirpPoly_coeff, ite_eq_left hlt]

theorem chirpPoly_eval_circle (n L : ℕ) (ε θ : ℝ) :
    (chirpPoly n L ε).eval (cexp (I * θ)) = cexp (I * L * θ) *
      ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), chirpCoeff n ε k * cexp (I * k * θ) := by
  rw [chirpPoly, Polynomial.eval_finsetSum, ← sum_range_shift_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : cexp (I * θ) ^ i = cexp (I * (i : ℂ) * θ) := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have e2 : cexp (I * L * θ) * cexp (I * (((i : ℤ) - L : ℤ) : ℂ) * θ) = cexp (I * (i : ℂ) * θ) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, e1, ← e2]
  ring

/-- The truncation tail `n √2 e^{-π ε L² / 2} Θ(2π/ε)`. -/
def chirpTail (n L : ℕ) (ε : ℝ) : ℝ :=
  n * Real.sqrt 2 * rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * thetaMajorant (2 * π / ε)

theorem gauss_tail_le {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2)
        - ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)
      ≤ rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * (Real.sqrt (2 / ε) * thetaMajorant (2 * π / ε)) := by
  have hπ := Real.pi_pos
  set g : ℤ → ℝ := fun x => rexp (-(π * ε) * (x : ℝ) ^ 2) with hg
  have hgs : Summable g := by simpa [hg] using summable_rexp_quad (by positivity : 0 < π * ε) 0
  have hsplit := hgs.sum_add_tsum_compl (s := Finset.Icc (-(L : ℤ)) L)
  have hcomp : ∑' x : ℤ, g x - ∑ d ∈ Finset.Icc (-(L : ℤ)) L, g d
      = ∑' x : ℤ, ((↑(Finset.Icc (-(L : ℤ)) L) : Set ℤ)ᶜ).indicator g x := by
    rw [← _root_.tsum_subtype]; linarith
  change ∑' x : ℤ, g x - ∑ d ∈ Finset.Icc (-(L : ℤ)) L, g d ≤ _
  rw [hcomp]
  have hmaj : Summable fun x : ℤ =>
      rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * rexp (-(π * ε / 2) * ((x : ℝ) - 0) ^ 2) :=
    (summable_rexp_quad (by positivity) 0).mul_left _
  calc ∑' x : ℤ, ((↑(Finset.Icc (-(L : ℤ)) L) : Set ℤ)ᶜ).indicator g x
      ≤ ∑' x : ℤ, rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * rexp (-(π * ε / 2) * ((x : ℝ) - 0) ^ 2) := by
        refine Summable.tsum_le_tsum (fun x => ?_) (hgs.indicator _) hmaj
        by_cases hx : x ∈ ((↑(Finset.Icc (-(L : ℤ)) L) : Set ℤ)ᶜ)
        · rw [Set.indicator_of_mem hx, hg, ← Real.exp_add]
          apply Real.exp_le_exp.2
          simp only [Set.mem_compl_iff, Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hx
          have hxL : (L : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := by
            rcases hx with hx | hx
            · have : (x : ℝ) ≤ -(L : ℝ) - 1 := by exact_mod_cast (by omega : x ≤ -(L : ℤ) - 1)
              nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
            · have : (L : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (by omega : (L : ℤ) + 1 ≤ x)
              nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
          nlinarith [mul_le_mul_of_nonneg_left hxL (le_of_lt (mul_pos hπ hε))]
        · rw [Set.indicator_of_notMem hx]; positivity
    _ = rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * ∑' x : ℤ, rexp (-(π * ε / 2) * ((x : ℝ) - 0) ^ 2) :=
        tsum_mul_left
    _ ≤ rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * (Real.sqrt (2 / ε) * thetaMajorant (2 * π / ε)) := by
        gcongr
        have := tsum_rexp_shift_le (by positivity : 0 < π * ε / 2) 0
        rwa [show π / (π * ε / 2) = 2 / ε by field_simp,
          show π ^ 2 / (π * ε / 2) = 2 * π / ε by field_simp] at this

theorem one_le_sqrt_mul_tsum_gauss {ε : ℝ} (hε : 0 < ε) :
    1 ≤ Real.sqrt ε * ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2) := by
  have h := Real.tsum_exp_neg_mul_int_sq hε
  have hs : Summable fun n : ℤ => rexp (-π / ε * (n : ℝ) ^ 2) := by
    have := summable_rexp_quad (by positivity : 0 < π / ε) 0
    refine this.congr fun n => ?_
    congr 1; ring
  have h1 : 1 ≤ ∑' n : ℤ, rexp (-π / ε * (n : ℝ) ^ 2) := by
    have := hs.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
    simpa using this
  have hE : ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2) = ∑' n : ℤ, rexp (-π * ε * (n : ℝ) ^ 2) := by
    congr 1; ext n; congr 1; ring
  rw [hE, h, ← Real.sqrt_eq_rpow, ← mul_assoc, mul_one_div_cancel (Real.sqrt_pos.2 hε).ne',
    one_mul]
  exact h1

theorem tsum_gaussWindow_eq (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∑' k : ℤ, gaussWindow n ε k = n * (Real.sqrt ε * ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2)) := by
  unfold gaussWindow
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · have : ∀ j ∈ Finset.range n, ∑' k : ℤ, rexp (-(π * ε) * ((k : ℝ) - j) ^ 2)
        = ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2) := by
      intro j _
      have := (Equiv.subRight (j : ℤ)).tsum_eq (fun x : ℤ => rexp (-(π * ε) * (x : ℝ) ^ 2))
      simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_natCast] at this
      exact this
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · intro j _
    exact summable_rexp_quad (by positivity : 0 < π * ε) (j : ℝ)

theorem sum_Ico_gaussWindow_ge (n L : ℕ) {ε : ℝ} :
    n * (Real.sqrt ε * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2))
      ≤ ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), gaussWindow n ε k := by
  unfold gaussWindow
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hj : ∀ j ∈ Finset.range n, ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), rexp (-(π * ε) * ((k : ℝ) - j) ^ 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have himg : ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)
        = ∑ k ∈ (Finset.Icc (-(L : ℤ)) L).image (· + (j : ℤ)),
            rexp (-(π * ε) * ((k : ℝ) - j) ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring_nf
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
    intro k hk
    simp only [Finset.mem_image, Finset.mem_Icc] at hk
    obtain ⟨d, ⟨hd1, hd2⟩, rfl⟩ := hk
    simp only [Finset.mem_Ico]
    omega
  have h := Finset.sum_le_sum hj
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  calc (n : ℝ) * (Real.sqrt ε * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2))
      = Real.sqrt ε * (n * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem tail_gaussWindow_le (n L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∑' k : ℤ, gaussWindow n ε k - ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), gaussWindow n ε k
      ≤ chirpTail n L ε := by
  rw [tsum_gaussWindow_eq n hε]
  have h1 := sum_Ico_gaussWindow_ge n L (ε := ε)
  have h2 := gauss_tail_le hε L
  have h3 : Real.sqrt ε * (rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) *
      (Real.sqrt (2 / ε) * thetaMajorant (2 * π / ε)))
      = Real.sqrt 2 * rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * thetaMajorant (2 * π / ε) := by
    have : Real.sqrt ε * Real.sqrt (2 / ε) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul hε.le]; congr 1; field_simp
    calc _ = (Real.sqrt ε * Real.sqrt (2 / ε)) * rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) *
          thetaMajorant (2 * π / ε) := by ring
      _ = _ := by rw [this]
  have h4 : n * (Real.sqrt ε * ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2))
      - n * (Real.sqrt ε * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2))
      ≤ chirpTail n L ε := by
    rw [← mul_sub, ← mul_sub, chirpTail]
    calc (n : ℝ) * (Real.sqrt ε * (∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2)
          - ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)))
        ≤ n * (Real.sqrt ε * (rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) *
          (Real.sqrt (2 / ε) * thetaMajorant (2 * π / ε)))) := by gcongr
      _ = _ := by rw [h3]; ring
  linarith

/-- Sup-norm bound of the truncated tapered chirp on the closed unit disc. -/
theorem norm_chirpPoly_eval_le {n : ℕ} (hn : 0 < n) (L : ℕ) {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖(chirpPoly n L ε).eval z‖ ≤ chirpSupBound n ε + chirpTail n L ε := by
  refine norm_eval_le_of_norm_le zero_le_one (fun w hw => ?_) hz
  rw [mem_sphere_zero_iff_norm] at hw
  have hwθ : w = cexp (I * (arg w : ℝ)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [hw, Complex.ofReal_one, one_mul, mul_comm]
  rw [hwθ, chirpPoly_eval_circle]
  set θ := arg w
  set S := Finset.Ico (-(L : ℤ)) (n + L)
  set h : ℤ → ℂ := fun k => chirpCoeff n ε k * cexp (I * k * θ)
  have hnorm : ∀ k, ‖h k‖ = gaussWindow n ε k := fun k => norm_chirpCoeff_mul n ε k θ
  have hsn : Summable fun k => ‖h k‖ := by
    simp_rw [hnorm]; exact summable_gaussWindow n hε
  have hs : Summable h := hsn.of_norm
  have hsplit := hs.sum_add_tsum_compl (s := S)
  have hsplitw := (summable_gaussWindow n hε).sum_add_tsum_compl (s := S)
  have hL1 : ‖cexp (I * L * θ)‖ = 1 := by
    rw [show I * (L : ℂ) * θ = (((L : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hL1, one_mul]
  have heq : ∑ k ∈ S, h k = ∑' k, h k - ∑' k : ↑((S : Set ℤ)ᶜ), h k := by
    rw [← hsplit]; ring
  change ‖∑ k ∈ S, h k‖ ≤ _
  rw [heq]
  have hcomp : ‖∑' k : ↑((S : Set ℤ)ᶜ), h k‖ ≤ chirpTail n L ε := by
    calc ‖∑' k : ↑((S : Set ℤ)ᶜ), h k‖ ≤ ∑' k : ↑((S : Set ℤ)ᶜ), ‖h k‖ :=
          norm_tsum_le_tsum_norm (hsn.subtype _)
      _ = ∑' k : ↑((S : Set ℤ)ᶜ), gaussWindow n ε k := by simp_rw [hnorm]
      _ = ∑' k : ℤ, gaussWindow n ε k - ∑ k ∈ S, gaussWindow n ε k := by
          rw [← hsplitw]; ring
      _ ≤ chirpTail n L ε := tail_gaussWindow_le n L hε
  calc ‖∑' k, h k - ∑' k : ↑((S : Set ℤ)ᶜ), h k‖
      ≤ ‖∑' k, h k‖ + ‖∑' k : ↑((S : Set ℤ)ᶜ), h k‖ := norm_sub_le _ _
    _ ≤ chirpSupBound n ε + chirpTail n L ε := add_le_add (norm_tsum_chirp_le hn hε θ) hcomp

/-- Coefficient `ℓ¹` mass of the truncated tapered chirp. -/
theorem coeff_sum_chirpPoly_ge_range (n L : ℕ) {ε : ℝ} (hε : 0 < ε) {d : ℕ}
    (hd : n + 2 * L ≤ d) :
    (n : ℝ) - chirpTail n L ε ≤ ∑ i ∈ Finset.range d, ‖(chirpPoly n L ε).coeff i‖ := by
  have hsum : ∑ i ∈ Finset.range d, ‖(chirpPoly n L ε).coeff i‖
      = ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), gaussWindow n ε k := by
    rw [← sum_range_shift_int]
    rw [← Finset.sum_subset (f := fun i => ‖(chirpPoly n L ε).coeff i‖)
      (Finset.range_subset_range.2 hd) (fun i _ hi => by
        have hlt : ¬ i < n + 2 * L := by simpa using hi
        simp only [chirpPoly_coeff, ite_eq_right hlt, norm_zero])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < n + 2 * L := by simpa using hi
    rw [chirpPoly_coeff, ite_eq_left hlt, chirpCoeff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussWindow_nonneg _ _ _)]
    have : ‖cexp (π * I * (((i : ℤ) - L : ℤ) : ℂ) ^ 2 / n)‖ = 1 := by
      rw [show (π : ℂ) * I * (((i : ℤ) - L : ℤ) : ℂ) ^ 2 / n
          = ((π * (((i : ℤ) - L : ℤ) : ℝ) ^ 2 / n : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, mul_one]
  rw [hsum]
  have h1 := tail_gaussWindow_le n L hε
  have h2 : (n : ℝ) ≤ ∑' k : ℤ, gaussWindow n ε k := by
    rw [tsum_gaussWindow_eq n hε]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_sqrt_mul_tsum_gauss hε)
  linarith

/-! ## Parameter schedule `n = r^8`, `L = r^7`, `ε = r^{-10}` -/

def chirpErr (r : ℕ) : ℝ :=
  Real.sqrt 2 * rexp (-(π * (r : ℝ) ^ 4 / 2)) * thetaMajorant (2 * π * (r : ℝ) ^ 10)

def chirpRatio (r : ℕ) : ℝ :=
  (1 - chirpErr r) /
    ((1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ) * thetaMajorant (π * (r : ℝ) ^ 10) + (r : ℝ) ^ 4 * chirpErr r)

theorem chirpTail_param {r : ℕ} (hr : 0 < r) :
    chirpTail (r ^ 8) (r ^ 7) (1 / (r : ℝ) ^ 10) = (r : ℝ) ^ 8 * chirpErr r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [chirpTail, chirpErr, show π * (1 / (r : ℝ) ^ 10) * (((r ^ 7 : ℕ) : ℝ)) ^ 2 / 2
      = π * (r : ℝ) ^ 4 / 2 by push_cast; field_simp,
    show 2 * π / (1 / (r : ℝ) ^ 10) = 2 * π * (r : ℝ) ^ 10 by field_simp]
  push_cast
  ring

theorem chirpSupBound_param {r : ℕ} (hr : 0 < r) :
    chirpSupBound (r ^ 8) (1 / (r : ℝ) ^ 10)
      = (r : ℝ) ^ 4 * ((1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ) * thetaMajorant (π * (r : ℝ) ^ 10)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [chirpSupBound, show π / (1 / (r : ℝ) ^ 10) = π * (r : ℝ) ^ 10 by field_simp,
    show (1 : ℝ) + (((r ^ 8 : ℕ) : ℝ)) ^ 2 * (1 / (r : ℝ) ^ 10) ^ 2 = 1 + 1 / (r : ℝ) ^ 4 by
      push_cast; field_simp]
  have : Real.sqrt (((r ^ 8 : ℕ) : ℝ)) = (r : ℝ) ^ 4 := by
    rw [show (((r ^ 8 : ℕ) : ℝ)) = ((r : ℝ) ^ 4) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  rw [this]
  ring

theorem chirpErr_nonneg (r : ℕ) : 0 ≤ chirpErr r := by
  unfold chirpErr
  have h : 0 ≤ thetaMajorant (2 * π * (r : ℝ) ^ 10) := by
    unfold thetaMajorant
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · have : 0 < 2 * π * (r : ℝ) ^ 10 := by positivity
      have hv : rexp (-(2 * π * (r : ℝ) ^ 10)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤
        1 - rexp (-(2 * π * (r : ℝ) ^ 10)))
      positivity
  positivity

theorem tendsto_thetaMajorant_one :
    Tendsto thetaMajorant atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ => rexp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hd : Tendsto (fun t : ℝ => 1 - rexp (-t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub he
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).div hd (by norm_num)).mul he
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).add h
  rw [show (1 : ℝ) + 2 / (1 - 0) * 0 = 1 by norm_num] at h'
  exact h'

theorem tendsto_natCast_pow_atTop {k : ℕ} (hk : k ≠ 0) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun r : ℕ => c * (r : ℝ) ^ k) atTop atTop :=
  (tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop |>.const_mul_atTop hc

theorem tendsto_chirpErr_zero : Tendsto chirpErr atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => rexp (-(π * (r : ℝ) ^ 4 / 2))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_pow_atTop (k := 4) (by norm_num) (π / 2) (by positivity))
    refine this.congr fun r => ?_
    simp only [Function.comp]; congr 1; ring
  have h2 := tendsto_thetaMajorant_one.comp
    (tendsto_natCast_pow_atTop (k := 10) (by norm_num) (2 * π) (by positivity))
  have := (h1.const_mul (Real.sqrt 2)).mul h2
  rw [mul_zero, zero_mul] at this
  exact this

theorem tendsto_pow_mul_chirpErr_zero :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 4 * chirpErr r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (r : ℝ) ^ 4 * rexp (-(π * (r : ℝ) ^ 4 / 2))) atTop (𝓝 0) := by
    have hy := tendsto_natCast_pow_atTop (k := 4) (by norm_num) (π / 2) (by positivity)
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hy).const_mul (2 / π)
    rw [mul_zero] at this
    refine this.congr fun r => ?_
    simp only [Function.comp, pow_one]
    rw [show -(π / 2 * (r : ℝ) ^ 4) = -(π * (r : ℝ) ^ 4 / 2) by ring]
    field_simp
  have h2 := tendsto_thetaMajorant_one.comp
    (tendsto_natCast_pow_atTop (k := 10) (by norm_num) (2 * π) (by positivity))
  have := (h1.const_mul (Real.sqrt 2)).mul h2
  rw [mul_zero, zero_mul] at this
  refine this.congr fun r => ?_
  simp only [chirpErr, Function.comp]
  ring

theorem tendsto_chirpRatio_one : Tendsto chirpRatio atTop (𝓝 1) := by
  have hq : Tendsto (fun r : ℕ => 1 / (r : ℝ) ^ 4) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (this.inv_tendsto_atTop).congr fun r => by simp [one_div]
  have hrp : Tendsto (fun r : ℕ => (1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ)) atTop (𝓝 1) := by
    have := ((hq.const_add 1).rpow_const (p := 1 / 4) (Or.inl (by norm_num)))
    simpa using this
  have hθ := tendsto_thetaMajorant_one.comp
    (tendsto_natCast_pow_atTop (k := 10) (by norm_num) π Real.pi_pos)
  have hden := (hrp.mul hθ).add tendsto_pow_mul_chirpErr_zero
  have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_chirpErr_zero
  have := hnum.div hden (by norm_num)
  rw [show ((1 : ℝ) - 0) / (1 * 1 + 0) = 1 by norm_num] at this
  exact this

/-- Largest `r` with `r^8 + 2 r^7 ≤ d`. -/
def chirpScale (d : ℕ) : ℕ := Nat.findGreatest (fun r => r ^ 8 + 2 * r ^ 7 ≤ d) d

theorem chirpScale_spec {d : ℕ} (hd : 3 ≤ d) :
    1 ≤ chirpScale d ∧ chirpScale d ^ 8 + 2 * chirpScale d ^ 7 ≤ d ∧
      d < (chirpScale d + 1) ^ 8 + 2 * (chirpScale d + 1) ^ 7 := by
  have h1 : 1 ≤ chirpScale d := Nat.le_findGreatest (by omega) (by norm_num; omega)
  refine ⟨h1, Nat.findGreatest_spec (P := fun r => r ^ 8 + 2 * r ^ 7 ≤ d) (m := 1)
    (by omega) (by norm_num; omega), ?_⟩
  by_contra hc0
  have hc : (chirpScale d + 1) ^ 8 + 2 * (chirpScale d + 1) ^ 7 ≤ d := not_lt.1 hc0
  have hle : chirpScale d + 1 ≤ d := by
    have : chirpScale d + 1 ≤ (chirpScale d + 1) ^ 8 :=
      Nat.le_self_pow (by norm_num) _
    omega
  have := Nat.findGreatest_is_greatest (P := fun r => r ^ 8 + 2 * r ^ 7 ≤ d)
    (Nat.lt_succ_self (chirpScale d)) hle
  exact this hc

theorem tendsto_chirpScale : Tendsto chirpScale atTop atTop := by
  refine tendsto_atTop_atTop.2 fun R => ⟨R ^ 8 + 2 * R ^ 7 + R, fun d hd => ?_⟩
  exact Nat.le_findGreatest (by omega) (by omega)

theorem tendsto_ratio_poly_one :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 8 / (((r : ℝ) + 1) ^ 8 + 2 * ((r : ℝ) + 1) ^ 7))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℕ => (1 : ℝ) / r) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (((ht.const_add 1).pow 8).add (((ht.const_add 1).pow 7).mul ht |>.const_mul 2)).inv₀
    (by norm_num)
  simp only [add_zero, one_pow, mul_zero, inv_one] at h
  refine h.congr' (eventually_atTop.2 ⟨1, fun r hr => ?_⟩)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  field_simp

/-- Explicit lower envelope `(r^4 / √d) · chirpRatio r` at `r = chirpScale d`, tending to `1`. -/
def chirpLower (d : ℕ) : ℝ := ((chirpScale d : ℝ) ^ 4 / Real.sqrt d) * chirpRatio (chirpScale d)

theorem tendsto_chirpLower_one : Tendsto chirpLower atTop (𝓝 1) := by
  have hsq : Tendsto (fun d : ℕ => (chirpScale d : ℝ) ^ 8 / d) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_ratio_poly_one.comp tendsto_chirpScale) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with d hd
      obtain ⟨_, _, h3⟩ := chirpScale_spec hd
      have h3' : (d : ℝ) < ((chirpScale d : ℝ) + 1) ^ 8 + 2 * ((chirpScale d : ℝ) + 1) ^ 7 := by
        exact_mod_cast h3
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      simp only [Function.comp_apply]
      exact div_le_div_of_nonneg_left (by positivity) hd0 h3'.le
    · filter_upwards [eventually_ge_atTop 3] with d hd
      obtain ⟨_, h2, _⟩ := chirpScale_spec hd
      have h2' : (chirpScale d : ℝ) ^ 8 + 2 * (chirpScale d : ℝ) ^ 7 ≤ d := by exact_mod_cast h2
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      rw [div_le_one hd0]
      nlinarith [pow_nonneg (Nat.cast_nonneg (chirpScale d) : (0 : ℝ) ≤ chirpScale d) 7]
  have hroot : Tendsto (fun d : ℕ => (chirpScale d : ℝ) ^ 4 / Real.sqrt d) atTop (𝓝 1) := by
    have := hsq.sqrt
    rw [Real.sqrt_one] at this
    refine this.congr' (eventually_atTop.2 ⟨1, fun d _ => ?_⟩)
    rw [Real.sqrt_div' _ (Nat.cast_nonneg _), show (chirpScale d : ℝ) ^ 8
      = ((chirpScale d : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have := hroot.mul (tendsto_chirpRatio_one.comp tendsto_chirpScale)
  rw [mul_one] at this
  exact this

/-- Quantitative chirp algebra turning `F * ∑_{k<d} |a_k| ≤ K M d^{1/2-α}` into
`F * d^α * chirpLower d ≤ K`. -/
lemma factor_mul_chirpLower_le {F α K : ℝ} (hF : 0 < F) {d : ℕ} (hd : 3 ≤ d)
    (hchirp : ∀ (n L : ℕ) (ε : ℝ), 0 < n → n + 2 * L ≤ d → 0 < ε →
      F * ((n : ℝ) - chirpTail n L ε)
        ≤ K * (chirpSupBound n ε + chirpTail n L ε) * (d : ℝ) ^ (1 / 2 - α)) :
    F * (d : ℝ) ^ α * chirpLower d ≤ K := by
  obtain ⟨hr1, h2, _⟩ := chirpScale_spec hd
  set r := chirpScale d
  have hr : 0 < r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hd1 : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hmain := hchirp (r ^ 8) (r ^ 7) (1 / (r : ℝ) ^ 10) (by positivity) h2 (by positivity)
  rw [chirpTail_param hr, chirpSupBound_param hr] at hmain
  set E := chirpErr r
  set Y := (1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ) * thetaMajorant (π * (r : ℝ) ^ 10) + (r : ℝ) ^ 4 * E
  have hY : 0 < Y := by
    have h1 : 0 < (1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have h2' := one_le_thetaMajorant (by positivity : 0 < π * (r : ℝ) ^ 10)
    have h3' := chirpErr_nonneg r
    positivity
  have hsplit : (d : ℝ) ^ (1 / 2 - α) * (d : ℝ) ^ α = Real.sqrt d := by
    rw [← Real.rpow_add hd0, sub_add_cancel, Real.sqrt_eq_rpow]
  have hmain' : F * (r : ℝ) ^ 8 * (1 - E) ≤ K * ((r : ℝ) ^ 4 * Y) * (d : ℝ) ^ (1 / 2 - α) := by
    have : ((r ^ 8 : ℕ) : ℝ) = (r : ℝ) ^ 8 := by push_cast; ring
    rw [this] at hmain
    calc F * (r : ℝ) ^ 8 * (1 - E) = F * ((r : ℝ) ^ 8 - (r : ℝ) ^ 8 * E) := by ring
      _ ≤ _ := hmain
      _ = K * ((r : ℝ) ^ 4 * Y) * (d : ℝ) ^ (1 / 2 - α) := by simp only [Y]; ring
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hda : 0 < (d : ℝ) ^ α := Real.rpow_pos_of_pos hd0 _
  have key : F * (r : ℝ) ^ 4 * (1 - E) ≤ K * Y * (d : ℝ) ^ (1 / 2 - α) := by
    have h4 : (0 : ℝ) < (r : ℝ) ^ 4 := by positivity
    have : (r : ℝ) ^ 4 * (F * (r : ℝ) ^ 4 * (1 - E))
        ≤ (r : ℝ) ^ 4 * (K * Y * (d : ℝ) ^ (1 / 2 - α)) := by
      calc _ = F * (r : ℝ) ^ 8 * (1 - E) := by ring
        _ ≤ _ := hmain'
        _ = _ := by ring
    exact le_of_mul_le_mul_left this h4
  rw [chirpLower, chirpRatio]
  change F * (d : ℝ) ^ α * (((r : ℝ) ^ 4 / Real.sqrt d) * ((1 - E) / Y)) ≤ K
  rw [show F * (d : ℝ) ^ α * (((r : ℝ) ^ 4 / Real.sqrt d) * ((1 - E) / Y))
      = (d : ℝ) ^ α * (F * (r : ℝ) ^ 4 * (1 - E)) / (Real.sqrt d * Y) by
    have := hsd.ne'; have := hY.ne'; field_simp, div_le_iff₀ (mul_pos hsd hY)]
  calc (d : ℝ) ^ α * (F * (r : ℝ) ^ 4 * (1 - E))
      ≤ (d : ℝ) ^ α * (K * Y * (d : ℝ) ^ (1 / 2 - α)) := mul_le_mul_of_nonneg_left key hda.le
    _ = K * (Real.sqrt d * Y) := by rw [← hsplit]; ring

/-! ## Unweighted truncated shift: asymptotic constant `1` -/

theorem unitShift_crouzeix_ge_chirpLower {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 3 ≤ N) {K : ℝ}
    (hK : 0 ≤ K) (h : HasCrouzeixBound p (unitShiftMat N) K) :
    (N : ℝ) ^ |1 / p - 1 / 2| * chirpLower N ≤ K := by
  have := factor_mul_chirpLower_le (F := 1) (α := |1 / p - 1 / 2|) (K := K) zero_lt_one hN
    fun n L ε hn hNL hε => by
      rw [one_mul]
      have hM0 : 0 ≤ chirpSupBound n ε + chirpTail n L ε :=
        (norm_nonneg _).trans (norm_chirpPoly_eval_le hn L hε (z := 0) (by simp))
      refine (coeff_sum_chirpPoly_ge_range n L hε hNL).trans ?_
      refine coeff_sum_le_of_hasCrouzeixBound_unitShift hp hK h (chirpPoly n L ε).coeff hM0 ?_
      intro z hz
      rw [← chirpPoly_eval_eq_sum n L ε hNL z]
      exact norm_chirpPoly_eval_le hn L hε hz
  simpa using this

theorem le_crouzeixConst_unitShiftMat {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 3 ≤ N) :
    (N : ℝ) ^ |1 / p - 1 / 2| * chirpLower N ≤ crouzeixConst p (unitShiftMat N) := by
  refine le_csInf ⟨_, ?_, hasCrouzeixBound_unitShiftMat_cos hp (by omega)⟩ fun K hK =>
    unitShift_crouzeix_ge_chirpLower hp hN hK.1 hK.2
  exact mul_nonneg (pow_nonneg (inv_nonneg.2 (cos_pi_div_pos (by omega)).le) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **Exact asymptotic Crouzeix constant of the unweighted truncated shift:**
`N^{-|1/p - 1/2|} C^W(S_N) → 1` as `N → ∞` for every `1 < p < ∞`. -/
theorem tendsto_unitShift_crouzeix_ratio_one {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-|1 / p - 1 / 2|) * crouzeixConst p (unitShiftMat N))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_chirpLower_one
    tendsto_cos_inv_pow_one ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [Real.rpow_neg hN0.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hN0 _)]
    exact le_crouzeixConst_unitShiftMat hp hN
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hle := crouzeixConst_unitShiftMat_le hp (by omega : 2 ≤ N)
    rw [Real.rpow_neg hN0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hN0 _)]
    linarith [hle]

/-! ## Boosted weighted shifts: asymptotic lower bound `m^{1/m}` and strict non-extremality -/

/-- Quantitative lower bound for every admissible constant `K` of the Young-boosted shift on
`ℂ^N` (`N ≥ 4`). -/
theorem wBoost_crouzeix_ge_chirpLower {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 4 ≤ N) {K : ℝ}
    (hK : 0 ≤ K) (h : HasCrouzeixBound p (shiftMat N (wBoost p N)) K) :
    boostFactor p * ((N - 1 : ℕ) : ℝ) ^ |1 / p - 1 / 2| * chirpLower (N - 1) ≤ K := by
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hd : 3 ≤ d := by omega
  have hbf : 0 < boostFactor p := lt_trans zero_lt_one (one_lt_boostFactor hp)
  exact factor_mul_chirpLower_le hbf hd fun n L ε hn hNL hε => by
    have hM0 : 0 ≤ chirpSupBound n ε + chirpTail n L ε :=
      (norm_nonneg _).trans (norm_chirpPoly_eval_le hn L hε (z := 0) (by simp))
    refine (mul_le_mul_of_nonneg_left (coeff_sum_chirpPoly_ge_range n L hε hNL) hbf.le).trans ?_
    refine boostFactor_mul_coeff_sum_le hp (by omega : 1 ≤ d) hK h (chirpPoly n L ε).coeff hM0 ?_
    intro z hz
    rw [← chirpPoly_eval_eq_sum n L ε hNL z]
    exact norm_chirpPoly_eval_le hn L hε hz

theorem le_crouzeixConst_wBoost {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 4 ≤ N) :
    boostFactor p * ((N - 1 : ℕ) : ℝ) ^ |1 / p - 1 / 2| * chirpLower (N - 1)
      ≤ crouzeixConst p (shiftMat N (wBoost p N)) := by
  refine le_csInf ⟨_, ?_, hasCrouzeixBound_shiftMat hp (by omega)
    (fun k _ => wBoost_pos hp N k)⟩ fun K hK =>
    wBoost_crouzeix_ge_chirpLower hp hN hK.1 hK.2
  exact mul_nonneg (le_trans zero_le_one (one_le_rpow_mul_rpow_conj hp))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Normalised lower envelope for `N^{-α_p} C^W(S_{wBoost p N})`, converging to `boostFactor p`. -/
def boostedChirpLower (p : ℝ) (N : ℕ) : ℝ :=
  boostFactor p * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ |1 / p - 1 / 2| * chirpLower (N - 1)

theorem boostedChirpLower_le_crouzeixRatio_wBoost {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 4 ≤ N) :
    boostedChirpLower p N
      ≤ (N : ℝ) ^ (-|1 / p - 1 / 2|) * crouzeixConst p (shiftMat N (wBoost p N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.rpow_neg hN0.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hN0 _)]
  have hle := le_crouzeixConst_wBoost hp hN
  have heq : (N : ℝ) ^ |1 / p - 1 / 2| * boostedChirpLower p N
      = boostFactor p * ((N - 1 : ℕ) : ℝ) ^ |1 / p - 1 / 2| * chirpLower (N - 1) := by
    unfold boostedChirpLower
    rw [Real.div_rpow hN1 hN0.le]
    have hNa : (N : ℝ) ^ |1 / p - 1 / 2| ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
    field_simp
  linarith

theorem tendsto_boostedChirpLower {p : ℝ} :
    Tendsto (boostedChirpLower p) atTop (𝓝 (boostFactor p)) := by
  have hrat : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ => 1 - (1 : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h0
    refine h0.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    dsimp only
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Nat.cast_sub hN, Nat.cast_one]
    field_simp
  have hrp : Tendsto (fun N : ℕ => (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ |1 / p - 1 / 2|) atTop (𝓝 1) := by
    have := hrat.rpow_const (p := |1 / p - 1 / 2|) (Or.inl one_ne_zero)
    simpa using this
  have hch : Tendsto (fun N : ℕ => chirpLower (N - 1)) atTop (𝓝 1) :=
    tendsto_chirpLower_one.comp (tendsto_sub_atTop_nat 1)
  have h := ((tendsto_const_nhds (x := boostFactor p)).mul hrp).mul hch
  rw [mul_one, mul_one] at h
  exact h

/-- **Asymptotic boosted-shift lower bound:** for every `1 < p < ∞` and every `δ > 0`, eventually
in `N` there exists a strictly positive weight sequence `w` with `W_p(S_w) ⊆ closedBall 0 1` and
`C^W(S_w) ≥ (m^{1/m} - δ) N^{|1/p - 1/2|}`. -/
theorem eventually_exists_weightedShift_crouzeix_ge {p : ℝ} (hp : 1 < p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ w : ℕ → ℝ,
      (∀ k, 0 < w k) ∧
      spatialRangeN p (shiftMat N w) ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      (boostFactor p - δ) * (N : ℝ) ^ |1 / p - 1 / 2| ≤ crouzeixConst p (shiftMat N w) := by
  have hev := (tendsto_order.1 (tendsto_boostedChirpLower (p := p))).1
    (boostFactor p - δ) (by linarith)
  filter_upwards [hev, eventually_ge_atTop 4] with N hN hN4
  refine ⟨wBoost p N, wBoost_pos hp N, spatialRangeN_wBoost_subset_closedBall hp N, ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hle := boostedChirpLower_le_crouzeixRatio_wBoost hp hN4
  have hpos : 0 < (N : ℝ) ^ |1 / p - 1 / 2| := Real.rpow_pos_of_pos hN0 _
  have hmul := mul_le_mul_of_nonneg_right (hN.le.trans hle) hpos.le
  rwa [mul_comm (_ * _) _, ← mul_assoc, ← Real.rpow_add hN0, add_neg_cancel,
    Real.rpow_zero, one_mul] at hmul

/-- **Strict non-extremality of the unweighted truncated shift `S_N` (for all `1 < p < ∞`):**
since `n^{-α_p} C^W(S_n) → 1 < m^{1/m}`, eventually in `N` there is a positive weight sequence
`w` with `W_p(S_w) ⊆ closedBall 0 1` and `C^W(S_N) < ((1 + m^{1/m})/2) C^W(S_N) ≤ C^W(S_w)`. -/
theorem eventually_unitShift_strictly_subextremal {p : ℝ} (hp : 1 < p) :
    ∀ᶠ N : ℕ in atTop, ∃ w : ℕ → ℝ,
      (∀ k, 0 < w k) ∧
      spatialRangeN p (shiftMat N w) ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      crouzeixConst p (unitShiftMat N) < crouzeixConst p (shiftMat N w) ∧
      ((1 + boostFactor p) / 2) * crouzeixConst p (unitShiftMat N)
        ≤ crouzeixConst p (shiftMat N w) := by
  have hbf : 1 < boostFactor p := one_lt_boostFactor hp
  set b := (1 + 3 * boostFactor p) / 4
  set a := (1 + 3 * boostFactor p) / (2 * (1 + boostFactor p))
  have hden : 0 < 2 * (1 + boostFactor p) := by linarith
  have ha1 : 1 < a := by
    simp only [a]
    rw [one_lt_div hden]
    linarith
  have hmid : ((1 + boostFactor p) / 2) * a ≤ b := by
    apply le_of_eq
    simp only [a, b]
    have h1b : 1 + boostFactor p ≠ 0 := by linarith
    field_simp
    ring
  have hevU := (tendsto_order.1 (tendsto_unitShift_crouzeix_ratio_one hp)).2 a ha1
  have hevU_pos := (tendsto_order.1 (tendsto_unitShift_crouzeix_ratio_one hp)).1 (1 / 2)
    (by norm_num)
  have hevB := (tendsto_order.1 (tendsto_boostedChirpLower (p := p))).1 b
    (by simp only [b]; linarith)
  filter_upwards [hevU, hevU_pos, hevB, eventually_ge_atTop 4] with N hU hUpos hB hN4
  refine ⟨wBoost p N, wBoost_pos hp N, spatialRangeN_wBoost_subset_closedBall hp N, ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNa : 0 < (N : ℝ) ^ |1 / p - 1 / 2| := Real.rpow_pos_of_pos hN0 _
  have hCW_pos : 0 < crouzeixConst p (unitShiftMat N) := by
    by_contra hc
    have hle0 : crouzeixConst p (unitShiftMat N) ≤ 0 := not_lt.1 hc
    have : (N : ℝ) ^ (-|1 / p - 1 / 2|) * crouzeixConst p (unitShiftMat N) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hN0.le _) hle0
    linarith
  have hU' : crouzeixConst p (unitShiftMat N) ≤ a * (N : ℝ) ^ |1 / p - 1 / 2| := by
    have hm := mul_le_mul_of_nonneg_right hU.le hNa.le
    rwa [mul_comm (_ * _) _, ← mul_assoc, ← Real.rpow_add hN0, add_neg_cancel,
      Real.rpow_zero, one_mul] at hm
  have hB' : b * (N : ℝ) ^ |1 / p - 1 / 2| ≤ crouzeixConst p (shiftMat N (wBoost p N)) := by
    have hle := boostedChirpLower_le_crouzeixRatio_wBoost hp hN4
    have hm := mul_le_mul_of_nonneg_right (hB.le.trans hle) hNa.le
    rwa [mul_comm (_ * _) _, ← mul_assoc, ← Real.rpow_add hN0, add_neg_cancel,
      Real.rpow_zero, one_mul] at hm
  have hfac : ((1 + boostFactor p) / 2) * crouzeixConst p (unitShiftMat N)
      ≤ crouzeixConst p (shiftMat N (wBoost p N)) := by
    calc ((1 + boostFactor p) / 2) * crouzeixConst p (unitShiftMat N)
        ≤ ((1 + boostFactor p) / 2) * (a * (N : ℝ) ^ |1 / p - 1 / 2|) :=
          mul_le_mul_of_nonneg_left hU' (by linarith)
      _ = (((1 + boostFactor p) / 2) * a) * (N : ℝ) ^ |1 / p - 1 / 2| := by ring
      _ ≤ b * (N : ℝ) ^ |1 / p - 1 / 2| := mul_le_mul_of_nonneg_right hmid hNa.le
      _ ≤ crouzeixConst p (shiftMat N (wBoost p N)) := hB'
  refine ⟨?_, hfac⟩
  have hgt : crouzeixConst p (unitShiftMat N)
      < ((1 + boostFactor p) / 2) * crouzeixConst p (unitShiftMat N) := by
    nlinarith
  exact lt_of_lt_of_le hgt hfac

/-! ## The asymptotic weighted-shift constant `Λ_ws(p)` and the two-sided Young interval -/

/-- Supremum of `n^{-|1/p - 1/2|} C^W(S_w)` over all truncated weighted shifts with positive
effective weights in dimension `n`. -/
def shiftSupRatio (p : ℝ) (n : ℕ) : ℝ :=
  sSup {R : ℝ | ∃ w : ℕ → ℝ, (∀ k, k + 1 < n → 0 < w k) ∧
    R = (n : ℝ) ^ (-|1 / p - 1 / 2|) * crouzeixConst p (shiftMat n w)}

/-- The asymptotic weighted-shift Crouzeix constant
`Λ_ws(p) = limsup_{n → ∞} sup_{w > 0} n^{-|1/p - 1/2|} C^W(S_w)`. -/
def lambdaWS (p : ℝ) : ℝ := Filter.limsup (shiftSupRatio p) atTop

theorem shiftSupRatio_nonneg (p : ℝ) (n : ℕ) : 0 ≤ shiftSupRatio p n :=
  Real.sSup_nonneg fun _ ⟨w, _, hR⟩ => by
    rw [hR]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (crouzeixConst_nonneg p (shiftMat n w))

theorem crouzeixRatio_le_shiftSupRatio {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n)
    {w : ℕ → ℝ} (hw : ∀ k, k + 1 < n → 0 < w k) :
    (n : ℝ) ^ (-|1 / p - 1 / 2|) * crouzeixConst p (shiftMat n w) ≤ shiftSupRatio p n := by
  refine le_csSup ⟨p ^ (1 / p) * qOf p ^ (1 / qOf p), ?_⟩ ⟨w, hw, rfl⟩
  rintro R ⟨w', hw', rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_neg hn0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
  have := crouzeixConst_shiftMat_le hp hn hw'
  linarith

theorem shiftSupRatio_le {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    shiftSupRatio p n ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) := by
  refine csSup_le ⟨_, ⟨fun _ => 1, fun _ _ => zero_lt_one, rfl⟩⟩ ?_
  rintro R ⟨w, hw, rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_neg hn0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
  have := crouzeixConst_shiftMat_le hp hn hw
  linarith

theorem boostedChirpLower_le_shiftSupRatio {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 4 ≤ n) :
    boostedChirpLower p n ≤ shiftSupRatio p n :=
  (boostedChirpLower_le_crouzeixRatio_wBoost hp hn).trans
    (crouzeixRatio_le_shiftSupRatio hp (by omega) fun k _ => wBoost_pos hp n k)

/-- `m^{1/m} ≤ liminf_{n → ∞} shiftSupRatio p n`. -/
theorem boostFactor_le_liminf_shiftSupRatio {p : ℝ} (hp : 1 < p) :
    boostFactor p ≤ Filter.liminf (shiftSupRatio p) atTop := by
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (shiftSupRatio p) :=
    ⟨p ^ (1 / p) * qOf p ^ (1 / qOf p), eventually_map.2 <|
      (eventually_ge_atTop 2).mono fun n hn => shiftSupRatio_le hp hn⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ n : ℕ in atTop, boostFactor p - ε ≤ shiftSupRatio p n := by
    have h1 := (tendsto_order.1 (tendsto_boostedChirpLower (p := p))).1
      (boostFactor p - ε) (by linarith)
    filter_upwards [h1, eventually_ge_atTop 4] with n hn hn4
    exact hn.le.trans (boostedChirpLower_le_shiftSupRatio hp hn4)
  have hle : boostFactor p - ε ≤ Filter.liminf (shiftSupRatio p) atTop :=
    Filter.le_liminf_of_le hbdd_above.isCobounded_ge hev
  linarith

/-- `Λ_ws(p) ≤ p^{1/p} q^{1/q}`. -/
theorem lambdaWS_le_young {p : ℝ} (hp : 1 < p) :
    lambdaWS p ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) := by
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (shiftSupRatio p) :=
    ⟨0, eventually_map.2 <| Eventually.of_forall fun n => shiftSupRatio_nonneg p n⟩
  exact Filter.limsup_le_of_le hbdd_below.isCobounded_le
    ((eventually_ge_atTop 2).mono fun n hn => shiftSupRatio_le hp hn)

/-- **The complete two-sided Young–Euler–Lagrange interval for `Λ_ws(p)`:**
for every `1 < p < ∞`, with `m = min(p, q)` and `q = p/(p-1)`,
`1 < m^{1/m} ≤ liminf_{n→∞} shiftSupRatio p n ≤ Λ_ws(p) ≤ p^{1/p} q^{1/q} ≤ 2`. -/
theorem lambdaWS_mem_young_interval {p : ℝ} (hp : 1 < p) :
    1 < boostFactor p ∧
    boostFactor p ≤ Filter.liminf (shiftSupRatio p) atTop ∧
    Filter.liminf (shiftSupRatio p) atTop ≤ lambdaWS p ∧
    lambdaWS p ≤ p ^ (1 / p) * qOf p ^ (1 / qOf p) ∧
    p ^ (1 / p) * qOf p ^ (1 / qOf p) ≤ 2 := by
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (shiftSupRatio p) :=
    ⟨p ^ (1 / p) * qOf p ^ (1 / qOf p), eventually_map.2 <|
      (eventually_ge_atTop 2).mono fun n hn => shiftSupRatio_le hp hn⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (shiftSupRatio p) :=
    ⟨0, eventually_map.2 <| Eventually.of_forall fun n => shiftSupRatio_nonneg p n⟩
  exact ⟨one_lt_boostFactor hp,
    boostFactor_le_liminf_shiftSupRatio hp,
    Filter.liminf_le_limsup hbdd_above hbdd_below,
    lambdaWS_le_young hp,
    rpow_self_mul_rpow_conj_le_two hp⟩

/-! ## Strictness of `p^{1/p} q^{1/q} < 2` for `p ≠ 2`, and exact value `Λ_ws(2) = 2` -/

/-- **Strict inequality at the right end of the Young interval:** for `1 < p < ∞` with `p ≠ 2`,
`p^{1/p} q^{1/q} < 2` (derived from `two_mul_entropy_gt_one` at `α = 1/p`). -/
theorem rpow_self_mul_rpow_conj_lt_two_of_ne {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    p ^ (1 / p) * qOf p ^ (1 / qOf p) < 2 := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < qOf p := qOf_pos hp
  set α : ℝ := 1 / p with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα, div_lt_one hp0]; exact hp
  have hα2 : α ≠ 1 / 2 := by
    intro h
    apply hp2
    have : p = 1 / α := by rw [hα]; field_simp
    rw [this, h]; norm_num
  have hent := two_mul_entropy_gt_one hα0 hα1 hα2
  have h1α : 1 - α = 1 / qOf p := by
    have := inv_p_add_inv_qOf hp
    linarith
  have hinv1 : α ^ α = (p ^ (1 / p))⁻¹ := by
    rw [hα, one_div, Real.inv_rpow hp0.le]
  have hinv2 : (1 - α) ^ (1 - α) = (qOf p ^ (1 / qOf p))⁻¹ := by
    rw [h1α, one_div, Real.inv_rpow hq0.le]
  rw [hinv1, hinv2, ← mul_inv] at hent
  have hprod : 0 < p ^ (1 / p) * qOf p ^ (1 / qOf p) :=
    mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hq0 _)
  have hmul := mul_lt_mul_of_pos_right hent hprod
  rwa [one_mul, mul_assoc, inv_mul_cancel₀ hprod.ne', mul_one] at hmul

/-- **Exact equality characterization:** for `1 < p < ∞`, `p^{1/p} q^{1/q} = 2 ↔ p = 2`. -/
theorem rpow_self_mul_rpow_conj_eq_two_iff {p : ℝ} (hp : 1 < p) :
    p ^ (1 / p) * qOf p ^ (1 / qOf p) = 2 ↔ p = 2 := by
  constructor
  · intro heq
    by_contra hne
    exact (rpow_self_mul_rpow_conj_lt_two_of_ne hp hne).ne heq
  · rintro rfl
    exact rpow_self_mul_rpow_conj_two

/-- Embedding the `2 × 2` sharp weight into dimension `n ≥ 2` with `ε`-padding on edges `k ≥ 1`. -/
def padTwoWeight (p ε : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then p ^ (1 / p) * qOf p ^ (1 / qOf p) else ε

lemma padTwoWeight_pos {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (k : ℕ) :
    0 < padTwoWeight p ε k := by
  unfold padTwoWeight
  split_ifs
  · exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (qOf_pos hp) _)
  · exact hε

lemma spatialRangeN_padTwoWeight_subset {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (n : ℕ) :
    spatialRangeN p (shiftMat n (padTwoWeight p ε)) ⊆ Metric.closedBall (0 : ℂ) (1 + ε) := by
  rintro z ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hp0 : (0 : ℝ) < p := by linarith
  have hq1 : 1 < qOf p := one_lt_qOf hp
  have hq0 : (0 : ℝ) < qOf p := qOf_pos hp
  have hpq : p.HolderConjugate (qOf p) := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by simpa [one_div] using inv_p_add_inv_qOf hp⟩
  refine (norm_pairingN_le_edge_sum hp n (padTwoWeight p ε) x).trans ?_
  set a : ℕ → ℝ := fun j => ‖ext0 n x j‖
  have ha : ∀ j, 0 ≤ a j := fun _ => norm_nonneg _
  have hmass : ∑ j ∈ Finset.range n, a j ^ p = 1 := by
    dsimp [a]
    rw [sum_ext0_rpow, hx]
  have hterm : ∀ j ∈ Finset.range n,
      |padTwoWeight p ε j| * a j * a (j + 1) ^ (p - 1)
        ≤ (if j = 0 then a 0 ^ p + a 1 ^ p else ε * (a j ^ p / p + a (j + 1) ^ p / qOf p)) := by
    intro j _
    rw [abs_of_pos (padTwoWeight_pos hp hε j)]
    by_cases hj : j = 0
    · subst hj
      simp only [padTwoWeight, ↓reduceIte]
      have hA : 0 ≤ p ^ (1 / p) * a 0 := mul_nonneg (Real.rpow_nonneg hp0.le _) (ha 0)
      have hB : 0 ≤ qOf p ^ (1 / qOf p) * a 1 ^ (p - 1) :=
        mul_nonneg (Real.rpow_nonneg hq0.le _) (Real.rpow_nonneg (ha 1) _)
      have hy := Real.young_inequality_of_nonneg hA hB hpq
      have h1 : (p ^ (1 / p) * a 0) ^ p / p = a 0 ^ p := by
        rw [Real.mul_rpow (Real.rpow_nonneg hp0.le _) (ha 0), rpow_inv_self hp0]
        field_simp
      have h2 : (qOf p ^ (1 / qOf p) * a 1 ^ (p - 1)) ^ qOf p / qOf p = a 1 ^ p := by
        rw [Real.mul_rpow (Real.rpow_nonneg hq0.le _) (Real.rpow_nonneg (ha 1) _),
          rpow_inv_self hq0, ← Real.rpow_mul (ha 1), hpq.sub_one_mul_conj]
        field_simp
      calc p ^ (1 / p) * qOf p ^ (1 / qOf p) * a 0 * a 1 ^ (p - 1)
          = (p ^ (1 / p) * a 0) * (qOf p ^ (1 / qOf p) * a 1 ^ (p - 1)) := by ring
        _ ≤ (p ^ (1 / p) * a 0) ^ p / p + (qOf p ^ (1 / qOf p) * a 1 ^ (p - 1)) ^ qOf p / qOf p := hy
        _ = a 0 ^ p + a 1 ^ p := by rw [h1, h2]
    · simp only [padTwoWeight, hj, ↓reduceIte]
      calc ε * a j * a (j + 1) ^ (p - 1)
          = ε * (a j * a (j + 1) ^ (p - 1)) := by ring
        _ ≤ ε * (a j ^ p / p + a (j + 1) ^ p / qOf p) :=
            mul_le_mul_of_nonneg_left (young_edge hpq (ha j) (ha (j + 1))) hε.le
  refine (Finset.sum_le_sum hterm).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp; linarith
  have h01 : a 0 ^ p + a 1 ^ p ≤ 1 := by
    by_cases hn2 : 2 ≤ n
    · have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]
        omega
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => Real.rpow_nonneg (ha k) p)
      rw [Finset.sum_pair (by norm_num), hmass] at hs
      exact hs
    · have hn1 : n = 1 := by omega
      subst hn1
      have ha1 : a 1 = 0 := by
        dsimp [a]
        rw [ext0_of_le x le_rfl, norm_zero]
      rw [ha1, Real.zero_rpow hp0.ne', add_zero]
      simpa using hmass.le
  have hrest : ∑ j ∈ Finset.range n,
      (if j = 0 then (0 : ℝ) else ε * (a j ^ p / p + a (j + 1) ^ p / qOf p)) ≤ ε := by
    have hle1 : ∑ j ∈ Finset.range n,
        (if j = 0 then (0 : ℝ) else ε * (a j ^ p / p + a (j + 1) ^ p / qOf p))
        ≤ ∑ j ∈ Finset.range n, ε * (a j ^ p / p + a (j + 1) ^ p / qOf p) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · positivity
      · exact le_rfl
    refine hle1.trans ?_
    rw [← Finset.mul_sum]
    have hsum2 : ∑ j ∈ Finset.range n, (a j ^ p / p + a (j + 1) ^ p / qOf p) ≤ 1 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hmass]
      have hshift : ∑ j ∈ Finset.range n, a (j + 1) ^ p ≤ 1 := by
        have han : a n ^ p = 0 := by
          dsimp [a]
          rw [ext0_of_le x le_rfl, norm_zero, Real.zero_rpow hp0.ne']
        have ha0_nn : 0 ≤ a 0 ^ p := Real.rpow_nonneg (ha 0) p
        have hs1 := Finset.sum_range_succ (fun k => a k ^ p) n
        have hs2 := Finset.sum_range_succ' (fun k => a k ^ p) n
        linarith
      have hdiv : (∑ j ∈ Finset.range n, a (j + 1) ^ p) / qOf p ≤ 1 / qOf p :=
        div_le_div_of_nonneg_right hshift hq0.le
      linarith [inv_p_add_inv_qOf hp]
    nlinarith
  have hsplit : ∑ j ∈ Finset.range n,
      (if j = 0 then a 0 ^ p + a 1 ^ p else ε * (a j ^ p / p + a (j + 1) ^ p / qOf p))
      = (a 0 ^ p + a 1 ^ p) + ∑ j ∈ Finset.range n,
          (if j = 0 then (0 : ℝ) else ε * (a j ^ p / p + a (j + 1) ^ p / qOf p)) := by
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.2 hn0
    rw [← Finset.add_sum_erase _ _ h0mem]
    conv_rhs => rw [← Finset.add_sum_erase _ _ h0mem]
    simp only [↓reduceIte, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
    simp [hj0]
  linarith

lemma crouzeixConst_padTwoWeight_ge {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) {n : ℕ} (hn : 2 ≤ n) :
    (p ^ (1 / p) * qOf p ^ (1 / qOf p)) / (1 + ε)
      ≤ crouzeixConst p (shiftMat n (padTwoWeight p ε)) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have h1ε : 0 < 1 + ε := by linarith
  refine le_csInf ⟨_, ?_, hasCrouzeixBound_shiftMat hp hn
    (fun k _ => padTwoWeight_pos hp hε k)⟩ fun K ⟨_, hK⟩ => ?_
  · exact mul_nonneg (le_trans zero_le_one (one_le_rpow_mul_rpow_conj hp))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbound : ∀ z ∈ spatialRangeN p (shiftMat n (padTwoWeight p ε)),
      ‖∑ k ∈ Finset.range 2, (if k = 1 then (1 : ℂ) else 0) * z ^ k‖ ≤ 1 + ε := by
    intro z hz
    have hz1 := spatialRangeN_padTwoWeight_subset hp hε n hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz1
    have hid : ∑ k ∈ Finset.range 2, (if k = 1 then (1 : ℂ) else 0) * z ^ k = z := by
      simp
    rwa [hid]
  have hop := hK 2 _ (1 + ε) hbound
  have hpoly : matPoly (fun k => if k = 1 then (1 : ℂ) else 0) 2
      (shiftMat n (padTwoWeight p ε)) = shiftMat n (padTwoWeight p ε) := by
    rw [matPoly]
    simp
  rw [hpoly] at hop
  have hev := hop (e0 n (by omega))
  rw [lpNorm_shiftMat_mulVec_e0 hp0 (by omega) hn (padTwoWeight p ε),
    lpNorm_e0 hp0 (by omega), mul_one,
    abs_of_pos (padTwoWeight_pos hp hε 0)] at hev
  dsimp [padTwoWeight] at hev
  rwa [div_le_iff₀ h1ε]

/-- In every dimension `n ≥ 2`, `p^{1/p} q^{1/q} n^{-|1/p - 1/2|} ≤ shiftSupRatio p n`. -/
theorem young_mul_rpow_le_shiftSupRatio {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-|1 / p - 1 / 2|) * (p ^ (1 / p) * qOf p ^ (1 / qOf p)) ≤ shiftSupRatio p n := by
  set C := p ^ (1 / p) * qOf p ^ (1 / qOf p)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (qOf_pos hp) _)
  have hn0 : 0 ≤ (n : ℝ) ^ (-|1 / p - 1 / 2|) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hden : 0 < (n : ℝ) ^ (-|1 / p - 1 / 2|) * C + δ := by positivity
  set ε : ℝ := δ / ((n : ℝ) ^ (-|1 / p - 1 / 2|) * C + δ) with hεdef
  have hε : 0 < ε := div_pos hδ hden
  have hstep1 := crouzeixConst_padTwoWeight_ge hp hε hn
  have hstep2 := crouzeixRatio_le_shiftSupRatio hp hn
    (w := padTwoWeight p ε) (fun k _ => padTwoWeight_pos hp hε k)
  have hmul : (n : ℝ) ^ (-|1 / p - 1 / 2|) * (C / (1 + ε)) ≤ shiftSupRatio p n :=
    (mul_le_mul_of_nonneg_left hstep1 hn0).trans hstep2
  have halg : (n : ℝ) ^ (-|1 / p - 1 / 2|) * C - δ
      ≤ (n : ℝ) ^ (-|1 / p - 1 / 2|) * (C / (1 + ε)) := by
    have h1ε : 0 < 1 + ε := by linarith
    rw [mul_div_assoc', le_div_iff₀ h1ε]
    have hexact : ((n : ℝ) ^ (-|1 / p - 1 / 2|) * C + δ) * ε = δ :=
      mul_div_cancel₀ δ hden.ne'
    nlinarith [hexact, mul_pos hδ hε]
  linarith

/-- **Exact finite-dimensional supremum at `p = 2`:** for every `n ≥ 2`,
`shiftSupRatio 2 n = 2`. -/
theorem shiftSupRatio_two_eq_two {n : ℕ} (hn : 2 ≤ n) : shiftSupRatio 2 n = 2 := by
  have hp2 : (1 : ℝ) < 2 := by norm_num
  have hle : shiftSupRatio 2 n ≤ 2 := by
    have := shiftSupRatio_le hp2 hn
    rwa [rpow_self_mul_rpow_conj_two] at this
  have hge : 2 ≤ shiftSupRatio 2 n := by
    have := young_mul_rpow_le_shiftSupRatio hp2 hn
    rw [rpow_self_mul_rpow_conj_two, sub_self, abs_zero, neg_zero, Real.rpow_zero, one_mul] at this
    exact this
  exact le_antisymm hle hge

/-- **Exact `liminf` at `p = 2`:** `liminf_{n → ∞} shiftSupRatio 2 n = 2`. -/
theorem liminf_shiftSupRatio_two_eq_two :
    Filter.liminf (shiftSupRatio 2) atTop = 2 := by
  have hev : shiftSupRatio 2 =ᶠ[atTop] fun _ : ℕ => (2 : ℝ) :=
    (eventually_ge_atTop 2).mono fun n hn => shiftSupRatio_two_eq_two hn
  rw [Filter.liminf_congr hev]
  exact Filter.liminf_const (f := atTop) (2 : ℝ)

/-- **Exact asymptotic weighted-shift Crouzeix constant on Hilbert space (`p = 2`):**
`Λ_ws(2) = 2`. -/
theorem lambdaWS_two_eq_two : lambdaWS 2 = 2 := by
  unfold lambdaWS
  have hev : shiftSupRatio 2 =ᶠ[atTop] fun _ : ℕ => (2 : ℝ) :=
    (eventually_ge_atTop 2).mono fun n hn => shiftSupRatio_two_eq_two hn
  rw [Filter.limsup_congr hev]
  exact Filter.limsup_const (f := atTop) (2 : ℝ)

end

end LpShiftYoungEulerLagrange.TaperedChirpAsymptotics
