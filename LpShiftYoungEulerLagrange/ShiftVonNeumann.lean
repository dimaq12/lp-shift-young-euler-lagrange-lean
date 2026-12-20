/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import LpShiftYoungEulerLagrange.YoungBoostedShift

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Von Neumann's inequality for truncated weighted shifts

Mathlib has no von Neumann inequality, so this file builds from scratch — using nothing from the
rest of the repository beyond the definition of the shift itself — the single-operator von Neumann
bound that the `ℓ_p` assembly
needs:  for a truncated weighted shift `S_w` with `0 < w j ≤ 1` and a polynomial
`f(z) = ∑_{k<d} c_k z^k` with `|f| ≤ M` on the closed disc of radius `r`,

`‖f(r · S_w)‖_{2→2} ≤ M`.

The development has three parts.

* **Part A** (`opNormLe_two_poly_unitShiftMat`).  For the *unweighted* truncated shift the bound is
  an exercise in discrete Fourier analysis:  the coordinates of `f(S_1) x` are the Cauchy
  convolution coefficients of `f` and the generating polynomial `X` of `x`, discrete Parseval at
  `N = n + d` points turns `∑_r |P_r|²` into `(1/N) ∑_m |f(ω^m) X(ω^m)|²`, and `|f(ω^m)| ≤ M`
  finishes.  No Hilbert space and no dilation is used.

* **Part B** (`opNormLe_two_poly_shiftMat`).  To pass from the unweighted shift to general
  contractive weights we use the Sz.-Nagy–Foiaş `C_{·0}` *model*: since
  `S_w` is nilpotent, the map
  `Φ x = (D x, D S_wᴴ x, …, D (S_wᴴ)^{n-1} x)`,  `D = (1 - S_w S_wᴴ)^{1/2}`,
  is an isometry of `ℂ^n` into `(ℂ^n)^n` intertwining `S_wᴴ` with the *block backward shift*, so
  that `S_w^k = Φ* 𝒮^k Φ` for **every** `k`, where `𝒮 = S_1 ⊗ 1` is a direct sum of `n` copies of
  the unweighted shift of Part A.  Hence `‖f(S_w)‖ ≤ ‖f(𝒮)‖ ≤ M`.  The crucial simplification is
  that for a weighted shift the defect operator `D` is *diagonal*,
  `D = diag(1, √(1-w_0²), …, √(1-w_{n-2}²))`, so no matrix square root, no continuous functional
  calculus and no unitary dilation is needed at all.

* **Part C** (`opNormLe_two_poly_smul_shiftMat`).  The scaled form, by absorbing `r^k` into the
  coefficients.  Both `r = 0` and `r > 0` are covered uniformly because `(a • A)^k = a^k • A^k`
  already gives the right answer at `k = 0`.

Why three naive one-step reductions from Part B to Part A fail: normalising by `π_i = ∏_{l<i} w_l`
turns the coordinate into a convolution but moves the weight the wrong way; the entrywise
domination `|(S_w^k x)_i| ≤ |(S_1^k x)_i|`, valid for each individual `k`, does not transfer to
linear combinations `∑_k c_k S_w^k`; and the rank-one Schur multiplier with symbol `π_i / π_j`
has multiplier norm `sup π_i · sup π_j^{-1}`, which is unbounded as `w_l → 0`.
-/

namespace LpShiftYoungEulerLagrange.ShiftVonNeumann

open Finset
open scoped Matrix
open scoped Kronecker
open LpShiftYoungEulerLagrange.YoungBoostedShift

/-! ## The `ℓ_p` norm of a finite vector and the `ℓ_p → ℓ_p` operator bound

The truncated weighted shift `shiftMat` and its unweighted case `unitShiftMat` are taken from
`LpShiftYoungEulerLagrange.YoungBoostedShift`.  The finite `ℓ_p` norm `lpNorm` and the operator
bound predicate `OpNormLe` are defined *here*, this being the earliest module of the chain that
needs them, and are used downstream by `LpShiftYoungEulerLagrange.AsymptoticShiftInterval`. -/

lemma unitShiftMat_eq (n : ℕ) : unitShiftMat n = shiftMat n (fun _ => 1) := rfl

/-- The `ℓ_p` norm `(∑_j |x_j|^p)^{1/p}` of a vector indexed by a finite type. -/
noncomputable def lpNorm {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → ℂ) : ℝ :=
  (∑ j, ‖x j‖ ^ p) ^ (1 / p)

lemma lpNorm_def {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → ℂ) :
    lpNorm p x = (∑ j, ‖x j‖ ^ p) ^ (1 / p) := rfl

/-- `OpNormLe p B c` says that the `ℓ_p → ℓ_p` operator norm of `B` is at most `c`:
`‖B x‖_p ≤ c ‖x‖_p` for every vector `x`. -/
def OpNormLe {ι : Type*} [Fintype ι] (p : ℝ) (B : Matrix ι ι ℂ) (c : ℝ) : Prop :=
  ∀ x : ι → ℂ, lpNorm p (B *ᵥ x) ≤ c * lpNorm p x

section LpApi

variable {ι : Type*} [Fintype ι]

lemma sum_rpow_nonneg (p : ℝ) (x : ι → ℂ) : 0 ≤ ∑ j, ‖x j‖ ^ p :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

lemma lpNorm_nonneg (p : ℝ) (x : ι → ℂ) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (sum_rpow_nonneg p x) _

/-- `(a^p)^{1/p} = a` for `a ≥ 0`, `p > 0`. -/
lemma rpow_rpow_one_div {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) : (a ^ p) ^ (1 / p) = a := by
  rw [← Real.rpow_mul ha, mul_one_div, div_self hp.ne', Real.rpow_one]

lemma lpNorm_eq_one_of_sum {p : ℝ} {x : ι → ℂ} (hx : ∑ j, ‖x j‖ ^ p = 1) :
    lpNorm p x = 1 := by
  rw [lpNorm_def, hx, Real.one_rpow]

lemma lpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (u : ι → ℂ) :
    lpNorm p (c • u) = ‖c‖ * lpNorm p u := by
  have h : ∑ j, ‖(c • u) j‖ ^ p = ‖c‖ ^ p * ∑ j, ‖u j‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [lpNorm_def, lpNorm_def, h,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (sum_rpow_nonneg p u),
    rpow_rpow_one_div hp (norm_nonneg c)]

/-- **Minkowski's inequality** for the finite `ℓ_p` norm. -/
lemma lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (u v : ι → ℂ) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le one_pos hp
  have hstep : ∑ j, ‖(u + v) j‖ ^ p ≤ ∑ j, (‖u j‖ + ‖v j‖) ^ p := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact Real.rpow_le_rpow (norm_nonneg _) (by simpa using norm_add_le (u j) (v j)) hp0.le
  calc lpNorm p (u + v) ≤ (∑ j, (‖u j‖ + ‖v j‖) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_rpow_nonneg p _) hstep (by positivity)
    _ ≤ (∑ j, ‖u j‖ ^ p) ^ (1 / p) + (∑ j, ‖v j‖ ^ p) ^ (1 / p) :=
        Real.Lp_add_le_of_nonneg _ hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    _ = lpNorm p u + lpNorm p v := rfl

lemma OpNormLe.mono {p : ℝ} {B : Matrix ι ι ℂ} {a b : ℝ} (h : OpNormLe p B a) (hab : a ≤ b) :
    OpNormLe p B b := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hab (lpNorm_nonneg p x))

lemma OpNormLe.mul {p : ℝ} {A B : Matrix ι ι ℂ} {a b : ℝ} (hA : OpNormLe p A a)
    (hB : OpNormLe p B b) (ha : 0 ≤ a) : OpNormLe p (A * B) (a * b) := by
  intro x
  rw [← Matrix.mulVec_mulVec]
  calc lpNorm p (A *ᵥ (B *ᵥ x)) ≤ a * lpNorm p (B *ᵥ x) := hA _
    _ ≤ a * (b * lpNorm p x) := mul_le_mul_of_nonneg_left (hB x) ha
    _ = a * b * lpNorm p x := by ring

lemma OpNormLe.add {p : ℝ} (hp : 1 ≤ p) {A B : Matrix ι ι ℂ} {a b : ℝ} (hA : OpNormLe p A a)
    (hB : OpNormLe p B b) : OpNormLe p (A + B) (a + b) := by
  intro x
  rw [Matrix.add_mulVec]
  calc lpNorm p (A *ᵥ x + B *ᵥ x) ≤ lpNorm p (A *ᵥ x) + lpNorm p (B *ᵥ x) :=
        lpNorm_add_le hp _ _
    _ ≤ a * lpNorm p x + b * lpNorm p x := add_le_add (hA x) (hB x)
    _ = (a + b) * lpNorm p x := by ring

lemma OpNormLe.smul {p : ℝ} (hp : 0 < p) {A : Matrix ι ι ℂ} {a : ℝ} (c : ℂ)
    (hA : OpNormLe p A a) : OpNormLe p (c • A) (‖c‖ * a) := by
  intro x
  rw [Matrix.smul_mulVec, lpNorm_smul hp]
  calc ‖c‖ * lpNorm p (A *ᵥ x) ≤ ‖c‖ * (a * lpNorm p x) :=
        mul_le_mul_of_nonneg_left (hA x) (norm_nonneg c)
    _ = ‖c‖ * a * lpNorm p x := by ring

lemma opNormLe_one {p : ℝ} [DecidableEq ι] : OpNormLe p (1 : Matrix ι ι ℂ) 1 := by
  intro x
  rw [Matrix.one_mulVec, one_mul]

lemma opNormLe_diagonal {p : ℝ} (hp : 0 < p) [DecidableEq ι] (d : ι → ℂ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ j, ‖d j‖ ≤ M) : OpNormLe p (Matrix.diagonal d) M := by
  intro x
  have h2 : ∑ j, ‖((Matrix.diagonal d) *ᵥ x) j‖ ^ p ≤ M ^ p * ∑ j, ‖x j‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hM j) hp.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  calc lpNorm p ((Matrix.diagonal d) *ᵥ x)
      ≤ (M ^ p * ∑ j, ‖x j‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_rpow_nonneg p _) h2 (by positivity)
    _ = M * lpNorm p x := by
        rw [Real.mul_rpow (Real.rpow_nonneg hM0 _) (sum_rpow_nonneg p x),
          rpow_rpow_one_div hp hM0, lpNorm_def]

end LpApi

/-! ## The squared `ℓ²` mass and the hermitian pairing -/

section Basic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `sq2 x = ∑_i ‖x i‖²`, the square of the `ℓ²` norm. -/
noncomputable def sq2 (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma sq2_def (x : ι → ℂ) : sq2 x = ∑ i, ‖x i‖ ^ 2 := rfl

lemma sq2_nonneg (x : ι → ℂ) : 0 ≤ sq2 x :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The hermitian pairing `⟨x, y⟩ = ∑_i conj (x i) * y i`. -/
def ip (x y : ι → ℂ) : ℂ := ∑ i, (starRingEnd ℂ) (x i) * y i

lemma ip_def (x y : ι → ℂ) : ip x y = ∑ i, (starRingEnd ℂ) (x i) * y i := rfl

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

lemma ip_self (x : ι → ℂ) : ip x x = ((sq2 x : ℝ) : ℂ) := by
  rw [ip_def, sq2_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (ofReal_norm_sq (x i)).symm

lemma sqrt_sq2_eq_norm (x : ι → ℂ) :
    Real.sqrt (sq2 x) = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma ip_eq_inner (x y : ι → ℂ) :
    ip x y = inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => (RCLike.inner_apply' (𝕜 := ℂ) _ _).symm

/-- Cauchy–Schwarz. -/
lemma norm_ip_le (x y : ι → ℂ) : ‖ip x y‖ ≤ Real.sqrt (sq2 x) * Real.sqrt (sq2 y) := by
  rw [ip_eq_inner, sqrt_sq2_eq_norm, sqrt_sq2_eq_norm]
  exact norm_inner_le_norm (𝕜 := ℂ) _ _

/-- The adjoint of a matrix with respect to `ip`. -/
lemma ip_mulVec (A : Matrix ι κ ℂ) (a : κ → ℂ) (b : ι → ℂ) :
    ip (A *ᵥ a) b = ip a (Aᴴ *ᵥ b) := by
  have h1 : ∀ i : ι, (A *ᵥ a) i = ∑ k, A i k * a k := fun _ => rfl
  have h2 : ∀ k : κ, (Aᴴ *ᵥ b) k = ∑ i, (starRingEnd ℂ) (A i k) * b i := fun _ => rfl
  rw [ip_def, ip_def]
  simp only [h1, h2, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

lemma ip_smul_right (x y : ι → ℂ) (c : ℂ) : ip x (c • y) = c * ip x y := by
  simp only [ip_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ip_sum_right (x : ι → ℂ) (s : Finset ℕ) (f : ℕ → (ι → ℂ)) :
    ip x (∑ k ∈ s, f k) = ∑ k ∈ s, ip x (f k) := by
  simp only [ip_def, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma lpNorm_two_eq_sqrt (x : ι → ℂ) : lpNorm 2 x = Real.sqrt (sq2 x) := by
  rw [lpNorm_def, sq2_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The square-mass reformulation of `OpNormLe 2`. -/
lemma opNormLe_two_of_sq2 {B : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ι → ℂ, sq2 (B *ᵥ x) ≤ c ^ 2 * sq2 x) : OpNormLe 2 B c := by
  intro x
  rw [lpNorm_two_eq_sqrt, lpNorm_two_eq_sqrt]
  have h1 := Real.sqrt_le_sqrt (h x)
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hc] at h1

/-- The extension of a `Fin n`-indexed vector by zero. -/
def vext {n : ℕ} (x : Fin n → ℂ) (t : ℕ) : ℂ := if h : t < n then x ⟨t, h⟩ else 0

lemma vext_of_lt {n : ℕ} (x : Fin n → ℂ) {t : ℕ} (h : t < n) : vext x t = x ⟨t, h⟩ := dite_eq_left h

lemma vext_of_ge {n : ℕ} (x : Fin n → ℂ) {t : ℕ} (h : ¬ t < n) : vext x t = 0 := dite_eq_right h

lemma vext_coe {n : ℕ} (x : Fin n → ℂ) (j : Fin n) : vext x (j : ℕ) = x j := by
  simp [vext, j.isLt]

end Basic

/-! ## Powers of a truncated weighted shift -/

/-- The partial product `∏_{l ∈ [a, a+k)} w l`. -/
def wprod (w : ℕ → ℝ) (a k : ℕ) : ℝ := ∏ l ∈ Finset.Ico a (a + k), w l

lemma wprod_def (w : ℕ → ℝ) (a k : ℕ) : wprod w a k = ∏ l ∈ Finset.Ico a (a + k), w l := rfl

lemma wprod_zero (w : ℕ → ℝ) (a : ℕ) : wprod w a 0 = 1 := by simp [wprod_def]

lemma wprod_succ (w : ℕ → ℝ) (a k : ℕ) : wprod w a (k + 1) = w a * wprod w (a + 1) k := by
  have h : a + (k + 1) = a + 1 + k := by omega
  rw [wprod_def, wprod_def, h]
  exact Finset.prod_eq_prod_Ico_succ_bot (by omega) w

lemma shiftMat_pow_apply (n : ℕ) (w : ℕ → ℝ) (k : ℕ) (i j : Fin n) :
    (shiftMat n w ^ k) i j =
      if (j : ℕ) + k = (i : ℕ) then ((wprod w (j : ℕ) k : ℝ) : ℂ) else 0 := by
  have hi : (i : ℕ) < n := i.isLt
  induction k generalizing j with
  | zero =>
      have hji : ((j : ℕ) + 0 = (i : ℕ)) ↔ (i = j) := by
        simp only [Nat.add_zero]
        exact ⟨fun h => Fin.val_injective h.symm, fun h => by rw [h]⟩
      simp only [pow_zero, Matrix.one_apply, wprod_zero, Complex.ofReal_one, hji]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      have hsum : ∑ m : Fin n, (shiftMat n w ^ k) i m * shiftMat n w m j
          = ∑ t ∈ Finset.range n,
              (if t + k = (i : ℕ) then ((wprod w t k : ℝ) : ℂ) else 0) *
                (if (j : ℕ) + 1 = t then ((w (j : ℕ) : ℝ) : ℂ) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun t => (if t + k = (i : ℕ) then ((wprod w t k : ℝ) : ℂ) else 0) *
            (if (j : ℕ) + 1 = t then ((w (j : ℕ) : ℝ) : ℂ) else 0)) n]
        exact Finset.sum_congr rfl fun m _ => by rw [ih m, shiftMat_apply]
      rw [hsum]
      have hre : ∀ t : ℕ,
          (if t + k = (i : ℕ) then ((wprod w t k : ℝ) : ℂ) else 0) *
              (if (j : ℕ) + 1 = t then ((w (j : ℕ) : ℝ) : ℂ) else 0)
            = if (j : ℕ) + 1 = t then
                ((if t + k = (i : ℕ) then ((wprod w t k : ℝ) : ℂ) else 0) *
                  ((w (j : ℕ) : ℝ) : ℂ))
              else 0 := by
        intro t; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun t _ => hre t), Finset.sum_ite_eq]
      by_cases hjn : (j : ℕ) + 1 < n
      · rw [ite_eq_left (Finset.mem_range.mpr hjn)]
        split_ifs with h1 h2 h3
        · rw [wprod_succ]
          push_cast
          ring
        · omega
        · omega
        · ring
      · rw [ite_eq_right (fun hc => hjn (Finset.mem_range.mp hc)), ite_eq_right (by omega)]

lemma unitShiftMat_pow_apply (n k : ℕ) (i j : Fin n) :
    (unitShiftMat n ^ k) i j = if (j : ℕ) + k = (i : ℕ) then 1 else 0 := by
  rw [unitShiftMat_eq, shiftMat_pow_apply]
  simp [wprod_def]

lemma shiftMat_pow_self (n : ℕ) (w : ℕ → ℝ) : shiftMat n w ^ n = 0 := by
  ext i j
  have hi : (i : ℕ) < n := i.isLt
  rw [shiftMat_pow_apply, Matrix.zero_apply, ite_eq_right (by omega)]

/-! ## Part A: the unweighted shift, by discrete Parseval -/

/-- The polynomial `∑_{k<d} c_k z^k`. -/
noncomputable def polyEval (d : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range d, c k * z ^ k

lemma polyEval_def (d : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    polyEval d c z = ∑ k ∈ Finset.range d, c k * z ^ k := rfl

/-- The generating polynomial `∑_{j<n} x_j z^j` of a vector. -/
noncomputable def vecEval {n : ℕ} (x : Fin n → ℂ) (z : ℂ) : ℂ := ∑ j : Fin n, x j * z ^ (j : ℕ)

lemma vecEval_def {n : ℕ} (x : Fin n → ℂ) (z : ℂ) :
    vecEval x z = ∑ j : Fin n, x j * z ^ (j : ℕ) := rfl

/-- The Cauchy convolution coefficient `∑_{k+j=t} c_k x_j`. -/
noncomputable def cauchyCoeff (n d : ℕ) (c : ℕ → ℂ) (x : Fin n → ℂ) (t : ℕ) : ℂ :=
  ∑ k ∈ Finset.range d, ∑ j : Fin n, (if (j : ℕ) + k = t then c k * x j else 0)

lemma cauchyCoeff_def (n d : ℕ) (c : ℕ → ℂ) (x : Fin n → ℂ) (t : ℕ) :
    cauchyCoeff n d c x t
      = ∑ k ∈ Finset.range d, ∑ j : Fin n, (if (j : ℕ) + k = t then c k * x j else 0) := rfl

/-- The coordinates of `f(S_1) x` are exactly the Cauchy convolution coefficients. -/
lemma cauchyCoeff_eq_mulVec (n d : ℕ) (c : ℕ → ℂ) (x : Fin n → ℂ) (i : Fin n) :
    ((∑ k ∈ Finset.range d, c k • unitShiftMat n ^ k) *ᵥ x) i = cauchyCoeff n d c x (i : ℕ) := by
  rw [Matrix.sum_mulVec, Finset.sum_apply, cauchyCoeff_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hk : ((unitShiftMat n ^ k) *ᵥ x) i
      = ∑ j : Fin n, (if (j : ℕ) + k = (i : ℕ) then (1 : ℂ) else 0) * x j := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [unitShiftMat_pow_apply]
  rw [hk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- The convolution coefficients are the coefficients of the product polynomial. -/
lemma cauchyCoeff_sum (n d : ℕ) (c : ℕ → ℂ) (x : Fin n → ℂ) (z : ℂ) :
    ∑ t ∈ Finset.range (n + d), cauchyCoeff n d c x t * z ^ t
      = polyEval d c z * vecEval x z := by
  have h1 : ∀ t ∈ Finset.range (n + d), cauchyCoeff n d c x t * z ^ t
      = ∑ k ∈ Finset.range d, ∑ j : Fin n,
          (if (j : ℕ) + k = t then c k * x j * z ^ t else 0) := by
    intro t _
    rw [cauchyCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, polyEval_def, vecEval_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  have hkd : k < d := Finset.mem_range.mp hk
  have hmem : (j : ℕ) + k ∈ Finset.range (n + d) := by
    rw [Finset.mem_range]
    have := j.isLt
    omega
  rw [ite_eq_left hmem, pow_add]
  ring

/-- The standard primitive `N`-th root of unity. -/
noncomputable def rou (N : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

lemma rou_def (N : ℕ) : rou N = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) := rfl

lemma rou_primitive (N : ℕ) (hN : N ≠ 0) : IsPrimitiveRoot (rou N) N :=
  Complex.isPrimitiveRoot_exp N hN

lemma norm_rou (N : ℕ) : ‖rou N‖ = 1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
      = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [rou_def, h, Complex.norm_exp_ofReal_mul_I]

lemma rou_pow_eq_one (N : ℕ) (hN : N ≠ 0) : rou N ^ N = 1 := (rou_primitive N hN).pow_eq_one

lemma conj_rou_pow_mul (N t : ℕ) : (starRingEnd ℂ) (rou N ^ t) * rou N ^ t = 1 := by
  rw [← ofReal_norm_sq, norm_pow, norm_rou]
  norm_num

/-- Orthogonality of the characters of `ℤ/N`. -/
lemma rou_orth (N : ℕ) (hN : N ≠ 0) {r s : ℕ} (hr : r < N) (hs : s < N) :
    ∑ m ∈ Finset.range N, (rou N ^ r * (starRingEnd ℂ) (rou N ^ s)) ^ m
      = if r = s then (N : ℂ) else 0 := by
  by_cases h : r = s
  · subst h
    have h1 : rou N ^ r * (starRingEnd ℂ) (rou N ^ r) = 1 := by
      rw [mul_comm]; exact conj_rou_pow_mul N r
    rw [h1]
    simp
  · have hne : rou N ^ r * (starRingEnd ℂ) (rou N ^ s) ≠ 1 := by
      intro hc
      refine h ((rou_primitive N hN).pow_inj hr hs ?_)
      have := congrArg (fun z : ℂ => z * rou N ^ s) hc
      simp only [one_mul] at this
      rwa [mul_assoc, conj_rou_pow_mul N s, mul_one] at this
    have h1 : (rou N ^ r) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, rou_pow_eq_one N hN, one_pow]
    have h2 : ((starRingEnd ℂ) (rou N ^ s)) ^ N = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, rou_pow_eq_one N hN, one_pow, map_one]
    rw [geom_sum_eq hne, mul_pow, h1, h2, mul_one, sub_self, zero_div, ite_eq_right h]

/-- **Discrete Parseval.** -/
lemma parseval (N : ℕ) (hN : N ≠ 0) (a : ℕ → ℂ) :
    ∑ m ∈ Finset.range N, ‖∑ t ∈ Finset.range N, a t * rou N ^ (m * t)‖ ^ 2
      = (N : ℝ) * ∑ t ∈ Finset.range N, ‖a t‖ ^ 2 := by
  have step1 : ∀ m : ℕ,
      ((‖∑ t ∈ Finset.range N, a t * rou N ^ (m * t)‖ ^ 2 : ℝ) : ℂ)
        = ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N,
            ((starRingEnd ℂ) (a s) * a t) * (rou N ^ t * (starRingEnd ℂ) (rou N ^ s)) ^ m := by
    intro m
    rw [ofReal_norm_sq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have e1 : rou N ^ (m * t) = (rou N ^ t) ^ m := by rw [← pow_mul, Nat.mul_comm]
    have e2 : (starRingEnd ℂ) (rou N ^ (m * s)) = ((starRingEnd ℂ) (rou N ^ s)) ^ m := by
      rw [← map_pow, ← pow_mul, Nat.mul_comm s m]
    rw [map_mul, e1, e2, mul_pow]
    ring
  have key : ((∑ m ∈ Finset.range N, ‖∑ t ∈ Finset.range N, a t * rou N ^ (m * t)‖ ^ 2 : ℝ) : ℂ)
      = (((N : ℝ) * ∑ t ∈ Finset.range N, ‖a t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    calc ∑ m ∈ Finset.range N, ((‖∑ t ∈ Finset.range N, a t * rou N ^ (m * t)‖ ^ 2 : ℝ) : ℂ)
        = ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N,
            ((starRingEnd ℂ) (a s) * a t) * (rou N ^ t * (starRingEnd ℂ) (rou N ^ s)) ^ m :=
          Finset.sum_congr rfl fun m _ => step1 m
      _ = ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N, ∑ m ∈ Finset.range N,
            ((starRingEnd ℂ) (a s) * a t) * (rou N ^ t * (starRingEnd ℂ) (rou N ^ s)) ^ m := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N,
            (if t = s then ((starRingEnd ℂ) (a s) * a t) * (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
          rw [← Finset.mul_sum,
            rou_orth N hN (Finset.mem_range.mp ht) (Finset.mem_range.mp hs)]
          split_ifs <;> ring
      _ = ∑ s ∈ Finset.range N, ((starRingEnd ℂ) (a s) * a s) * (N : ℂ) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.sum_ite_eq' (Finset.range N) s
            (fun t => ((starRingEnd ℂ) (a s) * a t) * (N : ℂ)), ite_eq_left hs]
      _ = ((N : ℝ) : ℂ) * ∑ t ∈ Finset.range N, ((‖a t‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [ofReal_norm_sq]
          push_cast
          ring
  exact_mod_cast key

/-- **Part A (square-mass form).**  Von Neumann's inequality for the unweighted truncated shift. -/
theorem partA_sq (n d : ℕ) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖∑ k ∈ Finset.range d, c k * ζ ^ k‖ ≤ M) (x : Fin n → ℂ) :
    sq2 ((∑ k ∈ Finset.range d, c k • unitShiftMat n ^ k) *ᵥ x) ≤ M ^ 2 * sq2 x := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [sq2_def]
  have hN : n + d ≠ 0 := by omega
  have hNpos : (0 : ℝ) < ((n + d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  -- the coordinates of `f(S_1) x`
  have h1 : sq2 ((∑ k ∈ Finset.range d, c k • unitShiftMat n ^ k) *ᵥ x)
      = ∑ t ∈ Finset.range n, ‖cauchyCoeff n d c x t‖ ^ 2 := by
    rw [sq2_def, ← Fin.sum_univ_eq_sum_range (fun t => ‖cauchyCoeff n d c x t‖ ^ 2) n]
    exact Finset.sum_congr rfl fun i _ => by rw [cauchyCoeff_eq_mulVec]
  have h2 : ∑ t ∈ Finset.range n, ‖cauchyCoeff n d c x t‖ ^ 2
      ≤ ∑ t ∈ Finset.range (n + d), ‖cauchyCoeff n d c x t‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.mpr (fun t ht => Finset.mem_range.mpr (by omega)))
      (fun t _ _ => by positivity)
  -- Parseval for the product polynomial
  have hprod : ∀ m : ℕ, ∑ t ∈ Finset.range (n + d),
      cauchyCoeff n d c x t * rou (n + d) ^ (m * t)
        = polyEval d c (rou (n + d) ^ m) * vecEval x (rou (n + d) ^ m) := by
    intro m
    rw [← cauchyCoeff_sum n d c x (rou (n + d) ^ m)]
    exact Finset.sum_congr rfl fun t _ => by rw [← pow_mul]
  have h3 : ((n + d : ℕ) : ℝ) * ∑ t ∈ Finset.range (n + d), ‖cauchyCoeff n d c x t‖ ^ 2
      = ∑ m ∈ Finset.range (n + d),
          ‖polyEval d c (rou (n + d) ^ m) * vecEval x (rou (n + d) ^ m)‖ ^ 2 := by
    rw [← parseval (n + d) hN (cauchyCoeff n d c x)]
    exact Finset.sum_congr rfl fun m _ => by rw [hprod m]
  -- Parseval for `x` itself
  have hxsum : ∀ m : ℕ, ∑ t ∈ Finset.range (n + d), vext x t * rou (n + d) ^ (m * t)
      = vecEval x (rou (n + d) ^ m) := by
    intro m
    have hsub : ∑ t ∈ Finset.range (n + d), vext x t * rou (n + d) ^ (m * t)
        = ∑ t ∈ Finset.range n, vext x t * rou (n + d) ^ (m * t) := by
      refine (Finset.sum_subset (Finset.range_subset.mpr (fun t ht => Finset.mem_range.mpr (by omega))) ?_).symm
      intro t _ ht
      rw [vext_of_ge x (fun hc => ht (Finset.mem_range.mpr hc)), zero_mul]
    rw [hsub, vecEval_def,
      ← Fin.sum_univ_eq_sum_range (fun t => vext x t * rou (n + d) ^ (m * t)) n]
    exact Finset.sum_congr rfl fun j _ => by rw [vext_coe, pow_mul]
  have hxmass : ∑ t ∈ Finset.range (n + d), ‖vext x t‖ ^ 2 = sq2 x := by
    have hsub : ∑ t ∈ Finset.range (n + d), ‖vext x t‖ ^ 2
        = ∑ t ∈ Finset.range n, ‖vext x t‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.range_subset.mpr (fun t ht => Finset.mem_range.mpr (by omega))) ?_).symm
      intro t _ ht
      rw [vext_of_ge x (fun hc => ht (Finset.mem_range.mpr hc))]
      simp
    rw [hsub, sq2_def, ← Fin.sum_univ_eq_sum_range (fun t => ‖vext x t‖ ^ 2) n]
    exact Finset.sum_congr rfl fun j _ => by rw [vext_coe]
  have h5 : ∑ m ∈ Finset.range (n + d), ‖vecEval x (rou (n + d) ^ m)‖ ^ 2
      = ((n + d : ℕ) : ℝ) * sq2 x := by
    rw [← hxmass, ← parseval (n + d) hN (vext x)]
    exact Finset.sum_congr rfl fun m _ => by rw [hxsum m]
  -- the pointwise bound
  have h4 : ∀ m ∈ Finset.range (n + d),
      ‖polyEval d c (rou (n + d) ^ m) * vecEval x (rou (n + d) ^ m)‖ ^ 2
        ≤ M ^ 2 * ‖vecEval x (rou (n + d) ^ m)‖ ^ 2 := by
    intro m _
    have hz : ‖rou (n + d) ^ m‖ ≤ 1 := by rw [norm_pow, norm_rou, one_pow]
    have hf : ‖polyEval d c (rou (n + d) ^ m)‖ ≤ M := by
      rw [polyEval_def]; exact hM _ hz
    have hf2 : ‖polyEval d c (rou (n + d) ^ m)‖ ^ 2 ≤ M ^ 2 := by
      nlinarith [norm_nonneg (polyEval d c (rou (n + d) ^ m))]
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hf2 (by positivity)
  have hkey : ((n + d : ℕ) : ℝ) * sq2 ((∑ k ∈ Finset.range d, c k • unitShiftMat n ^ k) *ᵥ x)
      ≤ ((n + d : ℕ) : ℝ) * (M ^ 2 * sq2 x) := by
    calc ((n + d : ℕ) : ℝ) * sq2 ((∑ k ∈ Finset.range d, c k • unitShiftMat n ^ k) *ᵥ x)
        = ((n + d : ℕ) : ℝ) * ∑ t ∈ Finset.range n, ‖cauchyCoeff n d c x t‖ ^ 2 := by rw [h1]
      _ ≤ ((n + d : ℕ) : ℝ) * ∑ t ∈ Finset.range (n + d), ‖cauchyCoeff n d c x t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hNpos.le
      _ = ∑ m ∈ Finset.range (n + d),
            ‖polyEval d c (rou (n + d) ^ m) * vecEval x (rou (n + d) ^ m)‖ ^ 2 := h3
      _ ≤ ∑ m ∈ Finset.range (n + d), M ^ 2 * ‖vecEval x (rou (n + d) ^ m)‖ ^ 2 :=
          Finset.sum_le_sum h4
      _ = M ^ 2 * ∑ m ∈ Finset.range (n + d), ‖vecEval x (rou (n + d) ^ m)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = M ^ 2 * (((n + d : ℕ) : ℝ) * sq2 x) := by rw [h5]
      _ = ((n + d : ℕ) : ℝ) * (M ^ 2 * sq2 x) := by ring
  exact le_of_mul_le_mul_left hkey hNpos

/-- **Part A.**  Von Neumann's inequality for the unweighted truncated shift. -/
theorem opNormLe_two_poly_unitShiftMat (n d : ℕ) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖∑ k ∈ Finset.range d, c k * ζ ^ k‖ ≤ M) :
    OpNormLe 2 (∑ k ∈ Finset.range d, c k • unitShiftMat n ^ k) M :=
  opNormLe_two_of_sq2 (le_trans (norm_nonneg _) (hM 0 (by simp))) (partA_sq n d c hM)

/-! ## The block shift `S_1 ⊗ 1`, a direct sum of `n` copies of `S_1` -/

/-- The block forward shift `S_1 ⊗ 1` on `ℂ^n ⊗ ℂ^n`. -/
noncomputable def blockShift (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  unitShiftMat n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)

lemma blockShift_def (n : ℕ) :
    blockShift n = unitShiftMat n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := rfl

lemma blockShift_pow (n k : ℕ) :
    blockShift n ^ k = (unitShiftMat n ^ k) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, blockShift_def, ← Matrix.mul_kronecker_mul, one_mul, ← pow_succ]

/-- Applying `A ⊗ 1` acts fibrewise. -/
lemma kron_one_mulVec (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n × Fin n → ℂ)
    (p1 p2 : Fin n) :
    ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v) (p1, p2) = (A *ᵥ (fun t => v (t, p2))) p1 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q1 _ => ?_
  have hstep : ∀ q2 : Fin n,
      (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) (p1, p2) (q1, q2) * v (q1, q2)
        = if p2 = q2 then A p1 q1 * v (q1, q2) else 0 := by
    intro q2
    rw [Matrix.kronecker_apply, Matrix.one_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun q2 _ => hstep q2), Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ p2)]

/-- **Part A for the block shift.** -/
theorem partA_block (n d : ℕ) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖∑ k ∈ Finset.range d, c k * ζ ^ k‖ ≤ M)
    (v : Fin n × Fin n → ℂ) :
    sq2 ((∑ k ∈ Finset.range d, c k • blockShift n ^ k) *ᵥ v) ≤ M ^ 2 * sq2 v := by
  have hfib : ∀ p1 p2 : Fin n,
      ((∑ k ∈ Finset.range d, c k • blockShift n ^ k) *ᵥ v) (p1, p2)
        = ((∑ k ∈ Finset.range d, c k • unitShiftMat n ^ k) *ᵥ (fun t => v (t, p2))) p1 := by
    intro p1 p2
    rw [Matrix.sum_mulVec, Finset.sum_apply, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, blockShift_pow, kron_one_mulVec]
  have e1 : sq2 ((∑ k ∈ Finset.range d, c k • blockShift n ^ k) *ᵥ v)
      = ∑ p2 : Fin n,
          sq2 ((∑ k ∈ Finset.range d, c k • unitShiftMat n ^ k) *ᵥ (fun t => v (t, p2))) := by
    rw [sq2_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [sq2_def]
    exact Finset.sum_congr rfl fun p1 _ => by rw [hfib]
  have e2 : sq2 v = ∑ p2 : Fin n, sq2 (fun t => v (t, p2)) := by
    rw [sq2_def, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p2 _ => rfl
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun p2 _ => partA_sq n d c hM _

/-! ## Part B: the weighted contraction shift, by the `C_{·0}` model -/

/-- The weights shifted by one: `wpred w 0 = 0`, `wpred w (j+1) = w j`. -/
def wpred (w : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else w (j - 1)

lemma wpred_zero (w : ℕ → ℝ) : wpred w 0 = 0 := by simp [wpred]

lemma wpred_succ (w : ℕ → ℝ) (j : ℕ) : wpred w (j + 1) = w j := by simp [wpred]

/-- The defect weights `√(1 - w_{j-1}²)`, with the convention `1` at `j = 0`.  These are the
diagonal entries of `(1 - S_w S_wᴴ)^{1/2}`. -/
noncomputable def dfct (w : ℕ → ℝ) (j : ℕ) : ℝ := Real.sqrt (1 - wpred w j ^ 2)

lemma dfct_def (w : ℕ → ℝ) (j : ℕ) : dfct w j = Real.sqrt (1 - wpred w j ^ 2) := rfl

lemma one_sub_wpred_sq_nonneg {w : ℕ → ℝ} (hw : ∀ j, |w j| ≤ 1) (j : ℕ) :
    0 ≤ 1 - wpred w j ^ 2 := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; rw [wpred_zero]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    rw [wpred_succ]
    have h1 := hw t
    nlinarith [abs_nonneg (w t), sq_abs (w t)]

lemma dfct_sq {w : ℕ → ℝ} (hw : ∀ j, |w j| ≤ 1) (j : ℕ) :
    dfct w j ^ 2 = 1 - wpred w j ^ 2 := by
  rw [dfct_def, Real.sq_sqrt (one_sub_wpred_sq_nonneg hw j)]

/-- The backward shift `S_wᴴ` acts by `y_j ↦ w_j y_{j+1}`. -/
lemma shiftMat_conjTranspose_mulVec (n : ℕ) (w : ℕ → ℝ) (y : Fin n → ℂ) (j : Fin n) :
    ((shiftMat n w)ᴴ *ᵥ y) j = ((w (j : ℕ) : ℝ) : ℂ) * vext y ((j : ℕ) + 1) := by
  have h : ((shiftMat n w)ᴴ *ᵥ y) j
      = ∑ t ∈ Finset.range n,
          (if (j : ℕ) + 1 = t then ((w (j : ℕ) : ℝ) : ℂ) else 0) * vext y t := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun t => (if (j : ℕ) + 1 = t then ((w (j : ℕ) : ℝ) : ℂ) else 0) * vext y t) n]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, shiftMat_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vext_coe]
    congr 1
    split_ifs
    · simp
    · simp
  rw [h]
  have hre : ∀ t : ℕ, (if (j : ℕ) + 1 = t then ((w (j : ℕ) : ℝ) : ℂ) else 0) * vext y t
      = if (j : ℕ) + 1 = t then (((w (j : ℕ) : ℝ) : ℂ) * vext y t) else 0 := by
    intro t; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun t _ => hre t), Finset.sum_ite_eq]
  by_cases hjn : (j : ℕ) + 1 < n
  · rw [ite_eq_left (Finset.mem_range.mpr hjn)]
  · rw [ite_eq_right (fun hc => hjn (Finset.mem_range.mp hc)), vext_of_ge y hjn, mul_zero]

/-- A single term of the defect sum, as a function of a natural index. -/
noncomputable def defectTerm (w : ℕ → ℝ) {n : ℕ} (y z : Fin n → ℂ) (t : ℕ) : ℂ :=
  ((wpred w t ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (vext y t) * vext z t)

lemma defectTerm_def (w : ℕ → ℝ) {n : ℕ} (y z : Fin n → ℂ) (t : ℕ) :
    defectTerm w y z t = ((wpred w t ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (vext y t) * vext z t) :=
  rfl

lemma defect_ip (n : ℕ) (w : ℕ → ℝ) (y z : Fin n → ℂ) :
    ip ((shiftMat n w)ᴴ *ᵥ y) ((shiftMat n w)ᴴ *ᵥ z)
      = ∑ j : Fin n, ((wpred w (j : ℕ) ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (y j) * z j) := by
  have hG0 : defectTerm w y z 0 = 0 := by
    rw [defectTerm_def, wpred_zero]
    norm_num
  have hGn : defectTerm w y z n = 0 := by
    rw [defectTerm_def, vext_of_ge z (lt_irrefl n), mul_zero, mul_zero]
  have hL : ip ((shiftMat n w)ᴴ *ᵥ y) ((shiftMat n w)ᴴ *ᵥ z)
      = ∑ t ∈ Finset.range n, defectTerm w y z (t + 1) := by
    rw [ip_def, ← Fin.sum_univ_eq_sum_range (fun t => defectTerm w y z (t + 1)) n]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shiftMat_conjTranspose_mulVec, shiftMat_conjTranspose_mulVec, defectTerm_def,
      wpred_succ]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hR : (∑ j : Fin n, ((wpred w (j : ℕ) ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (y j) * z j))
      = ∑ t ∈ Finset.range n, defectTerm w y z t := by
    rw [← Fin.sum_univ_eq_sum_range (defectTerm w y z) n]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [defectTerm_def, vext_coe, vext_coe]
  rw [hL, hR]
  have h1 := Finset.sum_range_succ' (defectTerm w y z) n
  have h2 := Finset.sum_range_succ (defectTerm w y z) n
  rw [hG0, add_zero] at h1
  rw [hGn, add_zero] at h2
  rw [← h1, h2]

lemma dfct_ip (n : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (y z : Fin n → ℂ) :
    ∑ j : Fin n, ((dfct w (j : ℕ) ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (y j) * z j)
      = ip y z - ip ((shiftMat n w)ᴴ *ᵥ y) ((shiftMat n w)ᴴ *ᵥ z) := by
  rw [defect_ip, ip_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dfct_sq hw]
  push_cast
  ring

/-- **The Sz.-Nagy–Foiaş model map.**  `Φ x = (D x, D S_wᴴ x, …, D (S_wᴴ)^{n-1} x)`. -/
noncomputable def modelMap (n : ℕ) (w : ℕ → ℝ) (x : Fin n → ℂ) : Fin n × Fin n → ℂ :=
  fun p => ((dfct w (p.2 : ℕ) : ℝ) : ℂ) * (((shiftMat n w)ᴴ ^ (p.1 : ℕ)) *ᵥ x) p.2

lemma modelMap_apply (n : ℕ) (w : ℕ → ℝ) (x : Fin n → ℂ) (p1 p2 : Fin n) :
    modelMap n w x (p1, p2)
      = ((dfct w (p2 : ℕ) : ℝ) : ℂ) * (((shiftMat n w)ᴴ ^ (p1 : ℕ)) *ᵥ x) p2 := rfl

lemma shiftMat_conjTranspose_pow_self (n : ℕ) (w : ℕ → ℝ) : ((shiftMat n w)ᴴ) ^ n = 0 := by
  rw [← Matrix.conjTranspose_pow, shiftMat_pow_self, Matrix.conjTranspose_zero]

/-- `Φ` is isometric, in the bilinear form that is all we need. -/
lemma modelMap_ip (n : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (x u : Fin n → ℂ) :
    ip (modelMap n w x) (modelMap n w u) = ip x u := by
  have e1 : ip (modelMap n w x) (modelMap n w u)
      = ∑ k ∈ Finset.range n,
          (∑ j : Fin n, ((dfct w (j : ℕ) ^ 2 : ℝ) : ℂ) *
            ((starRingEnd ℂ) ((((shiftMat n w)ᴴ ^ k) *ᵥ x) j)
              * (((shiftMat n w)ᴴ ^ k) *ᵥ u) j)) := by
    rw [ip_def, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun k => ∑ j : Fin n, ((dfct w (j : ℕ) ^ 2 : ℝ) : ℂ) *
        ((starRingEnd ℂ) ((((shiftMat n w)ᴴ ^ k) *ᵥ x) j)
          * (((shiftMat n w)ᴴ ^ k) *ᵥ u) j)) n]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [modelMap_apply, modelMap_apply]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have e2 : ∀ k : ℕ,
      (∑ j : Fin n, ((dfct w (j : ℕ) ^ 2 : ℝ) : ℂ) *
        ((starRingEnd ℂ) ((((shiftMat n w)ᴴ ^ k) *ᵥ x) j)
          * (((shiftMat n w)ᴴ ^ k) *ᵥ u) j))
        = ip (((shiftMat n w)ᴴ ^ k) *ᵥ x) (((shiftMat n w)ᴴ ^ k) *ᵥ u)
          - ip (((shiftMat n w)ᴴ ^ (k + 1)) *ᵥ x) (((shiftMat n w)ᴴ ^ (k + 1)) *ᵥ u) := by
    intro k
    rw [dfct_ip n w hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ']
  rw [e1, Finset.sum_congr rfl (fun k _ => e2 k),
    Finset.sum_range_sub'
      (fun k => ip (((shiftMat n w)ᴴ ^ k) *ᵥ x) (((shiftMat n w)ᴴ ^ k) *ᵥ u)) n,
    shiftMat_conjTranspose_pow_self, Matrix.zero_mulVec, Matrix.zero_mulVec]
  simp [ip_def]

/-- `Φ` intertwines `S_wᴴ` with the block backward shift. -/
lemma blockShift_conjTranspose_mulVec (n : ℕ) (v : Fin n × Fin n → ℂ) (p1 p2 : Fin n) :
    ((blockShift n)ᴴ *ᵥ v) (p1, p2) = vext (fun t => v (t, p2)) ((p1 : ℕ) + 1) := by
  rw [blockShift_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    kron_one_mulVec, unitShiftMat_eq, shiftMat_conjTranspose_mulVec]
  norm_num

lemma modelMap_comp (n : ℕ) (w : ℕ → ℝ) (x : Fin n → ℂ) :
    modelMap n w ((shiftMat n w)ᴴ *ᵥ x) = (blockShift n)ᴴ *ᵥ (modelMap n w x) := by
  funext p
  obtain ⟨p1, p2⟩ := p
  rw [blockShift_conjTranspose_mulVec, modelMap_apply, Matrix.mulVec_mulVec, ← pow_succ]
  by_cases h : (p1 : ℕ) + 1 < n
  · rw [vext_of_lt _ h, modelMap_apply]
  · have hp : (p1 : ℕ) + 1 = n := by have := p1.isLt; omega
    rw [vext_of_ge _ h, hp, shiftMat_conjTranspose_pow_self, Matrix.zero_mulVec,
      Pi.zero_apply, mul_zero]

lemma modelMap_pow (n : ℕ) (w : ℕ → ℝ) (k : ℕ) (x : Fin n → ℂ) :
    ((blockShift n)ᴴ ^ k) *ᵥ (modelMap n w x) = modelMap n w (((shiftMat n w)ᴴ ^ k) *ᵥ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, ← modelMap_comp, Matrix.mulVec_mulVec,
        ← pow_succ']

/-- The weak dilation identity `S_w^k = Φ* 𝒮^k Φ`, valid for every `k`. -/
lemma modelMap_ip_pow (n : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (k : ℕ) (x u : Fin n → ℂ) :
    ip (modelMap n w u) ((blockShift n ^ k) *ᵥ (modelMap n w x))
      = ip u ((shiftMat n w ^ k) *ᵥ x) := by
  have hadj : ∀ (m : ℕ) (a b : Fin n → ℂ),
      ip (((shiftMat n w)ᴴ ^ m) *ᵥ a) b = ip a ((shiftMat n w ^ m) *ᵥ b) := by
    intro m a b
    rw [ip_mulVec, Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose]
  have h1 := ip_mulVec ((blockShift n ^ k)ᴴ) (modelMap n w u) (modelMap n w x)
  rw [Matrix.conjTranspose_conjTranspose] at h1
  rw [← h1, Matrix.conjTranspose_pow, modelMap_pow, modelMap_ip n w hw, hadj]

lemma ip_poly (n d : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (c : ℕ → ℂ) (x u : Fin n → ℂ) :
    ip u ((∑ k ∈ Finset.range d, c k • shiftMat n w ^ k) *ᵥ x)
      = ip (modelMap n w u)
          ((∑ k ∈ Finset.range d, c k • blockShift n ^ k) *ᵥ (modelMap n w x)) := by
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, ip_sum_right, ip_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ip_smul_right, ip_smul_right]
  congr 1
  exact (modelMap_ip_pow n w hw k x u).symm

/-- **Part B (square-mass form).**  Von Neumann's inequality for a truncated weighted shift whose
weights satisfy `|w j| ≤ 1`. -/
theorem partB_sq (n d : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖∑ k ∈ Finset.range d, c k * ζ ^ k‖ ≤ M) (x : Fin n → ℂ) :
    sq2 ((∑ k ∈ Finset.range d, c k • shiftMat n w ^ k) *ᵥ x) ≤ M ^ 2 * sq2 x := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  obtain ⟨y, hy⟩ : ∃ y, y = (∑ k ∈ Finset.range d, c k • shiftMat n w ^ k) *ᵥ x := ⟨_, rfl⟩
  rw [← hy]
  have hisoy : sq2 (modelMap n w y) = sq2 y := by
    have h := modelMap_ip n w hw y y
    rw [ip_self, ip_self] at h
    exact_mod_cast h
  have hisox : sq2 (modelMap n w x) = sq2 x := by
    have h := modelMap_ip n w hw x x
    rw [ip_self, ip_self] at h
    exact_mod_cast h
  have key : ((sq2 y : ℝ) : ℂ)
      = ip (modelMap n w y)
          ((∑ k ∈ Finset.range d, c k • blockShift n ^ k) *ᵥ (modelMap n w x)) := by
    rw [← ip_self y]
    nth_rewrite 2 [hy]
    exact ip_poly n d w hw c x y
  have hbound : sq2 y ≤ Real.sqrt (sq2 y) * (M * Real.sqrt (sq2 x)) := by
    have h1 : sq2 y = ‖((sq2 y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq2_nonneg y)]
    have h2 : ‖((sq2 y : ℝ) : ℂ)‖ ≤ Real.sqrt (sq2 y) * (M * Real.sqrt (sq2 x)) := by
      rw [key]
      refine (norm_ip_le _ _).trans ?_
      rw [hisoy]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hA := partA_block n d c hM (modelMap n w x)
      rw [hisox] at hA
      calc Real.sqrt
            (sq2 ((∑ k ∈ Finset.range d, c k • blockShift n ^ k) *ᵥ (modelMap n w x)))
          ≤ Real.sqrt (M ^ 2 * sq2 x) := Real.sqrt_le_sqrt hA
        _ = M * Real.sqrt (sq2 x) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM0]
    exact h1.trans_le h2
  rcases eq_or_lt_of_le (sq2_nonneg y) with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg M) (sq2_nonneg x)
  · have hs : 0 < Real.sqrt (sq2 y) := Real.sqrt_pos.mpr h0
    have hsq : Real.sqrt (sq2 y) * Real.sqrt (sq2 y) = sq2 y := Real.mul_self_sqrt (sq2_nonneg y)
    have hle : Real.sqrt (sq2 y) ≤ M * Real.sqrt (sq2 x) := by nlinarith [hbound, hs, hsq]
    have hmm := mul_self_le_mul_self (Real.sqrt_nonneg (sq2 y)) hle
    rw [hsq] at hmm
    calc sq2 y ≤ (M * Real.sqrt (sq2 x)) * (M * Real.sqrt (sq2 x)) := hmm
      _ = M ^ 2 * (Real.sqrt (sq2 x) * Real.sqrt (sq2 x)) := by ring
      _ = M ^ 2 * sq2 x := by rw [Real.mul_self_sqrt (sq2_nonneg x)]

/-- **Part B.**  Von Neumann's inequality for a truncated weighted shift of weights `|w j| ≤ 1`. -/
theorem opNormLe_two_poly_shiftMat (n d : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (c : ℕ → ℂ)
    {M : ℝ} (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖∑ k ∈ Finset.range d, c k * ζ ^ k‖ ≤ M) :
    OpNormLe 2 (∑ k ∈ Finset.range d, c k • shiftMat n w ^ k) M :=
  opNormLe_two_of_sq2 (le_trans (norm_nonneg _) (hM 0 (by simp))) (partB_sq n d w hw c hM)

/-- **Part B**, in the form the assembly uses: `0 < w j ≤ 1`. -/
theorem opNormLe_two_poly_shiftMat_of_le_one (n d : ℕ) (w : ℕ → ℝ) (hw0 : ∀ j, 0 < w j)
    (hw1 : ∀ j, w j ≤ 1) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖∑ k ∈ Finset.range d, c k * ζ ^ k‖ ≤ M) :
    OpNormLe 2 (∑ k ∈ Finset.range d, c k • shiftMat n w ^ k) M :=
  opNormLe_two_poly_shiftMat n d w (fun j => abs_le.mpr ⟨by linarith [hw0 j], hw1 j⟩) c hM

/-! ## Part C: the scaled form -/

/-- **Part C.**  For `r ≥ 0` and `|f| ≤ M` on the disc of radius `r`,
`‖f(r · S_w)‖_{2→2} ≤ M` whenever `|w j| ≤ 1`.  This covers `r = 0` as well: the shift term then
vanishes and only the constant term `c 0` survives. -/
theorem opNormLe_two_poly_smul_shiftMat (n d : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1)
    (c : ℕ → ℂ) {r M : ℝ} (hr : 0 ≤ r)
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖∑ k ∈ Finset.range d, c k * ζ ^ k‖ ≤ M) :
    OpNormLe 2 (∑ k ∈ Finset.range d, c k • ((r : ℂ) • shiftMat n w) ^ k) M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simpa using hr))
  have hrec : (∑ k ∈ Finset.range d, c k • ((r : ℂ) • shiftMat n w) ^ k)
      = ∑ k ∈ Finset.range d, (c k * (r : ℂ) ^ k) • shiftMat n w ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_pow, smul_smul]
  rw [hrec]
  refine opNormLe_two_poly_shiftMat n d w hw (fun k => c k * (r : ℂ) ^ k) ?_
  intro ζ hζ
  have hsum : ∑ k ∈ Finset.range d, (c k * (r : ℂ) ^ k) * ζ ^ k
      = ∑ k ∈ Finset.range d, c k * ((r : ℂ) * ζ) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_assoc]
  rw [hsum]
  refine hM _ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  calc r * ‖ζ‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hζ hr
    _ = r := mul_one r

/-- **Part C**, in the form the assembly uses: `0 < w j ≤ 1`. -/
theorem opNormLe_two_poly_smul_shiftMat_of_le_one (n d : ℕ) (w : ℕ → ℝ) (hw0 : ∀ j, 0 < w j)
    (hw1 : ∀ j, w j ≤ 1) (c : ℕ → ℂ) {r M : ℝ} (hr : 0 ≤ r)
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖∑ k ∈ Finset.range d, c k * ζ ^ k‖ ≤ M) :
    OpNormLe 2 (∑ k ∈ Finset.range d, c k • ((r : ℂ) • shiftMat n w) ^ k) M :=
  opNormLe_two_poly_smul_shiftMat n d w
    (fun j => abs_le.mpr ⟨by linarith [hw0 j], hw1 j⟩) c hr hM

end LpShiftYoungEulerLagrange.ShiftVonNeumann
