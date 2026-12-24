/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordKernelSchwartz
public import CliffordAnalysis.Transform.CliffordFourierClassSystem
public import CliffordAnalysis.Transform.CliffordFourierClassBounds
public import CliffordAnalysis.Transform.CylindricalFourierOperational

/-!
# The transforms of the class on `𝓢(ℝᵐ; ℂ_m)` and on `B_i(ℝᵐ) ⊗ Cl_{0,m}`

[DBDS11, §6, Theorems 6.2, 6.3 and Proposition 6.5].  The generic analysis of kernel transforms
`T_K f(y) = (2π)^{−m/2} ∫ K(x, y) f(x) dV(x)` of `Transform/CliffordKernelSchwartz.lean`,
instantiated for the kernels `K^i_{+,m}` of (4.6) (`cfClassKernelEven`) and (5.3)
(`cfClassKernelOdd`), `i ≤ m − 2`, and `K^i_{−,m}(x, y) = K^i_{+,m}(x, −y)ᶜ`
(`cfClassKernelMinus`).

* **The kernel `K⁻`** — `cfClassKernelMinus_cfClassKernelOf`: `K⁻` is again of the shape
  `cfClassKernelOf`, with `(a, b)` replaced by `(−(−1)ⁱ ā, (−1)ⁱ b̄)`; hence it satisfies the
  Clifford–Fourier system with the constant `−c̄` and the partner `(K⁻)⁻ = K⁺`
  (`cfClassKernelOf_minus_system`); `hasTemperateGrowth_cfClassKernelMinus_even`, `…_odd`.
* **The systems in the form of the generic lemmas** — `leftSystem_of_kernelDiracLeft`, … .
* **Proposition 6.5** — `cfClassTransform_pos_even`, `cfClassTransform_pos_even_minus`,
  `cfClassTransform_dirac_even`, `cfClassTransform_dirac_even_minus` and the odd ones:
  `F^i_{±,m}[x f] = ∓(∓I)ᵐ ∂_y F^i_{∓,m}[f]`, `F^i_{±,m}[∂ₓ f] = ∓(∓I)ᵐ y F^i_{∓,m}[f]`; the
  printed signs are right.
* **Theorem 6.3, the first claim** — `cfClassSchwartzEven`, `cfClassSchwartzOdd` (and their
  `minus` versions): `F^i_{±,m}` as continuous operators on `𝓢(ℝᵐ; ℂ_m)`.
* **Theorem 6.2** — `continuous_cfClassTransform_even`, `continuous_cfClassTransform_odd`, from
  `exists_norm_cfClassKernelOf_le`, `‖K(x, y)‖ ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ`.
* **The adjoint kernels** — `isKernelAdjoint_cfClassKernelOf`: the adjoint of
  `cfClassKernelOf a b` is `cfClassKernelOf ā b̄`; the even kernels are self-adjoint
  (`isKernelAdjoint_cfClassKernelEven`); the adjoint of `K^i_{+,m}` of (5.3) with `e_i` has
  `ē_i` and the opposite sign of `f̂` (`isKernelAdjoint_cfClassKernelOdd`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The kernel `K⁻` -/

private theorem cliffordCoordConj_cliffordCoordConj (v : CliffordCoordVec m) :
    cliffordCoordConj (cliffordCoordConj v) = v := by
  ext A; simp [cliffordCoordConj_apply]

/-- `(K⁻)⁻ = K`. -/
theorem cfClassKernelMinus_cfClassKernelMinus (K : E × E → CliffordCoordVec m) :
    cfClassKernelMinus (cfClassKernelMinus K) = K := by
  funext p
  simp [cfClassKernelMinus, cliffordCoordConj_cliffordCoordConj]

private theorem natCast_mul_neg_one_pow_pred (i : ℕ) :
    (i : ℝ) * (-1) ^ (i - 1) = -((i : ℝ) * (-1) ^ i) := by
  rcases i with _ | k
  · simp
  · simp [pow_succ]

/-- **`K⁻ = K(x, −y)ᶜ` is of the same shape**: `(a, b) ↦ (−(−1)ⁱ ā, (−1)ⁱ b̄)`. -/
theorem cfClassKernelMinus_cfClassKernelOf (a b : ℂ) (i : ℕ) (ν : ℝ) :
    cfClassKernelMinus (cfClassKernelOf (m := m) a b i ν) =
      cfClassKernelOf (-(-1) ^ i * conj a) ((-1) ^ i * conj b) i ν := by
  funext p
  obtain ⟨x, y⟩ := p
  have e := natCast_mul_neg_one_pow_pred i
  simp only [cfClassKernelMinus, cfClassKernelOf, inner_neg_right, wedgeNormSq_neg_right,
    euclideanWedge_neg_right, map_neg, besselRatioProfile_neg, cliffordCoordConj_add,
    cliffordCoordConj_smul, cliffordCoordConj_cliffordC, smul_neg, map_add, map_mul,
    Complex.conj_ofReal]
  congr 1
  · congr 1
    push_cast
    have e' : ((i : ℂ) * (-1) ^ (i - 1)) = -((i : ℂ) * (-1) ^ i) := by exact_mod_cast e
    linear_combination (-(conj a) *
      (besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y) : ℂ)) * e'
  · rw [← neg_smul, cliffordCoordConj_smul, cliffordCoordConj_cliffordC]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_ofReal]
    push_cast
    ring

/-- **The system of `K⁻`**: if `b = c(−1)ⁱ ā`, `a = c(−1)ⁱ b̄`, then `K⁻` satisfies the
Clifford–Fourier system with the constant `−c̄` and the partner `(K⁻)⁻ = K`. -/
theorem cfClassKernelOf_minus_system {a b c : ℂ} {i : ℕ} {ν : ℝ}
    (hν : ν = ((m : ℝ) - 3) / 2) (hi : ((i / 2 : ℕ) : ℝ) < ν + 1)
    (hb : b = c * (-1) ^ i * conj a) (ha : a = c * (-1) ^ i * conj b) (x y : E) :
    kernelDiracLeft (cfClassKernelMinus (cfClassKernelOf a b i ν)) (x, y) =
        (-conj c) • cliffordCoordMul (cfClassKernelOf a b i ν (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (cfClassKernelMinus (cfClassKernelOf a b i ν)) (x, y) =
        (-conj c) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cfClassKernelOf a b i ν (x, y)) := by
  have hp : ((-1 : ℂ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hK := cfClassKernelMinus_cfClassKernelOf (m := m) a b i ν
  have h := cfClassKernelOf_system (m := m) (a := -(-1) ^ i * conj a) (b := (-1) ^ i * conj b)
    (c := -conj c) hν hi ?_ ?_ x y
  · rw [← hK, cfClassKernelMinus_cfClassKernelMinus] at h
    exact h
  · have := congrArg conj hb
    simp only [map_mul, map_pow, map_neg, map_one, Complex.conj_conj] at this ⊢
    linear_combination ((-1 : ℂ) ^ i) * this
  · have := congrArg conj ha
    simp only [map_mul, map_pow, map_neg, map_one, Complex.conj_conj] at this ⊢
    linear_combination (-(-1 : ℂ) ^ i) * this

/-! ## The systems in the form of the generic lemmas -/

/-- The left system in the form of `dirac_cfClassTransformC`. -/
theorem leftSystem_of_kernelDiracLeft {Kp Km : E × E → CliffordCoordVec m} {c : ℂ}
    (h : ∀ x y : E, kernelDiracLeft Kp (x, y) =
      c • cliffordCoordMul (Km (x, y)) (cliffordC m (euclideanVec x))) (x y : E) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ Kp (x, y) (0, unitVec j)) =
      c • cliffordCoordMul (Km (x, y)) (cliffordC m (euclideanVec x)) := by
  rw [← h x y, kernelDiracLeft]
  simp_rw [euclideanVec_single]

/-- The right system in the form of `cfClassTransform_dirac`. -/
theorem rightSystem_of_kernelDiracRight {Kp Km : E × E → CliffordCoordVec m} {c : ℂ}
    (h : ∀ x y : E, kernelDiracRight Kp (x, y) =
      c • cliffordCoordMul (cliffordC m (euclideanVec y)) (Km (x, y))) (x y : E) :
    ∑ j, cliffordCoordMul (fderiv ℝ Kp (x, y) (unitVec j, 0))
        (cliffordC m (euclideanCliffordGenerator j)) =
      c • cliffordMulC (euclideanVec y) (Km (x, y)) := by
  rw [← cliffordCoordMul_cliffordC_left, ← h x y, kernelDiracRight]
  simp_rw [euclideanVec_single, cliffordCoordMul_cliffordC_right]

/-! ## The even kernels -/

private theorem even_hb (m i : ℕ) :
    (((-1) ^ (m / 2 + i) * √(π / 2) : ℝ) : ℂ) =
      (-1) ^ (m / 2) * (-1) ^ i * conj ((√(π / 2) : ℝ) : ℂ) := by
  simp only [Complex.conj_ofReal]; push_cast; ring

private theorem even_ha (m i : ℕ) :
    ((√(π / 2) : ℝ) : ℂ) = (-1) ^ (m / 2) * (-1) ^ i *
      conj (((-1) ^ (m / 2 + i) * √(π / 2) : ℝ) : ℂ) := by
  have hp : ((-1 : ℂ) ^ (m / 2 + i)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  simp only [Complex.conj_ofReal]; push_cast
  linear_combination (-(√(π / 2) : ℂ)) * hp

variable (m) in
/-- **`K^i_{−,m}` of (4.6) has temperate growth**, `m ≥ 2`, `i ≤ m − 2`. -/
theorem hasTemperateGrowth_cfClassKernelMinus_even (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    (cfClassKernelMinus (cfClassKernelEven m i)).HasTemperateGrowth := by
  rw [cfClassKernelEven, cfClassKernelMinus_cfClassKernelOf]
  exact hasTemperateGrowth_cfClassKernelOf _ _ (neg_half_le_of_le_sub_two hm hi)

/-- **The system of `K^i_{−,m}` of (4.6)**: constant `−(−1)^{m/2}`, partner `K^i_{+,m}`. -/
theorem cfClassKernelEven_minus_system (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (x y : E) :
    kernelDiracLeft (cfClassKernelMinus (cfClassKernelEven m i)) (x, y) =
        (-((-1) ^ (m / 2) : ℂ)) • cliffordCoordMul (cfClassKernelEven m i (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (cfClassKernelMinus (cfClassKernelEven m i)) (x, y) =
        (-((-1) ^ (m / 2) : ℂ)) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cfClassKernelEven m i (x, y)) := by
  have h := cfClassKernelOf_minus_system (m := m) rfl (cast_div_two_lt_of_le hm hi)
    (even_hb m i) (even_ha m i) x y
  simp only [map_pow, map_neg, map_one] at h
  exact h

/-- `(−I)ᵐ = (−1)^{m/2}` and `Iᵐ = (−1)^{m/2}` for even `m`. -/
private theorem neg_I_pow_even {m : ℕ} (hm : Even m) :
    (-Complex.I) ^ m = (-1) ^ (m / 2) ∧ Complex.I ^ m = (-1) ^ (m / 2) := by
  obtain ⟨k, rfl⟩ := hm
  rw [show k + k = 2 * k by ring, Nat.mul_div_cancel_left k two_pos, pow_mul, pow_mul]
  simp

/-- **[DBDS11, Proposition 6.5], `F_+[x f]`, `m` even**:
`F^i_{+,m}[x f] = −(−I)ᵐ ∂_y F^i_{−,m}[f]`. -/
theorem cfClassTransform_pos_even (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) :
    cfClassTransformC (hasTemperateGrowth_cfClassKernelEven m hm hi) ((schwartzDiracWeyl m).pos f) =
      (-(-Complex.I) ^ m) • (smoothDiracWeylC m).dirac
        (cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_even m hm hi) f) := by
  rw [dirac_cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_even m hm hi)
    (hasTemperateGrowth_cfClassKernelEven m hm hi)
    (leftSystem_of_kernelDiracLeft fun x y => (cfClassKernelEven_minus_system hm hi x y).1),
    smul_smul,
    (neg_I_pow_even hme).1]
  have hp : ((-1 : ℂ) ^ (m / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [show -(-1 : ℂ) ^ (m / 2) * -(-1) ^ (m / 2) = 1 by linear_combination hp, one_smul]

/-- **[DBDS11, Proposition 6.5], `F_−[x f]`, `m` even**: `F^i_{−,m}[x f] = Iᵐ ∂_y F^i_{+,m}[f]`. -/
theorem cfClassTransform_pos_even_minus (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) :
    cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_even m hm hi)
        ((schwartzDiracWeyl m).pos f) =
      (Complex.I ^ m) • (smoothDiracWeylC m).dirac
        (cfClassTransformC (hasTemperateGrowth_cfClassKernelEven m hm hi) f) := by
  rw [dirac_cfClassTransformC (hasTemperateGrowth_cfClassKernelEven m hm hi)
    (hasTemperateGrowth_cfClassKernelMinus_even m hm hi)
    (leftSystem_of_kernelDiracLeft fun x y => (cfClassKernelEven_system m hm hi x y).1),
    smul_smul, (neg_I_pow_even hme).2]
  have hp : ((-1 : ℂ) ^ (m / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [show (-1 : ℂ) ^ (m / 2) * (-1) ^ (m / 2) = 1 by linear_combination hp, one_smul]

/-- **[DBDS11, Proposition 6.5], `F_+[∂ₓ f]`, `m` even**:
`F^i_{+,m}[∂ₓ f](y) = −(−I)ᵐ y F^i_{−,m}[f](y)`. -/
theorem cfClassTransform_dirac_even (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m (cfClassKernelEven m i) ((schwartzDiracWeyl m).dirac f) y =
      (-(-Complex.I) ^ m) • cliffordMulC (euclideanVec y)
        (cfClassTransform m (cfClassKernelMinus (cfClassKernelEven m i)) f y) := by
  rw [cfClassTransform_dirac (hasTemperateGrowth_cfClassKernelEven m hm hi)
    (hasTemperateGrowth_cfClassKernelMinus_even m hm hi)
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelEven_system m hm hi x y).2),
    (neg_I_pow_even hme).1, neg_smul]

/-- **[DBDS11, Proposition 6.5], `F_−[∂ₓ f]`, `m` even**:
`F^i_{−,m}[∂ₓ f](y) = Iᵐ y F^i_{+,m}[f](y)`. -/
theorem cfClassTransform_dirac_even_minus (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m (cfClassKernelMinus (cfClassKernelEven m i))
        ((schwartzDiracWeyl m).dirac f) y =
      (Complex.I ^ m) • cliffordMulC (euclideanVec y)
        (cfClassTransform m (cfClassKernelEven m i) f y) := by
  rw [cfClassTransform_dirac (hasTemperateGrowth_cfClassKernelMinus_even m hm hi)
    (hasTemperateGrowth_cfClassKernelEven m hm hi)
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelEven_minus_system hm hi x y).2),
    (neg_I_pow_even hme).2, neg_smul, neg_neg]

/-! ## The odd kernels -/

private theorem odd_hb (m i : ℕ) (e : ℂ) :
    ((-1) ^ ((m + 1) / 2 + i) : ℝ) * (Complex.I * conj e) =
      Complex.I * (-1) ^ ((m + 1) / 2) * (-1) ^ i * conj e := by
  push_cast; ring

private theorem odd_ha (m i : ℕ) (e : ℂ) :
    e = Complex.I * (-1) ^ ((m + 1) / 2) * (-1) ^ i *
      conj (((-1) ^ ((m + 1) / 2 + i) : ℝ) * (Complex.I * conj e)) := by
  have hp : ((-1 : ℂ) ^ ((m + 1) / 2 + i)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  simp only [map_mul, Complex.conj_I, Complex.conj_conj, Complex.conj_ofReal]
  push_cast
  linear_combination (-e) * hp + (e * ((-1 : ℂ) ^ ((m + 1) / 2 + i)) ^ 2) * Complex.I_sq

variable (m) in
/-- **`K^i_{−,m}` of (5.3) has temperate growth**, `m ≥ 2`, `i ≤ m − 2`, every `e_i ∈ ℂ`. -/
theorem hasTemperateGrowth_cfClassKernelMinus_odd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (e : ℂ) : (cfClassKernelMinus (cfClassKernelOdd m i e)).HasTemperateGrowth := by
  rw [cfClassKernelOdd, cfClassKernelMinus_cfClassKernelOf]
  exact hasTemperateGrowth_cfClassKernelOf _ _ (neg_half_le_of_le_sub_two hm hi)

/-- **The system of `K^i_{−,m}` of (5.3)**: constant `I (−1)^{(m+1)/2}`, partner `K^i_{+,m}`. -/
theorem cfClassKernelOdd_minus_system (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) (x y : E) :
    kernelDiracLeft (cfClassKernelMinus (cfClassKernelOdd m i e)) (x, y) =
        (Complex.I * (-1) ^ ((m + 1) / 2)) • cliffordCoordMul (cfClassKernelOdd m i e (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (cfClassKernelMinus (cfClassKernelOdd m i e)) (x, y) =
        (Complex.I * (-1) ^ ((m + 1) / 2)) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cfClassKernelOdd m i e (x, y)) := by
  have h := cfClassKernelOf_minus_system (m := m) (c := Complex.I * (-1) ^ ((m + 1) / 2)) rfl
    (cast_div_two_lt_of_le hm hi) ((odd_hb m i e).trans (by ring)) ((odd_ha m i e).trans
      (by ring)) x y
  have hc : -conj (Complex.I * (-1) ^ ((m + 1) / 2)) = Complex.I * (-1) ^ ((m + 1) / 2) := by
    simp [map_mul, Complex.conj_I]
  rw [hc] at h
  exact h

/-- For odd `m`: `(−I)ᵐ = I (−1)^{(m+1)/2}` and `Iᵐ = −I (−1)^{(m+1)/2}`. -/
private theorem neg_I_pow_odd {m : ℕ} (hm : Odd m) :
    (-Complex.I) ^ m = Complex.I * (-1) ^ ((m + 1) / 2) ∧
      Complex.I ^ m = -(Complex.I * (-1) ^ ((m + 1) / 2)) := by
  obtain ⟨k, rfl⟩ := hm
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  constructor
  · rw [pow_succ, pow_mul, neg_sq, Complex.I_sq, pow_succ]; ring
  · rw [pow_succ, pow_mul, Complex.I_sq, pow_succ]; ring

private theorem I_mul_sq (k : ℕ) :
    (Complex.I * (-1) ^ k) * (Complex.I * (-1) ^ k) = -1 := by
  have hp : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination ((-1 : ℂ) ^ k) ^ 2 * Complex.I_sq - hp

/-- **[DBDS11, Proposition 6.5], `F_+[x f]`, `m` odd**:
`F^i_{+,m}[x f] = −(−I)ᵐ ∂_y F^i_{−,m}[f]`. -/
theorem cfClassTransform_pos_odd (hmo : Odd m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ)
    (f : CliffordSchwartz m) :
    cfClassTransformC (hasTemperateGrowth_cfClassKernelOdd m hm hi e)
        ((schwartzDiracWeyl m).pos f) =
      (-(-Complex.I) ^ m) • (smoothDiracWeylC m).dirac
        (cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e) f) := by
  rw [dirac_cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e)
    (hasTemperateGrowth_cfClassKernelOdd m hm hi e)
    (leftSystem_of_kernelDiracLeft fun x y => (cfClassKernelOdd_minus_system hm hi e x y).1),
    smul_smul,
    (neg_I_pow_odd hmo).1, neg_mul, I_mul_sq, neg_neg, one_smul]

/-- **[DBDS11, Proposition 6.5], `F_−[x f]`, `m` odd**: `F^i_{−,m}[x f] = Iᵐ ∂_y F^i_{+,m}[f]`. -/
theorem cfClassTransform_pos_odd_minus (hmo : Odd m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (e : ℂ) (f : CliffordSchwartz m) :
    cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e)
        ((schwartzDiracWeyl m).pos f) =
      (Complex.I ^ m) • (smoothDiracWeylC m).dirac
        (cfClassTransformC (hasTemperateGrowth_cfClassKernelOdd m hm hi e) f) := by
  rw [dirac_cfClassTransformC (hasTemperateGrowth_cfClassKernelOdd m hm hi e)
    (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e)
    (leftSystem_of_kernelDiracLeft fun x y => (cfClassKernelOdd_system m hm hi e x y).1),
    smul_smul, (neg_I_pow_odd hmo).2, neg_mul, I_mul_sq, neg_neg, one_smul]

/-- **[DBDS11, Proposition 6.5], `F_+[∂ₓ f]`, `m` odd**:
`F^i_{+,m}[∂ₓ f](y) = −(−I)ᵐ y F^i_{−,m}[f](y)`. -/
theorem cfClassTransform_dirac_odd (hmo : Odd m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ)
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m (cfClassKernelOdd m i e) ((schwartzDiracWeyl m).dirac f) y =
      (-(-Complex.I) ^ m) • cliffordMulC (euclideanVec y)
        (cfClassTransform m (cfClassKernelMinus (cfClassKernelOdd m i e)) f y) := by
  rw [cfClassTransform_dirac (hasTemperateGrowth_cfClassKernelOdd m hm hi e)
    (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e)
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelOdd_system m hm hi e x y).2),
    (neg_I_pow_odd hmo).1, neg_smul]

/-- **[DBDS11, Proposition 6.5], `F_−[∂ₓ f]`, `m` odd**:
`F^i_{−,m}[∂ₓ f](y) = Iᵐ y F^i_{+,m}[f](y)`. -/
theorem cfClassTransform_dirac_odd_minus (hmo : Odd m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (e : ℂ) (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m (cfClassKernelMinus (cfClassKernelOdd m i e))
        ((schwartzDiracWeyl m).dirac f) y =
      (Complex.I ^ m) • cliffordMulC (euclideanVec y)
        (cfClassTransform m (cfClassKernelOdd m i e) f y) := by
  rw [cfClassTransform_dirac (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e)
    (hasTemperateGrowth_cfClassKernelOdd m hm hi e)
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelOdd_minus_system hm hi e x y).2),
    (neg_I_pow_odd hmo).2, neg_smul]

/-! ## Theorem 6.3: the operators on `𝓢(ℝᵐ; ℂ_m)` -/

/-- `(−1)ᵏ · (−(−1)ᵏ) ≠ 0`. -/
theorem cfClass_neg_one_pow_mul_ne_zero (k : ℕ) : ((-1 : ℂ) ^ k) * (-(-1) ^ k) ≠ 0 := by
  simp

variable (m) in
/-- **[DBDS11, Theorem 6.3], the first claim, `m` even**: `F^i_{+,m}`, `i ≤ m − 2`, is a
continuous operator `𝓢(ℝᵐ; ℂ_m) → 𝓢(ℝᵐ; ℂ_m)` (`cfClassSchwartzEven_apply`). -/
def cfClassSchwartzEven (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  cfClassTransformSchwartzOfDirac (hasTemperateGrowth_cfClassKernelEven m hm hi)
    (hasTemperateGrowth_cfClassKernelMinus_even m hm hi) (cfClass_neg_one_pow_mul_ne_zero (m / 2))
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelEven_system m hm hi x y).2)
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelEven_minus_system hm hi x y).2)

theorem cfClassSchwartzEven_apply (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (f : CliffordSchwartz m)
    (y : E) : cfClassSchwartzEven m hm hi f y = cfClassTransform m (cfClassKernelEven m i) f y :=
  rfl

variable (m) in
/-- **[DBDS11, Theorem 6.3], the first claim, `F^i_{−,m}`, `m` even**. -/
def cfClassSchwartzEvenMinus (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  cfClassTransformSchwartzOfDirac (hasTemperateGrowth_cfClassKernelMinus_even m hm hi)
    (hasTemperateGrowth_cfClassKernelEven m hm hi)
    (by rw [mul_comm]; exact cfClass_neg_one_pow_mul_ne_zero (m / 2))
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelEven_minus_system hm hi x y).2)
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelEven_system m hm hi x y).2)

theorem cfClassSchwartzEvenMinus_apply (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) (y : E) :
    cfClassSchwartzEvenMinus m hm hi f y =
      cfClassTransform m (cfClassKernelMinus (cfClassKernelEven m i)) f y :=
  rfl

/-- `(I(−1)ᵏ)² ≠ 0`. -/
theorem cfClass_I_mul_ne_zero (k : ℕ) :
    (Complex.I * (-1) ^ k) * (Complex.I * (-1) ^ k) ≠ 0 := by
  rw [I_mul_sq]; norm_num

variable (m) in
/-- **[DBDS11, Theorem 6.3], the first claim, `m` odd**: `F^i_{+,m}`, `i ≤ m − 2`, any `e_i`, is a
continuous operator `𝓢(ℝᵐ; ℂ_m) → 𝓢(ℝᵐ; ℂ_m)` (`cfClassSchwartzOdd_apply`). -/
def cfClassSchwartzOdd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  cfClassTransformSchwartzOfDirac (hasTemperateGrowth_cfClassKernelOdd m hm hi e)
    (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e) (cfClass_I_mul_ne_zero ((m + 1) / 2))
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelOdd_system m hm hi e x y).2)
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelOdd_minus_system hm hi e x y).2)

theorem cfClassSchwartzOdd_apply (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ)
    (f : CliffordSchwartz m) (y : E) :
    cfClassSchwartzOdd m hm hi e f y = cfClassTransform m (cfClassKernelOdd m i e) f y :=
  rfl

variable (m) in
/-- **[DBDS11, Theorem 6.3], the first claim, `F^i_{−,m}`, `m` odd**. -/
def cfClassSchwartzOddMinus (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  cfClassTransformSchwartzOfDirac (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e)
    (hasTemperateGrowth_cfClassKernelOdd m hm hi e) (cfClass_I_mul_ne_zero ((m + 1) / 2))
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelOdd_minus_system hm hi e x y).2)
    (rightSystem_of_kernelDiracRight fun x y => (cfClassKernelOdd_system m hm hi e x y).2)

theorem cfClassSchwartzOddMinus_apply (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ)
    (f : CliffordSchwartz m) (y : E) :
    cfClassSchwartzOddMinus m hm hi e f y =
      cfClassTransform m (cfClassKernelMinus (cfClassKernelOdd m i e)) f y :=
  rfl

/-! ## Theorem 6.2 -/

/-- **The bound of Lemma 6.1 for the whole kernel**: when every order `ν − ℓ ≥ −1/2`,
`‖K(x, y)‖ ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ` in `ℂ_m`. -/
theorem exists_norm_cfClassKernelOf_le (a b : ℂ) {i : ℕ} {ν : ℝ}
    (hi : -1 / 2 ≤ ν - ((i / 2 : ℕ) : ℝ)) :
    ∃ c, ∀ x y : E, ‖cfClassKernelOf (m := m) a b i ν (x, y)‖ ≤
      c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i := by
  obtain ⟨c1, hc1⟩ := exists_cfClassKernel_bound (m := m) a b hi
  obtain ⟨C3, h3⟩ := exists_sqrt_mul_abs_besselRatioProfile_le (μ := ν + 1) (n := i)
    (by linarith)
  have hC3 : 0 ≤ C3 := by
    have := (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans (h3 0 0 le_rfl)
    simpa using this
  refine ⟨c1 + ‖a‖ * C3, fun x y => ?_⟩
  have hS : (1 + |⟪x, y⟫|) ^ i ≤ (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (one_add_abs_inner_le x y) i
  have h3' := h3 ⟪x, y⟫ (wedgeNormSq x y) (wedgeNormSq_nonneg x y)
  have hb2 : ‖(a * ((besselRatioProfile i (ν + 1) ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ)) •
      cliffordC m (euclideanWedge x y)‖ ≤ ‖a‖ * C3 * ((1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i) := by
    rw [norm_smul, norm_cliffordC_euclideanWedge, wedgeNorm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc ‖a‖ * |besselRatioProfile i (ν + 1) ⟪x, y⟫ (wedgeNormSq x y)| * √(wedgeNormSq x y)
        = ‖a‖ * (√(wedgeNormSq x y) * |besselRatioProfile i (ν + 1) ⟪x, y⟫ (wedgeNormSq x y)|)
          := by ring
      _ ≤ ‖a‖ * (C3 * (1 + |⟪x, y⟫|) ^ i) := by gcongr
      _ ≤ ‖a‖ * (C3 * ((1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i)) := by gcongr
      _ = _ := by ring
  have hb1 : ‖(a * ((-(i : ℝ) * besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ) +
      b * ((besselRatioProfile i ν ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ)) • cliffordC m 1‖ ≤
      c1 * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i := by
    rw [norm_smul, norm_cliffordC_one, mul_one]
    exact (hc1 x y).1
  calc ‖cfClassKernelOf (m := m) a b i ν (x, y)‖
      ≤ c1 * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i + ‖a‖ * C3 * ((1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i) :=
        (norm_add_le _ _).trans (add_le_add hb1 hb2)
    _ = _ := by ring

/-- **[DBDS11, Theorem 6.2], `m` even**: for `f ∈ B_i(ℝᵐ) ⊗ Cl_{0,m}` (`f` integrable with
`∫ (1 + |x|)ⁱ |f(x)| dV(x) < ∞`), `F^i_{+,m}[f]` is defined (the integrand is integrable for
every `y`) and is a continuous function. -/
theorem continuous_cfClassTransform_even (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    {f : E → CliffordCoordVec m} (hf : Integrable f)
    (hfi : Integrable fun x => (1 + ‖x‖) ^ i * ‖f x‖) :
    (∀ y, Integrable fun x => cliffordCoordMul (cfClassKernelEven m i (x, y)) (f x)) ∧
      Continuous (cfClassTransform m (cfClassKernelEven m i) f) := by
  obtain ⟨c, hc⟩ := exists_norm_cfClassKernelOf_le (m := m) ((√(π / 2) : ℝ) : ℂ)
    (((-1) ^ (m / 2 + i) * √(π / 2) : ℝ) : ℂ) (neg_half_le_of_le_sub_two hm hi)
  have hK := (hasTemperateGrowth_cfClassKernelEven m hm hi).1.continuous
  exact ⟨integrable_cfClassTransform_of_bound hK hc hf hfi,
    continuous_cfClassTransform_of_bound hK hc hf hfi⟩

/-- **[DBDS11, Theorem 6.2], `m` odd**: the same for `F^i_{+,m}` of (5.3), every `e_i`. -/
theorem continuous_cfClassTransform_odd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ)
    {f : E → CliffordCoordVec m} (hf : Integrable f)
    (hfi : Integrable fun x => (1 + ‖x‖) ^ i * ‖f x‖) :
    (∀ y, Integrable fun x => cliffordCoordMul (cfClassKernelOdd m i e (x, y)) (f x)) ∧
      Continuous (cfClassTransform m (cfClassKernelOdd m i e) f) := by
  obtain ⟨c, hc⟩ := exists_norm_cfClassKernelOf_le (m := m) e
    (((-1) ^ ((m + 1) / 2 + i) : ℝ) * (Complex.I * conj e)) (neg_half_le_of_le_sub_two hm hi)
  have hK := (hasTemperateGrowth_cfClassKernelOdd m hm hi e).1.continuous
  exact ⟨integrable_cfClassTransform_of_bound hK hc hf hfi,
    continuous_cfClassTransform_of_bound hK hc hf hfi⟩

/-! ## The adjoint kernels -/

/-- **The adjoint of `cfClassKernelOf a b` is `cfClassKernelOf ā b̄`**:
`⟪K(x, y) u, v⟫ = ⟪u, K'(y, x) v⟫`, the profiles being symmetric in `(x, y)` and
`y ∧ x = −(x ∧ y)` the Clifford conjugate of `x ∧ y`. -/
theorem isKernelAdjoint_cfClassKernelOf (a b : ℂ) (i : ℕ) (ν : ℝ) :
    IsKernelAdjoint (cfClassKernelOf (m := m) a b i ν)
      (cfClassKernelOf (conj a) (conj b) i ν) := by
  intro x y u v
  simp only [cfClassKernelOf, real_inner_comm x y, wedgeNormSq_comm x y, euclideanWedge_swap x y,
    cliffordCoordMul_add_left, cliffordCoordMul_smul_left,
    cliffordCoordMul_cliffordC_left, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_cliffordMulC, cliffordConj_one, cliffordConj_euclideanWedge, map_add,
    map_mul, Complex.conj_ofReal]

variable (m) in
/-- **The even kernels are self-adjoint**: `⟪K^i_{+,m}(x, y) u, v⟫ = ⟪u, K^i_{+,m}(y, x) v⟫`. -/
theorem isKernelAdjoint_cfClassKernelEven (i : ℕ) :
    IsKernelAdjoint (cfClassKernelEven m i) (cfClassKernelEven m i) := by
  have h := isKernelAdjoint_cfClassKernelOf (m := m) ((√(π / 2) : ℝ) : ℂ)
    (((-1) ^ (m / 2 + i) * √(π / 2) : ℝ) : ℂ) i (((m : ℝ) - 3) / 2)
  simp only [Complex.conj_ofReal] at h
  exact h

variable (m) in
/-- **The adjoint of `K^i_{+,m}` of (5.3)** is the kernel with `ē_i` in place of `e_i` and the
opposite sign of `f̂`: `cfClassKernelOf ē_i (−(−1)^{(m+1)/2+i} I e_i)`; it is not of the form (5.3)
unless `e_i = 0`. -/
theorem isKernelAdjoint_cfClassKernelOdd (i : ℕ) (e : ℂ) :
    IsKernelAdjoint (cfClassKernelOdd m i e)
      (cfClassKernelOf (conj e) (-(((-1) ^ ((m + 1) / 2 + i) : ℝ) * (Complex.I * e))) i
        (((m : ℝ) - 3) / 2)) := by
  have h := isKernelAdjoint_cfClassKernelOf (m := m) e
    ((((-1) ^ ((m + 1) / 2 + i) : ℝ) : ℂ) * (Complex.I * conj e)) i (((m : ℝ) - 3) / 2)
  have hb : conj ((((-1) ^ ((m + 1) / 2 + i) : ℝ) : ℂ) * (Complex.I * conj e)) =
      -(((-1) ^ ((m + 1) / 2 + i) : ℝ) * (Complex.I * e)) := by
    simp [map_mul, Complex.conj_I]
  rw [hb] at h
  exact h

/-! ## Theorem 6.3, the first claim, as existence statements -/

/-- **[DBDS11, Theorem 6.3], the first claim, `m` even**: `F^i_{+,m}` and `F^i_{−,m}`,
`i ≤ m − 2`, are continuous operators of `𝓢(ℝᵐ) ⊗ Cl_{0,m}`. -/
theorem exists_cfClassSchwartz_even (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    (∃ T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m,
      ∀ f y, T f y = cfClassTransform m (cfClassKernelEven m i) f y) ∧
    ∃ T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m,
      ∀ f y, T f y = cfClassTransform m (cfClassKernelMinus (cfClassKernelEven m i)) f y :=
  ⟨⟨cfClassSchwartzEven m hm hi, cfClassSchwartzEven_apply hm hi⟩,
    ⟨cfClassSchwartzEvenMinus m hm hi, cfClassSchwartzEvenMinus_apply hm hi⟩⟩

/-- **[DBDS11, Theorem 6.3], the first claim, `m` odd**: the same for every `e_i ∈ ℂ`. -/
theorem exists_cfClassSchwartz_odd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    (∃ T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m,
      ∀ f y, T f y = cfClassTransform m (cfClassKernelOdd m i e) f y) ∧
    ∃ T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m,
      ∀ f y, T f y = cfClassTransform m (cfClassKernelMinus (cfClassKernelOdd m i e)) f y :=
  ⟨⟨cfClassSchwartzOdd m hm hi e, cfClassSchwartzOdd_apply hm hi e⟩,
    ⟨cfClassSchwartzOddMinus m hm hi e, cfClassSchwartzOddMinus_apply hm hi e⟩⟩

end CliffordAnalysis
