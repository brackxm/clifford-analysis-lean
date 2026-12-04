/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteWaveletTransform
public import CliffordAnalysis.Transform.FourierBesselOperational
public import CliffordAnalysis.Axial.SpecialOrthogonalHaar

/-!
# Clifford wavelets rotated by `Spin(m)`

The continuous family of [BS01, §4] adds a rotation to the dilations and translations of
`Transform/CliffordWaveletTransform.lean`: for a mother wavelet `ψ : ℝᵐ → ℂ_m`, `a > 0`, `b ∈ ℝᵐ` and
`s ∈ Spin(m)`,

`ψ^{a,b,s}(x) = a^{−m/2} s ψ(s̄ (x − b) s / a) s̄`,

the wavelets `ψ^{a,b}` of the rotated mother wavelet `ψ_s(y) = s ψ(s̄ y s) s̄`
(`cliffordSpinRotate`), so that the transform `T_ψ f(a, b, s) = ∫ (ψ^{a,b,s})† f` is the transform
`T_{ψ_s} f(a, b)` (`cliffordSpinWaveletTransform`).

## Main results

* `cliffordHat_cliffordSpinRotate` — `ψ̂_s(ξ) = s ψ̂(s̄ ξ s) s̄`, and `fourier_cliffordSpinRotateSchwartz`
  in mathlib's normalization;
* `cliffordHat_cliffordSpinWaveletFamily` — the Fourier transform of the family,
  `ψ̂^{a,b,s}(ξ) = e^{−i⟨ξ, b⟩} ψ̂^{a,0,s}(ξ)`, `ψ̂^{a,0,s}(ξ) = s ψ̂^{a,0,1}(s̄ξs) s̄`,
  `ψ̂^{a,0,1}(η) = a^{m/2} ψ̂(aη)` and `ψ̂^{a,b,s}(ξ) = e^{−i⟨ξ, b⟩} a^{m/2} s ψ̂(a s̄ξs) s̄`;
* `cliffordSpinWaveletTransform_eq_cliffordHat` — the transform in terms of the Fourier transform,
  `F_ψ(a, b, s) = (2π)^{−m} ∫ (ψ̂^{a,b,s})† f̂ = a^{m/2}/(2π)ᵐ (s ψ̂(a s̄ · s)† s̄ f̂)^(−b)`;
* `exists_cliffordSpinConj_cliffordHat_ne` — a mother wavelet whose `ψ̂(0)` is not fixed by
  `v ↦ s v s̄`, `m ≥ 2`: the Gaussian times `e₁`, with `s = e₁e₂`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-! ## The conjugation `v ↦ s v s̄` -/

/-- **`v ↦ s v s̄`** on `ℂ_m`, `s ∈ Spin(m)`. -/
def cliffordSpinConj (s : Spin) : V →L[ℂ] V :=
  (cliffordMulC (s : EuclideanCliffordAlgebra m)).comp (cliffordMulRightC (star (s : EuclideanCliffordAlgebra m)))

theorem cliffordSpinConj_apply (s : Spin) (v : V) :
    cliffordSpinConj s v = cliffordMulC (s : EuclideanCliffordAlgebra m)
      (cliffordMulRightC (star (s : EuclideanCliffordAlgebra m)) v) := rfl

theorem cliffordSpinConj_cliffordC (s : Spin) (a : EuclideanCliffordAlgebra m) :
    cliffordSpinConj s (cliffordC m a) = cliffordC m ((s : EuclideanCliffordAlgebra m) * a * star (s : EuclideanCliffordAlgebra m)) := by
  rw [cliffordSpinConj_apply, cliffordMulRightC_cliffordC, cliffordMulC_cliffordC, mul_assoc]

/-- `s v s̄` as a product in `ℂ_m`. -/
theorem cliffordSpinConj_eq_cliffordCoordMul (s : Spin) (v : V) :
    cliffordSpinConj s v = cliffordCoordMul (cliffordCoordMul (cliffordC m (s : EuclideanCliffordAlgebra m)) v)
      (cliffordC m (star (s : EuclideanCliffordAlgebra m))) := by
  rw [cliffordSpinConj_apply, ← cliffordCoordMul_cliffordC_right, ← cliffordCoordMul_cliffordC_left,
    cliffordCoordMul_assoc]

/-- `s̄ (s v s̄) s = v`. -/
theorem cliffordSpinConj_star_cliffordSpinConj (s : Spin) (v : V) :
    cliffordSpinConj (star s) (cliffordSpinConj s v) = v := by
  have h1 := spinGroup.star_mul_self_of_mem s.2
  rw [cliffordSpinConj_eq_cliffordCoordMul, cliffordSpinConj_eq_cliffordCoordMul, spinGroup.coe_star, star_star,
    ← cliffordCoordMul_assoc, ← cliffordCoordMul_assoc, cliffordCoordMul_cliffordC, h1,
    cliffordCoordMul_cliffordC_one_left, cliffordCoordMul_assoc, cliffordCoordMul_cliffordC, h1,
    cliffordCoordMul_cliffordC_one_right]

/-- `v ↦ s v s̄` as a continuous linear equivalence. -/
def cliffordSpinConjEquiv (s : Spin) : V ≃L[ℂ] V :=
  ContinuousLinearEquiv.equivOfInverse (cliffordSpinConj s) (cliffordSpinConj (star s))
    (cliffordSpinConj_star_cliffordSpinConj s)
    (fun v => by simpa using cliffordSpinConj_star_cliffordSpinConj (star s) v)

theorem cliffordSpinConjEquiv_apply (s : Spin) (v : V) : cliffordSpinConjEquiv s v = cliffordSpinConj s v := rfl

/-- `(s v s̄)† = s v† s̄`. -/
theorem cliffordDagger_cliffordSpinConj (s : Spin) (v : V) :
    cliffordDagger m (cliffordSpinConj s v) = cliffordSpinConj s (cliffordDagger m v) := by
  rw [cliffordSpinConj_eq_cliffordCoordMul, cliffordSpinConj_eq_cliffordCoordMul, cliffordDagger_mul,
    cliffordDagger_mul, cliffordDagger_cliffordC, cliffordDagger_cliffordC, cliffordConj_eq_star,
    cliffordConj_eq_star, star_star, cliffordCoordMul_assoc]

/-- `(s v s̄)(s w s̄) = s (v w) s̄`. -/
theorem cliffordCoordMul_cliffordSpinConj (s : Spin) (v w : V) :
    cliffordCoordMul (cliffordSpinConj s v) (cliffordSpinConj s w) = cliffordSpinConj s (cliffordCoordMul v w) := by
  have h1 := spinGroup.star_mul_self_of_mem s.2
  simp only [cliffordSpinConj_eq_cliffordCoordMul, cliffordCoordMul_assoc]
  congr 2
  rw [← cliffordCoordMul_assoc (cliffordC m _), cliffordCoordMul_cliffordC, h1, cliffordCoordMul_cliffordC_one_left]

/-- `s 1 s̄ = 1`. -/
theorem cliffordSpinConj_one (s : Spin) : cliffordSpinConj s (cliffordC m 1) = cliffordC m 1 := by
  rw [cliffordSpinConj_cliffordC, mul_one, spinGroup.mul_star_self_of_mem s.2]

theorem norm_cliffordSpinConj (s : Spin) (v : V) : ‖cliffordSpinConj s v‖ = ‖v‖ := by
  rw [cliffordSpinConj_apply, norm_cliffordMulC_of_conj_mul, norm_cliffordMulRightC_of_mul_conj]
  · rw [cliffordConj_eq_star, star_star]; exact spinGroup.star_mul_self_of_mem s.2
  · rw [cliffordConj_eq_star]; exact spinGroup.star_mul_self_of_mem s.2

/-! ## The rotated wavelets -/

/-- `s̄ x s = (s x s̄)⁻¹`: the rotation of `star s` is the inverse of that of `s`. -/
theorem spinSandwich_star_apply (s : Spin) (x : E) :
    spinSandwich (star s) x = (spinSandwich s).symm x := by
  rw [LinearIsometryEquiv.eq_symm_apply, spinSandwich, spinSandwich, star_star, ← orthogonalIsometry_mul,
    ← spinOrthogonal_mul, spinGroup.mul_star_self, spinOrthogonal_one, orthogonalIsometry_one]

/-- **The rotated mother wavelet** `ψ_s(y) = s ψ(s̄ y s) s̄`. -/
def cliffordSpinRotate (s : Spin) (ψ : E → V) (y : E) : V :=
  cliffordSpinConj s (ψ ((spinSandwich s).symm y))

/-- `ψ_1 = ψ`. -/
theorem cliffordSpinRotate_one (ψ : E → V) : cliffordSpinRotate 1 ψ = ψ := by
  funext y
  rw [cliffordSpinRotate, ← spinSandwich_star_apply, star_one, spinSandwich_one, cliffordSpinConj_eq_cliffordCoordMul,
    OneMemClass.coe_one, star_one, cliffordCoordMul_cliffordC_one_left, cliffordCoordMul_cliffordC_one_right]

/-- `ψ_s` for a Schwartz `ψ`, as a Schwartz function. -/
def cliffordSpinRotateSchwartz (s : Spin) (ψ : 𝓢(E, V)) : 𝓢(E, V) :=
  postcompCLM (𝕜 := ℝ) ((cliffordSpinConj s).restrictScalars ℝ)
    (compCLMOfContinuousLinearEquiv ℝ (spinSandwich s).symm.toContinuousLinearEquiv ψ)

theorem cliffordSpinRotateSchwartz_apply (s : Spin) (ψ : 𝓢(E, V)) (y : E) :
    cliffordSpinRotateSchwartz s ψ y = cliffordSpinRotate s ψ y := rfl

/-- **The continuous family of wavelets** `ψ^{a,b,s}(x) = a^{−m/2} s ψ(s̄ (x − b) s / a) s̄`. -/
def cliffordSpinWaveletFamily (ψ : E → V) (a : ℝ) (b : E) (s : Spin) (x : E) : V :=
  cliffordWaveletFamily (cliffordSpinRotate s ψ) a b x

theorem cliffordSpinWaveletFamily_apply (ψ : E → V) (a : ℝ) (b : E) (s : Spin) (x : E) :
    cliffordSpinWaveletFamily ψ a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (ψ (a⁻¹ • (spinSandwich s).symm (x - b))) := by
  rw [cliffordSpinWaveletFamily, cliffordWaveletFamily, cliffordSpinRotate, map_smul]

/-- **Property 1** of [BS01, §4]: `ψ^{a,b,s}(x) = ψ^{a,0,s}(x − b)`. -/
theorem cliffordSpinWaveletFamily_sub (ψ : E → V) (a : ℝ) (b : E) (s : Spin) (x : E) :
    cliffordSpinWaveletFamily ψ a b s x = cliffordSpinWaveletFamily ψ a 0 s (x - b) := by
  rw [cliffordSpinWaveletFamily, cliffordSpinWaveletFamily, cliffordWaveletFamily, cliffordWaveletFamily, sub_zero]

/-- **The continuous wavelet transform** `T_ψ f(a, b, s) = ∫ (ψ^{a,b,s}(x))† f(x) dx`. -/
def cliffordSpinWaveletTransform (ψ f : E → V) (a : ℝ) (b : E) (s : Spin) : V :=
  cliffordWaveletTransform (cliffordSpinRotate s ψ) f a b

theorem cliffordSpinWaveletTransform_eq (ψ f : E → V) (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s = ∫ x, cliffordPairingC m (cliffordSpinWaveletFamily ψ a b s x) (f x) := rfl

/-! ## Fourier transforms -/

/-- **`ψ̂_s(ξ) = s ψ̂(s̄ ξ s) s̄`**, for any `ψ`. -/
theorem cliffordHat_cliffordSpinRotate (s : Spin) (ψ : E → V) (ξ : E) :
    cliffordHat (cliffordSpinRotate s ψ) ξ = cliffordSpinConj s (cliffordHat ψ ((spinSandwich s).symm ξ)) := by
  have hmp := (spinSandwich s).measurePreserving
  have h := MeasurePreserving.integral_comp' (f := (spinSandwich s).toHomeomorph.toMeasurableEquiv) hmp
    (fun y => Complex.exp (-(Complex.I * ⟪y, ξ⟫)) • cliffordSpinRotate s ψ y)
  simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph] at h
  rw [cliffordHat, ← h, cliffordHat, ← cliffordSpinConjEquiv_apply, ← (cliffordSpinConjEquiv s).integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [cliffordSpinRotate, LinearIsometryEquiv.symm_apply_apply, cliffordSpinConjEquiv_apply, map_smul]
  congr 3
  rw [← LinearIsometryEquiv.inner_map_map (spinSandwich s).symm, LinearIsometryEquiv.symm_apply_apply]

/-- **`𝓕ψ_s(ξ) = s 𝓕ψ(s̄ ξ s) s̄`** in mathlib's normalization. -/
theorem fourier_cliffordSpinRotateSchwartz (s : Spin) (ψ : 𝓢(E, V)) (ξ : E) :
    𝓕 (cliffordSpinRotateSchwartz s ψ) ξ = cliffordSpinConj s (𝓕 ψ ((spinSandwich s).symm ξ)) := by
  rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat, ← map_smul]
  exact cliffordHat_cliffordSpinRotate s ψ _

/-- **Properties 2–5** of [BS01, §4] (Property 3 and 4 as corrected): for `a > 0`,
`ψ̂^{a,b,s}(ξ) = e^{−i⟨ξ, b⟩} ψ̂^{a,0,s}(ξ)`, `ψ̂^{a,0,s}(ξ) = s ψ̂^{a,0,1}(s̄ξs) s̄`,
`ψ̂^{a,0,1}(s̄ξs) = a^{m/2} ψ̂(a s̄ξs)`, `ψ̂^{a,b,s}(ξ) = e^{−i⟨ξ, b⟩} a^{m/2} s ψ̂(a s̄ξs) s̄`. -/
theorem cliffordHat_cliffordSpinWaveletFamily (ψ : E → V) {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) (ξ : E) :
    cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ =
        Complex.exp (-(Complex.I * ⟪ξ, b⟫)) • cliffordHat (cliffordSpinWaveletFamily ψ a 0 s) ξ ∧
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 s) ξ =
        cliffordSpinConj s (cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm ξ)) ∧
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm ξ) =
        (a ^ ((m : ℝ) / 2)) • cliffordHat ψ (a • (spinSandwich s).symm ξ) ∧
      cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ =
        Complex.exp (-(Complex.I * ⟪ξ, b⟫)) • ((a ^ ((m : ℝ) / 2)) •
          cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ))) := by
  have hf : ∀ (t : Spin) (c : E), cliffordSpinWaveletFamily ψ a c t = cliffordWaveletFamily (cliffordSpinRotate t ψ) a c :=
    fun t c => rfl
  have h1 := cliffordHat_cliffordWaveletFamily (cliffordSpinRotate s ψ) ha b ξ
  have h0 := cliffordHat_cliffordWaveletFamily (cliffordSpinRotate s ψ) ha 0 ξ
  have hone := cliffordHat_cliffordWaveletFamily (cliffordSpinRotate 1 ψ) ha 0 ((spinSandwich s).symm ξ)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h0 hone
  rw [cliffordSpinRotate_one] at hone
  rw [real_inner_comm ξ b] at h1
  refine ⟨by rw [hf, hf]; exact h1.1, ?_, by rw [hf, cliffordSpinRotate_one]; exact hone.2, ?_⟩
  · rw [hf, hf, h0.2, cliffordSpinRotate_one, hone.2, cliffordHat_cliffordSpinRotate, map_smul,
      ContinuousLinearMap.map_smul_of_tower]
  · rw [hf, h1.2, cliffordHat_cliffordSpinRotate, map_smul, smul_comm]

/-- **The transform in terms of the Fourier transform**, [BS01, §4], p. 9: for Schwartz `ψ`, `f` and
`a > 0`, `F_ψ(a, b, s) = (2π)^{−m} ∫ (ψ̂^{a,b,s})† f̂
= (2π)^{−m} ∫ (a^{m/2} e^{−i⟨b, ξ⟩} s ψ̂(a s̄ξs) s̄)† f̂(ξ) dξ
= a^{m/2}/(2π)ᵐ (s ψ̂(a s̄ · s)† s̄ f̂)^(−b)`. -/
theorem cliffordSpinWaveletTransform_eq_cliffordHat (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ)
          (cliffordHat f ξ) ∧
      cliffordSpinWaveletTransform ψ f a b s =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m ((a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, ξ⟫)) •
          cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ)))) (cliffordHat f ξ) ∧
      cliffordSpinWaveletTransform ψ f a b s =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordHat (fun ξ =>
          cliffordCoordMul (cliffordSpinConj s (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
            (cliffordHat f ξ)) (-b) := by
  have h1 := cliffordWaveletTransform_eq_cliffordHat (cliffordSpinRotateSchwartz s ψ) f ha b
  have h3 := (cliffordWaveletTransform_eq_cliffordHat_dilate (cliffordSpinRotateSchwartz s ψ) f ha b).2
  have hr : (cliffordSpinRotateSchwartz s ψ : E → V) = cliffordSpinRotate s ψ := rfl
  rw [hr] at h1 h3
  refine ⟨h1, h1.trans ?_, h3.trans ?_⟩
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [show cliffordHat (cliffordWaveletFamily (cliffordSpinRotate s ψ) a b) ξ =
      cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ from rfl,
      (cliffordHat_cliffordSpinWaveletFamily ψ ha b s ξ).2.2.2, real_inner_comm, smul_comm]
  · congr 1
    congr 1
    funext ξ
    rw [cliffordHat_cliffordSpinRotate, map_smul, cliffordDagger_cliffordSpinConj]

/-! ## A wavelet not fixed by the rotations -/

/-- `e₁ e₂ ∈ Spin(m)` and `(e₁e₂) e₁ (e₁e₂)‾ = −e₁`, `m ≥ 2`. -/
theorem exists_spin_conj_generator_neg (hm : 2 ≤ m) :
    ∃ s : Spin, (s : EuclideanCliffordAlgebra m) * euclideanCliffordGenerator ⟨0, by omega⟩ *
      star (s : EuclideanCliffordAlgebra m) = -euclideanCliffordGenerator ⟨0, by omega⟩ := by
  set i : Fin m := ⟨0, by omega⟩
  set j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hu : ∀ k : Fin m, ∑ l, standardBasisVector k l ^ 2 = 1 := fun k => by
    simp [standardBasisVector, Pi.single_apply, ite_pow]
  refine ⟨⟨_, ι_mul_ι_mem_spinGroup (hu i) (hu j)⟩, ?_⟩
  change euclideanCliffordGenerator i * euclideanCliffordGenerator j * euclideanCliffordGenerator i *
    star (euclideanCliffordGenerator i * euclideanCliffordGenerator j) = -euclideanCliffordGenerator i
  have hij' := euclideanCliffordGenerator_anticommutator i j
  simp only [hij, ite_false] at hij'
  have hsq : ∀ k : Fin m, euclideanCliffordGenerator k * euclideanCliffordGenerator k = -1 := fun k => by
    rw [euclideanCliffordGenerator, ι_mul_ι_self, euclideanNormSq, hu k, neg_smul, one_smul]
  have hst : ∀ k : Fin m, star (euclideanCliffordGenerator k) = -euclideanCliffordGenerator k := fun k => by
    rw [← cliffordConj_eq_star]; exact cliffordConj_generator k
  have hanti : euclideanCliffordGenerator j * euclideanCliffordGenerator i =
      -(euclideanCliffordGenerator i * euclideanCliffordGenerator j) := eq_neg_of_add_eq_zero_right hij'
  rw [star_mul, hst, hst, neg_mul_neg]
  calc euclideanCliffordGenerator i * euclideanCliffordGenerator j * euclideanCliffordGenerator i *
        (euclideanCliffordGenerator j * euclideanCliffordGenerator i)
      = euclideanCliffordGenerator i * euclideanCliffordGenerator j * euclideanCliffordGenerator i *
        (-(euclideanCliffordGenerator i * euclideanCliffordGenerator j)) := by rw [hanti]
    _ = -(euclideanCliffordGenerator i * euclideanCliffordGenerator j *
        (euclideanCliffordGenerator i * euclideanCliffordGenerator i) * euclideanCliffordGenerator j) := by
        noncomm_ring
    _ = -(euclideanCliffordGenerator i * euclideanCliffordGenerator j * (-1) * euclideanCliffordGenerator j) := by
        rw [hsq]
    _ = euclideanCliffordGenerator i * (euclideanCliffordGenerator j * euclideanCliffordGenerator j) := by
        noncomm_ring
    _ = -euclideanCliffordGenerator i := by rw [hsq, mul_neg, mul_one]

/-- **A mother wavelet not fixed by the rotations**, `m ≥ 2`: for `ψ(x) = e^{−|x|²/2} e₁` and
`s = e₁e₂`, `s ψ̂(0) s̄ = −ψ̂(0) ≠ ψ̂(0)`. -/
theorem exists_cliffordSpinConj_cliffordHat_ne (hm : 2 ≤ m) :
    ∃ (ψ : 𝓢(E, V)) (s : Spin), cliffordSpinConj s (cliffordHat ψ 0) ≠ cliffordHat ψ 0 := by
  obtain ⟨s, hs⟩ := exists_spin_conj_generator_neg hm
  set e := euclideanCliffordGenerator (n := m) ⟨0, by omega⟩
  refine ⟨postcompCLM (𝕜 := ℝ) ((cliffordMulRightC e).restrictScalars ℝ) (cliffordHermiteWaveletC m 0), s, ?_⟩
  have hhat : cliffordHat (postcompCLM (𝕜 := ℝ) ((cliffordMulRightC e).restrictScalars ℝ)
      (cliffordHermiteWaveletC m 0)) 0 = cliffordMulRightC e (cliffordHat (cliffordHermiteWaveletC m 0) 0) := by
    simp only [cliffordHat, inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul]
    rw [← (cliffordMulRightC e).integral_comp_comm (SchwartzMap.integrable (cliffordHermiteWaveletC m 0))]
    rfl
  rw [hhat, cliffordHat_cliffordHermiteWaveletC (by omega), map_smul, map_smul, cliffordMulRightC_cliffordC,
    cliffordSpinConj_cliffordC]
  simp only [pow_zero, one_mul, mul_one]
  rw [hs]
  intro h
  have h2 := sub_eq_zero.2 h
  rw [← smul_sub, smul_eq_zero, ← map_sub] at h2
  rcases h2 with hc0 | h3
  · simp only [mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero,
      Complex.ofReal_exp, or_false] at hc0
    exact absurd hc0 (by positivity)
  · have he : e = 0 := by
      have h4 := cliffordC_injective (h3.trans (map_zero (cliffordC m)).symm)
      rw [sub_eq_zero, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h4
      exact h4.resolve_left two_ne_zero
    have hsq := euclideanCliffordGenerator_anticommutator (n := m) ⟨0, by omega⟩ ⟨0, by omega⟩
    simp only [ite_true] at hsq
    rw [show euclideanCliffordGenerator (n := m) ⟨0, by omega⟩ = e from rfl, he, mul_zero, add_zero] at hsq
    have h2 : (2 : EuclideanCliffordAlgebra m) = 0 := neg_eq_zero.1 hsq.symm
    apply euclideanClifford_one_ne_zero (n := m)
    have h6 : (2 : EuclideanCliffordAlgebra m) = (2 : ℝ) • 1 := by rw [two_smul, one_add_one_eq_two]
    rw [h6] at h2
    have h7 := congrArg (fun x => (2 : ℝ)⁻¹ • x) h2
    simp [smul_smul] at h7

/-! ## Properties 3 and 4 as printed -/

theorem cliffordHat_cliffordSpinWaveletFamily_one_zero (ψ : E → V) (s : Spin) :
    cliffordHat (cliffordSpinWaveletFamily ψ 1 0 1) ((spinSandwich s).symm 0) = cliffordHat ψ 0 := by
  rw [(cliffordHat_cliffordSpinWaveletFamily ψ one_pos 0 s 0).2.2.1, map_zero, smul_zero, Real.one_rpow, one_smul]

/-- **Property 3 as printed is false**, `m ≥ 2`: `ψ̂^{a,0,s}(ξ) = ψ̂^{a,0,1}(s̄ξs)` fails. -/
theorem not_forall_cliffordHat_cliffordSpinWaveletFamily_printed_3 (hm : 2 ≤ m) :
    ¬ ∀ (ψ : 𝓢(E, V)) (a : ℝ), 0 < a → ∀ (s : Spin) (ξ : E),
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 s) ξ =
        cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm ξ) := by
  intro h
  obtain ⟨ψ, s, hne⟩ := exists_cliffordSpinConj_cliffordHat_ne hm
  have h1 := h ψ 1 one_pos s 0
  rw [(cliffordHat_cliffordSpinWaveletFamily (ψ : E → V) one_pos 0 s 0).2.1,
    cliffordHat_cliffordSpinWaveletFamily_one_zero] at h1
  exact hne h1

/-- **Property 4 as printed is false**, `m ≥ 2`: `ψ̂^{a,0,1}(s̄ξs) = a^{m/2} s ψ̂(a s̄ξs) s̄` fails. -/
theorem not_forall_cliffordHat_cliffordSpinWaveletFamily_printed_4 (hm : 2 ≤ m) :
    ¬ ∀ (ψ : 𝓢(E, V)) (a : ℝ), 0 < a → ∀ (s : Spin) (ξ : E),
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm ξ) =
        (a ^ ((m : ℝ) / 2)) • cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ)) := by
  intro h
  obtain ⟨ψ, s, hne⟩ := exists_cliffordSpinConj_cliffordHat_ne hm
  have h1 := h ψ 1 one_pos s 0
  rw [cliffordHat_cliffordSpinWaveletFamily_one_zero, map_zero, smul_zero, Real.one_rpow, one_smul] at h1
  exact hne h1.symm

end CliffordAnalysis
