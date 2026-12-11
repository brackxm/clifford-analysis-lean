/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SmoothConstants

/-!
# Bihomogeneous smooth functions

[BDeSS08b, §4.1]: `ℝ^{2n} = ℂⁿ`, `(x, y) ↦ x + iy`, with the complex dilations
`z ↦ ηz` (`cmulPt`, `η · (x, y) = (Re η x − Im η y, Im η x + Re η y)`). A function is
*homogeneous of degree `(k, l)`* when `g(ηz, η̄z†) = ηᵏ η̄ˡ g(z, z†)` for all `η ≠ 0`
(`IsBihomogeneous`, Definition 2), and then (Lemma 15, `IsBihomogeneous.hEuler`,
`IsBihomogeneous.hEulerDagger`) `E_z g = k g`, `E_{z†} g = l g`: from `E_z = ½(E − iJ)`,
`E_{z†} = ½(E + iJ)` (`DiracWeylSystem.hEuler_eq_euler_rotGen`) with the Euler operator `E`
the derivative along the real dilations, `E g = (k + l) g`, and `J = ∑ⱼ (xⱼ∂_{yⱼ} − yⱼ∂_{xⱼ})`
the derivative along the rotations `η = e^{iθ}` (`rotGen_apply`), `J g = i(k − l) g`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔼ℂ" => EuclideanSpace ℝ (Fin (n + n))

/-- `iξ`: `(x, y) ↦ (−y, x)` on `ℝ^{2n} = ℂⁿ`. -/
def jPtLinear : 𝔼ℂ →ₗ[ℝ] 𝔼ℂ where
  toFun ξ := WithLp.toLp 2
    (Fin.append (fun j => -ξ (Fin.natAdd n j)) (fun j => ξ (Fin.castAdd n j)))
  map_add' ξ ζ := by
    ext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
      simp [-Fin.natAdd_eq_addNat, add_comm]
  map_smul' c ξ := by
    ext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;> simp [-Fin.natAdd_eq_addNat]

/-- `iξ`. -/
def jPt (ξ : 𝔼ℂ) : 𝔼ℂ := jPtLinear ξ

@[simp]
theorem jPt_castAdd (ξ : 𝔼ℂ) (j : Fin n) : jPt ξ (Fin.castAdd n j) = -ξ (Fin.natAdd n j) := by
  simp [jPt, jPtLinear, -Fin.natAdd_eq_addNat]

@[simp]
theorem jPt_natAdd (ξ : 𝔼ℂ) (j : Fin n) : jPt ξ (Fin.natAdd n j) = ξ (Fin.castAdd n j) := by
  simp [jPt, jPtLinear, -Fin.natAdd_eq_addNat]

/-- **The complex dilation `ξ ↦ η ξ`** of `ℝ^{2n} = ℂⁿ`. -/
def cmulPt (η : ℂ) (ξ : 𝔼ℂ) : 𝔼ℂ := η.re • ξ + η.im • jPt ξ

/-- **Homogeneous of degree `(k, l)`** [BDeSS08b, Definition 2]: `g(ηz, η̄z†) = ηᵏ η̄ˡ g(z, z†)`
for all `η ≠ 0`. -/
def IsBihomogeneous (g : cliffordSmoothFun (n + n)) (k l : ℕ) : Prop :=
  ∀ η : ℂ, η ≠ 0 → ∀ ξ, g (cmulPt η ξ) = (η ^ k * starRingEnd ℂ η ^ l) • g ξ

/-- `J g(ξ) = g'(ξ)(iξ)`. -/
private theorem rotGen_apply (g : cliffordSmoothFun (n + n)) (ξ : 𝔼ℂ) :
    (𝒮).rotGen g ξ = fderiv ℝ g ξ (jPt ξ) := by
  conv_rhs => rw [← sum_coord_smul_unitVec (jPt ξ), map_sum, Fin.sum_univ_add]
  simp only [DiracWeylSystem.rotGen, LinearMap.sum_apply, cliffordSmoothFun.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [-Fin.natAdd_eq_addNat, mul_apply_eq_comp, Complex.coe_smul, sub_eq_add_neg, add_comm]

/-- Along the real dilations: `g'(ξ)ξ = (k + l) g(ξ)`. -/
theorem IsBihomogeneous.fderiv_self {g : cliffordSmoothFun (n + n)} {k l : ℕ}
    (h : IsBihomogeneous g k l) (ξ : 𝔼ℂ) :
    fderiv ℝ g ξ ξ = ((k + l : ℕ) : ℝ) • g ξ := by
  have h1 : HasDerivAt (fun t : ℝ => g (t • ξ)) (fderiv ℝ g ξ ξ) 1 := by
    have hin : HasDerivAt (fun t : ℝ => t • ξ) ξ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const ξ
    have hin' : HasDerivAt (fun t : ℝ => t • ξ) ξ 1 := hin
    have := (cliffordSmoothFun.hasFDerivAt g ((1 : ℝ) • ξ)).comp_hasDerivAt (x := (1 : ℝ)) hin'
    convert this using 2 <;> simp
  have h2 : HasDerivAt (fun t : ℝ => (t ^ (k + l)) • g ξ) (((k + l : ℕ) : ℝ) • g ξ) 1 := by
    simpa using (hasDerivAt_pow (k + l) (1 : ℝ)).smul_const (g ξ)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_ne_nhds (one_ne_zero (α := ℝ))] with t ht
  have := h (t : ℂ) (by exact_mod_cast ht) ξ
  simp only [cmulPt, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero,
    Complex.conj_ofReal] at this
  rw [this, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.coe_smul,
    pow_add]

/-- `(e^{iθ})ᵏ (e^{−iθ})ˡ = e^{i(k − l)θ}`. -/
private theorem exp_pow_mul_conj_pow (θ : ℝ) (k l : ℕ) :
    Complex.exp (θ * Complex.I) ^ k * starRingEnd ℂ (Complex.exp (θ * Complex.I)) ^ l =
      Complex.exp (((k : ℂ) - l) * (θ * Complex.I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Along the rotations: `g'(ξ)(iξ) = i(k − l) g(ξ)`. -/
private theorem IsBihomogeneous.fderiv_jPt {g : cliffordSmoothFun (n + n)} {k l : ℕ}
    (h : IsBihomogeneous g k l) (ξ : 𝔼ℂ) :
    fderiv ℝ g ξ (jPt ξ) = (((k : ℂ) - l) * Complex.I) • g ξ := by
  have hin : HasDerivAt (fun θ : ℝ => Real.cos θ • ξ + Real.sin θ • jPt ξ) (jPt ξ) 0 := by
    have := ((Real.hasDerivAt_cos 0).smul_const ξ).add ((Real.hasDerivAt_sin 0).smul_const (jPt ξ))
    convert this using 1
    simp
  have h1 : HasDerivAt (fun θ : ℝ => g (Real.cos θ • ξ + Real.sin θ • jPt ξ))
      (fderiv ℝ g ξ (jPt ξ)) 0 := by
    have := (cliffordSmoothFun.hasFDerivAt g (Real.cos 0 • ξ + Real.sin 0 • jPt ξ)).comp_hasDerivAt
      (x := (0 : ℝ)) hin
    convert this using 2 <;> simp
  have h2 : HasDerivAt (fun θ : ℝ => Complex.exp (((k : ℂ) - l) * (θ * Complex.I)) • g ξ)
      ((((k : ℂ) - l) * Complex.I) • g ξ) 0 := by
    have he : HasDerivAt (fun θ : ℝ => Complex.exp (((k : ℂ) - l) * (θ * Complex.I)))
        (((k : ℂ) - l) * Complex.I) 0 := by
      have hl : HasDerivAt (fun θ : ℝ => ((k : ℂ) - l) * ((θ : ℂ) * Complex.I))
          (((k : ℂ) - l) * Complex.I) 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_mul
          ((k : ℂ) - l)
      simpa using hl.cexp
    exact he.smul_const (g ξ)
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_))
  have := h (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _) ξ
  simp only [cmulPt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    exp_pow_mul_conj_pow] at this
  exact this

/-- **[BDeSS08b, Lemma 15]**: a function homogeneous of degree `(k, l)` has `E_z g = k g`. -/
theorem IsBihomogeneous.hEuler {g : cliffordSmoothFun (n + n)} {k l : ℕ}
    (h : IsBihomogeneous g k l) : (𝒮).hEuler g = (k : ℂ) • g := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  rw [hEuler_eq_euler_rotGen, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    cliffordSmoothFun.smul_apply, cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply,
    smoothDiracWeylC_euler_apply, rotGen_apply, h.fderiv_self, h.fderiv_jPt,
    cliffordSmoothFun.smul_apply, ← Complex.coe_smul, smul_smul, ← sub_smul, smul_smul]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **[BDeSS08b, Lemma 15]**: a function homogeneous of degree `(k, l)` has `E_{z†} g = l g`. -/
theorem IsBihomogeneous.hEulerDagger {g : cliffordSmoothFun (n + n)} {k l : ℕ}
    (h : IsBihomogeneous g k l) : (𝒮).hEulerDagger g = (l : ℂ) • g := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  rw [hEulerDagger_eq_euler_rotGen, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, cliffordSmoothFun.smul_apply, cliffordSmoothFun.add_apply,
    cliffordSmoothFun.smul_apply, smoothDiracWeylC_euler_apply, rotGen_apply, h.fderiv_self,
    h.fderiv_jPt, cliffordSmoothFun.smul_apply, ← Complex.coe_smul, smul_smul, ← add_smul,
    smul_smul]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **[BDeSS08b, Definition 3]**: a homogeneous function of degree `(k, l)` with
`∂_z P = 0 = ∂_z† P` is an `h`-spherical monogenic of degree `(k, l)`. -/
theorem IsBihomogeneous.isHSphericalMonogenic {P : cliffordSmoothFun (n + n)} {k l : ℕ}
    (h : IsBihomogeneous P k l) (h₁ : (𝒮).hDirac P = 0) (h₂ : (𝒮).hDiracDagger P = 0) :
    (𝒮).IsHSphericalMonogenic P k l :=
  ⟨h.hEuler, h.hEulerDagger, h₁, h₂⟩

/-! ## Holomorphic examples -/

/-- `ξ ↦ zⱼ(ξ) = ξⱼ + i ξ_{n+j}`, a real-linear map. -/
def zAtCLM (j : Fin n) : 𝔼ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (Fin.castAdd n j)) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (Fin.natAdd n j))

theorem zAtCLM_apply (j : Fin n) (ξ : 𝔼ℂ) : zAtCLM j ξ = zAt ξ j := by
  simp [zAtCLM, zAt]

theorem zAtCLM_unitVec_castAdd (j k : Fin n) :
    zAtCLM j (unitVec (Fin.castAdd n k)) = if j = k then 1 else 0 := by
  rw [zAtCLM_apply, zAt]
  by_cases h : j = k <;>
    simp [h, PiLp.single_apply, -Fin.natAdd_eq_addNat, CliffordGens.natAdd_ne_castAdd]

theorem zAtCLM_unitVec_natAdd (j k : Fin n) :
    zAtCLM j (unitVec (Fin.natAdd n k)) = if j = k then Complex.I else 0 := by
  rw [zAtCLM_apply, zAt]
  by_cases h : j = k <;>
    simp [h, PiLp.single_apply, -Fin.natAdd_eq_addNat, CliffordGens.castAdd_ne_natAdd]

/-- `ξ ↦ F(zⱼ) v`, or `ξ ↦ F(z̄ⱼ) v` (`conj = true`), for an entire `F`. -/
def holoFun (F : ℂ → ℂ) (hF : Differentiable ℂ F) (b : Bool) (j : Fin n)
    (v : CliffordCoordVec (n + n)) : cliffordSmoothFun (n + n) :=
  ⟨fun ξ => F (if b then starRingEnd ℂ (zAtCLM j ξ) else zAtCLM j ξ) • v, by
    have hF' : ContDiff ℝ ⊤ F := (hF.contDiff (n := ⊤)).restrict_scalars ℝ
    have hc : ContDiff ℝ ⊤
        (fun ξ : 𝔼ℂ => F (if b then starRingEnd ℂ (zAtCLM j ξ) else zAtCLM j ξ)) := by
      cases b
      · exact (hF'.of_le le_top).comp (zAtCLM j).contDiff
      · exact (hF'.of_le le_top).comp (Complex.conjCLE.contDiff.comp (zAtCLM j).contDiff)
    exact mem_cliffordSmoothFun.2 ((hc.smul contDiff_const).of_le le_top)⟩

private theorem holoFun_apply (F : ℂ → ℂ) (hF : Differentiable ℂ F) (b : Bool) (j : Fin n)
    (v : CliffordCoordVec (n + n)) (ξ : 𝔼ℂ) :
    holoFun F hF b j v ξ = F (if b then starRingEnd ℂ (zAtCLM j ξ) else zAtCLM j ξ) • v := rfl

private theorem holoFun_D_apply (F : ℂ → ℂ) (hF : Differentiable ℂ F) (b : Bool) (j : Fin n)
    (v : CliffordCoordVec (n + n)) (ξ : 𝔼ℂ) (a : Fin (n + n)) :
    (𝒮).D a (holoFun F hF b j v) ξ =
      (deriv F (if b then starRingEnd ℂ (zAtCLM j ξ) else zAtCLM j ξ) *
        (if b then starRingEnd ℂ (zAtCLM j (unitVec a)) else zAtCLM j (unitVec a))) • v := by
  rw [smoothDiracWeylC_D_apply]
  change fderiv ℝ (fun ξ => F (if b then starRingEnd ℂ (zAtCLM j ξ) else zAtCLM j ξ) • v) ξ
    (unitVec a) = _
  cases b
  · have hc := ((hF (zAtCLM j ξ)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp ξ
      (zAtCLM j).hasFDerivAt
    simp only [Bool.false_eq_true, ite_false]
    rw [show (fun ξ => F (zAtCLM j ξ) • v) = fun y => (F ∘ zAtCLM j) y • v from rfl,
      (hc.smul_const v).fderiv]
    simp [mul_comm]
  · have hc := ((hF (starRingEnd ℂ (zAtCLM j ξ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp ξ
      (Complex.conjCLE.toContinuousLinearMap.comp (zAtCLM j)).hasFDerivAt
    simp only [ite_true]
    rw [show (fun ξ => F (starRingEnd ℂ (zAtCLM j ξ)) • v) =
      fun y => (F ∘ (Complex.conjCLE.toContinuousLinearMap.comp (zAtCLM j))) y • v from rfl,
      (hc.smul_const v).fderiv]
    simp [mul_comm]

/-- The coefficient of `v` in `∂_{zₖ} F(zⱼ) v` and `∂_{z̄ₖ} F(zⱼ) v` (`F(z̄ⱼ)` when `b`). -/
private theorem holoFun_dz_dzc_apply (F : ℂ → ℂ) (hF : Differentiable ℂ F) (b : Bool) (j k : Fin n)
    (v : CliffordCoordVec (n + n)) (ξ : 𝔼ℂ) :
    (𝒮).dz k (holoFun F hF b j v) ξ =
      ((1 / 2 : ℂ) * deriv F (if b then starRingEnd ℂ (zAtCLM j ξ) else zAtCLM j ξ) *
        (if j = k then (if b then 0 else 2) else 0)) • v ∧
    (𝒮).dzc k (holoFun F hF b j v) ξ =
      ((1 / 2 : ℂ) * deriv F (if b then starRingEnd ℂ (zAtCLM j ξ) else zAtCLM j ξ) *
        (if j = k then (if b then 2 else 0) else 0)) • v := by
  simp only [DiracWeylSystem.dz, DiracWeylSystem.dzc, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, cliffordSmoothFun.smul_apply, cliffordSmoothFun.sub_apply,
    cliffordSmoothFun.add_apply, holoFun_D_apply, zAtCLM_unitVec_castAdd, zAtCLM_unitVec_natAdd,
    smul_smul, ← sub_smul, ← add_smul]
  constructor <;> congr 1 <;> by_cases h : j = k <;> cases b <;>
    simp [h, Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **[BDeSS08b, Example 1]**: for an entire `F`, `gⱼ = 𝔣ⱼ† F(zⱼ)` is `h`-monogenic. -/
theorem holoFun_wittDagger_hMonogenic (F : ℂ → ℂ) (hF : Differentiable ℂ F) (j : Fin n) :
    (𝒮).hDirac (holoFun F hF false j (coordOf ((complexEucGens (n + n)).wittDagger j))) = 0 ∧
      (𝒮).hDiracDagger (holoFun F hF false j (coordOf ((complexEucGens (n + n)).wittDagger j))) =
        0 := by
  constructor <;> refine cliffordSmoothFun.ext fun ξ => ?_ <;>
    simp only [DiracWeylSystem.hDirac, DiracWeylSystem.hDiracDagger, LinearMap.sum_apply,
      mul_apply_eq_comp, cliffordSmoothFun.sum_apply, ← smoothCliffordOpCC_wittDagger,
      ← smoothCliffordOpCC_witt, smoothCliffordOpCC_apply, (holoFun_dz_dzc_apply _ _ _ _ _ _ _).1,
      (holoFun_dz_dzc_apply _ _ _ _ _ _ _).2, map_smul, cliffordMulCC_coordOf,
      cliffordSmoothFun.zero_apply] <;>
    refine Finset.sum_eq_zero fun k _ => ?_ <;> by_cases h : j = k <;>
    simp [h, CliffordGens.wittDagger_mul_self, coordOf_zero]

/-- **[BDeSS08b, Example 1]**: for an entire `F`, `g̃ⱼ = 𝔣ⱼ F(z̄ⱼ)` is `h`-monogenic. -/
theorem holoFun_witt_hMonogenic (F : ℂ → ℂ) (hF : Differentiable ℂ F) (j : Fin n) :
    (𝒮).hDirac (holoFun F hF true j (coordOf ((complexEucGens (n + n)).witt j))) = 0 ∧
      (𝒮).hDiracDagger (holoFun F hF true j (coordOf ((complexEucGens (n + n)).witt j))) = 0 := by
  constructor <;> refine cliffordSmoothFun.ext fun ξ => ?_ <;>
    simp only [DiracWeylSystem.hDirac, DiracWeylSystem.hDiracDagger, LinearMap.sum_apply,
      mul_apply_eq_comp, cliffordSmoothFun.sum_apply, ← smoothCliffordOpCC_wittDagger,
      ← smoothCliffordOpCC_witt, smoothCliffordOpCC_apply, (holoFun_dz_dzc_apply _ _ _ _ _ _ _).1,
      (holoFun_dz_dzc_apply _ _ _ _ _ _ _).2, map_smul, cliffordMulCC_coordOf,
      cliffordSmoothFun.zero_apply] <;>
    refine Finset.sum_eq_zero fun k _ => ?_ <;> by_cases h : j = k <;>
    simp [h, CliffordGens.witt_mul_self, coordOf_zero]

end CliffordAnalysis
