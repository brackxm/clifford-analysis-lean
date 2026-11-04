/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.OuterProduct
public import CliffordAnalysis.Harmonic.MonogenicSpace
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The radial conjugate of a harmonic function

For `u` real, smooth and harmonic on an open `Ω ⊂ ℝᵐ`, `m ≥ 2`, star-shaped with respect to `0`,
the bivector-valued function

`w(x) = x ∧ ∫₀¹ s^{m−2} ∇u(sx) ds`

is a conjugate of `u`: `u + w` is monogenic on `Ω` (`smoothMonogenicOnNhd_add_radialConjugate`).
This is the conjugate [BVA93, §4] uses to build the conjugate Poisson kernel of the unit ball.

## The argument

Write `h(x) = ∫₀¹ s^{m−2} g(sx) ds` (`radialConjugateField`) for a smooth vector field `g` with
`D g = 0` on `Ω`, here `g = ∇u`, `D g = D² u = −Δu = 0`.  Differentiating under the integral,
`∂ᵢ h(x) = ∫₀¹ s^{m−1} ∂ᵢ g(sx) ds` (`hasFDerivAt_radialConjugateField`), so `D h = 0` and
`E h(x) = ∫₀¹ s^{m−1} g'(sx) x ds`.  With `x ∧ h = ½(x h − h x)`, `D(x h) = −m h − 2 E h − x D h` and
`D(h x) = (D h) x + ∑ᵢ eᵢ h eᵢ = (m − 2) h` (`sum_ι_mul_ι_mul_ι`),

`D(x ∧ h) = −(m − 1) h − E h = −∫₀¹ d/ds [s^{m−1} g(sx)] ds = −g(x)`

(`smoothDirac_cliffordOuter_radialConjugateField`), and `D u = ∇u = g`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology unitInterval ClassicalAnalysis
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔞" => algebraMap ℝ (EuclideanCliffordAlgebra m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## Linear images and products -/

section LinearImage

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The coordinates of a linear image `T ∘ h` are `C^∞` where `h` is. -/
theorem contDiffOn_cliffordCoordinates_linearMap_comp (T : V →ₗ[ℝ] EuclideanCliffordAlgebra m)
    {h : EuclideanPoint m → V} {Ω : Set (EuclideanPoint m)} (hh : ContDiffOn ℝ ∞ h Ω) :
    CliffordSmoothOn (fun y => T (h y)) Ω :=
  (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ T)).contDiff.comp_contDiffOn hh

/-- The coordinates of a linear image `T ∘ h` are differentiable where `h` is. -/
theorem differentiableAt_cliffordCoordinates_linearMap_comp
    (T : V →ₗ[ℝ] EuclideanCliffordAlgebra m) {h : EuclideanPoint m → V} {x : EuclideanPoint m}
    (hh : DifferentiableAt ℝ h x) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => T (h y)) x :=
  (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ T)).differentiableAt.comp x hh

/-- **`∂ᵢ (T ∘ h) = T(∂ᵢ h)`** for a linear `T`. -/
theorem smoothPartial_linearMap_comp_apply (T : V →ₗ[ℝ] EuclideanCliffordAlgebra m)
    {h : EuclideanPoint m → V} {x : EuclideanPoint m} (hh : DifferentiableAt ℝ h x) (i : Fin m) :
    smoothPartial i (fun y => T (h y)) x = T (fderiv ℝ h x (standardBasisVector i)) := by
  set L := LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ T)
  apply (𝔈).injective
  have h1 := cliffordCoordinates_smoothPartial_apply i (fun y => T (h y)) x
    (differentiableAt_cliffordCoordinates_linearMap_comp T hh)
  rw [cliffordCoordinates_apply] at h1
  have hc : cliffordCoordinates (fun y => T (h y)) = L ∘ h := rfl
  rw [h1, hc, fderiv_comp x L.differentiableAt hh, L.fderiv]
  rfl

end LinearImage

/-- The coordinates of a product are differentiable where those of the factors are. -/
theorem differentiableAt_cliffordCoordinates_mul {u f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => u y * f y) x := by
  have hcoord : cliffordCoordinates (fun y => u y * f y) = fun y =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := m))
        (cliffordCoordinates u y)) (cliffordCoordinates f y) := by
    funext y
    simp only [cliffordCoordinates_apply, LinearMap.coe_toContinuousLinearMap',
      cliffordCoordinateMul_apply]
  rw [hcoord]
  exact ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := m))).differentiableAt.comp
    x hu).clm_apply hf

/-- The coordinates of a product are `C^∞` on `Ω` where those of the factors are. -/
theorem CliffordSmoothOn.mul {u f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hu : CliffordSmoothOn u Ω) (hf : CliffordSmoothOn f Ω) :
    CliffordSmoothOn (fun y => u y * f y) Ω := by
  have hcoord : cliffordCoordinates (fun y => u y * f y) = fun y =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := m))
        (cliffordCoordinates u y)) (cliffordCoordinates f y) := by
    funext y
    simp only [cliffordCoordinates_apply, LinearMap.coe_toContinuousLinearMap',
      cliffordCoordinateMul_apply]
  show ContDiffOn ℝ ∞ (cliffordCoordinates fun y => u y * f y) Ω
  rw [hcoord]
  exact ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := m))).contDiff.comp_contDiffOn
    hu).clm_apply hf

/-- **`∑ᵢ eᵢ v eᵢ = (m − 2) v`** for a vector `v`. -/
theorem sum_ι_mul_ι_mul_ι (v : EuclideanPoint m) :
    ∑ i, ιₘ (standardBasisVector i) * ιₘ v * ιₘ (standardBasisVector i) = ((m : ℝ) - 2) • ιₘ v := by
  have hv : ∑ i, v i • ιₘ (standardBasisVector i) = ιₘ v := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    funext k
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  have hterm : ∀ i, ιₘ (standardBasisVector i) * ιₘ v * ιₘ (standardBasisVector i) =
      ιₘ v - (2 * v i) • ιₘ (standardBasisVector i) := by
    intro i
    have h1 := ι_standardBasisVector_mul_ι_add v i
    have h2 : ιₘ (standardBasisVector i) * ιₘ (standardBasisVector i) = -1 :=
      euclideanCliffordGenerator_sq i
    rw [show ιₘ (standardBasisVector i) * ιₘ v =
      𝔞 (-2 * v i) - ιₘ v * ιₘ (standardBasisVector i) by rw [← h1]; abel, sub_mul, mul_assoc, h2,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    simp only [mul_neg, mul_one, neg_mul, neg_smul, sub_neg_eq_add]
    abel
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  simp only [mul_smul, ← Finset.smul_sum, hv]
  rw [← Nat.cast_smul_eq_nsmul ℝ, sub_smul]

/-- **The product rule with the position on the right**: `D(f x) = (D f) x + ∑ᵢ eᵢ f eᵢ`. -/
theorem smoothDirac_mul_ι_apply {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => f y * ιₘ y) x = smoothDirac f x * ιₘ x +
      ∑ i, ιₘ (standardBasisVector i) * f x * ιₘ (standardBasisVector i) := by
  simp only [smoothDirac, smul_eq_mul]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_mul_apply i hf (differentiableAt_cliffordCoordinates_linearMap ιₘ x),
    smoothPartial_linearMap, mul_add, mul_assoc, mul_assoc]

/-! ## The radial average of a vector field -/

/-- `∫₀¹ f = ∫_I f`. -/
theorem intervalIntegral_zero_one_eq_integral_unitInterval {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : ℝ → V) : ∫ s in (0 : ℝ)..1, f s = ∫ u : I, f u := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  rfl

/-- **The radial average** `h(x) = ∫₀¹ s^{m−2} g(sx) ds` of a vector field `g`. -/
def radialConjugateField (m : ℕ) (g : EuclideanPoint m → EuclideanPoint m) (x : EuclideanPoint m) :
    EuclideanPoint m :=
  ∫ s in (0 : ℝ)..1, s ^ (m - 2) • g (s • x)

variable {Ω : Set (EuclideanPoint m)} {g : EuclideanPoint m → EuclideanPoint m}

/-- On a set star-shaped with respect to `0`, `u ↦ uᵏ G(ux)` is continuous on `I` for `G`
continuous on the set. -/
theorem continuous_unitInterval_pow_smul_comp {W : Type*} [TopologicalSpace W] [AddCommGroup W]
    [Module ℝ W] [ContinuousSMul ℝ W] (hstar : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω)
    {G : EuclideanPoint m → W} (hG : ContinuousOn G Ω) (k : ℕ) {x : EuclideanPoint m}
    (hx : x ∈ Ω) : Continuous fun u : I => (u : ℝ) ^ k • G ((u : ℝ) • x) :=
  (continuous_subtype_val.pow k).smul (hG.comp_continuous (by fun_prop) fun u => hstar x hx u u.2)

/-- `h` is `C^∞` on `Ω`, differentiating under the integral. -/
theorem contDiffOn_radialConjugateField (hΩ : IsOpen Ω)
    (hstar : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (radialConjugateField m g) Ω := by
  rw [contDiffOn_pi]
  intro k
  have hW : IsOpen {q : EuclideanPoint m × ℝ | q.2 • q.1 ∈ Ω} := hΩ.preimage (by fun_prop)
  have hK : ContDiffOn ℝ ∞ (fun q : EuclideanPoint m × ℝ => q.2 ^ (m - 2) * g (q.2 • q.1) k)
      {q : EuclideanPoint m × ℝ | q.2 • q.1 ∈ Ω} :=
    (contDiff_snd.pow _).contDiffOn.mul ((ContinuousLinearMap.proj k :
      EuclideanPoint m →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hg.comp (by fun_prop : ContDiff ℝ ∞ fun q : EuclideanPoint m × ℝ => q.2 • q.1).contDiffOn
        fun q hq => hq))
  have h := contDiffOn_integral_of_contDiffOn (μ := (volume : Measure I)) hW hK
    (j := Subtype.val) continuous_subtype_val (c := fun _ => (1 : ℝ)) continuous_const hΩ
    (fun x hx u => hstar x hx u u.2)
  refine h.congr fun x hx => ?_
  rw [radialConjugateField, intervalIntegral_zero_one_eq_integral_unitInterval]
  have hint : Integrable fun u : I => (u : ℝ) ^ (m - 2) • g ((u : ℝ) • x) :=
    (continuous_unitInterval_pow_smul_comp hstar hg.continuousOn _ hx).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have := (ContinuousLinearMap.proj k : EuclideanPoint m →L[ℝ] ℝ).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at this
  rw [← this]
  simp

/-- **The derivative of `h` under the integral**: `h'(x) = ∫₀¹ s^{m−1} g'(sx) ds`, `m ≥ 2`. -/
theorem hasFDerivAt_radialConjugateField (hm : 2 ≤ m) (hΩ : IsOpen Ω)
    (hstar : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) :
    HasFDerivAt (radialConjugateField m g)
      (∫ u : I, (u : ℝ) ^ (m - 1) • fderiv ℝ g ((u : ℝ) • x)) x := by
  have hrep : radialConjugateField m g = fun x => ∫ u : I, (u : ℝ) ^ (m - 2) • g ((u : ℝ) • x) :=
    funext fun x => intervalIntegral_zero_one_eq_integral_unitInterval _
  have hdg : ContinuousOn (fderiv ℝ g) Ω := hg.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hd : ∀ z ∈ Ω, HasFDerivAt g (fderiv ℝ g z) z := fun z hz =>
    ((hg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  rw [hrep]
  refine hasFDerivAt_integral_of_continuousOn (μ := (volume : Measure I))
    (F' := fun x (u : I) => (u : ℝ) ^ (m - 1) • fderiv ℝ g ((u : ℝ) • x)) hΩ
    (fun x hx => continuous_unitInterval_pow_smul_comp hstar hg.continuousOn (m - 2) hx) ?_ ?_ hx
  · exact (continuous_subtype_val.comp continuous_snd |>.pow _).continuousOn.smul
      (hdg.comp (by fun_prop) fun q hq => hstar q.1 hq.1 q.2 q.2.2)
  · intro y hy u
    have h1 := ((hd _ (hstar y hy u u.2)).comp y ((hasFDerivAt_id y).const_smul (u : ℝ))).const_smul
      ((u : ℝ) ^ (m - 2))
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
    rw [show m - 1 = m - 2 + 1 by omega, pow_succ]

/-- `s ↦ s^{m−1} g(sx)` has derivative `(m − 1)s^{m−2} g(sx) + s^{m−1} g'(sx) x`. -/
theorem hasDerivAt_pow_smul_comp (hm : 2 ≤ m) {x : EuclideanPoint m} {s : ℝ}
    (hg : DifferentiableAt ℝ g (s • x)) :
    HasDerivAt (fun s : ℝ => s ^ (m - 1) • g (s • x))
      ((((m : ℝ) - 1) * s ^ (m - 2)) • g (s • x) + s ^ (m - 1) • fderiv ℝ g (s • x) x) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ (m - 1)) (((m : ℝ) - 1) * s ^ (m - 2)) s := by
    have := hasDerivAt_pow (m - 1) s
    rwa [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at this
  have h2 : HasDerivAt (fun s : ℝ => g (s • x)) (fderiv ℝ g (s • x) x) s := by
    have := hg.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const x)
    rw [one_smul] at this
    exact this
  convert h1.smul h2 using 1
  rw [add_comm]

/-- **`(m − 1) h(x) + h'(x) x = g(x)`**: the integrand is `d/ds [s^{m−1} g(sx)]`. -/
theorem radialConjugateField_add_fderiv (hm : 2 ≤ m) (hΩ : IsOpen Ω)
    (hstar : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) :
    ((m : ℝ) - 1) • radialConjugateField m g x +
      (∫ u : I, (u : ℝ) ^ (m - 1) • fderiv ℝ g ((u : ℝ) • x)) x = g x := by
  have hdg : ContinuousOn (fderiv ℝ g) Ω := hg.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ g (s • x) := fun s hs =>
    (hg.contDiffAt (hΩ.mem_nhds (hstar x hx s (by rwa [uIcc_of_le zero_le_one] at hs)))).differentiableAt
      (by simp)
  have hcI : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : EuclideanPoint m → W},
      ContinuousOn G Ω → ∀ k : ℕ, ContinuousOn (fun s : ℝ => s ^ k • G (s • x)) (uIcc 0 1) :=
    fun hG k => (continuousOn_id.pow k).smul (hG.comp (by fun_prop) fun s hs =>
      hstar x hx s (by rwa [uIcc_of_le zero_le_one] at hs))
  have hi1 : IntervalIntegrable (fun s : ℝ => s ^ (m - 2) • g (s • x)) volume 0 1 :=
    (hcI hg.continuousOn _).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s : ℝ => s ^ (m - 1) • fderiv ℝ g (s • x) x) volume 0 1 :=
    ((hcI (G := fun z => fderiv ℝ g z x) (hdg.clm_apply continuousOn_const) _)).intervalIntegrable
  have hint : Integrable fun u : I => (u : ℝ) ^ (m - 1) • fderiv ℝ g ((u : ℝ) • x) :=
    (continuous_unitInterval_pow_smul_comp hstar hdg _ hx).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [FunLike.coe_smul, Pi.smul_apply]
  rw [← intervalIntegral_zero_one_eq_integral_unitInterval
      (fun s => s ^ (m - 1) • fderiv ℝ g (s • x) x),
    radialConjugateField, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add (f := fun s => ((m : ℝ) - 1) • (s ^ (m - 2) • g (s • x)))
      (hi1.smul ((m : ℝ) - 1) :) hi2]
  have hfun : (fun s : ℝ => ((m : ℝ) - 1) • (s ^ (m - 2) • g (s • x)) +
      s ^ (m - 1) • fderiv ℝ g (s • x) x) =
      fun s => (((m : ℝ) - 1) * s ^ (m - 2)) • g (s • x) + s ^ (m - 1) • fderiv ℝ g (s • x) x :=
    funext fun s => by rw [mul_smul]
  have hii : IntervalIntegrable (fun s : ℝ => (((m : ℝ) - 1) * s ^ (m - 2)) • g (s • x) +
      s ^ (m - 1) • fderiv ℝ g (s • x) x) volume 0 1 := by
    rw [← hfun]; exact (hi1.smul ((m : ℝ) - 1)).add hi2
  rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_pow_smul_comp hm (hd s hs)) hii]
  simp [zero_pow (by omega : m - 1 ≠ 0)]

/-! ## The conjugate -/

/-- **`D(x ∧ h) = −g`** on `Ω`, `m ≥ 2`, for `g` smooth with `D g = 0` on `Ω`. -/
theorem smoothDirac_cliffordOuter_radialConjugateField (hm : 2 ≤ m) (hΩ : IsOpen Ω)
    (hstar : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hDg : ∀ z ∈ Ω, smoothDirac (fun y => ιₘ (g y)) z = 0) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    smoothDirac (fun y => cliffordOuter (ιₘ y) (ιₘ (radialConjugateField m g y))) x = -ιₘ (g x) := by
  set h := radialConjugateField m g
  set h' := ∫ u : I, (u : ℝ) ^ (m - 1) • fderiv ℝ g ((u : ℝ) • x)
  have hh : HasFDerivAt h h' x := hasFDerivAt_radialConjugateField hm hΩ hstar hg hx
  have hH : DifferentiableAt ℝ (cliffordCoordinates fun y => ιₘ (h y)) x :=
    differentiableAt_cliffordCoordinates_linearMap_comp ιₘ hh.differentiableAt
  have hX : DifferentiableAt ℝ (cliffordCoordinates fun y => ιₘ y) x :=
    differentiableAt_cliffordCoordinates_linearMap ιₘ x
  have hint : Integrable fun u : I => (u : ℝ) ^ (m - 1) • fderiv ℝ g ((u : ℝ) • x) :=
    (continuous_unitInterval_pow_smul_comp hstar (hg.continuousOn_fderiv_of_isOpen hΩ (by simp)) _
      hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- `D h = 0`: `D` is a linear function of the derivative
  let Φ : (EuclideanPoint m →L[ℝ] EuclideanPoint m) →ₗ[ℝ] EuclideanCliffordAlgebra m :=
    { toFun := fun L => ∑ i, ιₘ (standardBasisVector i) * ιₘ (L (standardBasisVector i))
      map_add' := fun L L' => by
        simp only [add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c L => by
        simp only [smul_apply, map_smul, mul_smul_comm, Finset.smul_sum,
          RingHom.id_apply] }
  have hΦ : ∀ (k : EuclideanPoint m → EuclideanPoint m) (z : EuclideanPoint m),
      DifferentiableAt ℝ k z → smoothDirac (fun y => ιₘ (k y)) z = Φ (fderiv ℝ k z) := by
    intro k z hk
    simp only [smoothDirac, smoothPartial_linearMap_comp_apply ιₘ hk, smul_eq_mul]
    rfl
  have hDh : smoothDirac (fun y => ιₘ (h y)) x = 0 := by
    rw [hΦ h x hh.differentiableAt, hh.fderiv]
    set L := LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ Φ)
    apply (𝔈).injective
    rw [map_zero]
    change L (∫ u : I, (u : ℝ) ^ (m - 1) • fderiv ℝ g ((u : ℝ) • x)) = 0
    rw [← L.integral_comp_comm hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
    have hu := hstar x hx u u.2
    have hdu : DifferentiableAt ℝ g ((u : ℝ) • x) :=
      (hg.contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp)
    simp only [map_smul, L, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      ← hΦ g _ hdu, hDg _ hu, map_zero, smul_zero, Pi.zero_apply]
  -- `E h = h' x`
  have hEh : smoothEuler (fun y => ιₘ (h y)) x = ιₘ (h' x) := by
    simp only [smoothEuler, smoothPartial_linearMap_comp_apply ιₘ hh.differentiableAt, hh.fderiv,
      ← map_smul, ← map_sum, ← map_sum]
    conv_rhs => rw [show x = ∑ i, x i • standardBasisVector i by
      funext k; simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]]
  -- the function is `½ (x h − h x)`
  have hfun : (fun y => cliffordOuter (ιₘ y) (ιₘ (h y))) =
      fun y => (2⁻¹ : ℝ) • (smoothPosition (fun y => ιₘ (h y)) y + -(ιₘ (h y) * ιₘ y)) := by
    funext y; rw [cliffordOuter_ι_ι, smoothPosition, sub_eq_add_neg]
  have hP : DifferentiableAt ℝ (cliffordCoordinates (smoothPosition fun y => ιₘ (h y))) x :=
    differentiableAt_cliffordCoordinates_mul hX hH
  have hR : DifferentiableAt ℝ (cliffordCoordinates fun y => ιₘ (h y) * ιₘ y) x :=
    differentiableAt_cliffordCoordinates_mul hH hX
  have hRn : DifferentiableAt ℝ (cliffordCoordinates fun y => -(ιₘ (h y) * ιₘ y)) x := by
    rw [show cliffordCoordinates (fun y => -(ιₘ (h y) * ιₘ y)) =
      -cliffordCoordinates (fun y => ιₘ (h y) * ιₘ y) by funext y; simp [cliffordCoordinates_apply]]
    exact hR.neg
  have hS : DifferentiableAt ℝ (cliffordCoordinates fun y =>
      smoothPosition (fun y => ιₘ (h y)) y + -(ιₘ (h y) * ιₘ y)) x := by
    rw [cliffordCoordinates_add]; exact hP.add hRn
  rw [hfun, smoothDirac_const_smul_apply hS, smoothDirac_add_apply hP hRn,
    smoothDirac_neg_apply hR, smoothDirac_mul_ι_apply hH, hDh, zero_mul, zero_add,
    sum_ι_mul_ι_mul_ι, eq_sub_of_add_eq (smoothDirac_smoothPosition_add hH), hDh, mul_zero, sub_zero,
    hEh]
  have hkey := radialConjugateField_add_fderiv hm hΩ hstar hg hx
  rw [← hkey, map_add, map_smul]
  module

/-- The gradient `∇u = (∂₁u, …, ∂ₘu)` of a real function. -/
def coordGradient (u : EuclideanPoint m → ℝ) (z : EuclideanPoint m) : EuclideanPoint m :=
  fun i => fderiv ℝ u z (standardBasisVector i)

/-- **`D u = ∇u`** for `u` real, differentiable at `z`. -/
theorem smoothDirac_algebraMap_comp {u : EuclideanPoint m → ℝ} {z : EuclideanPoint m}
    (hu : DifferentiableAt ℝ u z) :
    smoothDirac (fun y => 𝔞 (u y)) z = ιₘ (coordGradient u z) := by
  have h := fun i => smoothPartial_linearMap_comp_apply (Algebra.linearMap ℝ
    (EuclideanCliffordAlgebra m)) hu i
  simp only [Algebra.linearMap_apply] at h
  simp only [smoothDirac, h]
  conv_rhs => rw [show coordGradient u z = ∑ i, coordGradient u z i • standardBasisVector i by
    funext k; simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, coordGradient, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← Algebra.commutes, ← Algebra.smul_def]

/-- `∇u` is `C^∞` on an open set where `u` is. -/
theorem contDiffOn_coordGradient {u : EuclideanPoint m → ℝ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) : ContDiffOn ℝ ∞ (coordGradient u) Ω := by
  rw [contDiffOn_pi]
  intro i
  exact (hu.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

/-- **The radial conjugate**: for `u` real, smooth and harmonic on an open `Ω`, star-shaped with
respect to `0`, `m ≥ 2`, the function `u(x) + x ∧ ∫₀¹ s^{m−2} ∇u(sx) ds` is monogenic on `Ω`. -/
theorem smoothMonogenicOnNhd_add_radialConjugate (hm : 2 ≤ m) (hΩ : IsOpen Ω)
    (hstar : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω) {u : EuclideanPoint m → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hΔ : ∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (u y)) x = 0) :
    SmoothMonogenicOnNhd (fun x => 𝔞 (u x) +
      cliffordOuter (ιₘ x) (ιₘ (radialConjugateField m (coordGradient u) x))) Ω := by
  set g := coordGradient u
  have hg : ContDiffOn ℝ ∞ g Ω := contDiffOn_coordGradient hΩ hu
  have hU : CliffordSmoothOn (fun y => 𝔞 (u y)) Ω :=
    contDiffOn_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _) hu
  have hud : ∀ z ∈ Ω, DifferentiableAt ℝ u z := fun z hz =>
    (hu.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hDg : ∀ z ∈ Ω, smoothDirac (fun y => ιₘ (g y)) z = 0 := by
    intro z hz
    have hev : (fun y => ιₘ (g y)) =ᶠ[𝓝 z] smoothDirac (fun y => 𝔞 (u y)) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy
      exact (smoothDirac_algebraMap_comp (hud y hy)).symm
    rw [smoothDirac_congr_of_eventuallyEq hev,
      (hU.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hΩ hz, Pi.neg_apply, hΔ z hz,
      neg_zero]
  have hW : CliffordSmoothOn (fun y => cliffordOuter (ιₘ y) (ιₘ (radialConjugateField m g y))) Ω := by
    have hX : CliffordSmoothOn (fun y => ιₘ y) Ω :=
      contDiffOn_cliffordCoordinates_linearMap_comp ιₘ contDiffOn_id
    have hH : CliffordSmoothOn (fun y => ιₘ (radialConjugateField m g y)) Ω :=
      contDiffOn_cliffordCoordinates_linearMap_comp ιₘ
        (contDiffOn_radialConjugateField hΩ hstar hg)
    have hc : cliffordCoordinates (fun y => cliffordOuter (ιₘ y) (ιₘ (radialConjugateField m g y))) =
        fun y => (2⁻¹ : ℝ) • (cliffordCoordinates (fun y => ιₘ y * ιₘ (radialConjugateField m g y)) y -
          cliffordCoordinates (fun y => ιₘ (radialConjugateField m g y) * ιₘ y) y) := by
      funext y
      simp only [cliffordCoordinates_apply, cliffordOuter_ι_ι, map_smul, map_sub]
    show ContDiffOn ℝ ∞ (cliffordCoordinates _) Ω
    rw [hc]
    exact ((hX.mul hH).sub (hH.mul hX)).const_smul _
  rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ]
  refine ⟨?_, fun x hx => ?_⟩
  · exact hU.add hW
  · have hdU : DifferentiableAt ℝ (cliffordCoordinates fun y => 𝔞 (u y)) x :=
      (hU.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have hdW : DifferentiableAt ℝ (cliffordCoordinates fun y =>
        cliffordOuter (ιₘ y) (ιₘ (radialConjugateField m g y))) x :=
      (hW.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    rw [Pi.zero_apply, smoothDirac_add_apply hdU hdW, smoothDirac_algebraMap_comp (hud x hx),
      smoothDirac_cliffordOuter_radialConjugateField hm hΩ hstar hg hDg hx, add_neg_cancel]

end CliffordAnalysis
