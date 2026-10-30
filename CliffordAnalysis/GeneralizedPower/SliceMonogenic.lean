/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.GeneralizedCKCauchyPlaneWave
public import CliffordAnalysis.CKSmooth.PlaneWave
public import CliffordAnalysis.Spherical.RadialPowerResidues
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Slice monogenic functions

[DDG23, §2.1, pp. 4–6]. A function `f` of `x₀ + x ∈ ℝ^{n+1}` is **slice monogenic** if on every
slice `ℂ_ω = {u + vω}`, `ω` a unit vector, `(∂ᵤ + ω ∂ᵥ) f(u + vω) = 0` (`IsSliceMonogenicOn`,
Definition 2.1). The domains are the axially symmetric slice domains
`Ω_D = {x₀ + x : x₀ + i|x| ∈ D}` over a connected open `D ⊆ ℂ` symmetric under conjugation and
meeting `ℝ` (`axialSliceDomain`, Definition 2.2 in its second form).

* `eqOn_zero_of_isCauchyRiemannAt` — **the identity theorem** for maps `ℂ → E` with
  `∂ᵤ g + J ∂ᵥ g = 0`, `J² = −1`, vanishing on `D ∩ ℝ`: each functional `λ(g) − iλ(Jg)` is
  holomorphic.
* `eq_sliceEven_add_sliceOdd`, `sliceEven_eq_and_sliceOdd_eq`, `fderiv_sliceEven_eq` — **the
  representation formula** (Theorem 2.4): `f(u + vω) = α(u, v) + ω β(u, v)` with
  `α = ½ (f(u + vω₀) + f(u − vω₀))` even, `β = ½ ω₀ (f(u − vω₀) − f(u + vω₀))` odd in `v`, both
  independent of `ω₀`, and `∂ᵤα = ∂ᵥβ`, `∂ᵥα = −∂ᵤβ`; `α`, `β` are real analytic
  (`analyticOnNhd_sliceEven_and_sliceOdd`).
* `sliceExtension`, `isSliceMonogenicOn_sliceExtension_mul`, `sliceExtension_ofReal` — **the slice
  extension** `S_C[F](x₀ + x) = α(x₀, |x|) + (x/|x|) β(x₀, |x|)` of an intrinsic holomorphic
  `F = α + iβ` (Definition 2.5, `F(z̄) = conj F(z)`): `S_C[F] c` is slice monogenic and restricts to
  `F` on the axis.
* `eqOn_of_isSliceMonogenicOn`, `eq_sum_sliceExtension_sliceComponent`,
  `differentiableOn_sliceComponent` — **the slice extension theorem** (Theorem 2.6),
  `SM(Ω_D) ≅ H(D) ⊗ Cl_{0,n}`: a slice monogenic function is determined by its values on the axis,
  and is `∑_A S_C[F_A] e_A` with `F_A = α_A + iβ_A` intrinsic holomorphic on `D`.
* `sliceExtension_eq_sliceSeries` — **`S = S_C ∘ C`** ((2.5)–(2.6)): on `|x₀ − t₀| + |x| < R` the
  slice extension of `F` is the series `∑ₖ (x − t₀)ᵏ cₖ` of the Taylor coefficients of `F|_ℝ`
  (`sliceSeries`).

The source cites the representation formula from its [6]; here it is proved by the identity
theorem on each slice, applied to `f(u + vω) − α − ωβ`. Values are read in the coordinates
`EuclideanCliffordCoordinates n`; the source's `Cl_{0,n}` is real, as here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set

namespace CliffordAnalysis

/-! ## Cauchy–Riemann maps into a space with a complex structure -/

section CauchyRiemann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `g : ℂ → E` satisfies the Cauchy–Riemann system `∂ᵤ g + J ∂ᵥ g = 0` at `z = u + iv`. -/
def IsCauchyRiemannAt (J : E →L[ℝ] E) (g : ℂ → E) (z : ℂ) : Prop :=
  DifferentiableAt ℝ g z ∧ fderiv ℝ g z 1 + J (fderiv ℝ g z I) = 0

variable {J : E →L[ℝ] E} {g h : ℂ → E} {z : ℂ}

theorem IsCauchyRiemannAt.fderiv_I (hJ : ∀ e, J (J e) = -e) (hg : IsCauchyRiemannAt J g z) :
    fderiv ℝ g z I = J (fderiv ℝ g z 1) := by
  have h := congrArg J hg.2
  rw [map_add, hJ, map_zero] at h
  exact (add_neg_eq_zero.1 h).symm

theorem IsCauchyRiemannAt.add (hg : IsCauchyRiemannAt J g z) (hh : IsCauchyRiemannAt J h z) :
    IsCauchyRiemannAt J (g + h) z := by
  refine ⟨hg.1.add hh.1, ?_⟩
  rw [fderiv_add hg.1 hh.1]
  simp only [add_apply, map_add]
  rw [add_add_add_comm, hg.2, hh.2, add_zero]

theorem IsCauchyRiemannAt.neg (hg : IsCauchyRiemannAt J g z) : IsCauchyRiemannAt J (-g) z := by
  refine ⟨hg.1.neg, ?_⟩
  rw [fderiv_neg]
  simp only [neg_apply, map_neg]
  rw [← neg_add, hg.2, neg_zero]

theorem IsCauchyRiemannAt.sub (hg : IsCauchyRiemannAt J g z) (hh : IsCauchyRiemannAt J h z) :
    IsCauchyRiemannAt J (g - h) z := by
  rw [sub_eq_add_neg]
  exact hg.add hh.neg

theorem IsCauchyRiemannAt.congr_of_eventuallyEq (hg : IsCauchyRiemannAt J g z) (hgh : g =ᶠ[𝓝 z] h) :
    IsCauchyRiemannAt J h z := by
  refine ⟨hg.1.congr_of_eventuallyEq hgh.symm, ?_⟩
  rw [← hgh.fderiv_eq]
  exact hg.2

/-- A real linear map commuting with `J` keeps the Cauchy–Riemann system. -/
theorem IsCauchyRiemannAt.comp_clm {L : E →L[ℝ] E} (hL : ∀ e, L (J e) = J (L e))
    (hg : IsCauchyRiemannAt J g z) : IsCauchyRiemannAt J (fun w => L (g w)) z := by
  refine ⟨L.differentiableAt.comp z hg.1, ?_⟩
  rw [fderiv_fun_comp z L.differentiableAt hg.1, L.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hL, ← map_add, hg.2, map_zero]

/-- The functional `λ(e) − i λ(J e)` turns a Cauchy–Riemann map into a holomorphic function. -/
def crFunctional (J : E →L[ℝ] E) (l : StrongDual ℝ E) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp l - (Complex.ofRealCLM.smulRight I).comp (l.comp J)

theorem crFunctional_apply (l : StrongDual ℝ E) (e : E) :
    crFunctional J l e = (l e : ℂ) - (l (J e) : ℂ) * I := by
  simp [crFunctional]

theorem re_crFunctional (l : StrongDual ℝ E) (e : E) : (crFunctional J l e).re = l e := by
  simp [crFunctional_apply]

theorem differentiableAt_crFunctional (hJ : ∀ e, J (J e) = -e) (l : StrongDual ℝ E)
    (hg : IsCauchyRiemannAt J g z) :
    DifferentiableAt ℂ (fun w => crFunctional J l (g w)) z := by
  set c := crFunctional J l (fderiv ℝ g z 1)
  have hd : HasFDerivAt (fun w => crFunctional J l (g w))
      ((crFunctional J l).comp (fderiv ℝ g z)) z :=
    (crFunctional J l).hasFDerivAt.comp z hg.1.hasFDerivAt
  refine (hasFDerivAt_of_restrictScalars ℝ hd ?_).differentiableAt
    (f' := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c)
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
  have hI := hg.fderiv_I hJ
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, ContinuousLinearMap.comp_apply]
  conv_rhs => rw [hw]
  have hlin : fderiv ℝ g z ((w.re : ℂ) + (w.im : ℂ) * I) =
      w.re • fderiv ℝ g z 1 + w.im • fderiv ℝ g z I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  rw [hlin, map_add, map_smul, map_smul, hI, crFunctional_apply, crFunctional_apply, hJ, map_neg]
  conv_lhs => rw [hw]
  simp only [c, crFunctional_apply, Complex.real_smul, Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **The identity theorem for Cauchy–Riemann maps**: a map `ℂ → E` satisfying
`∂ᵤ g + J ∂ᵥ g = 0`, `J² = −1`, on a connected open set `U` and vanishing on `U ∩ ℝ`, which is
nonempty, vanishes on `U`. -/
theorem eqOn_zero_of_isCauchyRiemannAt (hJ : ∀ e, J (J e) = -e) {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U)
    (hg : ∀ z ∈ U, IsCauchyRiemannAt J g z) (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → g x = 0) :
    EqOn g 0 U := by
  intro z hz
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_
  have han : AnalyticOnNhd ℂ (fun w => crFunctional J l (g w)) U :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      (differentiableAt_crFunctional hJ l (hg w hw)).differentiableWithinAt) hU
  have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ : ℂ), crFunctional J l (g w) = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.tendsto x₀ |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht => by
          simpa using (Complex.ofReal_injective.ne ht))
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, crFunctional J l (g (t : ℂ)) = 0 := by
      have hU' : ∀ᶠ t : ℝ in 𝓝 x₀, (t : ℂ) ∈ U :=
        Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀)
      filter_upwards [nhdsWithin_le_nhds hU'] with t ht
      rw [h0 t ht, map_zero]
    exact ht.frequently hev.frequently
  have h := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hc hx₀ hfreq hz
  have := congrArg Complex.re h
  rwa [re_crFunctional, Pi.zero_apply, Complex.zero_re] at this

/-! ### The representation formula, abstractly -/

/-- The even part `α(z) = ½ (g(z) + g(z̄))`. -/
def crEven (g : ℂ → E) (w : ℂ) : E := (1 / 2 : ℝ) • (g w + g (conj w))

/-- The odd part `β(z) = ½ J (g(z̄) − g(z))`, so that `g = α + J β`. -/
def crOdd (J : E →L[ℝ] E) (g : ℂ → E) (w : ℂ) : E := (1 / 2 : ℝ) • J (g (conj w) - g w)

theorem crEven_conj (g : ℂ → E) (w : ℂ) : crEven g (conj w) = crEven g w := by
  rw [crEven, crEven, Complex.conj_conj, add_comm]

theorem crOdd_conj (g : ℂ → E) (w : ℂ) : crOdd J g (conj w) = -crOdd J g w := by
  rw [crOdd, crOdd, Complex.conj_conj, ← smul_neg, ← map_neg, neg_sub]

theorem crEven_ofReal (g : ℂ → E) (x : ℝ) : crEven g x = g x := by
  rw [crEven, Complex.conj_ofReal, ← two_smul ℝ, smul_smul]
  norm_num

theorem crOdd_ofReal (g : ℂ → E) (x : ℝ) : crOdd J g x = 0 := by
  rw [crOdd, Complex.conj_ofReal, sub_self, map_zero, smul_zero]

theorem hasFDerivAt_comp_conj {G : ℂ →L[ℝ] E} (hG : HasFDerivAt g G (conj z)) :
    HasFDerivAt (fun w => g (conj w)) (G.comp Complex.conjCLE.toContinuousLinearMap) z := by
  have h : HasFDerivAt (fun w : ℂ => conj w) Complex.conjCLE.toContinuousLinearMap z :=
    Complex.conjCLE.hasFDerivAt
  exact hG.comp z h

theorem hasFDerivAt_crEven {G₀ G₁ : ℂ →L[ℝ] E} (h₀ : HasFDerivAt g G₀ z)
    (h₁ : HasFDerivAt g G₁ (conj z)) :
    HasFDerivAt (crEven g) ((1 / 2 : ℝ) • (G₀ + G₁.comp Complex.conjCLE.toContinuousLinearMap)) z :=
  (h₀.add (hasFDerivAt_comp_conj h₁)).const_smul (1 / 2 : ℝ)

theorem hasFDerivAt_crOdd {G₀ G₁ : ℂ →L[ℝ] E} (h₀ : HasFDerivAt g G₀ z)
    (h₁ : HasFDerivAt g G₁ (conj z)) :
    HasFDerivAt (crOdd J g)
      ((1 / 2 : ℝ) • J.comp (G₁.comp Complex.conjCLE.toContinuousLinearMap - G₀)) z :=
  (J.hasFDerivAt.comp z ((hasFDerivAt_comp_conj h₁).sub h₀)).const_smul (1 / 2 : ℝ)

/-- **The Cauchy–Riemann system of `α`, `β`**: `∂ᵤ α = ∂ᵥ β` and `∂ᵥ α = −∂ᵤ β`. -/
theorem fderiv_crEven_eq (hJ : ∀ e, J (J e) = -e) (h₀ : IsCauchyRiemannAt J g z)
    (h₁ : IsCauchyRiemannAt J g (conj z)) :
    fderiv ℝ (crEven g) z 1 = fderiv ℝ (crOdd J g) z I ∧
      fderiv ℝ (crEven g) z I = -fderiv ℝ (crOdd J g) z 1 := by
  rw [(hasFDerivAt_crEven h₀.1.hasFDerivAt h₁.1.hasFDerivAt).fderiv,
    (hasFDerivAt_crOdd (J := J) h₀.1.hasFDerivAt h₁.1.hasFDerivAt).fderiv]
  have hI₀ := h₀.fderiv_I hJ
  have hI₁ := h₁.fderiv_I hJ
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I, map_neg,
    hI₀, hI₁, map_sub, hJ]
  constructor <;> module

/-- `α + J′ β` satisfies the Cauchy–Riemann system for `J′`, for any `J′` with `J′² = −1`. -/
theorem isCauchyRiemannAt_crEven_add (hJ : ∀ e, J (J e) = -e) {J' : E →L[ℝ] E}
    (hJ' : ∀ e, J' (J' e) = -e) (h₀ : IsCauchyRiemannAt J g z)
    (h₁ : IsCauchyRiemannAt J g (conj z)) :
    IsCauchyRiemannAt J' (fun w => crEven g w + J' (crOdd J g w)) z := by
  have hE := hasFDerivAt_crEven h₀.1.hasFDerivAt h₁.1.hasFDerivAt
  have hO := hasFDerivAt_crOdd (J := J) h₀.1.hasFDerivAt h₁.1.hasFDerivAt
  have hk : HasFDerivAt (fun w => crEven g w + J' (crOdd J g w)) _ z :=
    hE.add (J'.hasFDerivAt.comp z hO)
  refine ⟨hk.differentiableAt, ?_⟩
  rw [hk.fderiv]
  have hI₀ := h₀.fderiv_I hJ
  have hI₁ := h₁.fderiv_I hJ
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I, map_neg,
    hI₀, hI₁, map_sub, map_add, map_smul, hJ, hJ']
  module

/-- **The representation formula, abstractly**: on a connected open `D` symmetric under
conjugation and meeting `ℝ`, if `g` satisfies the Cauchy–Riemann system for `J` and `g′` that for
`J′`, and they agree on `D ∩ ℝ`, then `g′ = α + J′ β` on `D`, with `α`, `β` the even and odd parts
of `g`. -/
theorem eqOn_crEven_add_crOdd (hJ : ∀ e, J (J e) = -e) {J' : E →L[ℝ] E}
    (hJ' : ∀ e, J' (J' e) = -e) {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D) {g' : ℂ → E}
    (hg : ∀ z ∈ D, IsCauchyRiemannAt J g z) (hg' : ∀ z ∈ D, IsCauchyRiemannAt J' g' z)
    (heq : ∀ x : ℝ, (x : ℂ) ∈ D → g' x = g x) :
    EqOn g' (fun w => crEven g w + J' (crOdd J g w)) D := by
  have h := eqOn_zero_of_isCauchyRiemannAt hJ' hD hc hx₀
    (g := g' - fun w => crEven g w + J' (crOdd J g w))
    (fun z hz => (hg' z hz).sub
      (isCauchyRiemannAt_crEven_add hJ hJ' (hg z hz) (hg _ (hsymm z hz))))
    (fun x hx => by
      simp only [Pi.sub_apply, crEven_ofReal, crOdd_ofReal, map_zero, add_zero, heq x hx,
        sub_self])
  intro z hz
  exact sub_eq_zero.1 (h hz)

end CauchyRiemann

/-! ## Slice monogenic functions -/

section Slice

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- Left multiplication by `a`, in coordinates. -/
def coordLeftMul (a : EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ a ∘ₗ (𝔈).symm.toLinearMap)

theorem coordLeftMul_apply (a : EuclideanCliffordAlgebra n) (e : EuclideanCliffordCoordinates n) :
    coordLeftMul a e = 𝔈 (a * (𝔈).symm e) :=
  rfl

/-- The unit vector `ω` of the slice `ℂ_ω` as a Clifford number. -/
abbrev sliceUnit (ω : unitSphere n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)

theorem sliceUnit_mul_self (ω : unitSphere n) : sliceUnit ω * sliceUnit ω = -1 :=
  ι_mul_ι_self_of_unit (sum_sq_of_mem_unitSphere ω.2)

theorem coordLeftMul_sliceUnit_sq (ω : unitSphere n) (e : EuclideanCliffordCoordinates n) :
    coordLeftMul (sliceUnit ω) (coordLeftMul (sliceUnit ω) e) = -e := by
  rw [coordLeftMul_apply, coordLeftMul_apply, LinearEquiv.symm_apply_apply, ← mul_assoc,
    sliceUnit_mul_self, neg_one_mul, map_neg, LinearEquiv.apply_symm_apply]

/-- The point `u + vω` of the slice `ℂ_ω`, `z = u + iv`, in the model `ℝ × ℝⁿ`. -/
def slicePoint (ω : unitSphere n) (z : ℂ) : ℝ × EuclideanPoint n :=
  (z.re, z.im • spherePoint ω)

theorem slicePoint_ofReal (ω : unitSphere n) (x : ℝ) : slicePoint ω x = (x, 0) := by
  simp [slicePoint]

/-- The restriction `z ↦ f(u + vω)` of `f` to the slice `ℂ_ω`, in coordinates. -/
def sliceCoord (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (ω : unitSphere n) :
    ℂ → EuclideanCliffordCoordinates n :=
  fun z => 𝔈 (f (slicePoint ω z))

/-- **Slice monogenic functions** [DDG23, Definition 2.1, p. 5]: on every slice `ℂ_ω`,
`(∂ᵤ + ω ∂ᵥ) f(u + vω) = 0`, in coordinates. -/
def IsSliceMonogenicOn (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ ω : unitSphere n, ∀ z : ℂ, slicePoint ω z ∈ Ω →
    IsCauchyRiemannAt (coordLeftMul (sliceUnit ω)) (sliceCoord f ω) z

/-- **The axially symmetric slice domain** `Ω_D = {x₀ + x : x₀ + i|x| ∈ D}` over a set `D ⊆ ℂ`
[DDG23, Definition 2.2, p. 5]. -/
def axialSliceDomain (D : Set ℂ) : Set (ℝ × EuclideanPoint n) :=
  {p | (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I ∈ D}

theorem euclideanNorm_smul_spherePoint (v : ℝ) (ω : unitSphere n) :
    euclideanNorm (v • spherePoint ω) = |v| :=
  euclideanNorm_smul_unitSphere v ω

theorem slicePoint_mem_axialSliceDomain_iff {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D)
    (ω : unitSphere n) (z : ℂ) : slicePoint ω z ∈ axialSliceDomain D ↔ z ∈ D := by
  simp only [axialSliceDomain, slicePoint, mem_ofPred_eq, euclideanNorm_smul_spherePoint]
  rcases le_or_gt 0 z.im with h | h
  · rw [abs_of_nonneg h, Complex.re_add_im]
  · rw [abs_of_neg h]
    have hz : (z.re : ℂ) + ((-z.im : ℝ) : ℂ) * I = conj z := by
      apply Complex.ext <;> simp
    rw [hz]
    exact ⟨fun h' => by simpa using hsymm _ h', hsymm z⟩

/-- Every point off the axis lies on a slice: `x₀ + x = u + vω` with `u = x₀`, `v = |x|`,
`ω = x/|x|`. -/
theorem exists_slicePoint_eq (p : ℝ × EuclideanPoint n) (hp : p.2 ≠ 0) :
    ∃ ω : unitSphere n, slicePoint ω ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) = p := by
  set t := (euclideanSpaceEquiv n).symm p.2
  have ht : t ≠ 0 := by
    intro h
    exact hp (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  have hnorm : euclideanNorm p.2 = ‖t‖ := by
    rw [← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨unitSphereNormalize ht, ?_⟩
  have h0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  simp only [slicePoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, spherePoint, unitSphereNormalize, map_smul, t,
    ContinuousLinearEquiv.apply_symm_apply, hnorm]
  rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-! ### The representation formula -/

/-- `α(z) = ½ (f(u + vω) + f(u − vω))`. -/
def sliceEven (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (ω : unitSphere n) (z : ℂ) :
    EuclideanCliffordAlgebra n :=
  (1 / 2 : ℝ) • (f (slicePoint ω z) + f (slicePoint ω (conj z)))

/-- `β(z) = ½ ω (f(u − vω) − f(u + vω))`. -/
def sliceOdd (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (ω : unitSphere n) (z : ℂ) :
    EuclideanCliffordAlgebra n :=
  (1 / 2 : ℝ) • (sliceUnit ω * (f (slicePoint ω (conj z)) - f (slicePoint ω z)))

theorem coord_sliceEven (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (ω : unitSphere n) (z : ℂ) : 𝔈 (sliceEven f ω z) = crEven (sliceCoord f ω) z := by
  simp [sliceEven, crEven, sliceCoord]

theorem coord_sliceOdd (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (ω : unitSphere n) (z : ℂ) :
    𝔈 (sliceOdd f ω z) = crOdd (coordLeftMul (sliceUnit ω)) (sliceCoord f ω) z := by
  simp [sliceOdd, crOdd, sliceCoord, coordLeftMul_apply, mul_sub]

theorem sliceEven_conj (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (ω : unitSphere n)
    (z : ℂ) : sliceEven f ω (conj z) = sliceEven f ω z := by
  rw [sliceEven, sliceEven, Complex.conj_conj, add_comm]

theorem sliceOdd_conj (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (ω : unitSphere n)
    (z : ℂ) : sliceOdd f ω (conj z) = -sliceOdd f ω z := by
  rw [sliceOdd, sliceOdd, Complex.conj_conj, ← smul_neg, ← mul_neg, neg_sub]

/-- **The representation formula** [DDG23, Theorem 2.4, p. 5]: for `f` slice monogenic on the
axially symmetric slice domain `Ω_D`, `D` a connected open set symmetric under conjugation and
meeting `ℝ`, and any unit vector `ω₀`, `f(u + vω) = α(u, v) + ω β(u, v)` for every unit vector
`ω` and `u + iv ∈ D`, with `α`, `β` built from the slice `ℂ_{ω₀}`. -/
theorem eq_sliceEven_add_sliceOdd {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω₀ ω : unitSphere n) {z : ℂ} (hz : z ∈ D) :
    f (slicePoint ω z) = sliceEven f ω₀ z + sliceUnit ω * sliceOdd f ω₀ z := by
  have h := eqOn_crEven_add_crOdd (coordLeftMul_sliceUnit_sq ω₀) (coordLeftMul_sliceUnit_sq ω) hD
    hc hsymm hx₀ (g := sliceCoord f ω₀) (g' := sliceCoord f ω)
    (fun w hw => hf ω₀ w ((slicePoint_mem_axialSliceDomain_iff hsymm ω₀ w).2 hw))
    (fun w hw => hf ω w ((slicePoint_mem_axialSliceDomain_iff hsymm ω w).2 hw))
    (fun x _ => by simp only [sliceCoord, slicePoint_ofReal]) hz
  apply (𝔈).injective
  simp only [sliceCoord] at h
  rw [h, map_add, coord_sliceEven, coordLeftMul_apply, ← coord_sliceOdd,
    LinearEquiv.symm_apply_apply]

/-- `α` and `β` do not depend on the slice they are built from. -/
theorem sliceEven_eq_and_sliceOdd_eq {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω₀ ω : unitSphere n) {z : ℂ} (hz : z ∈ D) :
    sliceEven f ω z = sliceEven f ω₀ z ∧ sliceOdd f ω z = sliceOdd f ω₀ z := by
  have h₁ := eq_sliceEven_add_sliceOdd hD hc hsymm hx₀ hf ω₀ ω hz
  have h₂ := eq_sliceEven_add_sliceOdd hD hc hsymm hx₀ hf ω₀ ω (hsymm z hz)
  rw [sliceEven_conj, sliceOdd_conj, mul_neg] at h₂
  constructor
  · rw [sliceEven, h₁, h₂]
    module
  · rw [sliceOdd, h₁, h₂, add_sub_add_left_eq_sub]
    simp only [mul_sub, mul_neg, ← mul_assoc, sliceUnit_mul_self, neg_one_mul, neg_neg]
    module

/-- **The Cauchy–Riemann system of `α`, `β`** [DDG23, Theorem 2.4, p. 5], in coordinates:
`∂ᵤ α = ∂ᵥ β` and `∂ᵥ α = −∂ᵤ β` on `D`. -/
theorem fderiv_sliceEven_eq {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω : unitSphere n) {z : ℂ} (hz : z ∈ D) :
    fderiv ℝ (fun w => 𝔈 (sliceEven f ω w)) z 1 = fderiv ℝ (fun w => 𝔈 (sliceOdd f ω w)) z I ∧
      fderiv ℝ (fun w => 𝔈 (sliceEven f ω w)) z I =
        -fderiv ℝ (fun w => 𝔈 (sliceOdd f ω w)) z 1 := by
  have hE : (fun w => 𝔈 (sliceEven f ω w)) = crEven (sliceCoord f ω) :=
    funext (coord_sliceEven f ω)
  have hO : (fun w => 𝔈 (sliceOdd f ω w)) = crOdd (coordLeftMul (sliceUnit ω)) (sliceCoord f ω) :=
    funext (coord_sliceOdd f ω)
  rw [hE, hO]
  exact fderiv_crEven_eq (coordLeftMul_sliceUnit_sq ω)
    (hf ω z ((slicePoint_mem_axialSliceDomain_iff hsymm ω z).2 hz))
    (hf ω _ ((slicePoint_mem_axialSliceDomain_iff hsymm ω _).2 (hsymm z hz)))

theorem mem_axialSliceDomain_ofReal {D : Set ℂ} {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) (h0 : p.2 = 0) : (p.1 : ℂ) ∈ D := by
  simpa [axialSliceDomain, h0, euclideanNorm, euclideanNormSq] using hp

/-- **A slice monogenic function is determined by its values on the axis** [DDG23, Theorem 2.6,
p. 6]: two slice monogenic functions on `Ω_D` that agree at the real points of `D` agree on
`Ω_D`. -/
theorem eqOn_of_isSliceMonogenicOn {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f f' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D))
    (hf' : IsSliceMonogenicOn f' (axialSliceDomain D))
    (heq : ∀ x : ℝ, (x : ℂ) ∈ D → f (x, 0) = f' (x, 0)) :
    EqOn f f' (axialSliceDomain D) := by
  intro p hp
  by_cases h0 : p.2 = 0
  · have hp' : p = (p.1, 0) := Prod.ext rfl h0
    rw [hp']
    exact heq p.1 (mem_axialSliceDomain_ofReal hp h0)
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq p h0
  have hzD : (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I ∈ D := hp
  have h := eqOn_zero_of_isCauchyRiemannAt (coordLeftMul_sliceUnit_sq ω) hD hc hx₀
    (g := sliceCoord f ω - sliceCoord f' ω)
    (fun w hw => (hf ω w ((slicePoint_mem_axialSliceDomain_iff hsymm ω w).2 hw)).sub
      (hf' ω w ((slicePoint_mem_axialSliceDomain_iff hsymm ω w).2 hw)))
    (fun x hx => by simp only [Pi.sub_apply, sliceCoord, slicePoint_ofReal, heq x hx, sub_self])
    hzD
  rw [← hω]
  exact (𝔈).injective (sub_eq_zero.1 h)

/-! ### The slice extension of intrinsic holomorphic functions -/

/-- `ψ_ω : ℂ → Cl_{0,n}`, `a + bi ↦ a + bω`, a homomorphism of `ℝ`-algebras. -/
def sliceHom (ω : unitSphere n) : ℂ →ₐ[ℝ] EuclideanCliffordAlgebra n :=
  Complex.liftAux (sliceUnit ω) (sliceUnit_mul_self ω)

theorem sliceHom_apply (ω : unitSphere n) (z : ℂ) :
    sliceHom ω z = algebraMap ℝ _ z.re + z.im • sliceUnit ω :=
  Complex.liftAux_apply _ _ z

/-- **The slice extension** `S_C` [DDG23, p. 6]: `F = α + iβ ↦ α(x₀, |x|) + (x/|x|) β(x₀, |x|)`,
read at `x₀ + i|x|`. -/
def sliceExtension (F : ℂ → ℂ) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ _ (F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re +
    ((F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im * (euclideanNorm p.2)⁻¹) •
      CliffordAlgebra.ι (euclideanQuadraticForm n) p.2

theorem im_eq_zero_of_intrinsic {F : ℂ → ℂ} {D : Set ℂ}
    (hF : ∀ z ∈ D, F (conj z) = conj (F z)) {x : ℝ} (hx : (x : ℂ) ∈ D) : (F x).im = 0 := by
  have h := congrArg Complex.im (hF x hx)
  rw [Complex.conj_ofReal, Complex.conj_im] at h
  linarith

/-- On the slice `ℂ_ω` the slice extension of an intrinsic `F` is `ψ_ω ∘ F`. -/
theorem sliceExtension_slicePoint {F : ℂ → ℂ} {D : Set ℂ} (hF : ∀ z ∈ D, F (conj z) = conj (F z))
    (ω : unitSphere n) {z : ℂ} (hz : z ∈ D) :
    sliceExtension F (slicePoint ω z) = sliceHom ω (F z) := by
  rw [sliceExtension, sliceHom_apply]
  simp only [slicePoint, euclideanNorm_smul_spherePoint, map_smul, smul_smul]
  rcases lt_trichotomy z.im 0 with h | h | h
  · have hz' : (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I = conj z := by
      rw [abs_of_neg h]; apply Complex.ext <;> simp
    rw [hz', hF z hz, Complex.conj_re, Complex.conj_im, abs_of_neg h]
    congr 2
    field_simp [h.ne]
  · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    have him : (F z).im = 0 := by
      rw [hzr]; exact im_eq_zero_of_intrinsic hF (hzr ▸ hz)
    simp [h, him]
    rw [← hzr]
  · have hz' : (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I = z := by
      rw [abs_of_pos h, Complex.re_add_im]
    rw [hz', abs_of_pos h]
    congr 2
    field_simp

/-- On the axis the slice extension restricts to `F`: `S_C[F](x₀) = F(x₀)` [DDG23, p. 6]. -/
theorem sliceExtension_ofReal (F : ℂ → ℂ) (x : ℝ) :
    sliceExtension F (x, (0 : EuclideanPoint n)) = algebraMap ℝ _ (F x).re := by
  have h0 : euclideanNorm (0 : EuclideanPoint n) = 0 := by simp [euclideanNorm, euclideanNormSq]
  simp [sliceExtension, h0]

/-- **Intrinsic holomorphic functions extend to slice monogenic functions** [DDG23, p. 6;
Theorem 2.6]: for `F` holomorphic on an open `D` symmetric under conjugation, with
`F(z̄) = conj F(z)`, and any `c ∈ Cl_{0,n}`, `S_C[F] c` is slice monogenic on `Ω_D`. -/
theorem isSliceMonogenicOn_sliceExtension_mul {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : ∀ z ∈ D, F (conj z) = conj (F z))
    (hFd : DifferentiableOn ℂ F D) (c : EuclideanCliffordAlgebra n) :
    IsSliceMonogenicOn (fun p => sliceExtension F p * c) (axialSliceDomain D) := by
  intro ω z hz
  rw [slicePoint_mem_axialSliceDomain_iff hsymm] at hz
  set Ψ : ℂ →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    ((𝔈).toLinearMap ∘ₗ LinearMap.mulRight ℝ c ∘ₗ (sliceHom ω).toLinearMap)
  have hΨ : ∀ w, Ψ w = 𝔈 (sliceHom ω w * c) := fun w => rfl
  have hev : (fun w => Ψ (F w)) =ᶠ[𝓝 z] sliceCoord (fun p => sliceExtension F p * c) ω := by
    filter_upwards [hD.mem_nhds hz] with w hw
    rw [hΨ, sliceCoord, sliceExtension_slicePoint hF ω hw]
  refine IsCauchyRiemannAt.congr_of_eventuallyEq ?_ hev
  set F' := deriv F z
  have hFd' : HasFDerivAt F (ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) F') z := by
    have h := ((hFd z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    convert h using 1
    exact ContinuousLinearMap.ext fun w => by simp [F']
  have hG : HasFDerivAt (fun w => Ψ (F w)) _ z := Ψ.hasFDerivAt.comp z hFd'
  refine ⟨hG.differentiableAt, ?_⟩
  rw [hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, one_mul, hΨ, coordLeftMul_apply, LinearEquiv.symm_apply_apply,
    map_mul, Complex.liftAux_apply_I, sliceHom, ← mul_assoc, sliceUnit_mul_self,
    neg_mul, map_neg, add_neg_cancel]

/-! ### Slice monogenic functions are slice extensions -/

/-- The complex structure `(a, b) ↦ (−b, a)` on pairs. -/
def pairComplexStructure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) →L[ℝ] (E × E) :=
  (-ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)

theorem pairComplexStructure_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E × E) : pairComplexStructure E e = (-e.2, e.1) :=
  rfl

/-- The `A`-th complex component `F_A = α_A + i β_A` of a slice monogenic function. -/
def sliceComponent (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (ω : unitSphere n)
    (A : Finset (Fin n)) (z : ℂ) : ℂ :=
  (𝔈 (sliceEven f ω z) A : ℂ) + (𝔈 (sliceOdd f ω z) A : ℂ) * I

/-- **`F_A` is holomorphic on `D`**: `α_A + i β_A` from the Cauchy–Riemann system of `α`, `β`. -/
theorem differentiableOn_sliceComponent {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω : unitSphere n) (A : Finset (Fin n)) :
    DifferentiableOn ℂ (sliceComponent f ω A) D := by
  intro z hz
  set E := EuclideanCliffordCoordinates n
  have h₀ := hf ω z ((slicePoint_mem_axialSliceDomain_iff hsymm ω z).2 hz)
  have h₁ := hf ω _ ((slicePoint_mem_axialSliceDomain_iff hsymm ω _).2 (hsymm z hz))
  have hE : (fun w => 𝔈 (sliceEven f ω w)) = crEven (sliceCoord f ω) :=
    funext (coord_sliceEven f ω)
  have hO : (fun w => 𝔈 (sliceOdd f ω w)) = crOdd (coordLeftMul (sliceUnit ω)) (sliceCoord f ω) :=
    funext (coord_sliceOdd f ω)
  have hdE : DifferentiableAt ℝ (fun w => 𝔈 (sliceEven f ω w)) z := by
    rw [hE]; exact (hasFDerivAt_crEven h₀.1.hasFDerivAt h₁.1.hasFDerivAt).differentiableAt
  have hdO : DifferentiableAt ℝ (fun w => 𝔈 (sliceOdd f ω w)) z := by
    rw [hO]; exact (hasFDerivAt_crOdd h₀.1.hasFDerivAt h₁.1.hasFDerivAt).differentiableAt
  have hk := hdE.hasFDerivAt.prodMk hdO.hasFDerivAt
  have hcr : IsCauchyRiemannAt (pairComplexStructure E)
      (fun w => (𝔈 (sliceEven f ω w), 𝔈 (sliceOdd f ω w))) z := by
    refine ⟨hk.differentiableAt, ?_⟩
    rw [hk.fderiv]
    obtain ⟨h1, h2⟩ := fderiv_sliceEven_eq hsymm hf ω hz
    simp only [ContinuousLinearMap.prod_apply, pairComplexStructure_apply, h1, h2, Prod.mk_add_mk,
      add_neg_cancel, Prod.mk_zero_zero]
  have hJ : ∀ e : E × E, pairComplexStructure E (pairComplexStructure E e) = -e := fun e => by
    ext <;> simp [pairComplexStructure_apply]
  set l : StrongDual ℝ (E × E) := (ContinuousLinearMap.proj A).comp (ContinuousLinearMap.fst ℝ E E)
  have heq : sliceComponent f ω A = fun w => crFunctional (pairComplexStructure E) l
      (𝔈 (sliceEven f ω w), 𝔈 (sliceOdd f ω w)) := by
    funext w
    simp only [sliceComponent, crFunctional_apply, pairComplexStructure_apply, l,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply]
    rw [show ∀ v : EuclideanCliffordCoordinates n, (-v) A = -(v A) from fun v => rfl,
      Complex.ofReal_neg]
    ring
  rw [heq]
  exact (differentiableAt_crFunctional hJ l hcr).differentiableWithinAt

/-- **`F_A` is intrinsic**: `F_A(z̄) = conj F_A(z)`, `α` being even and `β` odd. -/
theorem sliceComponent_conj (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (ω : unitSphere n) (A : Finset (Fin n)) (z : ℂ) :
    sliceComponent f ω A (conj z) = conj (sliceComponent f ω A z) := by
  apply Complex.ext <;> simp [sliceComponent, sliceEven_conj, sliceOdd_conj]

/-- **`α` and `β` are real analytic** [DDG23, Theorem 2.4, p. 5]: their coordinates are the real
and imaginary parts of the holomorphic `F_A`. -/
theorem analyticOnNhd_sliceEven_and_sliceOdd {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω : unitSphere n) :
    AnalyticOnNhd ℝ (fun z => 𝔈 (sliceEven f ω z)) D ∧
      AnalyticOnNhd ℝ (fun z => 𝔈 (sliceOdd f ω z)) D := by
  have han : ∀ A, AnalyticOnNhd ℝ (sliceComponent f ω A) D := fun A z hz =>
    ((differentiableOn_sliceComponent hsymm hf ω A).analyticOnNhd hD z hz).restrictScalars
  constructor
  · refine analyticOnNhd_pi_iff.2 fun A z hz => ?_
    have h := (Complex.reCLM.analyticAt _).comp (han A z hz)
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp [sliceComponent]
  · refine analyticOnNhd_pi_iff.2 fun A z hz => ?_
    have h := (Complex.imCLM.analyticAt _).comp (han A z hz)
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp [sliceComponent]

theorem sum_coord_smul_basis (a : EuclideanCliffordAlgebra n) :
    ∑ A, 𝔈 a A • euclideanCliffordBasis n A = a :=
  (euclideanCliffordBasis n).sum_repr a

/-- Every point is `u + vω` with `u + iv = x₀ + i|x|`. -/
theorem exists_slicePoint_eq_of_unitSphere (ω₀ : unitSphere n) (p : ℝ × EuclideanPoint n) :
    ∃ ω : unitSphere n, slicePoint ω ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) = p := by
  by_cases h0 : p.2 = 0
  · refine ⟨ω₀, ?_⟩
    have hn : euclideanNorm (0 : EuclideanPoint n) = 0 := by simp [euclideanNorm, euclideanNormSq]
    rw [h0, hn]
    simp only [slicePoint, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re,
      Complex.ofReal_im, zero_smul]
    exact Prod.ext rfl h0.symm
  · exact exists_slicePoint_eq p h0

/-- **The slice extension theorem** [DDG23, Theorem 2.6, p. 6], `SM(Ω_D) ≅ H(D) ⊗ Cl_{0,n}`: a
slice monogenic `f` on `Ω_D` is `∑_A S_C[F_A] e_A` with `F_A = α_A + i β_A` intrinsic holomorphic
on `D`. -/
theorem eq_sum_sliceExtension_sliceComponent {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω₀ : unitSphere n)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialSliceDomain D) :
    f p = ∑ A, sliceExtension (sliceComponent f ω₀ A) p * euclideanCliffordBasis n A := by
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq_of_unitSphere ω₀ p
  have hz : (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I ∈ D := hp
  rw [← hω, eq_sliceEven_add_sliceOdd hD hc hsymm hx₀ hf ω₀ ω hz]
  simp only [sliceExtension_slicePoint (fun z _ => sliceComponent_conj f ω₀ _ z) ω hz,
    sliceHom_apply, sliceComponent, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, add_mul, Finset.sum_add_distrib,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [sum_coord_smul_basis]
  congr 1
  conv_lhs => rw [← sum_coord_smul_basis (sliceOdd f ω₀ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by rw [mul_smul_comm]

/-! ### `S = S_C ∘ C` on power series -/

/-- `ψ_ω` in coordinates, a continuous real-linear map. -/
def sliceHomCLM (ω : unitSphere n) : ℂ →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ (sliceHom ω).toLinearMap)

theorem sliceHomCLM_apply (ω : unitSphere n) (z : ℂ) : sliceHomCLM ω z = 𝔈 (sliceHom ω z) :=
  rfl

/-- The paravector `x₀ + x` of a point of `ℝ × ℝⁿ`. -/
def paravector (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ _ p.1 + CliffordAlgebra.ι (euclideanQuadraticForm n) p.2

theorem paravector_slicePoint (ω : unitSphere n) (z : ℂ) :
    paravector (slicePoint ω z) = sliceHom ω z := by
  rw [paravector, slicePoint, sliceHom_apply, map_smul]

/-- On the slice `ℂ_ω` the slice extension `∑ₖ (q − t₀)ᵏ cₖ` of the Taylor series of `F|_ℝ` is
`ψ_ω ∘ F`, on the disc of convergence. -/
theorem sliceSeries_sliceHom {F : ℂ → ℂ} {t₀ R : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (t₀ : ℂ) R)) (hre : ∀ k, (iteratedDeriv k F t₀).im = 0)
    (ω : unitSphere n) {z : ℂ} (hz : z ∈ Metric.ball (t₀ : ℂ) R) :
    sliceSeries t₀ (holTaylorCoeff F t₀) (sliceHom ω z) = sliceHom ω (F z) := by
  have h := (Complex.hasSum_taylorSeries_on_ball hf hz).mapL (sliceHomCLM ω)
  apply (𝔈).injective
  rw [sliceSeries, LinearEquiv.apply_symm_apply, ← sliceHomCLM_apply, ← h.tsum_eq]
  refine tsum_congr fun k => ?_
  have hc : ∀ b : ℝ, sliceHom ω (b : ℂ) = algebraMap ℝ _ b := fun b => (sliceHom ω).commutes b
  rw [sliceHomCLM_apply, taylorTerm_eq_of_im_eq_zero (hre k)]
  congr 1
  rw [map_mul, map_pow, map_sub, hc, hc, holTaylorCoeff]

/-- **`S = S_C ∘ C`** [DDG23, (2.5)–(2.6), Theorem 2.6, p. 6]: for `F` intrinsic holomorphic on
the disc of radius `R` about a real `t₀`, with real derivatives at `t₀`, the slice extension of
`F` is the slice extension `∑ₖ (x − t₀)ᵏ cₖ` of the Taylor series of `F|_ℝ`, on
`|x₀ − t₀| + |x| < R`. -/
theorem sliceExtension_eq_sliceSeries {F : ℂ → ℂ} {t₀ R : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (t₀ : ℂ) R)) (hre : ∀ k, (iteratedDeriv k F t₀).im = 0)
    (hF : ∀ z ∈ Metric.ball (t₀ : ℂ) R, F (conj z) = conj (F z)) (ω₀ : unitSphere n)
    {p : ℝ × EuclideanPoint n} (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    sliceExtension F p = sliceSeries t₀ (holTaylorCoeff F t₀) (paravector p) := by
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq_of_unitSphere ω₀ p
  set z : ℂ := (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I
  have hz : z ∈ Metric.ball (t₀ : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt (lt_of_le_of_lt ?_ hp)
    simp [z, abs_of_nonneg (euclideanNorm_nonneg p.2)]
  rw [← hω, paravector_slicePoint, sliceExtension_slicePoint hF ω hz,
    sliceSeries_sliceHom hf hre ω hz]

end Slice

end CliffordAnalysis
