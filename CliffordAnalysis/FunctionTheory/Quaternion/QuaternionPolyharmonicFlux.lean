/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicWeakRegularity
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionMorera

/-!
# An integral characterization of polyharmonic functions in `ℍ`

**[BraMor, Corollary of §3]** (`quaternionLaplacian_iterate_eqOn_zero_iff_boxFlux`): `f` is
polyharmonic of order `k` in an open `Ω ⊆ ℝ⁴`, `f ∈ C_{2k}(Ω)` with `Δᵏf = 0`, iff `f ∈ C_{2k−1}(Ω)`
and `∫_{∂I} dσ D̄Δ^{k−1}f = 0` for every box `I ⊆ Ω`.

## The argument

`DD̄ = Δ` on functions of class `C²` (`quaternionDirac_quaternionConjDirac_of_contDiffAt`), so for
`f ∈ C_{2k}` the function `D̄Δ^{k−1}f ∈ C₁` is left monogenic and its fluxes vanish. Conversely
`g = D̄Δ^{k−1}f` is continuous with vanishing fluxes, smooth and left monogenic by Morera's theorem.
The rest is regularity: a function `v ∈ C₁` with `Dv` smooth is smooth
(`contDiffOn_of_quaternionDirac_contDiffOn`), since in `Cl_{0,3}` a classical solution of `Du = f`
is a weak one (`isCKWeakSolution_zero_of_contDiffOn`, integration by parts) and Weyl's lemma for `D`
([BP82, Theorem 3.8 (iii)]) makes it smooth (`contDiffOn_of_ckPointDirac_contDiffOn`); and so is a
`v ∈ C₁` with `D̄v` smooth, as `D(v ∘ R) = −(D̄v) ∘ R` for the reflection `R : x₀ ↦ −x₀`. So
`Δ^{k−1}f` is smooth, and downwards each `Δʲf ∈ C₂` with `ΔΔʲf` smooth is smooth: `D(D̄Δʲf) = ΔΔʲf`
makes `D̄Δʲf`, and then `Δʲf`, smooth. Finally `Δᵏf = D(D̄Δ^{k−1}f) = Dg = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

section Clifford

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- A function continuous on an open `Ω` whose topological support is a compact subset of `Ω` is
integrable. -/
theorem integrable_of_continuousOn_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {h : EuclideanPoint (n + 1) → E}
    (hh : ContinuousOn h Ω) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsupp : tsupport h ⊆ K) : Integrable h := by
  have hc : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact hh.continuousAt (hΩ.mem_nhds hx)
    · have hx' : x ∉ tsupport h := fun h' => hx (hKΩ (hsupp h'))
      exact (continuousAt_const (y := (0 : E))).congr
        (notMem_tsupport_iff_eventuallyEq.1 hx').symm
  exact hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport h) hsupp)

/-- The support of `∂_μψ` lies in that of `ψ`. -/
theorem tsupport_ckPartial_subset (μ : Fin (n + 1))
    (ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    tsupport (ckPartial μ ψ) ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
  by_contra h
  apply hx
  have h1 : x ∉ tsupport (fun y => 𝔈 n (ψ y)) := fun h' => h (tsupport_comp_subset (map_zero _) _ h')
  have h2 : fderiv ℝ (fun y => 𝔈 n (ψ y)) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => h1 (tsupport_fderiv_subset (𝕜 := ℝ) h')
  rw [ckPartial, h2, zero_apply, map_zero]

/-- `∂_μψ` is continuous for `ψ` of class `C¹`. -/
theorem continuous_coords_ckPartial {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ 1 (fun y => 𝔈 n (ψ y))) (μ : Fin (n + 1)) :
    Continuous fun x => 𝔈 n (ckPartial μ ψ x) := by
  have := (hψ.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := standardBasisVector μ))
  refine this.congr fun x => ?_
  rw [ckPartial, LinearEquiv.apply_symm_apply]

/-- `∂_μu` is continuous on `Ω` for `u` of class `C¹` there. -/
theorem continuousOn_coords_ckPartial {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : ContDiffOn ℝ 1 (fun y => 𝔈 n (u y)) Ω) (μ : Fin (n + 1)) :
    ContinuousOn (fun x => 𝔈 n (ckPartial μ u x)) Ω := by
  have := (hu.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).clm_apply
    (continuousOn_const (c := standardBasisVector μ))
  refine this.congr fun x hx => ?_
  dsimp only
  rw [ckPartial, LinearEquiv.apply_symm_apply, fderivWithin_of_isOpen hΩ hx]

/-- The product `a b` in coordinates is continuous in `(a, b)`. -/
theorem continuousOn_coords_mul {Ω : Set (EuclideanPoint (n + 1))}
    {a b : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (ha : ContinuousOn (fun x => 𝔈 n (a x)) Ω) (hb : ContinuousOn (fun x => 𝔈 n (b x)) Ω) :
    ContinuousOn (fun x => 𝔈 n (a x * b x)) Ω := by
  have := (cliffordMulCoord n).continuous₂.comp_continuousOn (ha.prodMk hb)
  exact this.congr fun x _ => (cliffordMulCoord_apply _ _).symm

/-- **Integration by parts in one direction**: `∫ ψ c ∂_μu = −∫ (∂_μψ) c u` for `ψ` of class `C¹`
with compact support in an open `Ω` and `u` of class `C¹` on `Ω`. -/
theorem integral_mul_ckPartial_eq_neg {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : ContDiffOn ℝ 1 (fun y => 𝔈 n (u y)) Ω) (hψ : ContDiff ℝ 1 (fun y => 𝔈 n (ψ y)))
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (μ : Fin (n + 1))
    (c : EuclideanCliffordAlgebra n) :
    ∫ x, 𝔈 n (ψ x * c * ckPartial μ u x) = -∫ x, 𝔈 n (ckPartial μ ψ x * c * u x) := by
  set R : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    (cliffordMulCoord n).flip (𝔈 n c)
  have hR : ∀ a, R (𝔈 n a) = 𝔈 n (a * c) := fun a => by
    rw [ContinuousLinearMap.flip_apply, cliffordMulCoord_apply]
  have hB : ∀ a b, cliffordMulCoord n (𝔈 n (a * c)) (𝔈 n b) = 𝔈 n (a * c * b) := fun a b =>
    cliffordMulCoord_apply _ _
  have hf'v : ∀ x, (R.comp (fderiv ℝ (fun y => 𝔈 n (ψ y)) x)) (standardBasisVector μ) =
      𝔈 n (ckPartial μ ψ x * c) := fun x => by
    rw [ContinuousLinearMap.comp_apply, ← hR, ckPartial, LinearEquiv.apply_symm_apply]
  have hg'v : ∀ x, fderiv ℝ (fun y => 𝔈 n (u y)) x (standardBasisVector μ) =
      𝔈 n (ckPartial μ u x) := fun x => by
    rw [ckPartial, LinearEquiv.apply_symm_apply]
  have hcψ : ContinuousOn (fun x => 𝔈 n (ψ x * c)) Ω :=
    continuousOn_coords_mul hψ.continuous.continuousOn continuousOn_const
  have hcD : ContinuousOn (fun x => 𝔈 n (ckPartial μ ψ x * c)) Ω :=
    continuousOn_coords_mul (continuous_coords_ckPartial hψ μ).continuousOn continuousOn_const
  have hsub1 : tsupport (fun x => 𝔈 n (ckPartial μ ψ x * c * u x)) ⊆ tsupport ψ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
    by_contra h
    apply hx
    have : ckPartial μ ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_ckPartial_subset μ ψ h')
    dsimp only
    rw [this, zero_mul, zero_mul, map_zero]
  have hsub2 : ∀ (w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      tsupport (fun x => 𝔈 n (ψ x * c * w x)) ⊆ tsupport ψ := fun w => by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
    by_contra h
    apply hx
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul, map_zero]
  have hint1 : Integrable (fun x => 𝔈 n (ckPartial μ ψ x * c * u x)) :=
    integrable_of_continuousOn_of_tsupport_subset hΩ (continuousOn_coords_mul hcD hu.continuousOn)
      hψc hψΩ hsub1
  have hint2 : Integrable (fun x => 𝔈 n (ψ x * c * ckPartial μ u x)) :=
    integrable_of_continuousOn_of_tsupport_subset hΩ
      (continuousOn_coords_mul hcψ (continuousOn_coords_ckPartial hΩ hu μ)) hψc hψΩ (hsub2 _)
  have hint0 : Integrable (fun x => 𝔈 n (ψ x * c * u x)) :=
    integrable_of_continuousOn_of_tsupport_subset hΩ (continuousOn_coords_mul hcψ hu.continuousOn)
      hψc hψΩ (hsub2 _)
  have hfsub : tsupport (fun x => R (𝔈 n (ψ x))) ⊆ tsupport ψ :=
    (tsupport_comp_subset (map_zero R) _).trans (tsupport_comp_subset (map_zero _) _)
  have hibp := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := cliffordMulCoord n) (f := fun x => R (𝔈 n (ψ x)))
    (f' := fun x => R.comp (fderiv ℝ (fun y => 𝔈 n (ψ y)) x)) (g := fun x => 𝔈 n (u x))
    (g' := fderiv ℝ (fun y => 𝔈 n (u y))) (v := standardBasisVector μ)
    (hint1.congr (.of_forall fun x => by dsimp only; rw [hf'v, hB]))
    (hint2.congr (.of_forall fun x => by dsimp only; rw [hg'v, hR, hB]))
    (hint0.congr (.of_forall fun x => by dsimp only; rw [hR, hB]))
    (fun x _ => R.hasFDerivAt.comp x ((hψ.differentiable (by simp) x).hasFDerivAt))
    (fun x hx => ((hu.contDiffAt (hΩ.mem_nhds (hψΩ (hfsub hx)))).differentiableAt
      (by simp)).hasFDerivAt)
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (hibp.trans ?_)
  · rw [hg'v, hR, hB]
  · exact congrArg Neg.neg (integral_congr_ae (.of_forall fun x => by dsimp only; rw [hf'v, hB]))

/-- `x ↦ ψ(x) c w(x)` is integrable for `ψ` continuous with compact support in an open `Ω` and `w`
continuous on `Ω`. -/
theorem integrable_coords_mul_mul_of_continuousOn {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {ψ w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContinuousOn (fun y => 𝔈 n (ψ y)) Ω) (hw : ContinuousOn (fun y => 𝔈 n (w y)) Ω)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (c : EuclideanCliffordAlgebra n) :
    Integrable (fun x => 𝔈 n (ψ x * c * w x)) := by
  refine integrable_of_continuousOn_of_tsupport_subset hΩ
    (continuousOn_coords_mul (continuousOn_coords_mul hψ continuousOn_const) hw) hψc hψΩ ?_
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
  by_contra h
  apply hx
  dsimp only
  rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul, map_zero]

/-- **A classical solution is a weak one**, `k = 0`: for `u` of class `C¹` on an open `Ω`,
`∫ (ψD) u = −∫ ψ (Du)` for every test function `ψ` with support in `Ω`. -/
theorem isCKWeakSolution_zero_of_contDiffOn {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : ContDiffOn ℝ 1 (fun y => 𝔈 n (u y)) Ω) : IsCKWeakSolution 0 Ω u (ckPointDirac u) := by
  intro ψ hψ hψc hψΩ
  have hψ1 : ContDiff ℝ 1 (fun y => 𝔈 n (ψ y)) := by simpa using hψ
  have hDψ : ∀ μ, tsupport (ckPartial μ ψ) ⊆ Ω := fun μ => (tsupport_ckPartial_subset μ ψ).trans hψΩ
  have hDψc : ∀ μ, HasCompactSupport (ckPartial μ ψ) := fun μ =>
    hψc.of_isClosed_subset (isClosed_tsupport _) (tsupport_ckPartial_subset μ ψ)
  have hI1 : ∀ μ c, Integrable (fun x => 𝔈 n (ckPartial μ ψ x * c * u x)) := fun μ c =>
    integrable_coords_mul_mul_of_continuousOn hΩ (continuous_coords_ckPartial hψ1 μ).continuousOn
      hu.continuousOn (hDψc μ) (hDψ μ) c
  have hI2 : ∀ μ c, Integrable (fun x => 𝔈 n (ψ x * c * ckPartial μ u x)) := fun μ c =>
    integrable_coords_mul_mul_of_continuousOn hΩ hψ1.continuous.continuousOn
      (continuousOn_coords_ckPartial hΩ hu μ) hψc hψΩ c
  have hL : ∀ x, 𝔈 n ((ckPointRightDirac^[0 + 1] ψ) x * u x) = 𝔈 n (ckPartial 0 ψ x * 1 * u x) +
      ∑ i : Fin n, 𝔈 n (ckPartial i.succ ψ x * ιₙ (standardBasisVector i) * u x) := fun x => by
    rw [Function.iterate_one, ckPointRightDirac, add_mul, Finset.sum_mul, map_add, map_sum, mul_one]
  have hR : ∀ x, 𝔈 n (ψ x * ckPointDirac u x) = 𝔈 n (ψ x * 1 * ckPartial 0 u x) +
      ∑ i : Fin n, 𝔈 n (ψ x * ιₙ (standardBasisVector i) * ckPartial i.succ u x) := fun x => by
    rw [ckPointDirac, mul_add, Finset.mul_sum, map_add, map_sum, mul_one]
    simp only [mul_assoc]
  rw [integral_congr_ae (.of_forall hL), integral_congr_ae (.of_forall hR),
    integral_add (hI1 0 1) (integrable_finsetSum _ fun i _ => hI1 _ _),
    integral_add (hI2 0 1) (integrable_finsetSum _ fun i _ => hI2 _ _),
    integral_finsetSum _ fun i _ => hI1 _ _, integral_finsetSum _ fun i _ => hI2 _ _]
  simp only [integral_mul_ckPartial_eq_neg hΩ hu hψ1 hψc hψΩ, Finset.sum_neg_distrib]
  simp

/-- **A function of class `C¹` with `Du` smooth is smooth**, `n ≥ 1`: a classical solution is a
weak one, smooth by Weyl's lemma ([BP82, Theorem 3.8 (iii)]). -/
theorem contDiffOn_of_ckPointDirac_contDiffOn (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : ContDiffOn ℝ 1 (fun y => 𝔈 n (u y)) Ω)
    (hs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPointDirac u y)) Ω) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (u y)) Ω := by
  obtain ⟨v, hv, hae⟩ := exists_contDiffOn_ae_eq_of_isCKWeakSolution_of_contDiffOn_infty hn 0 hΩ
    (hu.continuousOn.locallyIntegrableOn hΩ.measurableSet) hs
    (isCKWeakSolution_zero_of_contDiffOn hΩ hu)
  have he : EqOn (fun y => 𝔈 n (u y)) (fun y => 𝔈 n (v y)) Ω :=
    Measure.eqOn_open_of_ae_eq (hae.mono fun y hy => by simp only [hy]) hΩ hu.continuousOn
      hv.continuousOn
  exact hv.congr he

end Clifford

/-- `∂ₐ∂_b V(x)` is the second derivative for `V` of class `C²` at `x`. -/
theorem quaternionPartial_quaternionPartial_of_contDiffAt_two {f : EuclideanPoint 4 → ℍ}
    {x : EuclideanPoint 4} (hf : ContDiffAt ℝ 2 f x) (a b : Fin 4) :
    quaternionPartial a (quaternionPartial b f) x =
      fderiv ℝ (fderiv ℝ f) x (standardBasisVector a) (standardBasisVector b) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h := (hd.hasFDerivAt.clm_apply
    (hasFDerivAt_const (standardBasisVector b : EuclideanPoint 4) x)).fderiv
  show fderiv ℝ (fun y => fderiv ℝ f y (standardBasisVector b)) x (standardBasisVector a) = _
  rw [h]
  simp

/-- **`D D̄ = Δ`** at a point where `V` is of class `C²`. -/
theorem quaternionDirac_quaternionConjDirac_of_contDiffAt {V : EuclideanPoint 4 → ℍ}
    {x : EuclideanPoint 4} (hV : ContDiffAt ℝ 2 V x) :
    quaternionDirac (quaternionConjDirac V) x = quaternionLaplacian V x := by
  have hd : ∀ b, DifferentiableAt ℝ (quaternionPartial b V) x := fun b =>
    ((hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hD : quaternionConjDirac V = fun y => (1 : ℍ) * quaternionPartial 0 V y +
      ((-⟨0, 1, 0, 0⟩ : ℍ) * quaternionPartial 1 V y + ((-⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 V y +
        ((-⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 V y + 0))) := by
    funext y; simp only [quaternionConjDirac]; noncomm_ring
  have hpa : ∀ a, quaternionPartial a (quaternionConjDirac V) x =
      quaternionPartial a (quaternionPartial 0 V) x -
        ⟨0, 1, 0, 0⟩ * quaternionPartial a (quaternionPartial 1 V) x -
        ⟨0, 0, 1, 0⟩ * quaternionPartial a (quaternionPartial 2 V) x -
        ⟨0, 0, 0, 1⟩ * quaternionPartial a (quaternionPartial 3 V) x := by
    intro a
    rw [hD]
    have h0 : DifferentiableAt ℝ (fun _ : EuclideanPoint 4 => (0 : ℍ)) x := differentiableAt_const _
    have h3 : DifferentiableAt ℝ
        (fun y => (-⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 V y + 0) x :=
      ((hd 3).const_mul _).add h0
    have h2 : DifferentiableAt ℝ (fun y => (-⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 V y +
        ((-⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 V y + 0)) x :=
      ((hd 2).const_mul _).add h3
    have h1 : DifferentiableAt ℝ (fun y => (-⟨0, 1, 0, 0⟩ : ℍ) * quaternionPartial 1 V y +
        ((-⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 V y +
          ((-⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 V y + 0))) x :=
      ((hd 1).const_mul _).add h2
    rw [quaternionPartial_const_mul_add (hd 0) h1, quaternionPartial_const_mul_add (hd 1) h2,
      quaternionPartial_const_mul_add (hd 2) h3, quaternionPartial_const_mul_add (hd 3) h0]
    simp only [quaternionPartial, fderiv_const_apply, zero_apply, add_zero]
    noncomm_ring
  have hs := hV.isSymmSndFDerivAt (by simp)
  simp only [quaternionDirac, quaternionLaplacian, hpa, Fin.sum_univ_four,
    quaternionPartial_quaternionPartial_of_contDiffAt_two hV]
  rw [hs (standardBasisVector 1) (standardBasisVector 0),
    hs (standardBasisVector 2) (standardBasisVector 0),
    hs (standardBasisVector 3) (standardBasisVector 0),
    hs (standardBasisVector 2) (standardBasisVector 1),
    hs (standardBasisVector 3) (standardBasisVector 1),
    hs (standardBasisVector 3) (standardBasisVector 2)]
  ext <;> simp <;> ring


/-! ## In `ℍ` -/

/-- `∂ⱼ` lowers the order of smoothness by one on an open set. -/
theorem contDiffOn_quaternionPartial_of_le {m : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) (j : Fin 4) :
    ContDiffOn ℝ m (quaternionPartial j f) U :=
  (hf.fderiv_of_isOpen hU (by norm_cast)).clm_apply contDiffOn_const

/-- `D̄` lowers the order of smoothness by one on an open set. -/
theorem contDiffOn_quaternionConjDirac {m : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) :
    ContDiffOn ℝ m (quaternionConjDirac f) U := by
  have h := fun j => contDiffOn_quaternionPartial_of_le hU hf j
  exact ((((h 0).sub (contDiffOn_const.mul (h 1))).sub (contDiffOn_const.mul (h 2))).sub
    (contDiffOn_const.mul (h 3)))

/-- `Δ` lowers the order of smoothness by two on an open set. -/
theorem contDiffOn_quaternionLaplacian_of_le {m : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ (m + 2 : ℕ) f U) :
    ContDiffOn ℝ m (quaternionLaplacian f) U :=
  ContDiffOn.sum fun j _ => contDiffOn_quaternionPartial_of_le hU
    (contDiffOn_quaternionPartial_of_le (m := m + 1) hU hf j) j

/-- `Δʲ` lowers the order of smoothness by `2j` on an open set. -/
theorem contDiffOn_quaternionLaplacian_iterate {m : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (j : ℕ) (hf : ContDiffOn ℝ (m + 2 * j : ℕ) f U) :
    ContDiffOn ℝ m (quaternionLaplacian^[j] f) U := by
  induction j generalizing m with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_quaternionLaplacian_of_le hU (ih (by
      rw [show m + 2 + 2 * j = m + 2 * (j + 1) by ring]; exact hf))

/-- **A function of class `C¹` with `Dv` smooth is smooth**, transported from `Cl_{0,3}`. -/
theorem contDiffOn_of_quaternionDirac_contDiffOn {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {v : EuclideanPoint 4 → ℍ} (hv : ContDiffOn ℝ 1 v Ω)
    (hs : ContDiffOn ℝ ∞ (quaternionDirac v) Ω) : ContDiffOn ℝ ∞ v Ω := by
  have h := contDiffOn_of_ckPointDirac_contDiffOn (n := 3) (by norm_num) hΩ
    (u := fun y => quaternionCorner (v y)) (contDiffOn_quaternionCornerCoord hv)
    ((contDiffOn_quaternionCornerCoord hs).congr fun y _ => by
      simp only [ckPointDirac_quaternionCorner])
  refine (quaternionCornerCoordInv.contDiff.comp_contDiffOn h).congr fun y _ => ?_
  simp only [Function.comp_apply, ← quaternionCornerCoord_apply, quaternionCornerCoordInv_apply]

/-- The reflection `x₀ ↦ −x₀`. -/
def quaternionReflect : EuclideanPoint 4 →L[ℝ] EuclideanPoint 4 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun i => if i = 0 then -LinearMap.proj 0 else LinearMap.proj i)

theorem quaternionReflect_apply (x : EuclideanPoint 4) (i : Fin 4) :
    quaternionReflect x i = if i = 0 then -x 0 else x i := by
  by_cases hi : i = 0 <;> simp [quaternionReflect, hi]

theorem quaternionReflect_quaternionReflect (x : EuclideanPoint 4) :
    quaternionReflect (quaternionReflect x) = x := by
  funext i
  by_cases hi : i = 0 <;> simp [quaternionReflect_apply, hi]

theorem quaternionReflect_standardBasisVector (j : Fin 4) :
    quaternionReflect (standardBasisVector j) =
      if j = 0 then -standardBasisVector j else standardBasisVector j := by
  funext i
  by_cases hj : j = 0 <;> by_cases hi : i = 0 <;>
    simp [quaternionReflect_apply, standardBasisVector, Pi.single_apply, hi, hj, eq_comm]

/-- **`D(v ∘ R) = −(D̄v) ∘ R`** for the reflection `R : x₀ ↦ −x₀`. -/
theorem quaternionDirac_comp_quaternionReflect {v : EuclideanPoint 4 → ℍ} {y : EuclideanPoint 4}
    (hv : DifferentiableAt ℝ v (quaternionReflect y)) :
    quaternionDirac (fun z => v (quaternionReflect z)) y =
      -quaternionConjDirac v (quaternionReflect y) := by
  have hp : ∀ j, quaternionPartial j (fun z => v (quaternionReflect z)) y =
      fderiv ℝ v (quaternionReflect y) (quaternionReflect (standardBasisVector j)) := fun j => by
    rw [quaternionPartial, show (fun z => v (quaternionReflect z)) = v ∘ quaternionReflect from rfl,
      fderiv_comp y hv quaternionReflect.differentiableAt, quaternionReflect.fderiv]
    rfl
  simp only [quaternionDirac, quaternionConjDirac, hp, quaternionReflect_standardBasisVector]
  simp only [quaternionPartial]
  simp
  noncomm_ring

/-- **A function of class `C¹` with `D̄v` smooth is smooth**: `D(v ∘ R) = −(D̄v) ∘ R`. -/
theorem contDiffOn_of_quaternionConjDirac_contDiffOn {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {v : EuclideanPoint 4 → ℍ} (hv : ContDiffOn ℝ 1 v Ω)
    (hs : ContDiffOn ℝ ∞ (quaternionConjDirac v) Ω) : ContDiffOn ℝ ∞ v Ω := by
  set Ω' := quaternionReflect ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage quaternionReflect.continuous
  have hmaps : MapsTo quaternionReflect Ω' Ω := fun y hy => hy
  have hw1 : ContDiffOn ℝ 1 (fun z => v (quaternionReflect z)) Ω' :=
    hv.comp quaternionReflect.contDiff.contDiffOn hmaps
  have hws : ContDiffOn ℝ ∞ (quaternionDirac fun z => v (quaternionReflect z)) Ω' := by
    refine ((hs.comp quaternionReflect.contDiff.contDiffOn hmaps).neg).congr fun y hy => ?_
    rw [quaternionDirac_comp_quaternionReflect
      ((hv.differentiableOn one_ne_zero _ hy).differentiableAt (hΩ.mem_nhds hy))]
    rfl
  have hw := contDiffOn_of_quaternionDirac_contDiffOn hΩ' hw1 hws
  refine (hw.comp quaternionReflect.contDiff.contDiffOn fun y hy => ?_).congr fun y _ => ?_
  · show quaternionReflect (quaternionReflect y) ∈ Ω
    rwa [quaternionReflect_quaternionReflect]
  · simp only [Function.comp_apply, quaternionReflect_quaternionReflect]

/-- **[BraMor, Corollary of §3]**: `f` is polyharmonic of order `k` in `Ω`, `f ∈ C_{2k}(Ω)` with
`Δᵏf = 0`, iff `f ∈ C_{2k−1}(Ω)` and `∫_{∂I} dσ D̄Δ^{k−1}f = 0` for every box `I ⊆ Ω`. -/
theorem quaternionLaplacian_iterate_eqOn_zero_iff_boxFlux {k : ℕ} (hk : 0 < k)
    {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ (2 * k : ℕ) f Ω ∧ EqOn (quaternionLaplacian^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (2 * k - 1 : ℕ) f Ω ∧ ∀ a b, a ≤ b → Icc a b ⊆ Ω →
        quaternionBoxFlux a b (quaternionConjDirac (quaternionLaplacian^[k - 1] f)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨hf, hΔ⟩
    have hh : ContDiffOn ℝ (2 : ℕ) (quaternionLaplacian^[m] f) Ω :=
      contDiffOn_quaternionLaplacian_iterate hΩ m (by
        rw [show 2 + 2 * m = 2 * (m + 1) by ring]; exact hf)
    have hg : ContDiffOn ℝ (1 : ℕ) (quaternionConjDirac (quaternionLaplacian^[m] f)) Ω :=
      contDiffOn_quaternionConjDirac hΩ hh
    have hD : EqOn (quaternionDirac (quaternionConjDirac (quaternionLaplacian^[m] f))) 0 Ω :=
      fun x hx => by
        rw [quaternionDirac_quaternionConjDirac_of_contDiffAt (hh.contDiffAt (hΩ.mem_nhds hx)),
          ← Function.iterate_succ_apply' quaternionLaplacian]
        exact hΔ hx
    exact ⟨hf.of_le (by norm_cast; omega), fun a b hab hsub =>
      quaternionBoxFlux_eq_zero hab hΩ hsub (by exact_mod_cast hg) hD⟩
  · rintro ⟨hf, hflux⟩
    have hlap : ∀ j r, r + 2 * j ≤ 2 * (m + 1) - 1 →
        ContDiffOn ℝ (r : ℕ) (quaternionLaplacian^[j] f) Ω := fun j r hjr =>
      contDiffOn_quaternionLaplacian_iterate hΩ j (hf.of_le (by exact_mod_cast hjr))
    have hh1 : ContDiffOn ℝ (1 : ℕ) (quaternionLaplacian^[m] f) Ω := hlap m 1 (by omega)
    have hgc : ContinuousOn (quaternionConjDirac (quaternionLaplacian^[m] f)) Ω :=
      (contDiffOn_quaternionConjDirac (m := 0) hΩ hh1).continuousOn
    obtain ⟨hgs, hgD⟩ := quaternion_morera hΩ hgc hflux
    have hhs : ContDiffOn ℝ ∞ (quaternionLaplacian^[m] f) Ω :=
      contDiffOn_of_quaternionConjDirac_contDiffOn hΩ (by exact_mod_cast hh1) hgs
    -- downward induction: each `Δʲf` is smooth
    have hall : ∀ j ≤ m, ContDiffOn ℝ ∞ (quaternionLaplacian^[m - j] f) Ω := by
      intro j
      induction j with
      | zero => intro _; simpa using hhs
      | succ j ih =>
        intro hj
        set F := quaternionLaplacian^[m - (j + 1)] f
        have hF2 : ContDiffOn ℝ (2 : ℕ) F Ω := hlap _ 2 (by omega)
        have hΔF : quaternionLaplacian F = quaternionLaplacian^[m - j] f := by
          simp only [F]
          rw [← Function.iterate_succ_apply' quaternionLaplacian,
            show (m - (j + 1)).succ = m - j by omega]
        have hw1 : ContDiffOn ℝ (1 : ℕ) (quaternionConjDirac F) Ω := contDiffOn_quaternionConjDirac hΩ hF2
        have hws : ContDiffOn ℝ ∞ (quaternionConjDirac F) Ω := by
          refine contDiffOn_of_quaternionDirac_contDiffOn hΩ (by exact_mod_cast hw1) ?_
          refine (ih (by omega)).congr fun x hx => ?_
          rw [quaternionDirac_quaternionConjDirac_of_contDiffAt (hF2.contDiffAt (hΩ.mem_nhds hx)),
            hΔF]
        exact contDiffOn_of_quaternionConjDirac_contDiffOn hΩ ((hF2.of_le (by norm_num))) hws
    have hfs : ContDiffOn ℝ ∞ f Ω := by simpa using hall m le_rfl
    refine ⟨hfs.of_le (WithTop.coe_le_coe.2 le_top), fun x hx => ?_⟩
    rw [Function.iterate_succ_apply',
      ← quaternionDirac_quaternionConjDirac_of_contDiffAt
        ((hhs.contDiffAt (hΩ.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))]
    exact hgD hx

end CliffordAnalysis
