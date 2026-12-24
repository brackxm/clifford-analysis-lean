/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceCauchy
public import CliffordAnalysis.Hardy.PoissonCauchyKernel
public import CliffordAnalysis.Spherical.InversionProjection
public import ClassicalAnalysis.SmoothDomain.UnitBallDomain

/-!
# The Cauchy integral of a polynomial on the unit sphere

On the unit ball `B = unitBallDomain (n + 1)`, `n + 1 ≥ 2`, the Cauchy integral
`C[P|_S](x) = ∫_S E(ζ − x) ν(ζ) P(ζ) dσ(ζ)` of the trace of a Clifford polynomial `P` is, in `B`,
a monogenic polynomial (`exists_hypersurfaceCauchy_unitBallDomain_eq`): the part of the trace of
`P` in the inner spherical monogenics.

## The argument

The Fischer decomposition `f = π_M f + x h` of a homogeneous `f` of degree `d + 1`
(`exists_eq_monogenicProjection_add_polynomialPosition`), applied twice, gives
`f = M + x M' + x² h'` with `M`, `M'` monogenic and `h'` of degree `d − 1`; on the sphere `x² = −1`
and `x M' = I M'`, the inversion `I M'(x) = x/|x|^{n+1} M'(x/|x|²)` of `M'`, which is monogenic on
`ℝ^{n+1} ∖ {0}` and vanishes at infinity (`SmoothMonogenicAt.smoothInversion`,
`tendsto_smoothInversion_cocompact`). So `C[f|_S] = M + 0 − C[h'|_S]` in `B` by the interior and
the exterior Cauchy formulae (`hypersurfaceCauchy_of_mem_domainInner`,
`hypersurfaceCauchy_of_mem_domainInner_of_tendsto`), and induction on the degree concludes; the
Cauchy integral of a density continuous on the sphere is linear in it.

This is the polynomial core of the Cauchy integral on the ball in [ABBDeSMS14];
see the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔹" => unitBallDomain (n + 1)
local notation "ℜ" => cliffordPolynomialRealize (n + 1)
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## The unit ball -/

theorem mem_domainInner_unitBallDomain {x : EuclideanPoint (n + 1)} :
    x ∈ domainInner 𝔹 ↔ euclideanNormSq x < 1 := by
  change ‖(𝔢).symm x‖ ^ 2 - 1 < 0 ↔ _
  rw [norm_sq_euclideanSpaceEquiv_symm, sub_neg]

private theorem mem_boundary_unitBallDomain {ζ : EuclideanSpace ℝ (Fin (n + 1))} :
    ζ ∈ (𝔹).boundary ↔ euclideanNormSq (𝔢 ζ) = 1 := by
  change ‖ζ‖ ^ 2 - 1 = 0 ↔ _
  rw [← norm_sq_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply, sub_eq_zero]

private theorem closure_domainOuter_unitBallDomain_subset :
    closure (domainOuter 𝔹) ⊆ {0}ᶜ := by
  have hsub : domainOuter 𝔹 ⊆ {x : EuclideanPoint (n + 1) | 1 ≤ euclideanNormSq x} := by
    intro x hx
    change 0 < ‖(𝔢).symm x‖ ^ 2 - 1 at hx
    rw [norm_sq_euclideanSpaceEquiv_symm] at hx
    exact (by linarith : (1 : ℝ) ≤ euclideanNormSq x)
  refine (closure_minimal hsub (isClosed_le continuous_const continuous_euclideanNormSq)).trans ?_
  intro x hx h0
  rw [mem_singleton_iff.1 h0] at hx
  simp [euclideanNormSq] at hx
  linarith

/-! ## Linearity in the density -/

/-- The Cauchy integral is additive in densities continuous on the sphere, off the sphere. -/
private theorem hypersurfaceCauchy_add_of_continuous {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous (cliffordCoordinates f)) (hg : Continuous (cliffordCoordinates g))
    {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary 𝔹) :
    hypersurfaceCauchy 𝔹 (fun ζ => f (𝔢 ζ) + g (𝔢 ζ)) x =
      hypersurfaceCauchy 𝔹 (fun ζ => f (𝔢 ζ)) x + hypersurfaceCauchy 𝔹 (fun ζ => g (𝔢 ζ)) x := by
  have hK : ContinuousOn (hypersurfaceCauchyKernel 𝔹 x) (𝔹).boundary :=
    (continuousOn_hypersurfaceCauchyKernel 𝔹).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun ζ hζ => ⟨hx, hζ⟩) (f := fun ζ : EuclideanSpace ℝ (Fin (n + 1)) => (x, ζ))
  have hint : ∀ {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
      Continuous (cliffordCoordinates u) →
      Integrable (fun ζ => cliffordMulCoord (n + 1) (hypersurfaceCauchyKernel 𝔹 x ζ) (𝔈 (u (𝔢 ζ))))
        (𝔹).surfaceMeasure := fun {u} hu => by
    have hc : ContinuousOn (fun ζ => cliffordMulCoord (n + 1) (hypersurfaceCauchyKernel 𝔹 x ζ)
        (𝔈 (u (𝔢 ζ)))) (𝔹).boundary :=
      ((cliffordMulCoord (n + 1)).continuous.comp_continuousOn hK).clm_apply
        (hu.comp (𝔢).continuous).continuousOn
    exact (𝔹).integrable_of_continuousOn hc
  apply (𝔈).injective
  have e := cliffordCoordinates_hypersurfaceCauchy_eq 𝔹 (fun ζ => f (𝔢 ζ) + g (𝔢 ζ)) x
  have ef := cliffordCoordinates_hypersurfaceCauchy_eq 𝔹 (fun ζ => f (𝔢 ζ)) x
  have eg := cliffordCoordinates_hypersurfaceCauchy_eq 𝔹 (fun ζ => g (𝔢 ζ)) x
  simp only [cliffordCoordinates_apply] at e ef eg
  rw [map_add, e, ef, eg, ← integral_add (hint hf) (hint hg)]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [map_add]

/-- Densities equal on the sphere have the same Cauchy integral. -/
private theorem hypersurfaceCauchy_congr_boundary {f g : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanCliffordAlgebra (n + 1)} (h : ∀ ζ ∈ (𝔹).boundary, f ζ = g ζ) (x : EuclideanPoint (n + 1)) :
    hypersurfaceCauchy 𝔹 f x = hypersurfaceCauchy 𝔹 g x := by
  simp only [hypersurfaceCauchy]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(𝔹).ae_mem_boundary] with ζ hζ
  rw [h ζ hζ]

/-! ## The two Cauchy formulae for polynomials -/

private theorem cliffordContDiffOn_realize (P : CliffordPolynomial (n + 1)) (U : Set (EuclideanPoint (n + 1))) :
    CliffordContDiffOn 1 (ℜ P) U :=
  ((cliffordPolynomialRealize_smooth P).of_le (by exact_mod_cast le_top)).contDiffOn

/-- **The Cauchy formula** for a monogenic polynomial in the ball. -/
private theorem hypersurfaceCauchy_unitBallDomain_of_monogenic {M : CliffordPolynomial (n + 1)}
    (hM : PolynomialMonogenic M) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner 𝔹) :
    hypersurfaceCauchy 𝔹 (fun ζ => ℜ M (𝔢 ζ)) x = ℜ M x :=
  hypersurfaceCauchy_of_mem_domainInner 𝔹 hx isOpen_univ (subset_univ _)
    (cliffordContDiffOn_realize M _) (fun y _ => by
      rw [smoothDirac_cliffordPolynomialRealize, show polynomialDirac M = 0 from hM, map_zero])

/-- **The Cauchy integral of `x M` vanishes in the ball** for a monogenic polynomial `M`: on the
sphere `x M` is the inversion `I M`, monogenic outside the ball and vanishing at infinity. -/
private theorem hypersurfaceCauchy_unitBallDomain_position_of_monogenic (hn : 2 ≤ n + 1)
    {M : CliffordPolynomial (n + 1)} (hM : PolynomialMonogenic M) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner 𝔹) :
    hypersurfaceCauchy 𝔹 (fun ζ => ℜ (polynomialPosition M) (𝔢 ζ)) x = 0 := by
  have hb : ∀ ζ ∈ (𝔹).boundary, ℜ (polynomialPosition M) (𝔢 ζ) =
      smoothInversion (ℜ M) (𝔢 ζ) := by
    intro ζ hζ
    have h1 := mem_boundary_unitBallDomain.1 hζ
    have hinv : inversionMap (𝔢 ζ) = 𝔢 ζ := by
      funext j; simp [inversionMap, h1]
    rw [cliffordPolynomialRealize_polynomialPosition, smoothPosition, smoothInversion,
      cauchyKernel_eq_smul_ι, h1, Real.one_rpow, one_smul, hinv]
  rw [hypersurfaceCauchy_congr_boundary hb]
  have hmon : ∀ y : EuclideanPoint (n + 1), y ≠ 0 → SmoothMonogenicAt (smoothInversion (ℜ M)) y :=
    fun y hy => SmoothMonogenicAt.smoothInversion hy ⟨(cliffordPolynomialRealize_smooth M).contDiffAt,
      by rw [smoothDirac_cliffordPolynomialRealize, show polynomialDirac M = 0 from hM, map_zero]; rfl⟩
  refine hypersurfaceCauchy_of_mem_domainInner_of_tendsto 𝔹 hx (isOpen_compl_singleton)
    closure_domainOuter_unitBallDomain_subset ?_ ?_ ?_
  · intro y hy
    exact ((hmon y hy).1.of_le (by exact_mod_cast le_top)).contDiffWithinAt
  · intro y hy
    exact (hmon y (closure_domainOuter_unitBallDomain_subset (subset_closure hy))).2
  · exact tendsto_smoothInversion_cocompact hn
      ((cliffordPolynomialRealize_smooth M).continuous.continuousAt)

/-! ## The polynomial Cauchy integral -/

/-- The trace of `P` has a polynomial Cauchy integral in the ball, monogenic. -/
private def BallCauchyPoly (P : CliffordPolynomial (n + 1)) : Prop :=
  ∃ Q : CliffordPolynomial (n + 1), PolynomialMonogenic Q ∧
    ∀ x ∈ domainInner 𝔹, hypersurfaceCauchy 𝔹 (fun ζ => ℜ P (𝔢 ζ)) x = ℜ Q x

private theorem continuous_coord_realize (P : CliffordPolynomial (n + 1)) :
    Continuous (cliffordCoordinates (ℜ P)) :=
  (cliffordPolynomialRealize_smooth P).continuous

private theorem ballCauchyPoly_add {P P' : CliffordPolynomial (n + 1)} (h : BallCauchyPoly P)
    (h' : BallCauchyPoly P') : BallCauchyPoly (P + P') := by
  obtain ⟨Q, hQ, hP⟩ := h
  obtain ⟨Q', hQ', hP'⟩ := h'
  refine ⟨Q + Q', by rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_add,
    polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply, hQ, hQ', add_zero], fun x hx => ?_⟩
  have e : (fun ζ => ℜ (P + P') (𝔢 ζ)) = fun ζ => ℜ P (𝔢 ζ) + ℜ P' (𝔢 ζ) := by
    funext ζ; rw [map_add]; rfl
  rw [e, hypersurfaceCauchy_add_of_continuous (continuous_coord_realize P)
    (continuous_coord_realize P') (notMem_domainBoundary_of_mem_domainInner 𝔹 hx), hP x hx,
    hP' x hx, map_add]
  rfl

private theorem ballCauchyPoly_smul (c : ℝ) {P : CliffordPolynomial (n + 1)}
    (h : BallCauchyPoly P) : BallCauchyPoly (c • P) := by
  obtain ⟨Q, hQ, hP⟩ := h
  refine ⟨c • Q, by rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_smul,
    polynomialDiracLinearMap_apply, hQ, smul_zero], fun x hx => ?_⟩
  have e : (fun ζ => ℜ (c • P) (𝔢 ζ)) = fun ζ => c • ℜ P (𝔢 ζ) := by
    funext ζ; rw [map_smul]; rfl
  rw [e, map_smul, Pi.smul_apply, ← hP x hx]
  apply (𝔈).injective
  have e1 := cliffordCoordinates_hypersurfaceCauchy 𝔹 (fun ζ => c • ℜ P (𝔢 ζ)) x
  have e2 := cliffordCoordinates_hypersurfaceCauchy 𝔹 (fun ζ => ℜ P (𝔢 ζ)) x
  simp only [cliffordCoordinates_apply] at e1 e2
  rw [e1, map_smul, e2, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [mul_smul_comm, map_smul]

private theorem ballCauchyPoly_of_monogenic {M : CliffordPolynomial (n + 1)}
    (hM : PolynomialMonogenic M) : BallCauchyPoly M :=
  ⟨M, hM, fun _ hx => hypersurfaceCauchy_unitBallDomain_of_monogenic hM hx⟩

private theorem ballCauchyPoly_position (hn : 2 ≤ n + 1) {M : CliffordPolynomial (n + 1)}
    (hM : PolynomialMonogenic M) : BallCauchyPoly (polynomialPosition M) :=
  ⟨0, by rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_zero], fun _ hx => by
    rw [hypersurfaceCauchy_unitBallDomain_position_of_monogenic hn hM hx, map_zero]; rfl⟩

private theorem ballCauchyPoly_position_position {h : CliffordPolynomial (n + 1)}
    (hh : BallCauchyPoly h) : BallCauchyPoly (polynomialPosition (polynomialPosition h)) := by
  obtain ⟨Q, hQ, hP⟩ := ballCauchyPoly_smul (-1) hh
  refine ⟨Q, hQ, fun x hx => ?_⟩
  rw [← hP x hx]
  refine hypersurfaceCauchy_congr_boundary (fun ζ hζ => ?_) x
  have h1 := mem_boundary_unitBallDomain.1 hζ
  rw [cliffordPolynomialRealize_polynomialPosition, cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothPosition]
  rw [← mul_assoc, ι_mul_ι_self_of_euclideanNormSq_eq_one h1, map_smul, Pi.smul_apply]
  simp

private theorem ballCauchyPoly_homogeneous (hn : 2 ≤ n + 1) :
    ∀ d, ∀ f ∈ homogeneousCliffordSubmodule (n + 1) d, BallCauchyPoly f := by
  have hn0 : 0 < n + 1 := by omega
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro f hf
    match d, ih, hf with
    | 0, _, hf =>
      exact ballCauchyPoly_of_monogenic ((mem_homogeneousMonogenicSubmodule _).1
        (mem_homogeneousMonogenicSubmodule_zero hf)).2
    | d + 1, ih, hf =>
      obtain ⟨h, hh, hfe⟩ := exists_eq_monogenicProjection_add_polynomialPosition hn0 ⟨f, hf⟩
      have hπ := ((mem_homogeneousMonogenicSubmodule _).1
        (homogeneousMonogenicProjectionLinearMap hn0 (d + 1) ⟨f, hf⟩).2).2
      change f = _ at hfe
      rw [hfe]
      refine ballCauchyPoly_add (ballCauchyPoly_of_monogenic hπ) ?_
      match d, ih, hh with
      | 0, _, hh =>
        exact ballCauchyPoly_position hn ((mem_homogeneousMonogenicSubmodule _).1
          (mem_homogeneousMonogenicSubmodule_zero hh)).2
      | d + 1, ih, hh =>
        obtain ⟨h', hh', hhe⟩ := exists_eq_monogenicProjection_add_polynomialPosition hn0 ⟨h, hh⟩
        have hπ' := ((mem_homogeneousMonogenicSubmodule _).1
          (homogeneousMonogenicProjectionLinearMap hn0 (d + 1) ⟨h, hh⟩).2).2
        change h = _ at hhe
        rw [hhe, polynomialPosition_eq_linearMap, map_add, ← polynomialPosition_eq_linearMap,
          ← polynomialPosition_eq_linearMap]
        exact ballCauchyPoly_add (ballCauchyPoly_position hn hπ')
          (ballCauchyPoly_position_position (ih d (by omega) h' hh'))

/-- **The Cauchy integral of the trace of a polynomial**: for `n + 1 ≥ 2` and every Clifford
polynomial `P`, there is a monogenic polynomial `Q` with `C[P|_S] = Q` in the unit ball. -/
theorem exists_hypersurfaceCauchy_unitBallDomain_eq (hn : 2 ≤ n + 1) (P : CliffordPolynomial (n + 1)) :
    ∃ Q : CliffordPolynomial (n + 1), PolynomialMonogenic Q ∧
      ∀ x ∈ domainInner 𝔹, hypersurfaceCauchy 𝔹 (fun ζ => ℜ P (𝔢 ζ)) x = ℜ Q x := by
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent P
  rw [← hN N le_rfl]
  have h0 : BallCauchyPoly (0 : CliffordPolynomial (n + 1)) :=
    ballCauchyPoly_of_monogenic (by rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_zero])
  refine Finset.sum_induction _ BallCauchyPoly (fun _ _ => ballCauchyPoly_add) h0 fun d _ => ?_
  exact ballCauchyPoly_homogeneous hn d _ (cliffordHomogeneousComponent_mem d P)

/-! ## The Cauchy integral of a harmonic polynomial -/

/-- **The inner monogenic part** `Mⱼ = H + x∂H/(N + 2j − 2)` (`N = n + 1`) of a homogeneous
harmonic polynomial `H` of degree `j`: `H = Mⱼ + x Mⱼ₋₁` with the monogenic
`Mⱼ₋₁ = −∂H/(N + 2j − 2)` (the Fischer decomposition of a harmonic). -/
def innerMonogenicPart (j : ℕ) (H : CliffordPolynomial (n + 1)) : CliffordPolynomial (n + 1) :=
  H + ((n : ℝ) + 2 * j - 1)⁻¹ • polynomialPosition (polynomialDirac H)

private theorem polynomialDirac_eq_zero_of_mem_zero {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ homogeneousCliffordSubmodule (n + 1) 0) : polynomialDirac H = 0 :=
  ((mem_homogeneousMonogenicSubmodule _).1 (mem_homogeneousMonogenicSubmodule_zero hH)).2

private theorem innerMonogenicPart_zero {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ homogeneousCliffordSubmodule (n + 1) 0) : innerMonogenicPart 0 H = H := by
  rw [innerMonogenicPart, polynomialDirac_eq_zero_of_mem_zero hH, polynomialPosition_eq_linearMap,
    map_zero, smul_zero, add_zero]

/-- The inner monogenic part of a homogeneous harmonic is monogenic. -/
theorem polynomialMonogenic_innerMonogenicPart {j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ homogeneousHarmonicSubmodule (n + 1) j) :
    PolynomialMonogenic (innerMonogenicPart j H) := by
  obtain ⟨hh, -⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
  rcases j with _ | j
  · rw [innerMonogenicPart_zero hh]; exact polynomialDirac_eq_zero_of_mem_zero hh
  · obtain ⟨hGh, hGm⟩ := (mem_homogeneousMonogenicSubmodule _).1
      (polynomialDirac_mem_homogeneousMonogenic_of_harmonic hH)
    have e := polynomialDirac_polynomialPosition_of_homogeneous_monogenic hGh hGm
    have hc : ((n : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 1)⁻¹ * ((2 * j + (n + 1) : ℕ) : ℝ) = 1 := by
      have : (n : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 1 = ((2 * j + (n + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [this, inv_mul_cancel₀ (by positivity)]
    rw [PolynomialMonogenic, innerMonogenicPart, ← polynomialDiracLinearMap_apply, map_add, map_smul,
      polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply, e, smul_neg,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hc, one_smul, add_neg_cancel]

/-- The inner monogenic part of a homogeneous polynomial of degree `j` is homogeneous of degree
`j`. -/
theorem innerMonogenicPart_mem {j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ homogeneousCliffordSubmodule (n + 1) j) :
    innerMonogenicPart j H ∈ homogeneousCliffordSubmodule (n + 1) j := by
  rcases j with _ | j
  · rw [innerMonogenicPart_zero hH]; exact hH
  · have h := polynomialPosition_mem_homogeneous (polynomialDirac_mem_homogeneous hH)
    refine Submodule.add_mem _ hH ?_
    rw [← algebraMap_smul (EuclideanCliffordAlgebra (n + 1))]
    exact Submodule.smul_mem _ _ h

/-- **The Cauchy integral of a homogeneous harmonic** of degree `j` is its inner monogenic part in
the ball: `C[H|_S] = H + x∂H/(N + 2j − 2)` (`H = Mⱼ + x Mⱼ₋₁`, the interior Cauchy formula for
`Mⱼ`, and `C[x Mⱼ₋₁|_S] = 0`). -/
theorem hypersurfaceCauchy_unitBallDomain_of_harmonic (hn : 2 ≤ n + 1) {j : ℕ}
    {H : CliffordPolynomial (n + 1)} (hH : H ∈ homogeneousHarmonicSubmodule (n + 1) j)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner 𝔹) :
    hypersurfaceCauchy 𝔹 (fun ζ => ℜ H (𝔢 ζ)) x = ℜ (innerMonogenicPart j H) x := by
  set c : ℝ := ((n : ℝ) + 2 * j - 1)⁻¹
  have hG : PolynomialMonogenic (-c • polynomialDirac H) := by
    obtain ⟨-, hΔ⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
    rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply,
      polynomialDirac_sq, show polynomialLaplacian H = 0 from hΔ, neg_zero, smul_zero]
  have e : (fun ζ => ℜ H (𝔢 ζ)) = fun ζ => ℜ (innerMonogenicPart j H) (𝔢 ζ) +
      ℜ (polynomialPosition (-c • polynomialDirac H)) (𝔢 ζ) := by
    funext ζ
    rw [← Pi.add_apply (ℜ (innerMonogenicPart j H)), ← map_add, innerMonogenicPart,
      polynomialPosition_eq_linearMap, polynomialPosition_eq_linearMap, map_smul, add_assoc,
      ← add_smul, show ((n : ℝ) + 2 * j - 1)⁻¹ + -c = 0 from add_neg_cancel _, zero_smul, add_zero]
  rw [e, hypersurfaceCauchy_add_of_continuous (continuous_coord_realize _) (continuous_coord_realize _)
    (notMem_domainBoundary_of_mem_domainInner 𝔹 hx),
    hypersurfaceCauchy_unitBallDomain_of_monogenic (polynomialMonogenic_innerMonogenicPart hH) hx,
    hypersurfaceCauchy_unitBallDomain_position_of_monogenic hn hG hx, add_zero]

/-- The Cauchy integral of a finite sum of polynomial traces. -/
private theorem hypersurfaceCauchy_realize_sum {ι : Type*} (s : Finset ι)
    (P : ι → CliffordPolynomial (n + 1)) {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary 𝔹) :
    hypersurfaceCauchy 𝔹 (fun ζ => ℜ (∑ i ∈ s, P i) (𝔢 ζ)) x =
      ∑ i ∈ s, hypersurfaceCauchy 𝔹 (fun ζ => ℜ (P i) (𝔢 ζ)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hypersurfaceCauchy_add_of_continuous (continuous_coord_realize 0)
      (continuous_coord_realize 0) hx
    simp only [map_zero, Pi.zero_apply, add_zero] at h
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have e : (fun ζ => ℜ (P a + ∑ i ∈ s, P i) (𝔢 ζ)) =
        fun ζ => ℜ (P a) (𝔢 ζ) + ℜ (∑ i ∈ s, P i) (𝔢 ζ) := by
      funext ζ; rw [map_add]; rfl
    rw [e, hypersurfaceCauchy_add_of_continuous (continuous_coord_realize _)
      (continuous_coord_realize _) hx]

/-- **The Cauchy integral of the trace of a harmonic polynomial** is the sum of the inner
monogenic parts of its homogeneous components in the ball. -/
theorem hypersurfaceCauchy_unitBallDomain_of_polynomialHarmonic (hn : 2 ≤ n + 1)
    {H : CliffordPolynomial (n + 1)} (hH : PolynomialHarmonic H) {D : ℕ}
    (hD : ∀ j, D < j → cliffordHomogeneousComponent j H = 0) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner 𝔹) :
    hypersurfaceCauchy 𝔹 (fun ζ => ℜ H (𝔢 ζ)) x =
      ℜ (∑ j ∈ Finset.range (D + 1), innerMonogenicPart j (cliffordHomogeneousComponent j H)) x := by
  conv_lhs => rw [← sum_range_cliffordHomogeneousComponent hD]
  rw [hypersurfaceCauchy_realize_sum _ _ (notMem_domainBoundary_of_mem_domainInner 𝔹 hx), map_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hypersurfaceCauchy_unitBallDomain_of_harmonic hn
    (cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule hH j) hx

/-- **Densities equal on the unit sphere have the same Cauchy integral.** -/
theorem hypersurfaceCauchy_unitBallDomain_congr {f g : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanCliffordAlgebra (n + 1)} (h : ∀ ζ, ‖ζ‖ = 1 → f ζ = g ζ) (x : EuclideanPoint (n + 1)) :
    hypersurfaceCauchy 𝔹 f x = hypersurfaceCauchy 𝔹 g x :=
  hypersurfaceCauchy_congr_boundary (fun ζ hζ => h ζ (by
    have h1 : ‖ζ‖ ^ 2 - 1 = 0 := hζ
    nlinarith [norm_nonneg ζ])) x

end CliffordAnalysis
