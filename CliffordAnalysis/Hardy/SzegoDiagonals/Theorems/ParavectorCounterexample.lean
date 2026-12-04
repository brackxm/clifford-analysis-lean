/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.ExponentialCounterexample
public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.ExponentialSymmetry

@[expose] public section

/-!
# Full-algebra paravector counterexamples

Transport the verified exponential-domain results through the actual
even-algebra and Hardy-space equivalence, with the sharp dimensional
threshold, local scalar locus and explicit ordered-generator blades.

Declaration names and namespaces are retained from ExponentialCounterexample.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingPaperExponentialCaps ExistingPaperExponentialSymmetry
open ExistingPaperEqualAmplitude ExistingPaperSeparatedMarginals
open ExistingCenters ExistingClifford ExistingEulerianSubsetRecurrence
open ExistingEulerianAbelConvergence ExistingAbelSeparatedLimit
open RadialGramDensity ReproducingDifferentiation FiniteCoefficient OrderedVariation

/-! ## Full-algebra paravector consequences in every dimension -/

open ExistingPaperParavectorAlgebra ExistingPaperParavectorEven
open ExistingPaperParavectorHardy ExistingPaperDiagonalForm

/-- The distinguished paravector coefficient is the unique preimage
of the oriented first four ambient generators. -/
def paravectorBladeN (n : ℕ) (hm : 4 ≤ n+1) : EuclideanCliffordAlgebra n :=
  paravectorDecodeN n (bladeFour (n+1) hm)

theorem paravectorEmbedN_blade (n : ℕ) (hm : 4 ≤ n+1) :
    paravectorEmbedN n (paravectorBladeN n hm) = bladeFour (n+1) hm := by
  apply paravectorEmbed_decode_of_fixedN
  unfold bladeFour
  change CliffordAlgebra.involute (euclideanCliffordMonomial (n+1)
    (firstFourBlade (n+1) hm)) = _
  rw [involute_euclideanCliffordMonomial,firstFourBlade_card]
  norm_num

theorem paravectorBladeN_sq (n : ℕ) (hm : 4 ≤ n+1) :
    paravectorBladeN n hm * paravectorBladeN n hm = 1 := by
  apply paravectorEmbedN_injective n
  rw [map_mul,paravectorEmbedN_blade,map_one,bladeFour_mul_self]

theorem paravectorBladeN_conj (n : ℕ) (hm : 4 ≤ n+1) :
    cliffordConj (paravectorBladeN n hm) = paravectorBladeN n hm := by
  apply paravectorEmbedN_injective n
  rw [paravectorEmbedN_conj,paravectorEmbedN_blade,cliffordConj_bladeFour]

/-- Scalarity is reflected as well as preserved by the actual kernel
identification, on arbitrary smooth domains. -/
theorem paravector_diagonal_scalar_iff (n : ℕ) (hn : 2 ≤ n+1)
    (D : SmoothDomain (n+1)) {x : EuclideanPoint (n+1)} (hx : x ∈ domainInner D) :
    (∃ a : ℝ, paravectorSzegoKernelN D x x = algebraMap ℝ (EuclideanCliffordAlgebra n) a) ↔
      ∃ a : ℝ, hypersurfaceSzegoKernel D hn x x =
        algebraMap ℝ (EuclideanCliffordAlgebra (n+1)) a := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [← paravectorSzegoKernel_embedN hn D hx hx,ha,AlgHom.commutes]
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    apply paravectorEmbedN_injective n
    rw [paravectorSzegoKernel_embedN hn D hx hx,AlgHom.commutes]
    exact ha

/-- Positive real diagonals in the full paravector algebra in ambient
dimensions two and three. -/
theorem paravector_low_dimensional_scalar (n : ℕ) (hn : 2 ≤ n+1)
    (hm : n+1 ≤ 3) (D : SmoothDomain (n+1))
    {x : EuclideanPoint (n+1)} (hx : x ∈ domainInner D) :
    ∃ a : ℝ, 0 < a ∧ paravectorSzegoKernelN D x x =
      algebraMap ℝ (EuclideanCliffordAlgebra n) a := by
  obtain ⟨he,hpos⟩ := hypersurfaceSzegoKernel_self_eq_algebraMap hn hm hx
  refine ⟨_,hpos,?_⟩
  apply paravectorEmbedN_injective n
  rw [paravectorSzegoKernel_embedN hn D hx hx,AlgHom.commutes]
  exact he

/-- Full-algebra paravector counterexamples in every ambient dimension
at least four, with the same domains, coefficients and area gap. -/
theorem exponential_paravector_counterexampleN (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      ∀ᶠ s : ℝ in 𝓝[>] 0,
        let t := equalAmplitude s
        let D := exponentialDomain (n+1) hm δ hδ t
        ((exponentialProfiles (sphereInDimension (n+1) hm) δ hδ).lipSum t : ℝ) < 1 ∧
        StrictConvex ℝ (closure D.inner) ∧
        (0 : EuclideanPoint (n+1)) ∈ domainInner D ∧
        ∃ a b : ℝ, 0 < b ∧ b < a ∧
          b = exponentialGradeFour n hm δ hδ t ∧
          1 / D.surfaceMeasure.real D.boundary ≤ a-b ∧
          paravectorSzegoKernelN D 0 0 =
            a • (1 : EuclideanCliffordAlgebra n) + b • paravectorBladeN n hm ∧
          ∀ r : ℝ, paravectorSzegoKernelN D 0 0 ≠
            algebraMap ℝ (EuclideanCliffordAlgebra n) r := by
  filter_upwards [exponential_paper_counterexample n hm] with δ hδall
  intro hδ
  filter_upwards [hδall hδ] with s hs
  obtain ⟨hadm,hconv,h0,a,b,hpos,hlt,hb,harea,hform⟩ := hs
  let D := exponentialDomain (n+1) hm δ hδ (equalAmplitude s)
  have hn : 2 ≤ n+1 := by omega
  have hpara : paravectorSzegoKernelN D 0 0 =
      a • (1 : EuclideanCliffordAlgebra n) + b • paravectorBladeN n hm := by
    apply paravectorEmbedN_injective n
    rw [paravectorSzegoKernel_embedN hn D h0 h0,map_add,map_smul,map_smul,map_one,
      paravectorEmbedN_blade]
    exact hform
  dsimp only
  refine ⟨hadm,hconv,h0,a,b,hpos,hlt,hb,harea,hpara,?_⟩
  change ∀ r : ℝ, paravectorSzegoKernelN D 0 0 ≠
    algebraMap ℝ (EuclideanCliffordAlgebra n) r
  intro r hr
  have he := congrArg (paravectorEmbedN n) hr
  rw [paravectorSzegoKernel_embedN hn D h0 h0,AlgHom.commutes] at he
  exact not_scalar_of_gradeFourCoefficient_ne_zero (n+1) hm _
    (fun hz => hpos.ne' (hb.trans hz)) ⟨r,he⟩

/-- The same local scalar locus holds in the full paravector algebra. -/
theorem exponential_paravector_local_scalar_locus (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball (0 : Parameters) r,
        (∃ a : ℝ, paravectorSzegoKernelN (exponentialDomain (n+1) hm δ hδ t) 0 0 =
          algebraMap ℝ (EuclideanCliffordAlgebra n) a) ↔
          ∃ i : Fin 4, t i = 0 := by
  filter_upwards [exponential_local_scalar_locus n hm] with δ hδall
  intro hδ
  obtain ⟨r,hr,hscalar⟩ := hδall hδ
  refine ⟨r,hr,?_⟩
  intro t ht
  exact (paravector_diagonal_scalar_iff n (ExistingLibrary.kernel_dimension_bound hm)
    (exponentialDomain (n+1) hm δ hδ t)
    (exponentialDomain_zero_inner (n+1) hm δ hδ t)).trans (hscalar t ht)

/-- In rank three the preimage is the positive ordered volume element. -/
theorem paravectorBladeN_eq_volume :
    paravectorBladeN 3 (by decide) = paravectorVolume := by
  apply paravectorEmbedN_injective 3
  rw [paravectorEmbedN_blade, ← paravectorEmbed_eq_N, paravectorEmbed_volume]

/-- The literal full-algebra paravector Szego kernel on the same
continuous-width exponential domains, not a scalar projection or a
quaternionic quotient. The transport preserves the boundary pairing. -/
theorem exponential_paravector_counterexample :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      ∀ᶠ s : ℝ in 𝓝[>] 0,
        let t := equalAmplitude s
        let D := exponentialDomain 4 (by decide) δ hδ t
        ((exponentialProfiles (sphereInDimension 4 (by decide)) δ hδ).lipSum t : ℝ) < 1 ∧
        StrictConvex ℝ (closure D.inner) ∧
        (0 : EuclideanPoint 4) ∈ domainInner D ∧
        ∃ a b : ℝ, 0 < b ∧ b < a ∧
          b = exponentialGradeFour 3 (by decide) δ hδ t ∧
          1 / D.surfaceMeasure.real D.boundary ≤ a-b ∧
          ExistingPaperParavectorHardy.paravectorSzegoKernel D 0 0 =
            a • (1 : ExistingPaperParavectorAlgebra.Cl3) +
              b • ExistingPaperParavectorAlgebra.paravectorVolume ∧
          ∀ r : ℝ, ExistingPaperParavectorHardy.paravectorSzegoKernel D 0 0 ≠
            algebraMap ℝ ExistingPaperParavectorAlgebra.Cl3 r := by
  simpa only [paravectorSzegoKernel_eq_N, paravectorBladeN_eq_volume] using
    exponential_paravector_counterexampleN 3 (by decide)

/-- In rank at least four the preimage is the first four source generators,
with no sign or normalization change. -/
theorem paravectorBladeN_eq_four (n : ℕ) (hn : 4 ≤ n) :
    paravectorBladeN n (by omega) =
      gen n (Fin.castLE hn (0 : Fin 4)) *
      gen n (Fin.castLE hn (1 : Fin 4)) *
      (gen n (Fin.castLE hn (2 : Fin 4)) * gen n (Fin.castLE hn (3 : Fin 4))) := by
  apply paravectorEmbedN_injective n
  rw [paravectorEmbedN_blade,map_mul,CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorAlgebra.embed_generator_pairN,CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorAlgebra.embed_generator_pairN,
    CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorAlgebra.bladeFour_eq_generatorsN]
  have hcast (i : Fin 4) :
      Fin.castSucc (Fin.castLE hn i) = Fin.castLE (show 4 ≤ n+1 by omega) i := by
    apply Fin.ext
    rfl
  simp only [hcast]
  noncomm_ring

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial
