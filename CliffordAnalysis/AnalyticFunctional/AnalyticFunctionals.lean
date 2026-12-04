/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyTransform

/-!
# Analytic functionals: the pairing `∫ u D(φ f)` with indicatrices of Fantappiè

The elementary part of the source's description of the dual of the monogenic functions
[BDS82, 22, pp. 169–180], in the model `ℝ^{n+1}` with `Cl_{0,n+1}`. For `K` compact, `Φ(K)` is
the set of smooth real cutoffs `φ` of compact support in an open `Ω` with `φ = 1` on an open
neighbourhood of `K` (the source's `Φ_j` for `K = K_j`), and a function `u`, right monogenic
off `K`, defines the functional `T_u f = ∫ u(t) D(φ f)(t) dt` on the functions `f` monogenic
in `Ω` [BDS82, 22.4–22.5, pp. 170–172, (22.2)]; a functional bounded by `p_K` is of this form,
with `u` its *indicatrix of Fantappiè* [BDS82, 22.2–22.3, pp. 169–170, (22.1)].

## Main results

* `fantappieCutoffs`, `fantappiePairing` — the set `Φ(K)` of cutoffs and the pairing
  `∫ u(t) D(φ f)(t) dt`, in coordinates.
* `integrable_fantappiePairing` — the integrand is integrable: continuous, since `D(φ f) = D f
  = 0` where `φ = 1`, and of compact support.
* `fantappiePairing_eq_of_mem_fantappieCutoffs` — **`T_u` does not depend on `φ ∈ Φ(K)`**
  [BDS82, 22.4, p. 171]: Green's identity for `ψ = φ₁ − φ₂`, which vanishes near `K`.
* `fantappiePairing_sub`, `fantappiePairing_eq_iff_sub_eq_zero` — `T_{u₁} − T_{u₂} = T_{u₁ − u₂}`,
  so `T_{u₁} = T_{u₂}` exactly when `u₁ − u₂` represents the zero functional
  [BDS82, 22.11, p. 176]; `fantappiePairing_mul_left` — `T_{a u} = a T_u`, so the
  representatives of zero form a left `Cl_{0,n+1}`-submodule [BDS82, 22.9, p. 174].
* `cliffordCoordinates_eq_fantappiePairing_fundamentalSolution` — **the indicatrix of the point
  evaluation** [BDS82, 22.7, p. 173]: for `a ∈ K`, `f(a) = ∫ E(a − t) D(φ f)(t) dt`, the case
  `β = 0` of the example, by the representation formula [BDS82, 17.12, p. 148].
* `fantappiePairing_eq_zero_of_eq_zero_off`, `fantappiePairing_eq_zero_of_mem_of_eq_zero_off` —
  **a `u` vanishing outside a larger compact set represents the zero functional**, the direction
  "if" of [BDS82, 22.10, pp. 174–175], for one cutoff of `Φ(K')` and then, by 22.4, for every
  cutoff of `Φ(K)`, as the remark after [BDS82, 22.9, p. 174] has it.

The boundedness of `T_u` (22.5), 22.6 for one derivative and the Cauchy-type integrals (22.3)–(22.4)
of 22.8 are `AnalyticFunctional/AnalyticFunctionalsCauchy.lean`, 22.6 for every `β` and 22.7 for `β ≠ 0`
`AnalyticFunctional/AnalyticFunctionalsDerivatives.lean`. The measure representation and Fubini step of
22.2–22.3 are `AnalyticFunctional/AnalyticFunctionalsMeasure.lean`. The direction "only if" of 22.10 is
`AnalyticFunctional/AnalyticFunctionalsZero.lean`. Not formalized: the topologies and the
isomorphism `J` of 22.11–22.15. The pairing is stated for any `u` of class `C¹` right monogenic off
`K`; the source's `u ∈ M̃_(l)(ℝ^{m+1} ∖ K_j)` also asks regularity at infinity, which 22.4 and the
"if" direction of 22.10 do not use.

Source notes: 22.9 asks the vanishing "for all `f ∈ M_(r)(K; A)`", where the remark after it
and the proof of 22.10 read `f ∈ M_(r)(Ω; A)`, which is what is used here. The last line of 22.7,
`F₁(x) = ∂_x^β E(x − a)`, holds for `|β|` odd only: `E` is odd, so `(−1)^{|β|} ∂_x^β E(a − x)`
is `(−1)^{|β|+1} ∂_x^β E(x − a)`; for `β = 0` it is `E(a − x)` as in the line before.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The cutoffs `Φ(K)`** [BDS82, 22.4, p. 170]: the smooth real `φ` of compact support in `Ω`
with `φ = 1` on an open neighbourhood of `K` (the source's `Φ_j` for `K = K_j`). -/
def fantappieCutoffs (K Ω : Set (EuclideanPoint (n + 1))) : Set (EuclideanPoint (n + 1) → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, φ y = 1}

/-- **The pairing `T_u f = ∫ u(t) D(φ f)(t) dt`** [BDS82, 22.4, p. 170, (22.2)], in coordinates:
for `u` the indicatrix of Fantappiè of a functional `T`, this is `⟨T, f⟩` [BDS82, 22.3, p. 170,
(22.1)]. -/
def fantappiePairing (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (φ : EuclideanPoint (n + 1) → ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  ∫ t, cliffordCoordinates (fun y => u y * smoothDirac (fun z => φ z • f z) y) t

/-- The right Dirac operator only sees the germ of its argument. -/
theorem smoothRightDirac_congr_of_eventuallyEq
    {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint (n + 1)}
    (hgh : g =ᶠ[𝓝 x] h) : smoothRightDirac g x = smoothRightDirac h x :=
  Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i hgh]

/-- `D` vanishes off the closed support. -/
theorem smoothDirac_eq_zero_of_eventuallyEq_zero
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint (n + 1)}
    (hg : g =ᶠ[𝓝 x] fun _ => 0) : smoothDirac g x = 0 := by
  rw [smoothDirac_congr_of_eventuallyEq hg]
  simp [smoothDirac, smoothPartial_const]

/-- `D(φ f) = D f` where `φ = 1` on an open set. -/
theorem smoothDirac_smul_eq_of_eqOn_one {φ : EuclideanPoint (n + 1) → ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hφV : ∀ y ∈ V, φ y = 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ V) :
    smoothDirac (fun z => φ z • f z) x = smoothDirac f x :=
  smoothDirac_congr_of_eventuallyEq (by
    filter_upwards [hV.mem_nhds hx] with z hz
    rw [hφV z hz, one_smul])

/-- `D(φ f) = 0` off the closed support of `φ`. -/
theorem smoothDirac_smul_eq_zero_of_notMem_tsupport {φ : EuclideanPoint (n + 1) → ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint (n + 1)}
    (hx : x ∉ tsupport φ) : smoothDirac (fun z => φ z • f z) x = 0 :=
  smoothDirac_eq_zero_of_eventuallyEq_zero (by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
    simp [hz])

/-- The product in coordinates. -/
theorem cliffordCoordinates_mul_eq
    (u g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    cliffordCoordinates (fun y => u y * g y) =
      fun z => cliffordMulCoord (n + 1) (cliffordCoordinates u z) (cliffordCoordinates g z) := by
  funext z
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinates_apply,
    cliffordMulCoord_apply]

/-- A cutoff of `Φ(K)` lives in `Ω`: a point where `φ = 1` lies in `Ω`. -/
theorem mem_of_tsupport_subset_of_eq_one {Ω : Set (EuclideanPoint (n + 1))}
    {φ : EuclideanPoint (n + 1) → ℝ}
    (hφΩ : tsupport φ ⊆ Ω) {x : EuclideanPoint (n + 1)} (hx : φ x = 1) : x ∈ Ω :=
  hφΩ (subset_tsupport φ (by simp [hx]))

/-- **The integrand of `T_u f` is integrable**: for `u` continuous off `K` compact, `f` monogenic
of class `C¹` on `Ω` open and `φ ∈ Φ(K)`, `u D(φ f)` is continuous — `D(φ f) = D f = 0` near
`K` — and vanishes off the support of `φ`. -/
theorem integrable_fantappiePairing {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ) (hf : CliffordContDiffOn 1 f Ω)
    (hDf : ∀ t ∈ Ω, smoothDirac f t = 0) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    Integrable (cliffordCoordinates fun y => u y * smoothDirac (fun z => φ z • f z) y) := by
  obtain ⟨hφs, hφc, hφΩ, V, hV, hKV, hφV⟩ := hφ
  have hF : CliffordContDiffOn 1 (fun z => φ z • f z) univ :=
    (contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφs hΩ hφΩ hf).contDiffOn
  have hDc : Continuous (cliffordCoordinates (smoothDirac fun z => φ z • f z)) :=
    continuousOn_univ.1 (continuousOn_cliffordCoordinates_smoothDirac isOpen_univ hF)
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : t ∈ V
    · have hev : (cliffordCoordinates fun y => u y * smoothDirac (fun z => φ z • f z) y)
          =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hV.mem_nhds ht] with z hz
        rw [cliffordCoordinates_apply, smoothDirac_smul_eq_of_eqOn_one hV hφV hz,
          hDf z (mem_of_tsupport_subset_of_eq_one hφΩ (hφV z hz)), mul_zero, map_zero]
      exact continuousAt_const.congr_of_eventuallyEq hev
    · have htK : t ∈ Kᶜ := fun h => ht (hKV h)
      have hut : ContinuousAt (cliffordCoordinates u) t :=
        hu.continuousAt (hK.isClosed.isOpen_compl.mem_nhds htK)
      rw [cliffordCoordinates_mul_eq]
      exact (((cliffordMulCoord (n + 1)).continuous.continuousAt.comp hut).clm_apply
        hDc.continuousAt)
  · refine hφc.mono' fun t ht => ?_
    by_contra h
    exact ht (by
      rw [cliffordCoordinates_apply, smoothDirac_smul_eq_zero_of_notMem_tsupport h, mul_zero,
        map_zero])

/-- **`T_u` does not depend on the cutoff** [BDS82, 22.4, p. 171]: for `K` compact, `Ω` open,
`u` of class `C¹` off `K` with `u D = 0` there, and `f` monogenic of class `C¹` on `Ω`,
`∫ u D(φ₁ f) = ∫ u D(φ₂ f)` for all `φ₁, φ₂ ∈ Φ(K)`. Green's identity for `ψ f`,
`ψ = φ₁ − φ₂`, against `u` made smooth across `K` where `ψ = 0`. -/
theorem fantappiePairing_eq_of_mem_fantappieCutoffs {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : CliffordContDiffOn 1 u Kᶜ) (huD : ∀ t ∉ K, smoothRightDirac u t = 0)
    (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ₁ φ₂ : EuclideanPoint (n + 1) → ℝ} (h₁ : φ₁ ∈ fantappieCutoffs K Ω)
    (h₂ : φ₂ ∈ fantappieCutoffs K Ω) :
    fantappiePairing u φ₁ f = fantappiePairing u φ₂ f := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have huc : ContinuousOn (cliffordCoordinates u) Kᶜ := hu.continuousOn
  have hI₁ := integrable_fantappiePairing hK hΩ huc hf hDf h₁
  have hI₂ := integrable_fantappiePairing hK hΩ huc hf hDf h₂
  obtain ⟨hφ₁, hφ₁c, hφ₁Ω, V₁, hV₁, hKV₁, hφV₁⟩ := h₁
  obtain ⟨hφ₂, hφ₂c, hφ₂Ω, V₂, hV₂, hKV₂, hφV₂⟩ := h₂
  -- the cutoff `χ`, `1` near `K` with support where `φ₁ = φ₂ = 1`, and `ũ = (1 − χ) u`
  obtain ⟨δ, hδ, -, χ, hχ, -, hχW, -, hχ1⟩ :=
    exists_contDiff_cutoff hK (hV₁.inter hV₂) (subset_inter hKV₁ hKV₂)
  set ũ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y => (1 - χ y) • u y
    with hũdef
  have hũ : CliffordContDiffOn 1 ũ univ := by
    refine contDiffOn_univ.2 (contDiff_iff_contDiffAt.2 fun y => ?_)
    by_cases hy : y ∈ thickening δ K
    · have hev : cliffordCoordinates ũ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isOpen_thickening.mem_nhds hy] with z hz
        rw [cliffordCoordinates_apply, hũdef]
        simp [hχ1 z hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hyK : y ∈ Kᶜ := fun h => hy (self_subset_thickening hδ K h)
      have hcoord : cliffordCoordinates ũ = fun z => (1 - χ z) • cliffordCoordinates u z := by
        funext z; rw [cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
      rw [hcoord]
      exact (contDiffAt_const.sub (hχ.contDiffAt.of_le (by exact_mod_cast le_top))).smul
        ((show ContDiffOn ℝ 1 (cliffordCoordinates u) Kᶜ from hu).contDiffAt (hKo.mem_nhds hyK))
  -- `G = ψ f`, `ψ = φ₁ − φ₂`
  set G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun z => (φ₁ - φ₂) z • f z with hGdef
  have hψs : ContDiff ℝ ∞ (φ₁ - φ₂) := hφ₁.sub hφ₂
  have hψΩ : tsupport (φ₁ - φ₂) ⊆ Ω :=
    (tsupport_sub φ₁ φ₂).trans (union_subset hφ₁Ω hφ₂Ω)
  have hG : CliffordContDiffOn 1 G univ :=
    (contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hψs hΩ hψΩ hf).contDiffOn
  have hGc : HasCompactSupport G := hasCompactSupport_smul_of_hasCompactSupport (hφ₁c.sub hφ₂c) f
  have hF₁ : ContDiff ℝ 1 (cliffordCoordinates fun z => φ₁ z • f z) :=
    contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφ₁ hΩ hφ₁Ω hf
  have hF₂ : ContDiff ℝ 1 (cliffordCoordinates fun z => -(φ₂ z • f z)) := by
    have := contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφ₂ hΩ hφ₂Ω hf
    rw [show cliffordCoordinates (fun z => -(φ₂ z • f z)) =
      -cliffordCoordinates fun z => φ₂ z • f z by funext y; simp [cliffordCoordinates_apply]]
    exact this.neg
  have hDG : ∀ t, smoothDirac G t =
      smoothDirac (fun z => φ₁ z • f z) t - smoothDirac (fun z => φ₂ z • f z) t := by
    intro t
    have hGe : G = fun z => φ₁ z • f z + -(φ₂ z • f z) := by
      funext z; simp only [hGdef, Pi.sub_apply]; rw [sub_smul, sub_eq_add_neg]
    rw [hGe, smoothDirac_add_apply (hF₁.differentiable one_ne_zero t)
      (hF₂.differentiable one_ne_zero t),
      smoothDirac_neg_apply ((contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφ₂
        hΩ hφ₂Ω hf).differentiable one_ne_zero t), ← sub_eq_add_neg]
  -- where `φ₁ = φ₂ = 1`, `G` vanishes nearby
  have hDG0 : ∀ t ∈ V₁ ∩ V₂, smoothDirac G t = 0 := fun t ht =>
    smoothDirac_eq_zero_of_eventuallyEq_zero (by
      filter_upwards [(hV₁.inter hV₂).mem_nhds ht] with z hz
      simp only [hGdef, Pi.sub_apply]; rw [hφV₁ z hz.1, hφV₂ z hz.2, sub_self, zero_smul])
  -- Green's identity: `∫ (ũ D) G + ũ (D G) = 0`, whose first term vanishes
  have hIBP := integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero hũ hG hGc
  have hfirst : ∀ t, smoothRightDirac ũ t * G t = 0 := by
    intro t
    by_cases ht : t ∈ V₁ ∩ V₂
    · rw [hGdef]; simp [hφV₁ t ht.1, hφV₂ t ht.2]
    · have htχ : t ∉ tsupport χ := fun h => ht (hχW h)
      have htK : t ∉ K := fun h => ht ⟨hKV₁ h, hKV₂ h⟩
      have hev : ũ =ᶠ[𝓝 t] u := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 htχ] with z hz
        rw [hũdef]; simp [hz]
      rw [smoothRightDirac_congr_of_eventuallyEq hev, huD t htK, zero_mul]
  have hũG : ∀ t, ũ t * smoothDirac G t = u t * smoothDirac G t := by
    intro t
    by_cases ht : t ∈ V₁ ∩ V₂
    · rw [hDG0 t ht, mul_zero, mul_zero]
    · have htχ : χ t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => ht (hχW h)
      rw [hũdef]; simp [htχ]
  have hzero : ∫ t, cliffordCoordinates (fun y => u y * smoothDirac G y) t = 0 := by
    rw [← hIBP]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [cliffordCoordinates_apply]
    rw [hfirst, zero_add, hũG]
  have hsplit : (fun t => cliffordCoordinates (fun y => u y * smoothDirac G y) t) =
      fun t => cliffordCoordinates (fun y => u y * smoothDirac (fun z => φ₁ z • f z) y) t -
        cliffordCoordinates (fun y => u y * smoothDirac (fun z => φ₂ z • f z) y) t := by
    funext t
    simp only [cliffordCoordinates_apply]
    rw [hDG, mul_sub, map_sub]
  rw [hsplit, integral_sub hI₁ hI₂, sub_eq_zero] at hzero
  exact hzero

/-- **`T_{u₁} − T_{u₂} = T_{u₁ − u₂}`** [BDS82, 22.11, p. 176]: the pairing is additive in `u`
for `u₁, u₂` continuous off `K`. -/
theorem fantappiePairing_sub {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u₁ u₂ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu₁ : ContinuousOn (cliffordCoordinates u₁) Kᶜ)
    (hu₂ : ContinuousOn (cliffordCoordinates u₂) Kᶜ) (hf : CliffordContDiffOn 1 f Ω)
    (hDf : ∀ t ∈ Ω, smoothDirac f t = 0) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    fantappiePairing (fun y => u₁ y - u₂ y) φ f =
      fantappiePairing u₁ φ f - fantappiePairing u₂ φ f := by
  rw [fantappiePairing, fantappiePairing, fantappiePairing,
    ← integral_sub (integrable_fantappiePairing hK hΩ hu₁ hf hDf hφ)
      (integrable_fantappiePairing hK hΩ hu₂ hf hDf hφ)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  rw [sub_mul, map_sub]

/-- **`T_{a u} = a T_u`** [BDS82, 22.9, p. 174]: left multiplication of `u` by a constant
`a ∈ Cl_{0,n+1}` passes through the pairing, in coordinates, for `u` continuous off `K` — the
pairing is left `Cl_{0,n+1}`-linear in `u`, whence, with `fantappiePairing_sub`, the
representatives of the zero functional form a left submodule. -/
theorem fantappiePairing_mul_left {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ) (hf : CliffordContDiffOn 1 f Ω)
    (hDf : ∀ t ∈ Ω, smoothDirac f t = 0) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) (a : EuclideanCliffordAlgebra (n + 1)) :
    fantappiePairing (fun y => a * u y) φ f =
      cliffordMulCoord (n + 1) (euclideanCliffordCoordinateEquiv (n + 1) a)
        (fantappiePairing u φ f) := by
  rw [fantappiePairing, fantappiePairing,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_fantappiePairing hK hΩ hu hf hDf hφ)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  rw [cliffordMulCoord_apply, mul_assoc]

/-- **`T_{u₁} = T_{u₂}` if and only if `u₁ − u₂` represents the zero functional**
[BDS82, 22.11, p. 176], for one cutoff `φ ∈ Φ(K)` and all `f` monogenic in `Ω`. -/
theorem fantappiePairing_eq_iff_sub_eq_zero {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    {u₁ u₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu₁ : ContinuousOn (cliffordCoordinates u₁) Kᶜ)
    (hu₂ : ContinuousOn (cliffordCoordinates u₂) Kᶜ) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    (∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) →
        fantappiePairing u₁ φ f = fantappiePairing u₂ φ f) ↔
    ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) →
        fantappiePairing (fun y => u₁ y - u₂ y) φ f = 0 := by
  refine forall_congr' fun f => imp_congr_right fun hf => imp_congr_right fun hDf => ?_
  rw [fantappiePairing_sub hK hΩ hu₁ hu₂ hf hDf hφ, sub_eq_zero]

/-- **The indicatrix of Fantappiè of the point evaluation** [BDS82, 22.7, p. 173], the case
`β = 0`: for `a ∈ K` and `φ ∈ Φ(K)`, `f(a) = ∫ E(a − t) D(φ f)(t) dt` for `f` of class `C¹` on
`Ω` — so `δ_a` has the indicatrix `E(a − ·)`, by the representation formula
[BDS82, 17.12, p. 148]. -/
theorem cliffordCoordinates_eq_fantappiePairing_fundamentalSolution
    {K Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f Ω)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) {a : EuclideanPoint (n + 1)}
    (ha : a ∈ K) :
    cliffordCoordinates f a =
      fantappiePairing (fun t => fundamentalSolution (n + 1) (a - t)) φ f := by
  obtain ⟨hφs, hφc, hφΩ, V, -, hKV, hφV⟩ := hφ
  exact cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_smul hΩ hf hφs hφc
    hφΩ (hφV a (hKV ha))

/-- **A `u` vanishing off a compact set represents the zero functional** [BDS82, 22.10, p. 175],
the direction "if", for a cutoff `φ` equal to `1` on an open neighbourhood `V` of the compact `K'`
off which `u = 0` (the source's `φ ∈ Φ_{i₀}`): `∫ u D(φ f) = 0` for every `f` monogenic in `Ω`,
since `D(φ f) = D f = 0` on `V` and `u = 0` off it. -/
theorem fantappiePairing_eq_zero_of_eq_zero_off {Ω V K' : Set (EuclideanPoint (n + 1))}
    (hV : IsOpen V) (hK'V : K' ⊆ V)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hu0 : ∀ t ∉ K', u t = 0)
    (hDf : ∀ t ∈ Ω, smoothDirac f t = 0) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφΩ : tsupport φ ⊆ Ω) (hφV : ∀ y ∈ V, φ y = 1) :
    fantappiePairing u φ f = 0 := by
  rw [fantappiePairing]
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
  rw [cliffordCoordinates_apply]
  by_cases ht : t ∈ V
  · rw [smoothDirac_smul_eq_of_eqOn_one hV hφV ht,
      hDf t (mem_of_tsupport_subset_of_eq_one hφΩ (hφV t ht)), mul_zero, map_zero]
  · rw [hu0 t fun h => ht (hK'V h), zero_mul, map_zero]

/-- **A `u` vanishing off a larger compact set annihilates through every cutoff**
[BDS82, 22.10, p. 175, with the remark after 22.9, p. 174]: for `K ⊆ K' ⊆ Ω` compact, `u` of
class `C¹` and right monogenic off `K` with `u = 0` off `K'`, `∫ u D(φ f) = 0` for every
`φ ∈ Φ(K)` and `f` monogenic in `Ω` — a cutoff of `Φ(K')` gives `0`, and by 22.4 all cutoffs of
`Φ(K)` give the same value. -/
theorem fantappiePairing_eq_zero_of_mem_of_eq_zero_off {K K' Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hK' : IsCompact K') (hΩ : IsOpen Ω) (hKK' : K ⊆ K') (hK'Ω : K' ⊆ Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : CliffordContDiffOn 1 u Kᶜ) (huD : ∀ t ∉ K, smoothRightDirac u t = 0)
    (hu0 : ∀ t ∉ K', u t = 0) (hf : CliffordContDiffOn 1 f Ω)
    (hDf : ∀ t ∈ Ω, smoothDirac f t = 0) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    fantappiePairing u φ f = 0 := by
  obtain ⟨δ, hδ, -, φ', hφ's, hφ'c, hφ'Ω, -, hφ'1⟩ := exists_contDiff_cutoff hK' hΩ hK'Ω
  have hφ' : φ' ∈ fantappieCutoffs K Ω :=
    ⟨hφ's, hφ'c, hφ'Ω, thickening δ K', isOpen_thickening,
      hKK'.trans (self_subset_thickening hδ K'), hφ'1⟩
  rw [fantappiePairing_eq_of_mem_fantappieCutoffs hK hΩ hu huD hf hDf hφ hφ']
  exact fantappiePairing_eq_zero_of_eq_zero_off isOpen_thickening
    (self_subset_thickening hδ K') hu0 hDf hφ'Ω hφ'1

end CliffordAnalysis
