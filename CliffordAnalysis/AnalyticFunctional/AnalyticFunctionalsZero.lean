/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsSurjective
public import CliffordAnalysis.FunctionTheory.Runge

/-!
# The indicatrices of the zero functional

The direction "only if" of [BDS82, 22.10, pp. 174–176], in the model `ℝ^{n+1}` with
`Cl_{0,n+1}`, `n + 1 ≥ 2`: an indicatrix `u` off `K` — right monogenic of class `C¹` off the
compact `K` and regular at infinity — with `∫ u D(φ f) = 0` for one cutoff `φ ∈ Φ(K)` and every
`f` monogenic in `Ω` (the source's `u ∈ L^j_(1)` [BDS82, 22.9, p. 174]) vanishes outside a
compact subset of `Ω`. With the direction "if" (`AnalyticFunctional/AnalyticFunctionals.lean`) this is the
characterization of the representatives of the zero functional.

## Main results

* `cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution_of_tendsto` — the
  representation formula outside a compact set, on the right [BDS82, 17.14 with 17.17,
  p. 149]: for `g` of class `C¹` on `ℝ^{n+1}`, right monogenic off a compact set and vanishing
  at infinity, `g(x) = ∫ (g D)(y) E(x − y) dy`; by reversion.
* `cliffordCoordinates_eq_neg_fantappiePairing_fundamentalSolution_sub` — **the value of an
  indicatrix outside the cutoff**: for `u` an indicatrix off `K`, `φ ∈ Φ(K)` and `a ∉ supp φ`,
  `u(a) = −∫ u(t) D(φ(t) E(a − t)) dt = ∫ u(t) D(E(t − a) φ(t)) dt` — the last display of the
  proof of [BDS82, 22.10, pp. 175–176], with `(1 − φ) u` in place of the source's `u ψ`.
* `eq_zero_of_forall_fantappiePairing_eq_zero` — **the step `u(a) = 0`** [BDS82, 22.10,
  pp. 175–176]: if `∫ u D(φ f) = 0` for every `f` monogenic near `supp φ` (the source's
  `f* ∈ M_(r)(K_{i₀}; A)`), then `u = 0` off `supp φ`, taking `f = E(a − ·)`.
* `exists_isCompact_eq_zero_off_of_forall_fantappiePairing_eq_zero` — **the direction "only if"
  of 22.10** [BDS82, 22.10, pp. 174–176]: if `∫ u D(φ f) = 0` for every `f` monogenic in `Ω`,
  then `u = 0` off a compact `K'` with `supp φ ⊆ K' ⊆ Ω`; `E(a − ·)`, `a ∉ K'`, is a uniform
  limit on `K'` of functions monogenic in `Ω` by Runge's theorem with poles off `Ω`
  [BDS82, 18.7, p. 154], on a compact `K'` whose bounded holes meet `ℝ^{n+1} ∖ Ω`
  [BDS82, 18.10 (i), pp. 155–156], and `T_u` is continuous [BDS82, 22.5, p. 172].
* `exists_fantappieCutoffs_forall_fantappiePairing_eq_zero_iff` — **Proposition 22.10**
  [BDS82, 22.10, pp. 174–176]: `u ∈ L_(1)` if and only if `u` vanishes outside a compact subset
  of `Ω` containing `K`.

## Deviations from the source

The source states 22.10 for the compact exhaustion `(K_j)` of `Ω` of
[BDS82, 18.10, pp. 155–156] and finds `i₀ > j` with `supp φ ⊆ K̊_{i₀}`; here no exhaustion is
fixed and `K'` is the compact of 18.10 (i) built around `supp φ`, which is what the density
step uses: the source's density of `M_(r)(Ω; A)` in `M_(r)(K_{i₀}; A)` is applied to the
single function `E(a − ·)`, by Runge's theorem with poles in `ℝ^{n+1} ∖ Ω`, and only uniform
convergence on `supp φ` is used — `D(φ h) = (D φ) h` for `h` monogenic, so no derivatives of
the approximants enter. The source pairs with `E(t − a)`, here with `E(a − t) = −E(t − a)`.
Regularity at infinity is read as vanishing at infinity (`IsFantappieIndicatrix`), as in
`AnalyticFunctional/AnalyticFunctionalsSurjective.lean`; the source's Green's identity and asymptotic
extension `u ψ` give way to the representation formula outside a compact set [BDS82, 17.14,
p. 149] for `(1 − φ) u`, of class `C¹` on `ℝ^{n+1}` with `((1 − φ) u) D = −u (D φ)`, so
that no second cutoff `ψ` is needed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The representation formula outside a compact set, on the right -/

/-- **A `C¹` function right monogenic outside a compact set and vanishing at infinity is
`(g D) ⋆ E`** [BDS82, 17.14 with 17.17, p. 149], on the right: for `g` of class `C¹` on
`ℝ^{n+1}` with `g D = 0` off a compact `H` and `g → 0` at infinity,
`g(x) = ∫ (g D)(y) E(x − y) dy`; by reversion from
`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_tendsto`. -/
theorem cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution_of_tendsto
    {H : Set 𝕏} (hH : IsCompact H) {g : 𝕏 → 𝔸} (hg : CliffordContDiffOn 1 g univ)
    (hD : ∀ y ∉ H, smoothRightDirac g y = 0)
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) (x : 𝕏) :
    cliffordCoordinates g x =
      ∫ y, cliffordCoordinates (fun y => smoothRightDirac g y * fundamentalSolution (n + 1) (x - y))
        y := by
  set R := reverseCoordEquiv (n + 1)
  have hgc : ContDiffOn ℝ 1 (cliffordCoordinates g) univ := hg
  have hrev : ∀ z : 𝔸, R (𝔈 z) = 𝔈 (CliffordAlgebra.reverse z) := fun z => by
    show 𝔈 (CliffordAlgebra.reverse ((𝔈).symm (𝔈 z))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hd : ∀ y, DifferentiableAt ℝ (cliffordCoordinates g) y := fun y =>
    CliffordContDiffOn.differentiableAt hgc isOpen_univ (mem_univ y)
  have hg' : CliffordContDiffOn 1 (smoothReverse g) univ := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact R.contDiff.comp_contDiffOn hgc
  have hD' : ∀ y ∉ H, smoothDirac (smoothReverse g) y = 0 := fun y hy => by
    have h := congrArg CliffordAlgebra.reverse (smoothRightDirac_apply_eq_reverse (hd y))
    rw [CliffordAlgebra.reverse_reverse, hD y hy, map_zero] at h
    exact h.symm
  have hlim' : Tendsto (cliffordCoordinates (smoothReverse g)) (cocompact _) (𝓝 0) := by
    rw [cliffordCoordinates_smoothReverse]
    simpa using (R.continuous.tendsto 0).comp hlim
  have hL := cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_tendsto hH
    hg' hD' hlim' x
  have hx : cliffordCoordinates g x = R (cliffordCoordinates (smoothReverse g) x) := by
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hrev]
    simp [smoothReverse]
  rw [hx, hL, ← R.integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinates_apply]
  rw [hrev, CliffordAlgebra.reverse.map_mul, reverse_fundamentalSolution,
    ← smoothRightDirac_apply_eq_reverse (hd y)]

/-! ## The value of an indicatrix outside the cutoff -/

/-- **`((1 − φ) u) D = −u (D φ)`** off `K`, for `u` right monogenic of class `C¹` there and `φ`
smooth: the product rule, with the real factor central. -/
theorem smoothRightDirac_one_sub_smul_eq {K : Set 𝕏} (hK : IsClosed K) {u : 𝕏 → 𝔸}
    (hu : CliffordContDiffOn 1 u Kᶜ) (huD : ∀ t ∉ K, smoothRightDirac u t = 0)
    {φ : 𝕏 → ℝ} (hφs : ContDiff ℝ ∞ φ) {y : 𝕏} (hy : y ∉ K) :
    smoothRightDirac (fun z => (1 - φ z) • u z) y =
      -(u y * smoothDirac (fun z => φ z • (1 : 𝔸)) y) := by
  have hφ1 : ContDiff ℝ 1 φ := hφs.of_le (by exact_mod_cast le_top)
  have hφd : DifferentiableAt ℝ φ y := hφ1.differentiable one_ne_zero y
  have hψd : DifferentiableAt ℝ (fun z => 1 - φ z) y := (differentiableAt_const _).sub hφd
  have hud : DifferentiableAt ℝ (cliffordCoordinates u) y :=
    ((show ContDiffOn ℝ 1 (cliffordCoordinates u) Kᶜ from hu).contDiffAt
      (hK.isOpen_compl.mem_nhds hy)).differentiableAt one_ne_zero
  have hAd : DifferentiableAt ℝ
      (cliffordCoordinates fun z => (1 - φ z) • (1 : 𝔸)) y := by
    have h : (cliffordCoordinates fun z => (1 - φ z) • (1 : 𝔸)) =
        fun z => (1 - φ z) • 𝔈 1 := by
      funext z; rw [cliffordCoordinates_apply, map_smul]
    rw [h]; exact hψd.smul_const _
  have hmul : (fun z => (1 - φ z) • u z) = fun z => ((1 - φ z) • (1 : 𝔸)) * u z := by
    funext z; rw [smul_mul_assoc, one_mul]
  have hu0 := huD y hy
  simp only [smoothRightDirac] at hu0
  rw [hmul]
  simp only [smoothRightDirac, smoothDirac]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hsum : ∑ i : Fin (n + 1), smoothPartial i (fun z => ((1 - φ z) • (1 : 𝔸)) * u z) y *
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) =
      ∑ i : Fin (n + 1), (smoothPartial i (fun z => (1 - φ z) • (1 : 𝔸)) y * u y *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)) +
      (1 - φ y) • ∑ i : Fin (n + 1), smoothPartial i u y *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smoothPartial_mul_apply i hAd hud, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [hsum, hu0, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_smul_one_eq_fderiv i hψd, smoothPartial_smul_one_eq_fderiv i hφd,
    fderiv_const_sub]
  simp only [neg_apply, neg_smul, neg_mul, smul_eq_mul, mul_smul_comm,
    smul_mul_assoc, one_mul, mul_one]

/-- A cutoff of `Φ(K)` is `1` on `K`, so `K ⊆ supp φ`. -/
theorem subset_tsupport_of_mem_fantappieCutoffs {K Ω : Set 𝕏} {φ : 𝕏 → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) : K ⊆ tsupport φ := by
  obtain ⟨-, -, -, V, -, hKV, hφV⟩ := hφ
  exact fun y hy => subset_tsupport φ (by
    rw [Function.mem_support, hφV y (hKV hy)]; exact one_ne_zero)

/-- **The value of an indicatrix outside the cutoff** [BDS82, 22.10, pp. 175–176]: for `u` an
indicatrix off the compact `K` (right monogenic of class `C¹` off `K`, vanishing at infinity),
`φ ∈ Φ(K)` and `a ∉ supp φ`, `u(a) = −∫ u(t) D(φ(t) E(a − t)) dt`, that is
`u(a) = ∫ u(t) D(E(t − a) φ(t)) dt` as in the last display of the proof. The representation
formula outside a compact set for `g = (1 − φ) u`, of class `C¹` on `ℝ^{n+1}`, equal to `u` off
`supp φ`, with `g D = −u (D φ)` and `D(φ E(a − ·)) = (D φ) E(a − ·)`. -/
theorem cliffordCoordinates_eq_neg_fantappiePairing_fundamentalSolution_sub {K Ω : Set 𝕏}
    (hK : IsCompact K) {u : 𝕏 → 𝔸} (hu : IsFantappieIndicatrix K u) {φ : 𝕏 → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) {a : 𝕏} (ha : a ∉ tsupport φ) :
    cliffordCoordinates u a =
      -fantappiePairing u φ (fun t => fundamentalSolution (n + 1) (a - t)) := by
  have hKt := subset_tsupport_of_mem_fantappieCutoffs hφ
  obtain ⟨hφs, hφc, -, V, hV, hKV, hφV⟩ := hφ
  obtain ⟨hu1, huD, hulim⟩ := hu
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  set g : 𝕏 → 𝔸 := fun z => (1 - φ z) • u z with hgdef
  have hg0 : ∀ y ∈ V, g =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hV.mem_nhds hy] with z hz
    rw [hgdef]; simp [hφV z hz]
  have hgu : ∀ y ∉ tsupport φ, g =ᶠ[𝓝 y] u := fun y hy => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    rw [hgdef]; simp [hz]
  have hg : CliffordContDiffOn 1 g univ := by
    refine contDiffOn_univ.2 (contDiff_iff_contDiffAt.2 fun y => ?_)
    by_cases hy : y ∈ V
    · have hev : cliffordCoordinates g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hg0 y hy] with z hz
        rw [cliffordCoordinates_apply, hz, map_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hyK : y ∈ Kᶜ := fun h => hy (hKV h)
      have hcoord : cliffordCoordinates g = fun z => (1 - φ z) • cliffordCoordinates u z := by
        funext z; rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hgdef, map_smul]
      rw [hcoord]
      exact (contDiffAt_const.sub (hφs.contDiffAt.of_le (by exact_mod_cast le_top))).smul
        ((show ContDiffOn ℝ 1 (cliffordCoordinates u) Kᶜ from hu1).contDiffAt (hKo.mem_nhds hyK))
  have hgD : ∀ y ∉ tsupport φ, smoothRightDirac g y = 0 := fun y hy => by
    rw [smoothRightDirac_congr_of_eventuallyEq (hgu y hy)]
    exact huD y fun h => hy (hKt h)
  have hglim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0) := by
    refine hulim.congr' ?_
    filter_upwards [hφc.isCompact.compl_mem_cocompact] with z hz
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hgdef]
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hrep := cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution_of_tendsto
    hφc.isCompact hg hgD hglim a
  have hga : g a = u a := by
    rw [hgdef]; simp [image_eq_zero_of_notMem_tsupport ha]
  have hDg : ∀ y, smoothRightDirac g y =
      -(u y * smoothDirac (fun z => φ z • (1 : 𝔸)) y) := fun y => by
    by_cases hy : y ∈ V
    · have hD1 : smoothDirac (fun z => φ z • (1 : 𝔸)) y = 0 := by
        rw [smoothDirac_congr_of_eventuallyEq (g := fun _ => (1 : 𝔸)) (by
          filter_upwards [hV.mem_nhds hy] with z hz
          rw [hφV z hz, one_smul])]
        simp [smoothDirac, smoothPartial_const]
      rw [hD1, mul_zero, neg_zero, smoothRightDirac_congr_of_eventuallyEq (hg0 y hy)]
      simp [smoothRightDirac, smoothPartial_const]
    · exact smoothRightDirac_one_sub_smul_eq hK.isClosed hu1 huD hφs fun h => hy (hKV h)
  have hsupp : tsupport φ ⊆ {a}ᶜ := fun x hx hxa => ha ((mem_singleton_iff.1 hxa) ▸ hx)
  rw [fantappiePairing_eq_integral_mul_smoothDirac_mul isOpen_compl_singleton
    (cliffordContDiffOn_fundamentalSolution_sub a)
    (fun t ht => smoothDirac_fundamentalSolution_sub ht) hφs hsupp u,
    ← integral_neg, cliffordCoordinates_apply, ← hga, ← cliffordCoordinates_apply, hrep]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinates_apply]
  rw [hDg y, neg_mul, map_neg]

/-- `u(a) = 0` when `∫ u D(φ E(a − ·)) = 0`, `a ∉ supp φ`. -/
private theorem eq_zero_of_fantappiePairing_fundamentalSolution_sub_eq_zero {K Ω : Set 𝕏}
    (hK : IsCompact K) {u : 𝕏 → 𝔸} (hu : IsFantappieIndicatrix K u) {φ : 𝕏 → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) {a : 𝕏} (ha : a ∉ tsupport φ)
    (h0 : fantappiePairing u φ (fun t => fundamentalSolution (n + 1) (a - t)) = 0) : u a = 0 := by
  have h := cliffordCoordinates_eq_neg_fantappiePairing_fundamentalSolution_sub hK hu hφ ha
  rw [h0, neg_zero, cliffordCoordinates_apply] at h
  exact (𝔈).injective (by rw [h, map_zero])

/-- **The step `u(a) = 0`** [BDS82, 22.10, pp. 175–176]: for `u` an indicatrix off the compact
`K` and `φ ∈ Φ(K)` such that `∫ u D(φ f) = 0` for every `f` monogenic of class `C¹` on an open
neighbourhood of `supp φ` (the source's `f* ∈ M_(r)(K_{i₀}; A)`), `u = 0` off `supp φ`: take
`f = E(a − ·)`, monogenic off `a`. -/
theorem eq_zero_of_forall_fantappiePairing_eq_zero {K Ω : Set 𝕏} (hK : IsCompact K)
    {u : 𝕏 → 𝔸} (hu : IsFantappieIndicatrix K u) {φ : 𝕏 → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω)
    (h0 : ∀ U : Set 𝕏, IsOpen U → tsupport φ ⊆ U → ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f U →
      (∀ t ∈ U, smoothDirac f t = 0) → fantappiePairing u φ f = 0)
    {a : 𝕏} (ha : a ∉ tsupport φ) : u a = 0 := by
  have hsupp : tsupport φ ⊆ {a}ᶜ := fun x hx hxa => ha ((mem_singleton_iff.1 hxa) ▸ hx)
  exact eq_zero_of_fantappiePairing_fundamentalSolution_sub_eq_zero hK hu hφ ha
    (h0 {a}ᶜ isOpen_compl_singleton hsupp _ (cliffordContDiffOn_fundamentalSolution_sub a)
      fun t ht => smoothDirac_fundamentalSolution_sub ht)

/-- **The direction "only if" of Proposition 22.10** [BDS82, 22.10, pp. 174–176], `n + 1 ≥ 2`:
for `u` an indicatrix off the compact `K`, `Ω` open and `φ ∈ Φ(K)` such that `∫ u D(φ f) = 0`
for every `f` monogenic of class `C¹` in `Ω` (`u ∈ L_(1)`, [BDS82, 22.9, p. 174]), `u = 0`
outside a compact `K'` with `supp φ ⊆ K' ⊆ Ω`. `K'` is the compact of [BDS82, 18.10 (i),
pp. 155–156] around `supp φ`, whose bounded holes meet `ℝ^{n+1} ∖ Ω`; for `a ∉ K'`, `E(a − ·)`
is a uniform limit on `K'` of functions monogenic in `Ω` (Runge's theorem with poles off `Ω`,
[BDS82, 18.7, p. 154], as in the proof of [BDS82, 18.9, p. 155]), so `∫ u D(φ E(a − ·)) = 0`
by the continuity of `T_u` [BDS82, 22.5, p. 172], and `u(a) = 0` by
`cliffordCoordinates_eq_neg_fantappiePairing_fundamentalSolution_sub`. -/
theorem exists_isCompact_eq_zero_off_of_forall_fantappiePairing_eq_zero (hn : 2 ≤ n + 1)
    {K Ω : Set 𝕏} (hK : IsCompact K) (hΩ : IsOpen Ω) {u : 𝕏 → 𝔸}
    (hu : IsFantappieIndicatrix K u) {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    (h0 : ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) →
      fantappiePairing u φ f = 0) :
    ∃ K' : Set 𝕏, IsCompact K' ∧ tsupport φ ⊆ K' ∧ K' ⊆ Ω ∧ ∀ t ∉ K', u t = 0 := by
  obtain ⟨hφs, hφc, hφΩ, V, hV, hKV, hφV⟩ := id hφ
  -- the compact `K'` of 18.10 (i), in the model `EuclideanSpace`
  have hLc : IsCompact (𝔢 ⁻¹' tsupport φ) :=
    (𝔢).toHomeomorph.isCompact_preimage.2 hφc.isCompact
  obtain ⟨K'', hK''c, hLK'', hK''Ω, hholes⟩ := exists_isCompact_superset_forall_isBounded hLc
    (hΩ.preimage (𝔢).continuous) (preimage_mono hφΩ)
  have hsymm : ∀ x ∈ tsupport φ, (𝔢).symm x ∈ K'' := fun x hx =>
    hLK'' (show 𝔢 ((𝔢).symm x) ∈ tsupport φ by rwa [ContinuousLinearEquiv.apply_symm_apply])
  refine ⟨𝔢 '' K'', hK''c.image (𝔢).continuous, fun x hx => ⟨(𝔢).symm x, hsymm x hx, by simp⟩,
    by rintro _ ⟨y, hy, rfl⟩; exact hK''Ω hy, fun a ha => ?_⟩
  have ha' : a ∉ tsupport φ := fun h => ha ⟨(𝔢).symm a, hsymm a h, by simp⟩
  have hKU : K'' ⊆ 𝔢 ⁻¹' {a}ᶜ := fun y hy hya => ha ⟨y, hy, mem_singleton_iff.1 hya⟩
  -- Runge's theorem with poles off `Ω`
  have happ : ∀ s : ℕ, ∃ g : 𝕏 → 𝔸, CliffordContDiffOn 1 g Ω ∧
      (∀ t ∈ Ω, smoothDirac g t = 0) ∧ ∀ x ∈ K'',
        ‖cliffordCoordinatesL2 (fun t => fundamentalSolution (n + 1) (a - t)) x -
          cliffordCoordinatesL2 g x‖ < 1 / ((s : ℝ) + 1) := fun s => by
    obtain ⟨T, hTS, g, hg1, hgD,
        hgK⟩ := exists_norm_sub_lt_of_mem_connectedComponentIn (S := (𝔢 ⁻¹' Ω)ᶜ) hn
      hK''c hholes isOpen_compl_singleton hKU (cliffordContDiffOn_fundamentalSolution_sub a)
      (fun t ht => smoothDirac_fundamentalSolution_sub ht) Nat.one_div_pos_of_nat
    have hsub : Ω ⊆ (𝔢 '' (T : Set 𝔼))ᶜ := by
      rintro x hx ⟨t, ht, rfl⟩
      exact hTS ht hx
    exact ⟨g, hg1.mono hsub, fun t ht => hgD (hsub ht), hgK⟩
  choose gs hgs1 hgsD hgsK using happ
  -- passage to the limit in `T_u`
  have hW : IsOpen (Ω ∩ {a}ᶜ) := hΩ.inter isOpen_compl_singleton
  have hφW : φ ∈ fantappieCutoffs K (Ω ∩ {a}ᶜ) :=
    ⟨hφs, hφc, subset_inter hφΩ fun x hx hxa => ha' ((mem_singleton_iff.1 hxa) ▸ hx), V, hV,
      hKV, hφV⟩
  have hlim : TendstoUniformlyOn (fun s => cliffordCoordinates (gs s))
      (cliffordCoordinates fun t => fundamentalSolution (n + 1) (a - t)) atTop
      (tsupport φ \ V) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with s hs x hx
    have h := hgsK s ((𝔢).symm x) (hsymm x hx.1)
    simp only [cliffordCoordinatesL2, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [dist_eq_norm]
    exact (h.trans_le (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hs 1))).trans hN
  have hT := tendsto_fantappiePairing_of_tendstoUniformlyOn_right hK hW hV hu.1.continuousOn hφW
    hφV ((cliffordContDiffOn_fundamentalSolution_sub a).mono inter_subset_right)
    (fun t ht => smoothDirac_fundamentalSolution_sub ht.2)
    (fun s => (hgs1 s).mono inter_subset_left) (fun s t ht => hgsD s t ht.1) hlim
  exact eq_zero_of_fantappiePairing_fundamentalSolution_sub_eq_zero hK hu hφ ha'
    (tendsto_nhds_unique hT (tendsto_const_nhds.congr fun s => (h0 _ (hgs1 s) (hgsD s)).symm))

/-- **Proposition 22.10** [BDS82, 22.10, pp. 174–176], `n + 1 ≥ 2`: for `K` compact, `Ω` open
and `u` an indicatrix off `K`, `u ∈ L_(1)` — `∫ u D(φ f) = 0` for some `φ ∈ Φ(K)` and
every `f` monogenic of class `C¹` in `Ω` — if and only if `u` vanishes outside a compact `K'`
with `K ⊆ K' ⊆ Ω`. "If" is `fantappiePairing_eq_zero_of_eq_zero_off` for a cutoff of `Φ(K')`,
"only if" `exists_isCompact_eq_zero_off_of_forall_fantappiePairing_eq_zero`. -/
theorem exists_fantappieCutoffs_forall_fantappiePairing_eq_zero_iff (hn : 2 ≤ n + 1)
    {K Ω : Set 𝕏} (hK : IsCompact K) (hΩ : IsOpen Ω) {u : 𝕏 → 𝔸}
    (hu : IsFantappieIndicatrix K u) :
    (∃ φ ∈ fantappieCutoffs K Ω, ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Ω →
      (∀ t ∈ Ω, smoothDirac f t = 0) → fantappiePairing u φ f = 0) ↔
    ∃ K' : Set 𝕏, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Ω ∧ ∀ t ∉ K', u t = 0 := by
  constructor
  · rintro ⟨φ, hφ, h0⟩
    obtain ⟨K', hK', hφK', hK'Ω, hu0⟩ :=
      exists_isCompact_eq_zero_off_of_forall_fantappiePairing_eq_zero hn hK hΩ hu hφ h0
    exact ⟨K', hK', (subset_tsupport_of_mem_fantappieCutoffs hφ).trans hφK', hK'Ω, hu0⟩
  · rintro ⟨K', hK', hKK', hK'Ω, hu0⟩
    obtain ⟨δ, hδ, -, φ, hφs, hφc, hφΩ, -, hφ1⟩ := exists_contDiff_cutoff hK' hΩ hK'Ω
    refine ⟨φ, ⟨hφs, hφc, hφΩ, thickening δ K', isOpen_thickening,
      hKK'.trans (self_subset_thickening hδ K'), hφ1⟩, fun f _ hDf => ?_⟩
    exact fantappiePairing_eq_zero_of_eq_zero_off isOpen_thickening
      (self_subset_thickening hδ K') hu0 hDf hφΩ hφ1

end CliffordAnalysis
