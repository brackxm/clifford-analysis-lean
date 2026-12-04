/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsZero

/-!
# The pairing of Theorem 5.3.2 between `M_{l,0}(ℝ^{n+1} ∖ K)` and `M_r(K)`

[DSS92, II.5.3.2, Theorem 5.3.2, p. 272], read at the level of functions, without topologies, in
the model `ℝ^{n+1}` with `Cl_{0,n+1}`. The source pairs `f ∈ M_{l,0}(ℝ^m ∖ K)` — left monogenic
off the compact `K` and vanishing at infinity — with `g ∈ M_r(K)` — right monogenic near `K` —
by `B(f)[g] = ∫_{∂U} g dσ f`, `U` a suitable neighbourhood of `K`. Here `∂U` is replaced by a
cutoff: for `φ ∈ Φ(K)` (`fantappieCutoffs`: smooth, compactly supported where `g` is right
monogenic, `1` near `K`), `B(f)[g] = −∫ g (D φ) f`, the integrand living where `φ` is not
locally constant, off `K`.

* `IsLaurentDualFunction` — `M_{l,0}(ℝ^{n+1} ∖ K)`: `C¹` and left monogenic off `K`, vanishing at
  infinity.
* `laurentPairing` — `B(f)[g] = −∫ g (D φ) f`, in coordinates.
* `laurentPairing_eq_neg_fantappiePairing` — **reversion** turns it into the pairing of analytic
  functionals of [BDS82, 22.4, p. 170]: `B(f)[g]˜ = −T_{f̃} g̃` (`reverse_smoothDirac_smul_one`:
  `D φ` is a vector), with `smoothReverse_of_smoothRightDirac`, `smoothReverse_of_smoothDirac`,
  `IsLaurentDualFunction.isFantappieIndicatrix` and the coordinate identities
  `reverseCoordEquiv_euclideanCliffordCoordinateEquiv`, `reverseCoordEquiv_reverseCoordEquiv`.
* `laurentPairing_eq_of_mem_fantappieCutoffs` — **`B(f)[g]` does not depend on the cutoff**
  [BDS82, 22.4, p. 171], the source's "suitable neighbourhood".
* `laurentPairing_eq_ballFluxMul` — **it is the flux `∫_{∂U} g dσ f`** for `U` a ball about `K`
  on which `φ = 1` [BDS82, 22.8, p. 174].
* `cliffordCoordinates_eq_laurentPairing_fundamentalSolution_sub` — **the Cauchy transform
  inverts `B`**: `f(x) = B(f)[E(x − ·)]` for `x` off the support of the cutoff, the source's
  `B⁻¹ = T ↦ ⟨T, E(x − ·)⟩` at the level of functions.
* `eq_zero_of_forall_laurentPairing_eq_zero` — **`B` is injective**: if `B(f)[g] = 0` for every
  `g` right monogenic near `K`, then `f = 0` off `K` [BDS82, 22.10, pp. 175–176, the step
  `u(a) = 0`]; `eqOn_of_forall_laurentPairing_eq` for two functions, through
  `laurentPairing_sub` and `IsLaurentDualFunction.sub`.
* `isLaurentDualFunction_fundamentalSolution_sub`,
  `cliffordCoordinates_eq_neg_laurentPairing_fundamentalSolution` — **the point evaluations**:
  for `a ∈ K`, `E(a − ·) ∈ M_{l,0}(ℝ^{n+1} ∖ K)` and `g(a) = −B(E(a − ·))[g]`
  [BDS82, 22.7, p. 173]; so `B(f)[g] = 0` for all `f` forces `g = 0` on `K`
  (`eqOn_zero_of_forall_laurentPairing_eq_zero`).

## Deviations from the source

The source's `∂U` is a smooth boundary around `K` and the topologies (uniform convergence on compact
sets, the inductive limit `M_r(K)` and its strong dual) are not formalized; here the boundary
integral is the cutoff integral `−∫ g (D φ) f`, equal to the flux through any sphere on which `φ =
1` inside. The functions are of class `C¹` rather than smooth. Separation on the `g` side is proved
here on `K` only; `g = 0` near `K` (as an element of `M_r(K)`) is
`exists_isOpen_eqOn_zero_of_forall_laurentPairing_eq_zero` of
`GeneralizedTaylor/LaurentPairingGerm.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- **`M_{l,0}(ℝ^{n+1} ∖ K)`** [DSS92, II.5.3.2, p. 272]: of class `C¹` and left monogenic off
`K`, vanishing at infinity. -/
def IsLaurentDualFunction (K : Set 𝕏) (f : 𝕏 → 𝔸) : Prop :=
  CliffordContDiffOn 1 f Kᶜ ∧ (∀ t ∉ K, smoothDirac f t = 0) ∧
    Tendsto (cliffordCoordinates f) (cocompact 𝕏) (𝓝 0)

/-- **The pairing `B(f)[g] = ∫_{∂U} g dσ f`** [DSS92, II.5.3.2, Theorem 5.3.2, p. 272], through
a cutoff: `−∫ g (D φ) f`, in coordinates. -/
def laurentPairing (g : 𝕏 → 𝔸) (φ : 𝕏 → ℝ) (f : 𝕏 → 𝔸) : EuclideanCliffordCoordinates (n + 1) :=
  -∫ t, cliffordCoordinates (fun y => g y * smoothDirac (fun z => φ z • (1 : 𝔸)) y * f y) t

/-- **`D φ` is a vector**: reversion fixes it, for `φ` real and smooth. -/
theorem reverse_smoothDirac_smul_one {φ : 𝕏 → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : 𝕏) :
    CliffordAlgebra.reverse (smoothDirac (fun z => φ z • (1 : 𝔸)) y) =
      smoothDirac (fun z => φ z • (1 : 𝔸)) y := by
  simp only [smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_smul_one_eq_fderiv i ((hφ.differentiable (by simp)) y), smul_eq_mul,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, map_smul,
    CliffordAlgebra.reverse.map_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- A right monogenic function reversed is left monogenic. -/
theorem smoothReverse_of_smoothRightDirac {Ω : Set 𝕏} (hΩ : IsOpen Ω) {g : 𝕏 → 𝔸}
    (hg : CliffordContDiffOn 1 g Ω) (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0) :
    CliffordContDiffOn 1 (smoothReverse g) Ω ∧ ∀ t ∈ Ω, smoothDirac (smoothReverse g) t = 0 := by
  refine ⟨?_, fun t ht => ?_⟩
  · exact CliffordContDiffOn.smoothReverse hg
  · have h := congrArg CliffordAlgebra.reverse
      (smoothRightDirac_apply_eq_reverse (hg.differentiableAt hΩ ht))
    rw [CliffordAlgebra.reverse_reverse, hgD t ht, map_zero] at h
    exact h.symm

/-- A left monogenic function reversed is right monogenic. -/
theorem smoothReverse_of_smoothDirac {Ω : Set 𝕏} (hΩ : IsOpen Ω) {g : 𝕏 → 𝔸}
    (hg : CliffordContDiffOn 1 g Ω) (hgD : ∀ t ∈ Ω, smoothDirac g t = 0) :
    CliffordContDiffOn 1 (smoothReverse g) Ω ∧
      ∀ t ∈ Ω, smoothRightDirac (smoothReverse g) t = 0 := by
  have hg' : CliffordContDiffOn 1 (smoothReverse g) Ω :=
    CliffordContDiffOn.smoothReverse hg
  refine ⟨hg', fun t ht => ?_⟩
  rw [smoothRightDirac_apply_eq_reverse (hg'.differentiableAt hΩ ht), smoothReverse_smoothReverse,
    hgD t ht, map_zero]

/-- The reverse of a function of `M_{l,0}(ℝ^{n+1} ∖ K)` is an indicatrix off `K`. -/
theorem IsLaurentDualFunction.isFantappieIndicatrix {K : Set 𝕏} (hK : IsClosed K) {f : 𝕏 → 𝔸}
    (hf : IsLaurentDualFunction K f) : IsFantappieIndicatrix K (smoothReverse f) := by
  obtain ⟨h1, h2⟩ := smoothReverse_of_smoothDirac hK.isOpen_compl hf.1 fun t ht => hf.2.1 t ht
  refine ⟨h1, fun t ht => h2 t ht, ?_⟩
  rw [cliffordCoordinates_smoothReverse]
  simpa using ((reverseCoordEquiv (n + 1)).continuous.tendsto 0).comp hf.2.2

/-- **Reversion turns `B(f)[g]` into the pairing of analytic functionals**: for `g` right
monogenic of class `C¹` on `Ω` and `φ` smooth with support in `Ω`,
`B(f)[g] = −(T_{f̃} g̃)˜` [BDS82, 22.4, p. 170]. -/
theorem laurentPairing_eq_neg_fantappiePairing {Ω : Set 𝕏} (hΩ : IsOpen Ω) {g : 𝕏 → 𝔸}
    (hg : CliffordContDiffOn 1 g Ω) (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0) {φ : 𝕏 → ℝ}
    (hφs : ContDiff ℝ ∞ φ) (hφΩ : tsupport φ ⊆ Ω) (f : 𝕏 → 𝔸) :
    laurentPairing g φ f =
      -reverseCoordEquiv (n + 1) (fantappiePairing (smoothReverse f) φ (smoothReverse g)) := by
  obtain ⟨hg', hD'⟩ := smoothReverse_of_smoothRightDirac hΩ hg hgD
  rw [fantappiePairing_eq_integral_mul_smoothDirac_mul hΩ hg' hD' hφs hφΩ,
    ← (reverseCoordEquiv (n + 1)).integral_comp_comm, laurentPairing]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  rw [reverseCoordEquiv_euclideanCliffordCoordinateEquiv, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse.map_mul, reverse_smoothDirac_smul_one hφs, smoothReverse, smoothReverse,
    CliffordAlgebra.reverse_reverse, CliffordAlgebra.reverse_reverse, mul_assoc]

/-- **`B(f)[g]` does not depend on the cutoff** [DSS92, II.5.3.2, p. 272, "a suitable
neighbourhood of `K`"; BDS82, 22.4, p. 171]: for `φ₁, φ₂ ∈ Φ(K)` with supports where `g` is
right monogenic, `B(f)[g]` is the same. -/
theorem laurentPairing_eq_of_mem_fantappieCutoffs {K Ω : Set 𝕏} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {f g : 𝕏 → 𝔸} (hf : IsLaurentDualFunction K f)
    (hg : CliffordContDiffOn 1 g Ω) (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0)
    {φ₁ φ₂ : 𝕏 → ℝ} (h₁ : φ₁ ∈ fantappieCutoffs K Ω) (h₂ : φ₂ ∈ fantappieCutoffs K Ω) :
    laurentPairing g φ₁ f = laurentPairing g φ₂ f := by
  have hu := hf.isFantappieIndicatrix hK.isClosed
  obtain ⟨hg', hD'⟩ := smoothReverse_of_smoothRightDirac hΩ hg hgD
  rw [laurentPairing_eq_neg_fantappiePairing hΩ hg hgD h₁.1 h₁.2.2.1,
    laurentPairing_eq_neg_fantappiePairing hΩ hg hgD h₂.1 h₂.2.2.1,
    fantappiePairing_eq_of_mem_fantappieCutoffs hK hΩ hu.1 hu.2.1 hg' hD' h₁ h₂]

/-- **`B(f)[g]` is the flux `∫_{∂U} g dσ f`** [DSS92, II.5.3.2, p. 272; BDS82, 22.8, p. 174]:
for `K` inside the ball `|t − c| < ρ` whose closure lies where `φ = 1`. -/
theorem laurentPairing_eq_ballFluxMul {K Ω V : Set 𝕏} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hV : IsOpen V) {f g : 𝕏 → 𝔸} (hf : IsLaurentDualFunction K f)
    (hg : CliffordContDiffOn 1 g Ω) (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0)
    {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) (hφV : ∀ y ∈ V, φ y = 1)
    {c : 𝕏} {ρ : ℝ} (hρ : 0 < ρ) (hKρ : K ⊆ euclideanBall c ρ)
    (hρV : euclideanClosedBall c ρ ⊆ V) :
    laurentPairing g φ f = ballFluxMul c ρ g f := by
  have hu := hf.isFantappieIndicatrix hK.isClosed
  obtain ⟨hg', hD'⟩ := smoothReverse_of_smoothRightDirac hΩ hg hgD
  rw [laurentPairing_eq_neg_fantappiePairing hΩ hg hgD hφ.1 hφ.2.2.1,
    fantappiePairing_eq_neg_ballFluxMul hK hΩ hV hu.1 hu.2.1 hg' hD' hφ hφV hρ hKρ hρV,
    ballFluxMul_smoothReverse_smoothReverse, map_neg, neg_neg,
    reverseCoordEquiv_reverseCoordEquiv]

/-- **The Cauchy transform inverts `B`** [DSS92, II.5.3.2, Theorem 5.3.2, p. 272, the isomorphism
`T ↦ T̂`, `T̂(x) = ⟨T, E(x − ·)⟩`, inverse to `B`; BDS82, 22.10, pp. 175–176]: for
`f ∈ M_{l,0}(ℝ^{n+1} ∖ K)`, `φ ∈ Φ(K)` and `x ∉ supp φ`, `f(x) = B(f)[E(x − ·)]`, the kernel
`E(x − ·)` being right monogenic near `supp φ`. -/
theorem cliffordCoordinates_eq_laurentPairing_fundamentalSolution_sub {K Ω : Set 𝕏}
    (hK : IsCompact K) {f : 𝕏 → 𝔸} (hf : IsLaurentDualFunction K f) {φ : 𝕏 → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) {x : 𝕏} (hx : x ∉ tsupport φ) :
    cliffordCoordinates f x =
      laurentPairing (fun t => fundamentalSolution (n + 1) (x - t)) φ f := by
  have hu := hf.isFantappieIndicatrix hK.isClosed
  have hsupp : tsupport φ ⊆ {x}ᶜ := fun y hy hyx => hx ((mem_singleton_iff.1 hyx) ▸ hy)
  have hE : smoothReverse (fun t => fundamentalSolution (n + 1) (x - t)) =
      fun t => fundamentalSolution (n + 1) (x - t) :=
    funext fun t => reverse_fundamentalSolution _
  have h := cliffordCoordinates_eq_neg_fantappiePairing_fundamentalSolution_sub hK hu hφ hx
  rw [laurentPairing_eq_neg_fantappiePairing isOpen_compl_singleton
    (cliffordContDiffOn_fundamentalSolution_sub x)
    (fun t ht => smoothRightDirac_fundamentalSolution_sub ht) hφ.1 hsupp, hE,
    show fantappiePairing (smoothReverse f) φ (fun t => fundamentalSolution (n + 1) (x - t)) =
      -cliffordCoordinates (smoothReverse f) x by rw [h, neg_neg],
    map_neg, neg_neg, cliffordCoordinates_smoothReverse, Function.comp_apply,
    reverseCoordEquiv_reverseCoordEquiv]

/-- **`B` is injective** [DSS92, II.5.3.2, Theorem 5.3.2, p. 272; BDS82, 22.10, pp. 175–176]: for
`f ∈ M_{l,0}(ℝ^{n+1} ∖ K)`, if `B(f)[g] = 0` for every open `Ω ⊇ K`, every `φ ∈ Φ(K)` with
support in `Ω` and every `g` right monogenic of class `C¹` on `Ω`, then `f = 0` off `K`: for
`a ∉ K` take `Ω = ℝ^{n+1} ∖ {a}`; by reversion `T_{f̃} = 0` on the functions monogenic near
`supp φ`, so `f̃(a) = 0`, pairing with `E(a − ·)`. -/
theorem eq_zero_of_forall_laurentPairing_eq_zero {K : Set 𝕏} (hK : IsCompact K) {f : 𝕏 → 𝔸}
    (hf : IsLaurentDualFunction K f)
    (h0 : ∀ Ω : Set 𝕏, IsOpen Ω → K ⊆ Ω → ∀ φ ∈ fantappieCutoffs K Ω, ∀ g : 𝕏 → 𝔸,
      CliffordContDiffOn 1 g Ω → (∀ t ∈ Ω, smoothRightDirac g t = 0) → laurentPairing g φ f = 0)
    {a : 𝕏} (ha : a ∉ K) : f a = 0 := by
  have hu := hf.isFantappieIndicatrix hK.isClosed
  have hKa : K ⊆ {a}ᶜ := fun x hx hxa => ha ((mem_singleton_iff.1 hxa) ▸ hx)
  obtain ⟨δ, hδ, -, φ, hφs, hφc, hφΩ, -, hφ1⟩ :=
    exists_contDiff_cutoff hK isOpen_compl_singleton hKa
  have hφ : φ ∈ fantappieCutoffs K {a}ᶜ :=
    ⟨hφs, hφc, hφΩ, thickening δ K, isOpen_thickening, self_subset_thickening hδ K, hφ1⟩
  have haφ : a ∉ tsupport φ := fun h => hφΩ h rfl
  have h := eq_zero_of_forall_fantappiePairing_eq_zero hK hu hφ (fun U hU hφU h hh hhD => by
    have hφ' : φ ∈ fantappieCutoffs K U :=
      ⟨hφs, hφc, hφU, thickening δ K, isOpen_thickening, self_subset_thickening hδ K, hφ1⟩
    obtain ⟨hg1, hg2⟩ := smoothReverse_of_smoothDirac hU hh hhD
    have e := laurentPairing_eq_neg_fantappiePairing hU hg1 hg2 hφs hφU f
    rw [smoothReverse_smoothReverse,
      h0 U hU ((subset_tsupport_of_mem_fantappieCutoffs hφ).trans hφU) φ hφ' _ hg1 hg2] at e
    have e' : reverseCoordEquiv (n + 1) (fantappiePairing (smoothReverse f) φ h) = 0 := by
      rw [← neg_eq_zero, ← e]
    exact (reverseCoordEquiv (n + 1)).map_eq_zero_iff.1 e') haφ
  have := congrArg CliffordAlgebra.reverse h
  simpa [smoothReverse] using this

/-- `B(f)[g]` is additive in `f`. -/
theorem laurentPairing_sub {K Ω : Set 𝕏} (hK : IsCompact K) (hΩ : IsOpen Ω) {f₁ f₂ g : 𝕏 → 𝔸}
    (hf₁ : IsLaurentDualFunction K f₁) (hf₂ : IsLaurentDualFunction K f₂)
    (hg : CliffordContDiffOn 1 g Ω) (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0) {φ : 𝕏 → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    laurentPairing g φ (fun y => f₁ y - f₂ y) = laurentPairing g φ f₁ - laurentPairing g φ f₂ := by
  obtain ⟨hg', hD'⟩ := smoothReverse_of_smoothRightDirac hΩ hg hgD
  have hu₁ := hf₁.isFantappieIndicatrix hK.isClosed
  have hu₂ := hf₂.isFantappieIndicatrix hK.isClosed
  rw [laurentPairing_eq_neg_fantappiePairing hΩ hg hgD hφ.1 hφ.2.2.1,
    laurentPairing_eq_neg_fantappiePairing hΩ hg hgD hφ.1 hφ.2.2.1,
    laurentPairing_eq_neg_fantappiePairing hΩ hg hgD hφ.1 hφ.2.2.1,
    show smoothReverse (fun y => f₁ y - f₂ y) =
      fun y => smoothReverse f₁ y - smoothReverse f₂ y from funext fun y => map_sub _ _ _,
    fantappiePairing_sub hK hΩ hu₁.1.continuousOn hu₂.1.continuousOn hg' hD' hφ, map_sub]
  abel

theorem IsLaurentDualFunction.sub {K : Set 𝕏} (hK : IsClosed K) {f₁ f₂ : 𝕏 → 𝔸}
    (hf₁ : IsLaurentDualFunction K f₁) (hf₂ : IsLaurentDualFunction K f₂) :
    IsLaurentDualFunction K (fun y => f₁ y - f₂ y) := by
  have hc : cliffordCoordinates (fun y => f₁ y - f₂ y) =
      cliffordCoordinates f₁ - cliffordCoordinates f₂ := by
    funext y; simp [cliffordCoordinates_apply]
  refine ⟨?_, fun t ht => ?_, ?_⟩
  · unfold CliffordContDiffOn; rw [hc]; exact hf₁.1.sub hf₂.1
  · have hd₁ := hf₁.1.differentiableAt hK.isOpen_compl ht
    have hd₂ := hf₂.1.differentiableAt hK.isOpen_compl ht
    have hdn : DifferentiableAt ℝ (cliffordCoordinates fun y => -f₂ y) t := by
      rw [show cliffordCoordinates (fun y => -f₂ y) = -cliffordCoordinates f₂ by
        funext y; simp [cliffordCoordinates_apply]]
      exact hd₂.neg
    rw [show (fun y => f₁ y - f₂ y) = fun y => f₁ y + -f₂ y from
        funext fun y => sub_eq_add_neg _ _, smoothDirac_add_apply hd₁ hdn,
      smoothDirac_neg_apply hd₂, hf₁.2.1 t ht, hf₂.2.1 t ht, neg_zero, add_zero]
  · rw [hc]
    have := hf₁.2.2.sub hf₂.2.2
    rwa [sub_zero] at this

/-- **`B` is injective**, for two functions: if `B(f₁)[g] = B(f₂)[g]` for every `g` right
monogenic near `K`, then `f₁ = f₂` off `K`. -/
theorem eqOn_of_forall_laurentPairing_eq {K : Set 𝕏} (hK : IsCompact K) {f₁ f₂ : 𝕏 → 𝔸}
    (hf₁ : IsLaurentDualFunction K f₁) (hf₂ : IsLaurentDualFunction K f₂)
    (h : ∀ Ω : Set 𝕏, IsOpen Ω → K ⊆ Ω → ∀ φ ∈ fantappieCutoffs K Ω, ∀ g : 𝕏 → 𝔸,
      CliffordContDiffOn 1 g Ω → (∀ t ∈ Ω, smoothRightDirac g t = 0) →
        laurentPairing g φ f₁ = laurentPairing g φ f₂) :
    EqOn f₁ f₂ Kᶜ := fun a ha => by
  have h0 := eq_zero_of_forall_laurentPairing_eq_zero hK (hf₁.sub hK.isClosed hf₂)
    (fun Ω hΩ _ φ hφ g hg hgD => by
      rw [laurentPairing_sub hK hΩ hf₁ hf₂ hg hgD hφ, h Ω hΩ (by assumption) φ hφ g hg hgD,
        sub_self]) ha
  exact sub_eq_zero.1 h0

/-! ## The point evaluations on the `g` side -/

/-- For `a ∈ K`, `E(a − ·)` lies in `M_{l,0}(ℝ^{n+1} ∖ K)`, `n + 1 ≥ 2`. -/
theorem isLaurentDualFunction_fundamentalSolution_sub (hn : 2 ≤ n + 1) {K : Set 𝕏} {a : 𝕏}
    (ha : a ∈ K) : IsLaurentDualFunction K (fun t => fundamentalSolution (n + 1) (a - t)) := by
  have hKa : Kᶜ ⊆ {a}ᶜ := fun x hx hxa => hx ((mem_singleton_iff.1 hxa) ▸ ha)
  refine ⟨(cliffordContDiffOn_fundamentalSolution_sub a).mono hKa,
    fun t ht => smoothDirac_fundamentalSolution_sub (hKa ht), ?_⟩
  have hE := tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn
  have hmap : Tendsto (fun t : 𝕏 => a - t) (cocompact 𝕏) (cocompact 𝕏) :=
    (Homeomorph.subLeft a).map_cocompact.le
  exact hE.comp hmap

/-- **The point evaluations** [BDS82, 22.7, p. 173, read through reversion]: for `g` right
monogenic of class `C¹` on `Ω`, `φ ∈ Φ(K)` and `a ∈ K`, `g(a) = −B(E(a − ·))[g]`. -/
theorem cliffordCoordinates_eq_neg_laurentPairing_fundamentalSolution {K Ω : Set 𝕏}
    (hΩ : IsOpen Ω) {g : 𝕏 → 𝔸} (hg : CliffordContDiffOn 1 g Ω)
    (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0) {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    {a : 𝕏} (ha : a ∈ K) :
    cliffordCoordinates g a =
      -laurentPairing g φ (fun t => fundamentalSolution (n + 1) (a - t)) := by
  obtain ⟨hg', -⟩ := smoothReverse_of_smoothRightDirac hΩ hg hgD
  have hE : smoothReverse (fun t => fundamentalSolution (n + 1) (a - t)) =
      fun t => fundamentalSolution (n + 1) (a - t) :=
    funext fun t => reverse_fundamentalSolution _
  rw [laurentPairing_eq_neg_fantappiePairing hΩ hg hgD hφ.1 hφ.2.2.1, hE,
    ← cliffordCoordinates_eq_fantappiePairing_fundamentalSolution hΩ hg' hφ ha, neg_neg,
    cliffordCoordinates_smoothReverse, Function.comp_apply,
    reverseCoordEquiv_reverseCoordEquiv]

/-- **Separation on `K` on the `g` side**: if `B(f)[g] = 0` for every `f ∈ M_{l,0}(ℝ^{n+1} ∖ K)`,
then `g = 0` on `K`, `n + 1 ≥ 2`. -/
theorem eqOn_zero_of_forall_laurentPairing_eq_zero (hn : 2 ≤ n + 1) {K Ω : Set 𝕏}
    (hΩ : IsOpen Ω) {g : 𝕏 → 𝔸} (hg : CliffordContDiffOn 1 g Ω)
    (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0) {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    (h0 : ∀ f : 𝕏 → 𝔸, IsLaurentDualFunction K f → laurentPairing g φ f = 0) :
    EqOn g 0 K := fun a ha => by
  have h := cliffordCoordinates_eq_neg_laurentPairing_fundamentalSolution hΩ hg hgD hφ ha
  rw [h0 _ (isLaurentDualFunction_fundamentalSolution_sub hn ha), neg_zero,
    cliffordCoordinates_apply] at h
  exact (𝔈).injective (by rw [h, Pi.zero_apply, map_zero])

end CliffordAnalysis
