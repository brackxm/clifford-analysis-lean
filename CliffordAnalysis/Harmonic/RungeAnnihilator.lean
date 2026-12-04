/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyTransform

/-!
# The annihilator of the functions monogenic outside a compact set

For a compact `K` and an open `ω ⊇ K`, a density `g` continuous with compact support off `ω`
annihilates the functions monogenic off `K` and vanishing at infinity — the source's
`M̃(ℝ^{n+1} ∖ K)` — once `g ⋆ E = 0` on `ω`; conversely, if it annihilates them, `g ⋆ E = 0` on
`K` [BDS82, 18.19, Lemma, p. 158]. Here `g ⋆ E (a) = ∫ g(x) E(a − x) dx`, the source's `μ ⋆ E`
for the measure `μ = g dx`.

* `integral_mul_eq_zero_of_tendsto` — **the sufficiency of [BDS82, 18.19]**, by Fubini for a
  Cauchy integral (`integral_mul_eq_zero_of_eq_integral_fundamentalSolution`): with a cutoff `φ`,
  `1` near `K` and supported in `ω`, `f = E ⋆ D((1 − φ) f)` off `supp φ`
  (`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_isCompact`, the
  source's Cauchy formula outside a compact set [BDS82, 17.15]), and `D((1 − φ) f)` lives in `ω`.
* `fundamentalSolution_sub_mem_of_mem`, `integral_mul_fundamentalSolution_eq_zero_of_mem` — the
  first step of the necessity: `E(a − ·)`, `a ∈ K`, is monogenic off `K` and vanishes at
  infinity, so `g ⋆ E (a) = 0`.

## Scope

The source's measures are continuous densities here, as in the library's [BDS82, 18.3]. The
source's `ω` is bounded with each component meeting `K`; sufficiency needs neither. Necessity is
proved on `K` only: the source passes from `μ ⋆ E (aᵢ) = 0` at one point `aᵢ ∈ ωᵢ ∩ K` to
`μ ⋆ E = 0` on the component `ωᵢ` by analyticity, which needs the vanishing of all derivatives
at `aᵢ` (the derivatives `∂^α E(aᵢ − ·)` are in `M̃(ℝ^{n+1} ∖ K)` as well, as in the proof of
[BDS82, 18.20]); that step is `FunctionTheory/RungeAnnihilatorComponents.lean`.

See the reference key in `references.md`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)

/-- **The annihilator of the functions monogenic outside a compact set** [BDS82, 18.19, Lemma,
p. 158], sufficiency, for a continuous density, `n + 1 ≥ 2`: let `K ⊆ ω` be compact and open,
`g` continuous with compact support off `ω`, with `∫ g(x) E(a − x) dx = 0` for every `a ∈ ω`.
Then `∫ g f = 0` for every `f` monogenic of class `C¹` on `ℝ^{n+1} ∖ K` with `f → 0` at
infinity. As in the source: outside a cutoff `φ`, `1` near `K` and supported in `ω`,
`f = E ⋆ D((1 − φ) f)` (Cauchy's formula outside a compact set, [BDS82, 17.15]), and
`D((1 − φ) f)` lives in `ω`; Fubini. -/
theorem integral_mul_eq_zero_of_tendsto (hn : 2 ≤ n + 1) {K ω : Set 𝕏}
    (hK : IsCompact K) (hω : IsOpen ω) (hKω : K ⊆ ω)
    {g : 𝕏 → 𝔸}
    (hg : Continuous (cliffordCoordinates g)) (hgs : HasCompactSupport g)
    (hgω : Disjoint (tsupport g) ω)
    (hE : ∀ a ∈ ω,
      ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a - x)) x = 0)
    {f : 𝕏 → 𝔸}
    (hf : CliffordContDiffOn 1 f Kᶜ) (hD : EqOn (smoothDirac f) 0 Kᶜ)
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0 := by
  obtain ⟨H, Ψ, hH, hHω, hΨc, hΨH, hrep⟩ :=
    exists_cliffordCoordinates_eq_integral_fundamentalSolution_mul hn hK hω hKω hf hD hlim
  exact integral_mul_eq_zero_of_eq_integral_fundamentalSolution hg hgs hΨc
    (hH.of_isClosed_subset (isClosed_tsupport Ψ) hΨH) (fun y hy => hE y (hHω (hΨH hy)))
    fun x hx => hrep x fun h => hgω.ne_of_mem hx (hHω h) rfl

/-- The Cauchy kernel `x ↦ E(a − x)` with pole `a ∈ K` is monogenic of class `C¹` off `K` and
vanishes at infinity, `n + 1 ≥ 2`: it lies in the source's `M̃(ℝ^{n+1} ∖ K)` [BDS82, 18.19,
p. 158]. -/
theorem fundamentalSolution_sub_mem_of_mem (hn : 2 ≤ n + 1) {K : Set 𝕏}
    {a : 𝕏} (ha : a ∈ K) :
    CliffordContDiffOn 1 (fun x => fundamentalSolution (n + 1) (a - x)) Kᶜ ∧
      EqOn (smoothDirac fun x => fundamentalSolution (n + 1) (a - x)) 0 Kᶜ ∧
      Tendsto (cliffordCoordinates fun x => fundamentalSolution (n + 1) (a - x))
        (cocompact _) (𝓝 0) := by
  obtain ⟨c, hcdef⟩ : ∃ c : 𝔸,
      c = ((sphereMeasure (n + 1)).real univ)⁻¹ • (1 : 𝔸) :=
    ⟨_, rfl⟩
  have hEa : (fun x => fundamentalSolution (n + 1) (a - x)) =
      fun x => cauchyKernel (n + 1) (x - a) * c := by
    funext x
    rw [fundamentalSolution, ← neg_sub x a, cauchyKernel_neg, smul_neg, neg_smul, neg_neg,
      hcdef, mul_smul_comm, mul_one]
  have hsub : Kᶜ ⊆ {a}ᶜ := fun x hx h' => hx (h' ▸ ha)
  refine ⟨?_, ?_, ?_⟩
  · rw [hEa]
    exact (show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub_mul a c).mono hsub
  · rw [hEa]
    exact (smoothDirac_cauchyKernel_sub_mul a c).mono hsub
  · have h := (tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn).comp
      (Homeomorph.subLeft a).isClosedEmbedding.tendsto_cocompact
    exact h

/-- **The annihilator of the functions monogenic outside a compact set** [BDS82, 18.19, Lemma,
p. 158], the first step of necessity, `n + 1 ≥ 2`: if `∫ g f = 0` for every `f` monogenic of
class `C¹` off the compact `K` with `f → 0` at infinity, then `∫ g(x) E(a − x) dx = 0` for every
`a ∈ K`, i.e. `g ⋆ E = 0` on `K`, by `f = E(a − ·)`. -/
theorem integral_mul_fundamentalSolution_eq_zero_of_mem (hn : 2 ≤ n + 1)
    {K : Set 𝕏} {g : 𝕏 → 𝔸}
    (h : ∀ f : 𝕏 → 𝔸,
      CliffordContDiffOn 1 f Kᶜ → EqOn (smoothDirac f) 0 Kᶜ →
        Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) →
          ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0)
    {a : 𝕏} (ha : a ∈ K) :
    ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a - x)) x = 0 :=
  let ⟨h1, h2, h3⟩ := fundamentalSolution_sub_mem_of_mem hn ha
  h _ h1 h2 h3

/-- **One zero does not make an analytic function vanish** ([BDS82, 18.19, proof, p. 158], as
printed): the inference "`μ ⋆ E(aᵢ) = 0`, `ωᵢ` being connected and `μ ⋆ E` analytic, so
`μ ⋆ E = 0` in `ωᵢ`" fails: `x ↦ x₀` is analytic on the connected open `ℝ^{n+1}`, zero at the
origin and not identically zero (coordinates indexed from `0`). -/
theorem not_forall_eqOn_zero_of_analyticOnNhd_of_apply_eq_zero (n : ℕ) :
    ¬ ∀ (ω : Set (EuclideanPoint (n + 1)))
      (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (a : EuclideanPoint (n + 1)),
        IsOpen ω → IsConnected ω → AnalyticOnNhd ℝ (cliffordCoordinates g) ω → a ∈ ω →
          g a = 0 → EqOn g 0 ω := by
  intro H
  set L : EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    (ContinuousLinearMap.proj 0).smulRight (euclideanCliffordCoordinateEquiv (n + 1) 1)
  have hg : cliffordCoordinates
      (fun x : EuclideanPoint (n + 1) => x 0 • (1 : EuclideanCliffordAlgebra (n + 1))) = L := by
    funext x
    simp [cliffordCoordinates, L, map_smul]
  have h := H univ (fun x => x 0 • 1) 0 isOpen_univ isConnected_univ
    (by rw [hg]; exact L.analyticOnNhd _) (mem_univ _) (by simp) (mem_univ (Pi.single 0 1))
  simp at h

end CliffordAnalysis
