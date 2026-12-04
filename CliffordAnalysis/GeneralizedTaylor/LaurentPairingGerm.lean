/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentPairing
public import CliffordAnalysis.FunctionTheory.RungeAnnihilatorComponents

/-!
# The pairing of Theorem 5.3.2 separates the germs on `K`

[DSS92, II.5.3.2, Theorem 5.3.2, p. 272], the `g` side of the pairing `B(f)[g] = −∫ g (D φ) f` of
`GeneralizedTaylor/LaurentPairing.lean` between `M_{l,0}(ℝ^{n+1} ∖ K)` and `M_r(K)`: if `B(f)[g] =
0` for every `f ∈ M_{l,0}(ℝ^{n+1} ∖ K)`, then `g = 0` near `K`, i.e. `g` is `0` in the inductive
limit `M_r(K)`. With the injectivity on the `f` side (`eq_zero_of_forall_laurentPairing_eq_zero`)
the pairing is separating on both sides, which is the algebraic content of the source's dual pair.

* `continuous_cliffordCoordinates_mul_smoothDirac_cutoff`,
  `hasCompactSupport_mul_smoothDirac_cutoff` — the density `g (D φ)` is continuous with compact
  support.
* `cliffordCoordinates_eq_integral_mul_smoothDirac_cutoff_mul_fundamentalSolution` — **the
  Cauchy formula through the cutoff**: `g(b) = ∫ g(x) (D φ)(x) E(b − x) dx` where `φ = 1` near
  `b`, from the point evaluation `g(b) = −B(E(b − ·))[g]`.
* `eventually_eq_zero_of_forall_laurentPairing_eq_zero` — **`g = 0` near each `a ∈ K`**: the
  density `g (D φ)` annihilates `M_{l,0}(ℝ^{n+1} ∖ K)`, so its Cauchy transform vanishes near `a`
  (`integral_mul_fundamentalSolution_add_eq_zero`, the Laurent expansion of `E(a + v − ·)` about
  the pole `a` [BDS82, 18.20, proof, p. 159]), and that transform is `g` where `φ = 1`.
* `exists_isOpen_eqOn_zero_of_forall_laurentPairing_eq_zero` — **separation on the `g` side**:
  `g = 0` on an open set containing `K`.

## Deviations from the source

The source deduces the dual pair from the topological isomorphism of Theorem 5.3.2; here the
separation is proved directly, at the level of functions, and needs `n + 1 ≥ 2`. The germ of `g`
on `K` is read as "`g = 0` on an open neighbourhood of `K`".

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
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- The density `g (D φ)` is continuous, for `g` continuous on `Ω` and `φ` smooth with support
in `Ω`. -/
theorem continuous_cliffordCoordinates_mul_smoothDirac_cutoff {Ω : Set 𝕏} (hΩ : IsOpen Ω)
    {g : 𝕏 → 𝔸} (hg : ContinuousOn (cliffordCoordinates g) Ω) {φ : 𝕏 → ℝ}
    (hφs : ContDiff ℝ ∞ φ) (hφΩ : tsupport φ ⊆ Ω) :
    Continuous (cliffordCoordinates fun y => g y * smoothDirac (fun z => φ z • (1 : 𝔸)) y) := by
  have h1 : CliffordContDiffOn 1 (fun _ => (1 : 𝔸)) univ :=
    show ContDiffOn ℝ 1 (fun _ => 𝔈 1) univ from contDiffOn_const
  have hF : CliffordContDiffOn 1 (fun z => φ z • (1 : 𝔸)) univ :=
    (contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφs isOpen_univ
      (subset_univ _) h1).contDiffOn
  have hDc : Continuous (cliffordCoordinates (smoothDirac fun z => φ z • (1 : 𝔸))) :=
    continuousOn_univ.1 (continuousOn_cliffordCoordinates_smoothDirac isOpen_univ hF)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ Ω
  · have hgx : ContinuousAt (cliffordCoordinates g) x := hg.continuousAt (hΩ.mem_nhds hx)
    rw [cliffordCoordinates_mul_eq]
    exact (((cliffordMulCoord (n + 1)).continuous.continuousAt.comp hgx).clm_apply
      hDc.continuousAt)
  · have hxs : x ∉ tsupport φ := fun h => hx (hφΩ h)
    refine continuousAt_const (y := (0 : EuclideanCliffordCoordinates (n + 1))).congr ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxs] with z hz
    rw [cliffordCoordinates_apply, smoothDirac_smul_eq_zero_of_notMem_tsupport hz, mul_zero,
      map_zero]

/-- The density `g (D φ)` has compact support. -/
theorem hasCompactSupport_mul_smoothDirac_cutoff {g : 𝕏 → 𝔸} {φ : 𝕏 → ℝ}
    (hφc : HasCompactSupport φ) :
    HasCompactSupport fun y => g y * smoothDirac (fun z => φ z • (1 : 𝔸)) y :=
  HasCompactSupport.intro hφc.isCompact fun x hx => by
    rw [smoothDirac_smul_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- **The Cauchy formula through the cutoff**: for `g` right monogenic of class `C¹` on `Ω`, `φ`
smooth with support in `Ω` and equal to `1` on an open `V ∋ b`,
`g(b) = ∫ g(x) (D φ)(x) E(b − x) dx`. -/
theorem cliffordCoordinates_eq_integral_mul_smoothDirac_cutoff_mul_fundamentalSolution
    {Ω V : Set 𝕏} (hΩ : IsOpen Ω) (hV : IsOpen V) {g : 𝕏 → 𝔸} (hg : CliffordContDiffOn 1 g Ω)
    (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0) {φ : 𝕏 → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) (hφV : ∀ y ∈ V, φ y = 1) {b : 𝕏}
    (hb : b ∈ V) :
    cliffordCoordinates g b = ∫ x, cliffordCoordinates (fun x =>
      (g x * smoothDirac (fun z => φ z • (1 : 𝔸)) x) * fundamentalSolution (n + 1) (b - x)) x := by
  have hφ : φ ∈ fantappieCutoffs {b} Ω :=
    ⟨hφs, hφc, hφΩ, V, hV, singleton_subset_iff.2 hb, hφV⟩
  rw [cliffordCoordinates_eq_neg_laurentPairing_fundamentalSolution hΩ hg hgD hφ rfl,
    laurentPairing, neg_neg]

/-- **`g = 0` near each point of `K`** [DSS92, II.5.3.2, Theorem 5.3.2, p. 272; BDS82, 18.20,
proof, p. 159], `n + 1 ≥ 2`: for `g` right monogenic of class `C¹` on `Ω` and `φ ∈ Φ(K)` with
support in `Ω`, if `B(f)[g] = 0` for every `f ∈ M_{l,0}(ℝ^{n+1} ∖ K)`, then `g = 0` near every
`a ∈ K`: the density `g (D φ)`, supported off the open set where `φ = 1`, annihilates
`M_{l,0}(ℝ^{n+1} ∖ K)`, so its Cauchy transform vanishes near `a`, and it is `g` there. -/
theorem eventually_eq_zero_of_forall_laurentPairing_eq_zero (hn : 1 ≤ n) {K Ω : Set 𝕏}
    (hΩ : IsOpen Ω) {g : 𝕏 → 𝔸} (hg : CliffordContDiffOn 1 g Ω)
    (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0) {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    (h0 : ∀ f : 𝕏 → 𝔸, IsLaurentDualFunction K f → laurentPairing g φ f = 0) {a : 𝕏}
    (ha : a ∈ K) : ∀ᶠ b in 𝓝 a, g b = 0 := by
  obtain ⟨hφs, hφc, hφΩ, V, hV, hKV, hφV⟩ := hφ
  set h : 𝕏 → 𝔸 := fun y => g y * smoothDirac (fun z => φ z • (1 : 𝔸)) y with hhdef
  have hc : Continuous (cliffordCoordinates h) :=
    continuous_cliffordCoordinates_mul_smoothDirac_cutoff hΩ hg.continuousOn hφs hφΩ
  have hcs : HasCompactSupport h := hasCompactSupport_mul_smoothDirac_cutoff hφc
  have hV0 : ∀ t ∈ V, h t = 0 := fun t ht => by
    rw [hhdef]
    dsimp only
    rw [smoothDirac_smul_eq_of_eqOn_one hV hφV ht]
    simp [smoothDirac]
  have hsuppV : tsupport h ⊆ Vᶜ :=
    closure_minimal (fun x hx hxV => hx (hV0 x hxV)) hV.isClosed_compl
  -- a Euclidean radius `δ` about `a` inside `V`
  have hV' : IsOpen ((fun w : 𝔼 => a - 𝔢 w) ⁻¹' V) :=
    hV.preimage ((Homeomorph.subLeft a).continuous.comp (𝔢).continuous)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV' 0 (by simpa using hKV ha)
  have hinV : ∀ x : 𝕏, ‖(𝔢).symm (a - x)‖ < δ → x ∈ V := fun x hx => by
    have := hδV (mem_ball_zero_iff.2 hx)
    simpa using this
  have hsep : ∀ x ∈ tsupport h, δ ≤ ‖(𝔢).symm (a - x)‖ := fun x hx =>
    not_lt.1 fun hlt => hsuppV hx (hinV x hlt)
  -- the annihilation
  have hann : ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Kᶜ → EqOn (smoothDirac f) 0 Kᶜ →
      Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) →
        ∫ x, cliffordCoordinates (fun x => h x * f x) x = 0 := fun f h1 h2 h3 => by
    have := h0 f ⟨h1, fun t ht => h2 ht, h3⟩
    rw [laurentPairing, neg_eq_zero] at this
    exact this
  have hnear : ∀ᶠ b in 𝓝 a, ‖(𝔢).symm (b - a)‖ < δ / 4 := by
    have hcont : Continuous fun b : 𝕏 => ‖(𝔢).symm (b - a)‖ :=
      ((𝔢).symm.continuous.comp (Homeomorph.subRight a).continuous).norm
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using by positivity)
  filter_upwards [hnear] with b hb
  have hz := integral_mul_fundamentalSolution_add_eq_zero hn hc hcs hann ha hδ hsep
    (v := b - a) hb
  rw [show a + (b - a) = b by abel] at hz
  have hbV : b ∈ V := hinV b (by
    rw [show a - b = -(b - a) by abel, map_neg, norm_neg]; linarith)
  have he := cliffordCoordinates_eq_integral_mul_smoothDirac_cutoff_mul_fundamentalSolution hΩ hV
    hg hgD hφs hφc hφΩ hφV hbV
  have h2 : cliffordCoordinates g b = 0 := he.trans hz
  rw [cliffordCoordinates_apply] at h2
  exact (𝔈).injective (by rw [h2, map_zero])

/-- **Separation on the `g` side** [DSS92, II.5.3.2, Theorem 5.3.2, p. 272], `n + 1 ≥ 2`: if
`B(f)[g] = 0` for every `f ∈ M_{l,0}(ℝ^{n+1} ∖ K)`, then `g = 0` on an open set containing `K`,
i.e. `g = 0` in `M_r(K)`. -/
theorem exists_isOpen_eqOn_zero_of_forall_laurentPairing_eq_zero (hn : 1 ≤ n) {K Ω : Set 𝕏}
    (hΩ : IsOpen Ω) {g : 𝕏 → 𝔸} (hg : CliffordContDiffOn 1 g Ω)
    (hgD : ∀ t ∈ Ω, smoothRightDirac g t = 0) {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    (h0 : ∀ f : 𝕏 → 𝔸, IsLaurentDualFunction K f → laurentPairing g φ f = 0) :
    ∃ U : Set 𝕏, IsOpen U ∧ K ⊆ U ∧ EqOn g 0 U :=
  ⟨{b | ∀ᶠ y in 𝓝 b, g y = 0}, isOpen_setOfPred_eventually_nhds,
    fun _ ha => eventually_eq_zero_of_forall_laurentPairing_eq_zero hn hΩ hg hgD hφ h0 ha,
    fun _ hb => hb.self_of_nhds⟩

end CliffordAnalysis
