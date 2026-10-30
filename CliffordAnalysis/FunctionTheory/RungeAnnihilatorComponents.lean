/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.RungeAnnihilator
public import CliffordAnalysis.FunctionTheory.LaurentKernelEstimate
public import CliffordAnalysis.FunctionTheory.OuterBasis

/-!
# The annihilator condition on the components of `ω`

[BDS82, 18.19, Lemma, p. 158]: for `K` compact, `ω ⊇ K` open and a density `g` supported off `ω`, if
`g` annihilates the functions monogenic off `K` and vanishing at infinity, `M̃(ℝ^{n+1} ∖ K)`, then
`g ⋆ E = 0` on every component of `ω` meeting `K`. `Harmonic/RungeAnnihilator.lean` has `g ⋆ E = 0`
on `K`; the source then concludes on the components from one zero `aᵢ` by analyticity, which needs
all the derivatives at `aᵢ` (the proof of [BDS82, 18.20, p. 159]). Here:

* `rungeTerm`, `rungeTerm_mem` — the Laurent terms `x ↦ qₖ(u, a − x)` of the Cauchy kernel about a
  pole `a ∈ K` lie in `M̃(ℝ^{n+1} ∖ K)` (`isOuterSphericalMonogenic_laurentKernelFun`).
* `integral_mul_fundamentalSolution_add_eq_zero` — `g ⋆ E` vanishes on a ball about each `a ∈ K`:
  `E(a + v − x) = −σ⁻¹ ∑ₖ qₖ(−v, a − x)` uniformly on the support of `g`
  (`exists_norm_laurentKernel_le_of_two_le`), and `g` annihilates every term.
* `integral_mul_fundamentalSolution_eq_zero_of_isPreconnected`,
  `integral_mul_fundamentalSolution_eq_zero_of_mem_connectedComponentIn` — **the necessity of
  18.19 on `ω`**: the reverse of `g ⋆ E` is the Cauchy integral of the reverse of `g`, monogenic
  off its support, so vanishes on every preconnected open set off the support meeting `K`, in
  particular on the components of `ω` meeting `K` (`eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothDirac`).

## Deviations from the source

The source's measures are continuous densities here, as in `Harmonic/RungeAnnihilator.lean`; `ω`
need not be bounded. The source's step from one zero `aᵢ` is replaced by the vanishing near `aᵢ`
([Errors found in the sources] in `references.md`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)

/-- The term `x ↦ qₖ(u, a − x)` of the Laurent expansion of the Cauchy kernel `E(a − u − x)`
about the pole `a`. -/
def rungeTerm (a : 𝕏) (k : ℕ) (u : 𝔼) : 𝕏 → 𝔸 :=
  fun x => laurentKernelFun (n + 1) k u (a - x)

theorem smoothMonogenicOnNhd_rungeTerm (hn : 1 ≤ n) (a : 𝕏) (k : ℕ) (u : 𝔼) :
    SmoothMonogenicOnNhd (rungeTerm a k u) {a}ᶜ := by
  have hQ := (isOuterSphericalMonogenic_laurentKernelFun (n := n + 1) (by omega) k u).1
  have he : rungeTerm a k u = fun y => laurentKernelFun (n + 1) k u (a + (-1 : ℝ) • y) :=
    funext fun y => by simp [rungeTerm, sub_eq_add_neg]
  intro x hx
  rw [he]
  refine SmoothMonogenicAt.comp_affine a (-1) (hQ _ fun h => hx ?_)
  have : a + (-1 : ℝ) • x = 0 := h
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at this
  exact this.symm

/-- **The Laurent terms lie in `M̃(ℝ^{n+1} ∖ K)`** for a pole `a ∈ K`: monogenic of class `C¹` off
`K`, vanishing at infinity. -/
theorem rungeTerm_mem (hn : 1 ≤ n) {K : Set 𝕏} {a : 𝕏} (ha : a ∈ K) (k : ℕ) (u : 𝔼) :
    CliffordContDiffOn 1 (rungeTerm a k u) Kᶜ ∧ EqOn (smoothDirac (rungeTerm a k u)) 0 Kᶜ ∧
      Tendsto (cliffordCoordinates (rungeTerm a k u)) (cocompact _) (𝓝 0) := by
  obtain ⟨hs, h2⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1
    (smoothMonogenicOnNhd_rungeTerm hn a k u)
  have h1 := hs.cliffordContDiffOn 1
  have hsub : Kᶜ ⊆ {a}ᶜ := fun x hx h' => hx (h' ▸ ha)
  refine ⟨h1.mono hsub, h2.mono hsub, ?_⟩
  exact (tendsto_cliffordCoordinates_cocompact_of_isOuterSphericalMonogenic hn
    (isOuterSphericalMonogenic_laurentKernelFun (n := n + 1) (by omega) k u)).comp
      (Homeomorph.subLeft a).isClosedEmbedding.tendsto_cocompact

/-- The pairing with a Laurent term, in coordinates, off the pole. -/
theorem cliffordCoordinates_mul_rungeTerm {g : 𝕏 → 𝔸} {a x : 𝕏} (hx : a - x ≠ 0) (k : ℕ) (u : 𝔼) :
    cliffordCoordinates (fun x => g x * rungeTerm a k u x) x =
      𝕄 (𝔈 (g x)) (laurentKernel (n + 1) k u ((𝔢).symm (a - x))) := by
  rw [cliffordCoordinates_apply, ← cliffordMulCoord_apply]
  simp only [rungeTerm, laurentKernelFun, hx, ite_false, LinearEquiv.apply_symm_apply]

theorem continuous_cliffordCoordinates_mul_rungeTerm (hn : 1 ≤ n) {g : 𝕏 → 𝔸}
    (hg : Continuous (cliffordCoordinates g)) {a : 𝕏} (ha : a ∉ tsupport g) (k : ℕ) (u : 𝔼) :
    Continuous (cliffordCoordinates (fun x => g x * rungeTerm a k u x)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hxa : x = a
  · subst hxa
    refine (continuousAt_const (y := (0 : EuclideanCliffordCoordinates (n + 1)))).congr ?_
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds ha] with y hy
    simp only [cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hy, zero_mul, map_zero]
  · have hR : ContinuousAt (cliffordCoordinates (rungeTerm a k u)) x :=
      ((smoothMonogenicOnNhd_rungeTerm hn a k u) x hxa).1.continuousAt
    refine (((𝕄).continuous₂.continuousAt).comp (hg.continuousAt.prodMk hR)).congr
      (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, cliffordCoordinates_apply, Function.uncurry_apply_pair]
    exact cliffordMulCoord_apply _ _

/-- **`g ⋆ E` vanishes near each point of `K`** ([BDS82, 18.20, proof, p. 159]): if `g` annihilates
`M̃(ℝ^{n+1} ∖ K)`, `a ∈ K` and `|x − a| ≥ δ` on the support of `g`, then `∫ g(x) E(a + v − x) dx = 0`
for `|v| < δ/4`: `E(a + v − x) = −σ⁻¹ ∑ₖ qₖ(−v, a − x)`, uniformly on the support of `g`
(`exists_norm_laurentKernel_le_of_two_le`), and each term lies in `M̃(ℝ^{n+1} ∖ K)`. -/
theorem integral_mul_fundamentalSolution_add_eq_zero (hn : 1 ≤ n) {K : Set 𝕏} {g : 𝕏 → 𝔸}
    (hg : Continuous (cliffordCoordinates g)) (hgs : HasCompactSupport g)
    (h : ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Kᶜ → EqOn (smoothDirac f) 0 Kᶜ →
        Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) →
          ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0)
    {a : 𝕏} (ha : a ∈ K) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ tsupport g, δ ≤ ‖(𝔢).symm (a - x)‖) {v : 𝕏} (hv : ‖(𝔢).symm v‖ < δ / 4) :
    ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a + v - x)) x = 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : 𝔼, u = (𝔢).symm (-v) := ⟨_, rfl⟩
  have hun : ‖u‖ = ‖(𝔢).symm v‖ := by rw [hu, map_neg, norm_neg]
  have haS : a ∉ tsupport g := fun haS => by
    have := hsep a haS
    rw [sub_self, map_zero, norm_zero] at this
    linarith
  set F : ℕ → 𝕏 → EuclideanCliffordCoordinates (n + 1) := fun k =>
    cliffordCoordinates (fun x => g x * rungeTerm a k u x) with hF
  have hF0 : ∀ k, ∫ x, F k x = 0 := fun k =>
    let ⟨h1, h2, h3⟩ := rungeTerm_mem hn ha k u; h _ h1 h2 h3
  -- the uniform bound on the support of `g`
  obtain ⟨C, hC0, hC⟩ := exists_norm_laurentKernel_le_of_two_le (n := n + 1) (by omega)
    (θ := 1 / 2) (by norm_num) (by norm_num)
  set B : ℝ := ‖𝕄‖ * C * δ ^ (-(n : ℝ)) with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hC0) (Real.rpow_nonneg hδ.le _)
  have hbound : ∀ k x, ‖F k x‖ ≤ B * (1 / 2) ^ k * ‖cliffordCoordinates g x‖ := fun k x => by
    by_cases hx : x ∈ tsupport g
    · have hy := hsep x hx
      have hne : a - x ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at hy; linarith
      have hy0 : (𝔢).symm (a - x) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy; linarith
      show ‖cliffordCoordinates (fun x => g x * rungeTerm a k u x) x‖ ≤ _
      rw [cliffordCoordinates_mul_rungeTerm hne]
      refine ((𝕄).le_opNorm₂ _ _).trans ?_
      have hq := hC k u _ hy0
      have hr : ‖u‖ / (1 / 2 * ‖(𝔢).symm (a - x)‖) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity), hun]
        nlinarith
      have hp : ‖(𝔢).symm (a - x)‖ ^ (1 - ((n + 1 : ℕ) : ℝ)) ≤ δ ^ (-(n : ℝ)) := by
        rw [show 1 - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]
        exact Real.rpow_le_rpow_of_nonpos hδ hy (by simp)
      have hq' : ‖laurentKernel (n + 1) k u ((𝔢).symm (a - x))‖ ≤ C * (1 / 2) ^ k * δ ^ (-(n : ℝ)) :=
        hq.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hr k) hC0) hp (by positivity) (by positivity))
      calc ‖𝕄‖ * ‖𝔈 (g x)‖ * ‖laurentKernel (n + 1) k u ((𝔢).symm (a - x))‖
          ≤ ‖𝕄‖ * ‖𝔈 (g x)‖ * (C * (1 / 2) ^ k * δ ^ (-(n : ℝ))) :=
            mul_le_mul_of_nonneg_left hq' (by positivity)
        _ = B * (1 / 2) ^ k * ‖cliffordCoordinates g x‖ := by
            rw [hB, cliffordCoordinates_apply]; ring
    · show ‖cliffordCoordinates (fun x => g x * rungeTerm a k u x) x‖ ≤ _
      rw [cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul, map_zero,
        norm_zero]
      positivity
  -- the pointwise expansion
  have hpt : ∀ x, HasSum (fun k => (-σ⁻¹) • F k x)
      (cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a + v - x)) x) := by
    intro x
    by_cases hx : x ∈ tsupport g
    · have hy := hsep x hx
      have hne : a - x ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at hy; linarith
      have hlt : ‖u‖ < ‖(𝔢).symm (a - x)‖ := by rw [hun]; linarith
      have hs := hasSum_laurentKernel (n := n + 1) (by omega) hlt
      have hyu : (𝔢).symm (a - x) - u = (𝔢).symm (a + v - x) := by
        rw [hu, ← map_sub]; congr 1; abel
      rw [hyu] at hs
      have htot : cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a + v - x)) x =
          (-σ⁻¹) • 𝕄 (𝔈 (g x)) (cliffordCoordinatesL2 (cauchyKernel (n + 1)) ((𝔢).symm (a + v - x))) := by
        rw [cliffordCoordinates_apply, ← cliffordMulCoord_apply, fundamentalSolution, map_smul,
          map_smul, ← hσ]
        simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
      rw [htot]
      simp only [hF, cliffordCoordinates_mul_rungeTerm hne]
      exact (hs.mapL (𝕄 (𝔈 (g x)))).const_smul (-σ⁻¹)
    · simp only [hF, cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul,
        map_zero, smul_zero]
      exact hasSum_zero
  -- exchange the sum and the integral
  have hint : ∀ k, Integrable (fun x => (-σ⁻¹) • F k x) := fun k => by
    have hc : Integrable (F k) :=
      (continuous_cliffordCoordinates_mul_rungeTerm hn hg haS k u).integrable_of_hasCompactSupport
        (hgs.mono' fun x hx => by
          by_contra hx'
          apply hx
          simp only [cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hx', zero_mul,
            map_zero])
    exact hc.smul (-σ⁻¹)
  have hgi : Integrable (cliffordCoordinates g) := hg.integrable_of_hasCompactSupport
    (hgs.comp_left (map_zero _))
  have hsum : Summable fun k => ∫ x, ‖(-σ⁻¹) • F k x‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) (fun k => ?_)
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (‖-σ⁻¹‖ * B * ∫ x, ‖cliffordCoordinates g x‖)))
    calc ∫ x, ‖(-σ⁻¹) • F k x‖ ≤ ∫ x, ‖-σ⁻¹‖ * (B * (1 / 2) ^ k * ‖cliffordCoordinates g x‖) :=
          integral_mono (hint k).norm ((hgi.norm.const_mul _).const_mul _) fun x => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hbound k x) (norm_nonneg _)
      _ = ‖-σ⁻¹‖ * B * (∫ x, ‖cliffordCoordinates g x‖) * (1 / 2) ^ k := by
          rw [integral_const_mul, integral_const_mul]; ring
  calc ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a + v - x)) x
      = ∫ x, ∑' k, (-σ⁻¹) • F k x := integral_congr_ae (Eventually.of_forall fun x => (hpt x).tsum_eq.symm)
    _ = ∑' k, ∫ x, (-σ⁻¹) • F k x := (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = 0 := by simp only [integral_smul, hF0, smul_zero, tsum_zero]

/-- Reversion turns `g(x) E(b − x)` into `E(b − x) ĝ(x)`, `ĝ` the reverse of `g`. -/
theorem reverseCoordEquiv_cliffordCoordinates_mul_fundamentalSolution (g : 𝕏 → 𝔸) (b x : 𝕏) :
    reverseCoordEquiv (n + 1) (cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (b - x)) x) =
      cliffordCoordinates
        (fun x => fundamentalSolution (n + 1) (b - x) * CliffordAlgebra.reverse (g x)) x := by
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply,
    reverseCoordEquiv_euclideanCliffordCoordinateEquiv, CliffordAlgebra.reverse.map_mul,
    reverse_fundamentalSolution]

/-- **`g ⋆ E` vanishes on every connected open set off the support of `g` meeting `K`**
([BDS82, 18.20, proof, p. 159]), `n + 1 ≥ 2`: if `g` annihilates `M̃(ℝ^{n+1} ∖ K)`, then
`∫ g(x) E(b − x) dx = 0` for every `b` in a preconnected open `ω₀` disjoint from the support of `g`
with a point `a ∈ K`. It vanishes near `a` (`integral_mul_fundamentalSolution_add_eq_zero`), and its
reverse, the left Cauchy integral of `ĝ`, is monogenic in `ω₀`, so vanishes there by unique
continuation. -/
theorem integral_mul_fundamentalSolution_eq_zero_of_isPreconnected (hn : 1 ≤ n) {K : Set 𝕏}
    {g : 𝕏 → 𝔸} (hg : Continuous (cliffordCoordinates g)) (hgs : HasCompactSupport g)
    (h : ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Kᶜ → EqOn (smoothDirac f) 0 Kᶜ →
        Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) →
          ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0)
    {ω₀ : Set 𝕏} (hω₀ : IsOpen ω₀) (hω₀c : IsPreconnected ω₀) (hdisj : Disjoint (tsupport g) ω₀)
    {a : 𝕏} (ha : a ∈ K) (haω : a ∈ ω₀) {b : 𝕏} (hb : b ∈ ω₀) :
    ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (b - x)) x = 0 := by
  set Ψ : 𝕏 → 𝔸 := fun x => CliffordAlgebra.reverse (g x) with hΨ
  have hΨc : cliffordCoordinates Ψ = reverseCoordEquiv (n + 1) ∘ cliffordCoordinates g := by
    funext x
    rw [Function.comp_apply, cliffordCoordinates_apply, cliffordCoordinates_apply,
      reverseCoordEquiv_euclideanCliffordCoordinateEquiv]
  have hΨi : Integrable (cliffordCoordinates Ψ) := by
    rw [hΨc]
    exact ((reverseCoordEquiv (n + 1)).continuous.comp hg).integrable_of_hasCompactSupport
      ((hgs.comp_left (map_zero _)).comp_left (map_zero (reverseCoordEquiv (n + 1))))
  have hΨ0 : ∀ y ∈ ω₀, Ψ y = 0 := fun y hy => by
    show CliffordAlgebra.reverse (g y) = 0
    rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.1 hdisj hy), map_zero]
  -- the reversed transform
  set H : 𝕏 → EuclideanCliffordCoordinates (n + 1) := fun b =>
    ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (b - x)) x with hH
  set F : 𝕏 → 𝔸 := fun b => (𝔈).symm
    (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (b - y) * Ψ y) y) with hFdef
  have hFH : ∀ b, 𝔈 (F b) = reverseCoordEquiv (n + 1) (H b) := fun b => by
    rw [hFdef, LinearEquiv.apply_symm_apply, hH, ← (reverseCoordEquiv (n + 1)).integral_comp_comm]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (reverseCoordEquiv_cliffordCoordinates_mul_fundamentalSolution g b x).symm)
  have hFm := smoothMonogenicOnNhd_integral_fundamentalSolution_mul (by omega) hΨi hω₀ hΨ0
  obtain ⟨hFs, hFD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hω₀).1 hFm
  -- vanishing near `a`
  have haS : a ∉ tsupport g := Set.disjoint_right.1 hdisj haω
  obtain ⟨δ, hδ, hsep⟩ := exists_le_euclideanNorm_sub_of_isCompact (isCompact_singleton (x := a))
    (isClosed_tsupport g).isOpen_compl (Set.singleton_subset_iff.2 haS)
  have hsep' : ∀ x ∈ tsupport g, δ ≤ ‖(𝔢).symm (a - x)‖ := fun x hx => by
    rw [norm_euclideanSpaceEquiv_symm]
    exact hsep a rfl x (fun h' => h' hx)
  have hnear : ∀ᶠ y in 𝓝 ((𝔢).symm a), cliffordCoordinatesL2 F y = 0 := by
    have hU : ∀ᶠ y in 𝓝 ((𝔢).symm a), ‖y - (𝔢).symm a‖ < δ / 4 := by
      filter_upwards [Metric.ball_mem_nhds ((𝔢).symm a) (by linarith : (0 : ℝ) < δ / 4)] with y hy
      rwa [mem_ball, dist_eq_norm] at hy
    filter_upwards [hU] with y hy
    have hv : ‖(𝔢).symm (𝔢 y - a)‖ < δ / 4 := by
      rwa [map_sub, ContinuousLinearEquiv.symm_apply_apply]
    have h0 := integral_mul_fundamentalSolution_add_eq_zero hn hg hgs h ha hδ hsep' hv
    simp only [add_sub_cancel] at h0
    change 𝔈 (F (𝔢 y)) = 0
    rw [hFH, hH]
    simp only
    rw [h0, map_zero]
  have hderiv : ∀ m, iteratedFDeriv ℝ m (cliffordCoordinatesL2 F) ((𝔢).symm a) = 0 := fun m => by
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ)
      (hnear : cliffordCoordinatesL2 F =ᶠ[𝓝 ((𝔢).symm a)] 0) m).eq_of_nhds]
    exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (n := m)) _
  have hzero := eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothDirac (by omega) hω₀ hω₀c
    (hFs.cliffordContDiffOn 2) hFD haω hderiv
  have hFb := congrArg 𝔈 (hzero hb)
  rw [hFH, Pi.zero_apply, map_zero] at hFb
  exact (reverseCoordEquiv (n + 1)).map_eq_zero_iff.1 hFb

/-- **BDS82 18.20, necessity on the components** ([BDS82, 18.19–18.20, pp. 158–159]),
`n + 1 ≥ 2`: if `g` annihilates `M̃(ℝ^{n+1} ∖ K)` and `ω ⊇ K` is open and misses the support of
`g`, then `g ⋆ E = 0` on every component of `ω` that meets `K`. -/
theorem integral_mul_fundamentalSolution_eq_zero_of_mem_connectedComponentIn (hn : 1 ≤ n)
    {K ω : Set 𝕏} {g : 𝕏 → 𝔸} (hg : Continuous (cliffordCoordinates g))
    (hgs : HasCompactSupport g)
    (h : ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Kᶜ → EqOn (smoothDirac f) 0 Kᶜ →
        Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) →
          ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0)
    (hω : IsOpen ω) (hKω : K ⊆ ω) (hdisj : Disjoint (tsupport g) ω) {a : 𝕏} (ha : a ∈ K)
    {b : 𝕏} (hb : b ∈ connectedComponentIn ω a) :
    ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (b - x)) x = 0 :=
  integral_mul_fundamentalSolution_eq_zero_of_isPreconnected hn hg hgs h
    (hω.connectedComponentIn) isPreconnected_connectedComponentIn
    (hdisj.mono_right (connectedComponentIn_subset ω a)) ha (mem_connectedComponentIn (hKω ha)) hb

end CliffordAnalysis
