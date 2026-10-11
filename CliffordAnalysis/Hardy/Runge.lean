/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.CauchyTransform
import CliffordAnalysis.Harmonic.MeanValueConverse
import CliffordAnalysis.Harmonic.Analyticity
import CliffordAnalysis.Hardy.LaurentKernelEstimate

/-!
# Runge's theorem

A function monogenic near a compact set `K` with connected complement is, uniformly on `K`, a limit of monogenic
polynomials [BDS82, 18.4–18.5, pp. 152–153]; when the complement is not connected, a limit of
functions monogenic off finitely many points of any set meeting each bounded component of `ℝ^{n+1} ∖ K`
[BDS82, 18.7, p. 154], indeed of monogenic polynomials plus derivatives of Cauchy kernels with poles there
[BDS82, 18.8, p. 154].

* `exists_polynomialMonogenic_norm_sub_lt_of_ball` — a function monogenic on a ball about the origin is, uniformly on
  each compact subset, a limit of monogenic polynomials, its Taylor partial sums [BDS82, 16.5].
* `mem_of_isPreconnected_of_eventually_mem` — a closed subspace of `C(K)` containing the Cauchy kernels
  `x ↦ E(x − a) c` for the `a` near one point of a connected open set off `K` contains them for every `a` in it.
* `mem_of_polynomialMonogenic`, `eventually_mem_of_laurentKernelFun` — such a subspace contains the
  kernels with pole far out once it contains the monogenic polynomials, and those with pole near `s` once it contains
  the Laurent kernels `qₖ(u, · − s) c` (`exists_norm_laurentKernel_le_pow_of_le_norm`), in particular once it contains
  the functions monogenic off `s` (`eventually_mem_of_smoothDirac_eq_zero`).
* `mem_of_not_isBounded` — when no component of `ℝ^{n+1} ∖ K` is bounded, it contains them all.
* `exists_polynomialMonogenic_norm_sub_lt_of_isPreconnected_compl` — **Runge's theorem** [BDS82, 18.4–18.5].
* `exists_norm_sub_lt_of_mem_connectedComponentIn` — **Runge's theorem with poles** [BDS82, 18.7], through
  `exists_norm_sum_sub_lt_of_forall_exists`, poles in connected sets reaching `S` or infinity.
* `exists_mem_span_rungeGenerators_norm_sub_lt` — [BDS82, 18.8]: the approximants as monogenic polynomials plus
  finitely many `qₖ(u, x − t) c = (−1)ᵏ/k! ⟨u, ∇⟩ᵏ E(x − t) c`, `t ∈ S` (`rungeGenerators`), through
  `mem_of_isPreconnected_of_mem`; `exists_mem_span_rungePartialGenerators_norm_sub_lt` — as in the source, with the
  partial derivatives `∂_{i₁} ⋯ ∂_{iₖ} E(x − t) c` (`cauchyKernelPartial`, `laurentKernelFun_sub_mul_eq_sum`).
* `exists_norm_sub_lt_of_tendsto` — **Runge (v)** [BDS82, 18.20]: outside a compact `K`, poles in a set meeting each
  component of `K`.
* `exists_polynomialMonogenic_norm_sub_lt_of_not_isBounded` — Runge's theorem when no component of `ℝ^{n+1} ∖ K` is
  bounded.
* `exists_norm_sub_lt_of_isOpen` — **Runge (iii)** [BDS82, 18.9]: approximation on `K` by functions monogenic on `Ω`
  when no component of `Ω ∖ K` is relatively compact in `Ω`.
* `exists_isCompact_superset_forall_isBounded` — a compact `K ⊆ Ω` lies in a compact `K' ⊆ Ω` whose bounded holes
  meet `ℝ^{n+1} ∖ Ω` [BDS82, 18.10].
* `exists_norm_sub_lt_of_isOpen_of_mem_connectedComponentIn` — **Runge (iv)** [BDS82, 18.12]: on an open `Ω`, poles in
  the bounded components of `ℝ^{n+1} ∖ Ω`; `exists_polynomialMonogenic_norm_sub_lt_of_isOpen`,
  `…_of_isPreconnected` — the monogenic polynomials are dense in `M(Ω)` when `ℝ^{n+1} ∖ Ω` has no bounded component,
  in particular when it is connected and unbounded [BDS82, 18.13–18.14];
  `exists_polynomialMonogenic_norm_sub_lt_of_exhaustion` — and for `Ω` simply connected, an increasing union of
  compact sets with connected complements [BDS82, 18.15].

## The argument

As in [BDS82, 18.4], by duality, with continuous functions on `K` in place of measures. If a Cauchy kernel
`x ↦ E(x − a) c`, `a ∉ K`, were not in a closed subspace `M` of `C(K)`, Hahn–Banach would give a continuous functional
`L` vanishing on `M` with `L(E(· − a) c) ≠ 0`. But `u(b) = L(E(· − b) c)` is continuous off `K` with the mean-value
property, since `b ↦ E(x − b) c` is harmonic off `x`, so `u` is harmonic off `K` (`harmonicOnNhd_of_hasSphereMeanValueOn`),
and it vanishes on all of a component of `ℝ^{n+1} ∖ K` once it vanishes near one of its points. Far out,
`x ↦ E(x − b) c` is monogenic on a ball containing `K`, a uniform limit there of monogenic polynomials; near a pole `s`,
of the partial sums `∑ₖ qₖ(b − s, x − s) c` of its Laurent series, monogenic off `s`. Every kernel off `K` is then in
`M`, so are the finite sums `∑ E(x − aₖ) cₖ` which approximate `f` on `K` [BDS82, 18.1]
(`exists_sum_fundamentalSolution_mul_approx`), and so is `f`.

See the reference key in `references.md`.
-/
noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- `x ↦ K(x − y) a` is of class `C²` off `y`, for a constant `a`. -/
theorem cliffordContDiffOn_two_cauchyKernel_sub_mul (y : EuclideanPoint (n + 1))
    (a : EuclideanCliffordAlgebra (n + 1)) :
    CliffordContDiffOn 2 (fun x => cauchyKernel (n + 1) (x - y) * a) {y}ᶜ := by
  unfold CliffordContDiffOn
  have h : cliffordCoordinates (fun x => cauchyKernel (n + 1) (x - y) * a) =
      ((𝕄).flip (𝔈 a)) ∘ (cliffordCoordinates (cauchyKernel (n + 1)) ∘ fun x => x - y) := by
    funext x
    simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
  rw [h]
  exact fun x hx => (((𝕄).flip (𝔈 a)).contDiff.contDiffAt.comp x
    (((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel (sub_ne_zero.2 hx))).comp x
      (contDiffAt_id.sub contDiffAt_const)).of_le (by simp))).contDiffWithinAt

/-- `z ↦ E(z) c` is harmonic off the origin, in coordinates on Euclidean space. -/
theorem harmonicOnNhd_cliffordCoordinatesL2_fundamentalSolution_mul (c : EuclideanCliffordAlgebra (n + 1)) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 fun w => fundamentalSolution (n + 1) w * c)
      ({0}ᶜ : Set 𝔼) := by
  have h : (cliffordCoordinatesL2 fun w => fundamentalSolution (n + 1) w * c) =
      ((𝕄).flip (𝔈 c)) ∘
        ((-((sphereMeasure (n + 1)).real univ)⁻¹) • cliffordCoordinatesL2 (cauchyKernel (n + 1))) := by
    funext z
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, fundamentalSolution,
      cliffordMulCoord_apply]
  have hK := harmonicOnNhd_cauchyKernel (n := n + 1)
  have hset : (𝔢 ⁻¹' {0}ᶜ : Set 𝔼) = {0}ᶜ := by ext z; simp
  rw [hset] at hK
  rw [h]
  exact hK.const_smul.comp_CLM _

/-- The Cauchy kernels `x ↦ E(x − a) c` with pole `a ∉ K`, as continuous functions on `K`, depending continuously on
`a` off `K`. -/
theorem exists_continuousOn_fundamentalSolution_mul_restrict {K : Set 𝔼} (c : EuclideanCliffordAlgebra (n + 1)) :
    ∃ Φ : 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ a ∉ K, ∀ x : K, Φ a x = cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a)) ∧
      ContinuousOn Φ Kᶜ := by
  classical
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : 𝔼 → EuclideanCliffordCoordinates (n + 1),
      Γ = cliffordCoordinatesL2 fun w => fundamentalSolution (n + 1) w * c := ⟨_, rfl⟩
  have hΓ : ContinuousOn Γ {0}ᶜ :=
    hΓdef ▸ (harmonicOnNhd_cliffordCoordinatesL2_fundamentalSolution_mul c).continuousOn
  have hc : ∀ a ∉ K, Continuous fun x : K => Γ (x - a) := fun a ha =>
    hΓ.comp_continuous (continuous_subtype_val.sub continuous_const) fun x =>
      mem_compl_singleton_iff.2 (sub_ne_zero.2 fun h => ha (h ▸ x.2))
  refine ⟨fun a => if ha : a ∉ K then ⟨_, hc a ha⟩ else 0, fun a ha x => by simp [ha, hΓdef], ?_⟩
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
  refine (hΓ.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst).continuousOn
    fun p hp => mem_compl_singleton_iff.2 (sub_ne_zero.2 fun h => hp.1 (h ▸ p.2.2))).congr fun p hp => ?_
  obtain ⟨a, x⟩ := p
  have ha : a ∉ K := hp.1
  simp [Function.uncurry, ha]

/-- **A function monogenic on a ball about the origin is a uniform limit of monogenic polynomials** on each compact
subset [BDS82, 16.5, p. 143], `n ≥ 2`: its Taylor partial sums, sums of inner spherical monogenics
(`exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm`). -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_ball {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ} (hR : 0 < R)
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKR : K ⊆ ball 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CliffordPolynomial n, PolynomialMonogenic P ∧
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize n P) x‖ < ε := by
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (tendstoLocallyUniformlyOn_cliffordTaylorTerm hn hΩ hf hD hB) K hKR hK
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hU ε hε).exists
  choose Q hQ hQf using fun k => exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn
    hΩ hf hD (y₀ := 0) (hB (mem_ball_self hR)) k
  refine ⟨∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k, ?_, fun x hx => ?_⟩
  · unfold PolynomialMonogenic
    rw [← polynomialDiracLinearMap_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [LinearMap.map_smul_of_tower, polynomialDiracLinearMap_apply,
      ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).2, smul_zero]
  · have h := hN x hx
    rw [dist_eq_norm] at h
    convert h using 2
    simp only [cliffordCoordinatesL2, cliffordCoordinates, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, hQf, sub_zero]

/-- **The Cauchy kernels off `K` in a closed subspace of `C(K)`**, `n + 1 ≥ 2`: if a closed subspace `M` contains
`x ↦ E(x − b) c` for every `b` near a point `a₀` of a connected open `W` off `K`, it contains it for every `b ∈ W`.
Otherwise Hahn–Banach gives `L` vanishing on `M` and not on `E(· − a) c`; `b ↦ L(E(· − b) c)` is continuous off `K` with
the mean-value property, `b ↦ E(x − b) c` being harmonic off `x`, so harmonic, and zero near `a₀`, so zero on `W`. -/
theorem mem_of_isPreconnected_of_eventually_mem (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {c : EuclideanCliffordAlgebra (n + 1)} {Φ : 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ a ∉ K, ∀ x : K, Φ a x = cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    (hΦc : ContinuousOn Φ Kᶜ) {M : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1))}
    (hM : IsClosed (M : Set C(K, EuclideanCliffordCoordinates (n + 1)))) {W : Set 𝔼} (hW : IsOpen W)
    (hWc : IsPreconnected W) (hWK : W ⊆ Kᶜ) {a₀ : 𝔼} (ha₀ : a₀ ∈ W) (h₀ : ∀ᶠ b in 𝓝 a₀, Φ b ∈ M) {a : 𝔼}
    (ha : a ∈ W) : Φ a ∈ M := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  by_contra haM
  obtain ⟨L, t, hLt, htL⟩ := geometric_hahn_banach_closed_point M.convex hM haM
  have hL0 : ∀ φ ∈ M, L φ = 0 := fun φ hφ => by
    by_contra h0
    have h := hLt ((t / L φ) • φ) (M.smul_mem _ hφ)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0] at h
    exact lt_irrefl _ h
  have ht : 0 < t := by simpa using hLt 0 M.zero_mem
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : 𝔼 → EuclideanCliffordCoordinates (n + 1),
      Γ = cliffordCoordinatesL2 fun w => fundamentalSolution (n + 1) w * c := ⟨_, rfl⟩
  have hΓh : InnerProductSpace.HarmonicOnNhd Γ {0}ᶜ :=
    hΓdef ▸ harmonicOnNhd_cliffordCoordinatesL2_fundamentalSolution_mul c
  obtain ⟨u, hudef⟩ : ∃ u : 𝔼 → ℝ, u = fun b => L (Φ b) := ⟨_, rfl⟩
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have huc : ContinuousOn u Kᶜ := hudef ▸ L.continuous.comp_continuousOn hΦc
  -- the mean-value property
  have hmv : HasSphereMeanValueOn (n + 1) u Kᶜ := by
    intro b hb r hr hsub
    have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
    have hvc : ContinuousOn (fun z => Φ (b + r • z)) (closedBall 0 1) :=
      continuousOn_comp_add_smul_closedBall hr (hΦc.mono hsub)
    have hint : Integrable (fun ω : unitSphere (n + 1) => Φ (b + r • (ω : 𝔼))) (sphereMeasure (n + 1)) :=
      integrable_sphereMeasure_of_continuous
        (hvc.comp_continuous continuous_subtype_val fun ω => sphere_subset_closedBall ω.2)
    have hmem : ∀ ω : unitSphere (n + 1), b + r • (ω : 𝔼) ∉ K := fun ω => hsub (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (sphere_subset_closedBall ω.2 |> mem_closedBall_zero_iff.1))
    have hmean : ∫ ω, Φ (b + r • (ω : 𝔼)) ∂sphereMeasure (n + 1) = (sphereMeasure (n + 1)).real univ • Φ b := by
      ext x : 1
      have h1 := (ContinuousMap.evalCLM (R := ℝ) x).integral_comp_comm hint
      simp only [ContinuousMap.evalCLM_apply] at h1
      rw [← h1, ContinuousMap.smul_apply, hΦ b hb x]
      rw [integral_congr_ae (Eventually.of_forall fun ω => hΦ _ (hmem ω) x)]
      -- the mean-value property of `y ↦ E(x − y) c`
      have hxy : ∀ y ∈ closedBall b r, (x : 𝔼) - y ≠ 0 := fun y hy => sub_ne_zero.2 fun h => hsub hy (h ▸ x.2)
      have hcont : ContinuousOn (fun y => Γ (x - y)) (closedBall b r) :=
        hΓh.continuousOn.comp (continuous_const.sub continuous_id).continuousOn fun y hy =>
          mem_compl_singleton_iff.2 (hxy y hy)
      have hharm : InnerProductSpace.HarmonicOnNhd (fun y => Γ (x - y)) (ball b r) := fun y hy => by
        have hneg : ∀ z : 𝔼, (x : 𝔼) + (-1 : ℝ) • z = x - z := fun z => by
          rw [neg_one_smul, ← sub_eq_add_neg]
        have h := harmonicAt_comp_add_smul (u := Γ) (c := (x : 𝔼)) (r := -1) (y := y)
          (by rw [hneg]; exact hΓh _ (mem_compl_singleton_iff.2 (hxy y (ball_subset_closedBall hy))))
        simpa only [hneg] using h
      have h2 := eq_inv_smul_integral_of_harmonicOnNhd hn hr hcont hharm
      rw [← hΓdef] at *
      rw [h2, smul_inv_smul₀ hσ]
    show u b = _ * ∫ ω, u (b + r • (ω : 𝔼)) ∂sphereMeasure (n + 1)
    rw [hudef]
    simp only
    rw [L.integral_comp_comm hint, hmean, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hσ]
  have hharm : InnerProductSpace.HarmonicOnNhd u W := fun b hb =>
    harmonicOnNhd_of_hasSphereMeanValueOn hn hopen huc hmv b (hWK hb)
  -- zero near `a₀`, so on `W`
  have hev : u =ᶠ[𝓝 a₀] fun _ => 0 := h₀.mono fun b hb => by rw [hudef]; exact hL0 _ hb
  have h := eqOn_of_harmonicOnNhd_of_eventuallyEq hn hW hWc hharm
    (InnerProductSpace.harmonicOnNhd_const 0) ha₀ hev ha
  rw [hudef] at h
  simp only at h
  linarith

/-- **The Cauchy kernels with pole far out**, `n + 1 ≥ 2`: a closed subspace of `C(K)` containing the monogenic
polynomials contains `x ↦ E(x − a) c` for `K ⊆ B̄(0, R₀)` and `|a| > max R₀ 0`, monogenic on `B(0, |a|) ⊇ K`
(`exists_polynomialMonogenic_norm_sub_lt_of_ball`). -/
theorem mem_of_polynomialMonogenic (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {c : EuclideanCliffordAlgebra (n + 1)} {Φ : 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ a ∉ K, ∀ x : K, Φ a x = cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    {M : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1))}
    (hM : IsClosed (M : Set C(K, EuclideanCliffordCoordinates (n + 1))))
    (hMP : ∀ P : CliffordPolynomial (n + 1), PolynomialMonogenic P → ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ x : K, φ x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x) → φ ∈ M)
    {R₀ : ℝ} (hR₀ : K ⊆ closedBall 0 R₀) {a : 𝔼} (ha : max R₀ 0 < ‖a‖) : Φ a ∈ M := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hR : 0 < ‖a‖ := (le_max_right R₀ 0).trans_lt ha
  have haK : a ∉ K := fun h => by
    have := mem_closedBall_zero_iff.1 (hR₀ h)
    linarith [le_max_left R₀ 0]
  rw [← SetLike.mem_coe, ← hM.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  have hf2 : (fun w => fundamentalSolution (n + 1) (w - 𝔢 a) * c) =
      fun w => cauchyKernel (n + 1) (w - 𝔢 a) * ((-((sphereMeasure (n + 1)).real univ)⁻¹) • c) := by
    funext w
    rw [fundamentalSolution, smul_mul_assoc, mul_smul_comm]
  have hB : ball (0 : 𝔼) ‖a‖ ⊆ 𝔢 ⁻¹' {𝔢 a}ᶜ := fun z hz => by
    rw [mem_preimage, mem_compl_singleton_iff]
    intro h
    rw [(𝔢).injective h, mem_ball_zero_iff] at hz
    exact lt_irrefl _ hz
  have hKR : K ⊆ ball 0 ‖a‖ := fun x hx =>
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hR₀ hx)).trans_lt ((le_max_left _ _).trans_lt ha))
  obtain ⟨P, hP, hPK⟩ := exists_polynomialMonogenic_norm_sub_lt_of_ball hn isOpen_compl_singleton
    (hf2 ▸ cliffordContDiffOn_two_cauchyKernel_sub_mul (𝔢 a) _)
    (hf2 ▸ smoothDirac_cauchyKernel_sub_mul (𝔢 a) _) hR hB hK hKR (half_pos hδ)
  have hPc : Continuous fun x : K => cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x :=
    (cliffordPolynomialRealize_smooth P).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  refine ⟨⟨_, hPc⟩, hMP P hP _ fun _ => rfl, lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hδ).le).2 fun x => ?_)
    (half_lt_self hδ)⟩
  rw [hΦ a haK x, dist_eq_norm]
  convert (hPK x x.2).le using 3
  simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_sub]

/-- **The estimate** `|qₖ(u, y)| ≤ C δ^{1−n} (2 n e |u|/δ)ᵏ` for `|y| ≥ δ > 0`, uniformly, `n ≥ 2`: `qₖ(u, y)` is
`D^k E(y)(−u, …, −u)/k!`, each coordinate of `E` is harmonic on `B̄(y, δ/2)`, where `|E| ≤ C (δ/2)^{1−n}`, so the
interior estimate `‖D^k‖ ≤ (n k/(δ/2))ᵏ sup |E|` (`norm_iteratedFDeriv_le_of_harmonicOnNhd`) and `kᵏ/k! ≤ eᵏ` give the
bound. -/
theorem exists_norm_laurentKernel_le_pow_of_le_norm {m : ℕ} (hm : 2 ≤ m) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (u y : EuclideanSpace ℝ (Fin m)) {δ : ℝ}, 0 < δ → δ ≤ ‖y‖ →
      ‖laurentKernel m k u y‖ ≤ C * δ ^ (1 - (m : ℝ)) * (2 * m * Real.exp 1 * ‖u‖ / δ) ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le m
  refine ⟨C * 2 ^ ((m : ℝ) - 1), by positivity, fun k u y δ hδ hδy => ?_⟩
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanSpace ℝ (Fin m) → EuclideanCliffordCoordinates m,
      F = cliffordCoordinatesL2 (cauchyKernel m) := ⟨_, rfl⟩
  have hR : 0 < δ / 2 := by positivity
  have hball : closedBall y (δ / 2) ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))) := fun z hz h0 => by
    rw [mem_singleton_iff] at h0
    rw [h0, mem_closedBall, dist_zero_left] at hz
    linarith
  have hnorm : ∀ z ∈ closedBall y (δ / 2), δ / 2 ≤ ‖z‖ := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    have := norm_sub_norm_le y z
    rw [norm_sub_rev] at hz
    linarith
  set M := C * 2 ^ ((m : ℝ) - 1) * δ ^ (1 - (m : ℝ))
  have hM : ∀ z ∈ closedBall y (δ / 2), ‖F z‖ ≤ M := fun z hz => by
    rw [hFdef]
    have h1 := hC (euclideanSpaceEquiv m z)
    rw [euclideanNorm_euclideanSpaceEquiv] at h1
    have hz := hnorm z hz
    have h2 : ‖z‖ ^ (1 - (m : ℝ)) ≤ (δ / 2) ^ (1 - (m : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hR hz (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm])
    have h3 : (δ / 2) ^ (1 - (m : ℝ)) = 2 ^ ((m : ℝ) - 1) * δ ^ (1 - (m : ℝ)) := by
      rw [Real.div_rpow hδ.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
    calc ‖cliffordCoordinatesL2 (cauchyKernel m) z‖ ≤ C * ‖z‖ ^ (1 - (m : ℝ)) := h1
      _ ≤ C * (2 ^ ((m : ℝ) - 1) * δ ^ (1 - (m : ℝ))) := mul_le_mul_of_nonneg_left (h2.trans h3.le) hC0
      _ = M := by simp only [M]; ring
  have hFh : InnerProductSpace.HarmonicOnNhd F ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))) := by
    have hK := harmonicOnNhd_cauchyKernel (n := m)
    have hset : (euclideanSpaceEquiv m ⁻¹' {0}ᶜ : Set (EuclideanSpace ℝ (Fin m))) = {0}ᶜ := by ext z; simp
    rw [hset] at hK
    rw [hFdef]; exact hK
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hδ.trans_le hδy)
  have hFs : ∀ s : Finset (Fin m), ‖iteratedFDeriv ℝ k (fun z => F z s) y‖ ≤ ((m : ℝ) * k / (δ / 2)) ^ k * M :=
    fun s => norm_iteratedFDeriv_le_of_harmonicOnNhd hm isOpen_compl_singleton
      (hFh.comp_CLM (ContinuousLinearMap.proj s)) hR hball
      (fun z hz => (norm_le_pi_norm (F z) s).trans (hM z hz)) k
  have hq : laurentKernel m k u y = ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k F y (fun _ => -u) := by
    rw [laurentKernel, cliffordCoordinatesL2_cliffordTaylorTerm, hFdef]
  have hM0 : 0 ≤ M := by positivity
  have hcoord : ∀ s : Finset (Fin m), ‖iteratedFDeriv ℝ k F y (fun _ => -u) s‖ ≤
      ((m : ℝ) * k / (δ / 2)) ^ k * M * ‖u‖ ^ k := fun s => by
    have hc := contDiffAt_cliffordCoordinatesL2_cauchyKernel (n := m) hy0
    rw [← hFdef] at hc
    have h := (ContinuousLinearMap.proj s).iteratedFDeriv_comp_left hc (i := k) (by exact_mod_cast le_top)
    have hval : iteratedFDeriv ℝ k F y (fun _ => -u) s = iteratedFDeriv ℝ k (fun z => F z s) y (fun _ => -u) := by
      rw [show (fun z => F z s) = (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates m →L[ℝ] ℝ) ∘ F from rfl,
        h]
      rfl
    rw [hval]
    calc ‖iteratedFDeriv ℝ k (fun z => F z s) y (fun _ => -u)‖
        ≤ ‖iteratedFDeriv ℝ k (fun z => F z s) y‖ * ∏ _i : Fin k, ‖-u‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ ((m : ℝ) * k / (δ / 2)) ^ k * M * ‖u‖ ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_neg]
          gcongr
          exact hFs s
  have hexp : ((k : ℝ) ^ k / k.factorial) ≤ Real.exp 1 ^ k := by
    rw [Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k
  rw [hq, norm_smul, norm_inv, Real.norm_natCast]
  have hbound : ‖iteratedFDeriv ℝ k F y (fun _ => -u)‖ ≤ ((m : ℝ) * k / (δ / 2)) ^ k * M * ‖u‖ ^ k :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 hcoord
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc ((k.factorial : ℝ))⁻¹ * ‖iteratedFDeriv ℝ k F y (fun _ => -u)‖
      ≤ ((k.factorial : ℝ))⁻¹ * (((m : ℝ) * k / (δ / 2)) ^ k * M * ‖u‖ ^ k) := by gcongr
    _ = M * (2 * m * ‖u‖ / δ) ^ k * ((k : ℝ) ^ k / k.factorial) := by
        field_simp
        ring
    _ ≤ M * (2 * m * ‖u‖ / δ) ^ k * Real.exp 1 ^ k := by gcongr
    _ = C * 2 ^ ((m : ℝ) - 1) * δ ^ (1 - (m : ℝ)) * (2 * m * Real.exp 1 * ‖u‖ / δ) ^ k := by
        simp only [M]
        rw [show 2 * (m : ℝ) * Real.exp 1 * ‖u‖ / δ = (2 * m * ‖u‖ / δ) * Real.exp 1 by ring, mul_pow]
        ring

/-- `z ↦ h(z − p) c` is `C¹` and monogenic off `p` for `h` monogenic off the origin. -/
theorem cliffordContDiffOn_sub_mul_of_smoothMonogenicOnNhd {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hh : SmoothMonogenicOnNhd h {0}ᶜ) (p : EuclideanPoint (n + 1)) (c : EuclideanCliffordAlgebra (n + 1)) :
    CliffordContDiffOn 1 (fun z => h (z - p) * c) {p}ᶜ ∧ EqOn (smoothDirac fun z => h (z - p) * c) 0 {p}ᶜ := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 hh
  have hs1 : ContDiffOn ℝ 1 (cliffordCoordinates fun z => h (z - p)) {p}ᶜ := by
    have : cliffordCoordinates (fun z => h (z - p)) = cliffordCoordinates h ∘ fun z => z - p := rfl
    rw [this]
    exact (show ContDiffOn ℝ 1 (cliffordCoordinates h) {0}ᶜ from hs.cliffordContDiffOn 1).comp
      (contDiffOn_id.sub contDiffOn_const) fun z hz => mem_compl_singleton_iff.2 (sub_ne_zero.2 hz)
  refine ⟨?_, fun z hz => ?_⟩
  · unfold CliffordContDiffOn
    have h : cliffordCoordinates (fun z => h (z - p) * c) =
        fun z => ((𝕄).flip (𝔈 c)) (cliffordCoordinates (fun z => h (z - p)) z) := by
      funext z
      simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
    rw [h]
    exact ((𝕄).flip (𝔈 c)).contDiff.comp_contDiffOn hs1
  · have hd : DifferentiableAt ℝ (cliffordCoordinates fun z => h (z - p)) z :=
      (hs1.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hz)
    rw [smoothDirac_mul_const_apply hd]
    have : (fun z => h (z - p)) = fun z => h (z + -p) := by
      funext z; rw [sub_eq_add_neg]
    rw [this, smoothDirac_comp_add, ← sub_eq_add_neg,
      hD (mem_compl_singleton_iff.2 (sub_ne_zero.2 hz)), Pi.zero_apply, zero_mul, Pi.zero_apply]

/-- **The Cauchy kernels with pole near `s`**, `n + 1 ≥ 2`: a closed subspace of `C(K)` containing the Laurent kernels
`x ↦ qₖ(u, x − s) c'` at `s ∉ K` — the derivatives `(−1)ᵏ/k! ⟨u, ∇⟩ᵏ E(x − s) c'` — contains `x ↦ E(x − a) c` for `a`
near `s`: for `|a − s| < δ/4`, `δ` the distance from `s` to `K`, the partial sums of `E(x − a) = ∑ₖ qₖ(a − s, x − s)`
(`hasSum_laurentKernel`) converge uniformly on `K` (`exists_norm_laurentKernel_le_pow_of_le_norm`). -/
theorem eventually_mem_of_laurentKernelFun (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {c : EuclideanCliffordAlgebra (n + 1)} {Φ : 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ a ∉ K, ∀ x : K, Φ a x = cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    {M : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1))}
    (hM : IsClosed (M : Set C(K, EuclideanCliffordCoordinates (n + 1)))) {s : 𝔼} (hs : s ∉ K)
    (hMq : ∀ (k : ℕ) (u : 𝔼) (c' : EuclideanCliffordAlgebra (n + 1)) (φ : C(K, EuclideanCliffordCoordinates (n + 1))),
      (∀ x : K, φ x = cliffordCoordinatesL2 (fun z => laurentKernelFun (n + 1) k u (z - 𝔢 s) * c') x) → φ ∈ M) :
    ∀ᶠ a in 𝓝 s, Φ a ∈ M := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds hs)
  have hδx : ∀ x ∈ K, δ ≤ ‖(x : 𝔼) - s‖ := fun x hx => by
    by_contra h
    exact hδK (mem_ball.2 (by rw [dist_eq_norm]; linarith)) hx
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_le_pow_of_le_norm hn
  set c' : EuclideanCliffordAlgebra (n + 1) := (-((sphereMeasure (n + 1)).real univ)⁻¹) • c
  set Λ := (𝕄).flip (𝔈 c')
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = δ / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρδ : ρ ≤ δ / 4 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
  filter_upwards [ball_mem_nhds s hρ] with a ha
  have haK : a ∉ K := fun h => by
    have := hδx a h
    rw [mem_ball, dist_eq_norm] at ha
    linarith
  set u := a - s
  have hu : ‖u‖ < ρ := by rw [mem_ball, dist_eq_norm] at ha; exact ha
  -- the terms and their bound
  have hterm : ∀ x : K, HasSum (fun k => Λ (laurentKernel (n + 1) k u ((x : 𝔼) - s))) (Φ a x) := by
    intro x
    have hux : ‖u‖ < ‖(x : 𝔼) - s‖ := by linarith [hδx x x.2]
    have h := (hasSum_laurentKernel (by omega) hux).mapL Λ
    convert h using 1
    rw [hΦ a haK, sub_sub_sub_cancel_right]
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, fundamentalSolution, Λ, c',
      cliffordMulCoord_apply]
  set B : ℕ → ℝ := fun k => ‖Λ‖ * (C * δ ^ (1 - ((n + 1 : ℕ) : ℝ))) * (1 / 2) ^ k
  have hB : Summable B := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound : ∀ k, ∀ x : K, x ∈ univ → ‖Λ (laurentKernel (n + 1) k u ((x : 𝔼) - s))‖ ≤ B k := by
    intro k x _
    have h1 := hq k u ((x : 𝔼) - s) hδ (hδx x x.2)
    have h2 : (2 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 * ‖u‖ / δ) ^ k ≤ (1 / 2) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [div_le_iff₀ hδ]
      have : ‖u‖ * (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1) ≤ δ := by
        rw [hρdef, lt_div_iff₀ (by positivity)] at hu; exact hu.le
      nlinarith
    calc ‖Λ (laurentKernel (n + 1) k u ((x : 𝔼) - s))‖
        ≤ ‖Λ‖ * ‖laurentKernel (n + 1) k u ((x : 𝔼) - s)‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * (C * δ ^ (1 - ((n + 1 : ℕ) : ℝ)) * (1 / 2) ^ k) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = B k := by simp only [B]; ring
  have hU := tendstoUniformlyOn_tsum_nat hB hbound
  -- the partial sums, monogenic off `s`
  rw [← SetLike.mem_coe, ← hM.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hU (ε / 2) (half_pos hε)).exists
  have hmono : ∀ k, SmoothMonogenicOnNhd (laurentKernelFun (n + 1) k u) {0}ᶜ := fun k =>
    (isOuterSphericalMonogenic_laurentKernelFun (by omega) k u).1
  obtain ⟨g, hgdef⟩ : ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      g = fun z => ∑ k ∈ Finset.range N, laurentKernelFun (n + 1) k u (z - 𝔢 s) * c' := ⟨_, rfl⟩
  have hg1 : CliffordContDiffOn 1 g {𝔢 s}ᶜ := by
    unfold CliffordContDiffOn
    rw [hgdef, cliffordCoordinates_finset_sum, Finset.sum_fn]
    exact ContDiffOn.sum fun k _ => (cliffordContDiffOn_sub_mul_of_smoothMonogenicOnNhd (hmono k) _ _).1
  have hgD : EqOn (smoothDirac g) 0 {𝔢 s}ᶜ := fun z hz => by
    rw [hgdef, smoothDirac_finset_sum_apply _ isOpen_compl_singleton
      (fun k _ => (cliffordContDiffOn_sub_mul_of_smoothMonogenicOnNhd (hmono k) _ _).1) hz]
    exact Finset.sum_eq_zero fun k _ => (cliffordContDiffOn_sub_mul_of_smoothMonogenicOnNhd (hmono k) _ _).2 hz
  have hgx : ∀ x : K, cliffordCoordinatesL2 g x =
      ∑ k ∈ Finset.range N, Λ (laurentKernel (n + 1) k u ((x : 𝔼) - s)) := fun x => by
    have hx0 : 𝔢 x - 𝔢 s ≠ 0 := fun h => hs (by rw [← (𝔢).injective (sub_eq_zero.1 h)]; exact x.2)
    rw [hgdef]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [laurentKernelFun, hx0, Λ, ← cliffordMulCoord_apply, map_sub]
  have hgc : Continuous fun x : K => cliffordCoordinatesL2 g x :=
    (show ContinuousOn (cliffordCoordinates g) {𝔢 s}ᶜ from hg1.continuousOn).comp_continuous
      ((𝔢).continuous.comp continuous_subtype_val) fun x =>
        mem_compl_singleton_iff.2 fun h => hs (by rw [← (𝔢).injective h]; exact x.2)
  have hoff : ∀ x : K, 𝔢 x ∈ ({𝔢 s}ᶜ : Set (EuclideanPoint (n + 1))) := fun x =>
    mem_compl_singleton_iff.2 fun h => hs (by rw [← (𝔢).injective h]; exact x.2)
  have hkc : ∀ k, Continuous fun x : K =>
      cliffordCoordinatesL2 (fun z => laurentKernelFun (n + 1) k u (z - 𝔢 s) * c') x := fun k =>
    (show ContinuousOn (cliffordCoordinates _) {𝔢 s}ᶜ from
      (cliffordContDiffOn_sub_mul_of_smoothMonogenicOnNhd (hmono k) _ c').1.continuousOn).comp_continuous
      ((𝔢).continuous.comp continuous_subtype_val) hoff
  have hgM : (⟨_, hgc⟩ : C(K, EuclideanCliffordCoordinates (n + 1))) ∈ M := by
    have : (⟨_, hgc⟩ : C(K, EuclideanCliffordCoordinates (n + 1))) =
        ∑ k ∈ Finset.range N, (⟨_, hkc k⟩ : C(K, EuclideanCliffordCoordinates (n + 1))) := by
      ext1 x
      simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply, hgdef, cliffordCoordinatesL2,
        cliffordCoordinates_apply, map_sum]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => hMq k u c' _ fun _ => rfl
  refine ⟨⟨_, hgc⟩, hgM,
    lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun x => ?_) (half_lt_self hε)⟩
  have h := hN x (mem_univ _)
  rw [(hterm x).tsum_eq] at h
  simp only [ContinuousMap.coe_mk]
  rw [hgx x]
  exact h.le

/-- **The Cauchy kernels with pole near `s`**, `n + 1 ≥ 2`: a closed subspace of `C(K)` containing the functions
monogenic off `s ∉ K` contains `x ↦ E(x − a) c` for `a` near `s`: the Laurent kernels at `s` are monogenic off `s`
(`isOuterSphericalMonogenic_laurentKernelFun`), so `eventually_mem_of_laurentKernelFun`. -/
theorem eventually_mem_of_smoothDirac_eq_zero (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {c : EuclideanCliffordAlgebra (n + 1)} {Φ : 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ a ∉ K, ∀ x : K, Φ a x = cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    {M : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1))}
    (hM : IsClosed (M : Set C(K, EuclideanCliffordCoordinates (n + 1)))) {s : 𝔼} (hs : s ∉ K)
    (hMs : ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn 1 g {𝔢 s}ᶜ →
      EqOn (smoothDirac g) 0 {𝔢 s}ᶜ → ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ x : K, φ x = cliffordCoordinatesL2 g x) → φ ∈ M) :
    ∀ᶠ a in 𝓝 s, Φ a ∈ M :=
  eventually_mem_of_laurentKernelFun hn hK hΦ hM hs fun k u c' φ hφ =>
    have h := cliffordContDiffOn_sub_mul_of_smoothMonogenicOnNhd
      (isOuterSphericalMonogenic_laurentKernelFun (by omega) k u).1 (𝔢 s) c'
    hMs _ h.1 h.2 φ hφ

/-- **Approximation by Cauchy kernels in `C(K)`** [BDS82, 18.1]: `exists_sum_fundamentalSolution_mul_approx` read
through the kernels `Φ c a = E(· − a) c` on `K`. -/
theorem exists_sum_norm_sub_lt {K : Set 𝔼} (hK : IsCompact K)
    {Φ : EuclideanCliffordAlgebra (n + 1) → 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ c, ∀ a ∉ K, ∀ x : K, Φ c a x =
      cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ 𝔢 ⁻¹' U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : ℕ → 𝔼) (c : ℕ → EuclideanCliffordAlgebra (n + 1)), (∀ k < N, a k ∉ K) ∧
      ∀ x : K, ‖cliffordCoordinatesL2 f x - ∑ k ∈ Finset.range N, Φ (c k) (a k) x‖ < ε := by
  obtain ⟨N, a, c, haK, happ⟩ := exists_sum_fundamentalSolution_mul_approx (hK.image (𝔢).continuous) hU
    (image_subset_iff.2 hKU) hf hD hε
  have hnot : ∀ k < N, (𝔢).symm (a k) ∉ K := fun k hk h => haK k hk ⟨_, h, by simp⟩
  refine ⟨N, fun k => (𝔢).symm (a k), c, hnot, fun x => ?_⟩
  convert happ (𝔢 x) ⟨x, x.2, rfl⟩ using 3
  · rfl
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hΦ _ _ (hnot k (Finset.mem_range.1 hk)) x]
  simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_sub]

/-- **Components reaching beyond a sphere are unbounded**: if `F` contains every `y` with `|y| > R`, the component of
`F` through such an `x` contains the ray `t x`, `t ≥ 1`. -/
theorem not_isBounded_connectedComponentIn_of_lt_norm {F : Set 𝔼} {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ y : 𝔼, R < ‖y‖ → y ∈ F) {x : 𝔼} (hx : R < ‖x‖) :
    ¬ Bornology.IsBounded (connectedComponentIn F x) := by
  have hx0 : 0 < ‖x‖ := hR.trans_lt hx
  have hray : (fun t : ℝ => t • x) '' Ici 1 ⊆ connectedComponentIn F x :=
    (isPreconnected_Ici.image (fun t : ℝ => t • x) (by fun_prop)).subset_connectedComponentIn
      ⟨1, Set.mem_Ici.2 le_rfl, one_smul ℝ x⟩ (by
        rintro _ ⟨t, ht, rfl⟩
        refine hF _ (hx.trans_le ?_)
        rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)]
        exact le_mul_of_one_le_left (norm_nonneg _) ht)
  intro hb
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : 𝔼)).1 hb
  have ht : (1 : ℝ) ≤ max 1 ((|C| + 1) / ‖x‖) := le_max_left _ _
  have h := mem_closedBall_zero_iff.1 (hC (hray ⟨_, ht, rfl⟩))
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)] at h
  have h2 : (|C| + 1) / ‖x‖ * ‖x‖ ≤ max 1 ((|C| + 1) / ‖x‖) * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  rw [div_mul_cancel₀ _ hx0.ne'] at h2
  linarith [le_abs_self C]

/-- **Every Cauchy kernel off `K` in a closed subspace of `C(K)` containing the monogenic polynomials**, `n + 1 ≥ 2`,
when no component of `ℝ^{n+1} ∖ K` is bounded: each component reaches far out (`mem_of_polynomialMonogenic`,
`mem_of_isPreconnected_of_eventually_mem`). -/
theorem mem_of_not_isBounded (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    (hKb : ∀ a ∉ K, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) {c : EuclideanCliffordAlgebra (n + 1)}
    {Φ : 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ a ∉ K, ∀ x : K, Φ a x = cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    (hΦc : ContinuousOn Φ Kᶜ) {M : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1))}
    (hM : IsClosed (M : Set C(K, EuclideanCliffordCoordinates (n + 1))))
    (hMP : ∀ P : CliffordPolynomial (n + 1), PolynomialMonogenic P → ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ x : K, φ x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x) → φ ∈ M)
    {a : 𝔼} (ha : a ∉ K) : Φ a ∈ M := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : 𝔼)
  obtain ⟨b, hbW, hbR⟩ : ∃ b ∈ connectedComponentIn Kᶜ a, max R₀ 0 < ‖b‖ := by
    by_contra h
    push Not at h
    exact hKb a ha ((Metric.isBounded_closedBall (x := (0 : 𝔼)) (r := max R₀ 0)).subset fun y hy =>
      mem_closedBall_zero_iff.2 (h y hy))
  exact mem_of_isPreconnected_of_eventually_mem hn hK hΦ hΦc hM hK.isClosed.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hbW
    (by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hbR] with b' hb' using
        mem_of_polynomialMonogenic hn hK hΦ hM hMP hR₀ hb')
    (mem_connectedComponentIn ha)

/-- **Runge's theorem** [BDS82, 18.4–18.5, pp. 152–153], for `K` compact with no bounded component of `ℝ^{n+1} ∖ K`
and `f` monogenic of class `C¹` on an open `U ⊇ K`, `n + 1 ≥ 2`: monogenic polynomials uniformly within `ε` of `f` on
`K`. The closure of the monogenic polynomials in `C(K)` contains every Cauchy kernel `x ↦ E(x − a) c`, `a ∉ K`: those
far out (`mem_of_polynomialMonogenic`), hence those in each component of `ℝ^{n+1} ∖ K`, all unbounded
(`mem_of_isPreconnected_of_eventually_mem`); so the sums of [BDS82, 18.1] and `f`. -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_not_isBounded (hn : 2 ≤ n + 1) {K : Set 𝔼}
    (hK : IsCompact K) (hKb : ∀ a ∉ K, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hKU : K ⊆ 𝔢 ⁻¹' U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖ < ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- the monogenic polynomials on `K`
  have hρc : ∀ P : CliffordPolynomial (n + 1),
      Continuous fun x : K => cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x := fun P =>
    (cliffordPolynomialRealize_smooth P).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CliffordPolynomial (n + 1) →ₗ[ℝ] C(K, EuclideanCliffordCoordinates (n + 1)),
      ∀ P (x : K), ρ P x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x :=
    ⟨{ toFun := fun P => ⟨_, hρc P⟩
       map_add' := fun P Q => by
         ext x s
         simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_add]
       map_smul' := fun r P => by
         ext x s
         simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul] }, fun _ _ => rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1)),
      S = (LinearMap.ker (polynomialDiracLinearMap (n := n + 1))).map ρ := ⟨_, rfl⟩
  have hMP : ∀ P : CliffordPolynomial (n + 1), PolynomialMonogenic P →
      ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ x : K, φ x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x) → φ ∈ S.topologicalClosure :=
    fun P hP φ hφ => S.le_topologicalClosure (by
      rw [hSdef, show φ = ρ P from ContinuousMap.ext fun x => by rw [hφ, hρ]]
      exact Submodule.mem_map_of_mem (by rw [LinearMap.mem_ker, polynomialDiracLinearMap_apply]; exact hP))
  have hM := S.isClosed_topologicalClosure
  -- every Cauchy kernel off `K`
  choose Φ hΦ hΦc using fun c : EuclideanCliffordAlgebra (n + 1) =>
    exists_continuousOn_fundamentalSolution_mul_restrict (K := K) c
  have hmem : ∀ c, ∀ a ∉ K, Φ c a ∈ S.topologicalClosure := fun c a ha =>
    mem_of_not_isBounded hn hK hKb (hΦ c) (hΦc c) hM hMP ha
  -- hence `f`
  obtain ⟨N, a, c, haK, happ⟩ := exists_sum_norm_sub_lt hK hΦ hU hKU hf hD (half_pos hε)
  have hsum : ∑ k ∈ Finset.range N, Φ (c k) (a k) ∈ S.topologicalClosure :=
    Submodule.sum_mem _ fun k hk => hmem _ _ (haK k (Finset.mem_range.1 hk))
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hsum
  obtain ⟨φ, hφS, hφ⟩ := hsum (ε / 2) (half_pos hε)
  rw [hSdef] at hφS
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hφS
  refine ⟨P, by rw [LinearMap.mem_ker, polynomialDiracLinearMap_apply] at hP; exact hP, fun x hx => ?_⟩
  have h := ContinuousMap.dist_apply_le_dist (f := ∑ k ∈ Finset.range N, Φ (c k) (a k)) (g := ρ P) ⟨x, hx⟩
  rw [hρ, dist_eq_norm] at h
  have h' := happ ⟨x, hx⟩
  rw [← ContinuousMap.sum_apply] at h'
  calc ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖
      ≤ ‖cliffordCoordinatesL2 f x - (∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩‖ +
        ‖(∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩ -
          cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h' (h.trans_lt hφ)
    _ = ε := add_halves ε

/-- **Runge's theorem** [BDS82, 18.4–18.5, pp. 152–153]: for `K` compact with connected complement and `f`
monogenic of class `C¹` on an open `U ⊇ K`, `n + 1 ≥ 2`, there are monogenic polynomials uniformly within `ε` of `f`
on `K`: the complement, unbounded, is its only component (`exists_polynomialMonogenic_norm_sub_lt_of_not_isBounded`). -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_isPreconnected_compl (hn : 2 ≤ n + 1) {K : Set 𝔼}
    (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hKU : K ⊆ 𝔢 ⁻¹' U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖ < ε := by
  refine exists_polynomialMonogenic_norm_sub_lt_of_not_isBounded hn hK (fun a ha hb => ?_) hU hKU hf hD hε
  rw [hKc.connectedComponentIn ha] at hb
  obtain ⟨R₀, hR₀⟩ := (hK.isBounded.union hb).subset_closedBall (0 : 𝔼)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : 𝔼, ‖a₀‖ = max R₀ 0 + 1 :=
    ⟨(max R₀ 0 + 1) • EuclideanSpace.single 0 1, by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]⟩
  have := mem_closedBall_zero_iff.1 (hR₀ (show a₀ ∈ K ∪ Kᶜ from em _))
  linarith [le_max_left R₀ 0]

/-- **Sums of Cauchy kernels are limits of functions with poles in `S`**, `n + 1 ≥ 2`: for `K` compact and poles
`aₖ`, each in a connected open `Wₖ ⊆ Kᶜ` that contains a point of `S` or is unbounded, some `g` monogenic of class `C¹`
off finitely many points of `S` is uniformly within `ε` of `∑ₖ E(x − aₖ) cₖ` on `K`. The closure in `C(K)` of the
functions monogenic off a finite `T ⊆ S` contains `E(· − a) c` for `a ∈ Wₖ`: from far out if `Wₖ` is unbounded
(`mem_of_polynomialMonogenic`), from near its point of `T` otherwise (`eventually_mem_of_smoothDirac_eq_zero`), by
`mem_of_isPreconnected_of_eventually_mem`. -/
theorem exists_norm_sum_sub_lt_of_forall_exists (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K) {S : Set 𝔼}
    {Φ : EuclideanCliffordAlgebra (n + 1) → 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ c, ∀ a ∉ K, ∀ x : K, Φ c a x =
      cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    (hΦc : ∀ c, ContinuousOn (Φ c) Kᶜ) (N : ℕ) (a : ℕ → 𝔼) (c : ℕ → EuclideanCliffordAlgebra (n + 1))
    (hS : ∀ k < N, ∃ W : Set 𝔼, IsOpen W ∧ IsPreconnected W ∧ W ⊆ Kᶜ ∧ a k ∈ W ∧
      ((∃ s ∈ S, s ∈ W) ∨ ¬ Bornology.IsBounded W)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset 𝔼, (T : Set 𝔼) ⊆ S ∧ ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 g (𝔢 '' T)ᶜ ∧ EqOn (smoothDirac g) 0 (𝔢 '' T)ᶜ ∧
      ∀ x : K, ‖(∑ k ∈ Finset.range N, Φ (c k) (a k)) x - cliffordCoordinatesL2 g x‖ < ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hn2 : 2 ≤ n + 1 := by omega
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  -- the functions monogenic off `T`
  have hTo : ∀ T : Finset 𝔼, IsOpen (𝔢 '' (T : Set 𝔼))ᶜ := fun T =>
    ((T.finite_toSet.image _).isClosed).isOpen_compl
  obtain ⟨A, hA⟩ : ∃ A : Finset 𝔼 → Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1)), ∀ T φ,
      φ ∈ A T ↔ ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        CliffordContDiffOn 1 g (𝔢 '' T)ᶜ ∧ EqOn (smoothDirac g) 0 (𝔢 '' T)ᶜ ∧
          ∀ x : K, φ x = cliffordCoordinatesL2 g x := by
    have hdiff : ∀ T : Finset 𝔼, ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        CliffordContDiffOn 1 g (𝔢 '' T)ᶜ → ∀ z ∈ (𝔢 '' (T : Set 𝔼))ᶜ,
          DifferentiableAt ℝ (cliffordCoordinates g) z := fun T g hg z hz =>
      ((show ContDiffOn ℝ 1 _ _ from hg).differentiableOn (by simp)).differentiableAt ((hTo T).mem_nhds hz)
    refine ⟨fun T =>
      { carrier := {φ | ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          CliffordContDiffOn 1 g (𝔢 '' T)ᶜ ∧ EqOn (smoothDirac g) 0 (𝔢 '' T)ᶜ ∧
            ∀ x : K, φ x = cliffordCoordinatesL2 g x}
        zero_mem' := by
          refine ⟨0, ?_, fun x _ => by simp, fun x => by simp [cliffordCoordinatesL2, cliffordCoordinates_apply]⟩
          unfold CliffordContDiffOn
          have : cliffordCoordinates (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) = 0 := by
            funext x; simp [cliffordCoordinates_apply]
          rw [this]
          exact contDiffOn_const
        add_mem' := by
          rintro φ ψ ⟨g, hg1, hgD, hgφ⟩ ⟨h, hh1, hhD, hhψ⟩
          refine ⟨fun y => g y + h y, ?_, fun z hz => ?_, fun x => ?_⟩
          · unfold CliffordContDiffOn
            have : cliffordCoordinates (fun y => g y + h y) = cliffordCoordinates g + cliffordCoordinates h := by
              funext x; simp [cliffordCoordinates_apply, map_add]
            rw [this]
            exact ContDiffOn.add hg1 hh1
          · rw [smoothDirac_add_apply (hdiff T g hg1 z hz) (hdiff T h hh1 z hz), hgD hz, hhD hz]
            simp
          · simp [hgφ, hhψ, cliffordCoordinatesL2, cliffordCoordinates_apply, map_add]
        smul_mem' := by
          rintro r φ ⟨g, hg1, hgD, hgφ⟩
          refine ⟨fun y => r • g y, ?_, fun z hz => ?_, fun x => ?_⟩
          · unfold CliffordContDiffOn
            have : cliffordCoordinates (fun y => r • g y) = r • cliffordCoordinates g := by
              funext x; simp [cliffordCoordinates_apply, map_smul]
            rw [this]
            exact ContDiffOn.const_smul r hg1
          · rw [smoothDirac_const_smul_apply (hdiff T g hg1 z hz), hgD hz]
            simp
          · simp [hgφ, cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul] }, fun _ _ => Iff.rfl⟩
  -- a point of `S` in the set of each `aₖ` reaching one
  choose W hW using fun k => show ∃ W : Set 𝔼, k < N → IsOpen W ∧ IsPreconnected W ∧ W ⊆ Kᶜ ∧ a k ∈ W ∧
      ((∃ s ∈ S, s ∈ W) ∨ ¬ Bornology.IsBounded W) from by
    by_cases h : k < N
    · obtain ⟨W, hW⟩ := hS k h
      exact ⟨W, fun _ => hW⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose s hs using fun k => show ∃ s : 𝔼, (∃ s ∈ S, s ∈ W k) → s ∈ S ∧ s ∈ W k from by
    by_cases h : ∃ s ∈ S, s ∈ W k
    · obtain ⟨s, hsS, hsW⟩ := h
      exact ⟨s, fun _ => ⟨hsS, hsW⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  set T : Finset 𝔼 := ((Finset.range N).filter fun k => ∃ s ∈ S, s ∈ W k).image s
  have hTS : (T : Set 𝔼) ⊆ S := by
    intro t ht
    simp only [T, Finset.coe_image, Finset.coe_filter, mem_image, Set.mem_ofPred_eq, Finset.mem_range] at ht
    obtain ⟨k, ⟨-, hb⟩, rfl⟩ := ht
    exact (hs k hb).1
  set M := (A T).topologicalClosure
  have hM : IsClosed (M : Set C(K, EuclideanCliffordCoordinates (n + 1))) := (A T).isClosed_topologicalClosure
  have hMP : ∀ P : CliffordPolynomial (n + 1), PolynomialMonogenic P →
      ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ x : K, φ x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x) → φ ∈ M := by
    intro P hP φ hφ
    refine (A T).le_topologicalClosure ((hA T φ).2 ⟨_, ?_, fun z _ => ?_, hφ⟩)
    · exact fun x _ => ((cliffordPolynomialRealize_smooth P).of_le (by simp)).contDiffAt.contDiffWithinAt
    · rw [smoothDirac_cliffordPolynomialRealize, hP, map_zero]
  have hMs : ∀ t ∈ T, ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 g {𝔢 t}ᶜ → EqOn (smoothDirac g) 0 {𝔢 t}ᶜ →
      ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)), (∀ x : K, φ x = cliffordCoordinatesL2 g x) → φ ∈ M := by
    intro t ht g hg1 hgD φ hφ
    have hsub : (𝔢 '' (T : Set 𝔼))ᶜ ⊆ {𝔢 t}ᶜ := compl_subset_compl.2
      (singleton_subset_iff.2 (mem_image_of_mem _ ht))
    exact (A T).le_topologicalClosure ((hA T φ).2 ⟨g, hg1.mono hsub, hgD.mono hsub, hφ⟩)
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : 𝔼)
  have hmem : ∀ k < N, Φ (c k) (a k) ∈ M := by
    intro k hk
    obtain ⟨hWo, hWc, hWK, haW, hWs⟩ := hW k hk
    by_cases hb : ∃ s ∈ S, s ∈ W k
    · obtain ⟨-, hsW⟩ := hs k hb
      have hsT : s k ∈ T := Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hb⟩, rfl⟩
      exact mem_of_isPreconnected_of_eventually_mem hn2 hK (hΦ _) (hΦc _) hM hWo hWc hWK hsW
        (eventually_mem_of_smoothDirac_eq_zero hn hK (hΦ _) hM (hWK hsW) (hMs _ hsT)) haW
    · have hub := hWs.resolve_left hb
      obtain ⟨b, hbW, hbR⟩ : ∃ b ∈ W k, max R₀ 0 < ‖b‖ := by
        by_contra h
        push Not at h
        exact hub ((Metric.isBounded_closedBall (x := (0 : 𝔼)) (r := max R₀ 0)).subset fun y hy =>
          mem_closedBall_zero_iff.2 (h y hy))
      exact mem_of_isPreconnected_of_eventually_mem hn2 hK (hΦ _) (hΦc _) hM hWo hWc hWK hbW
        (by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hbR] with b' hb' using
            mem_of_polynomialMonogenic hn2 hK (hΦ _) hM hMP hR₀ hb')
        haW
  -- hence the sum
  have hsum : ∑ k ∈ Finset.range N, Φ (c k) (a k) ∈ M :=
    Submodule.sum_mem _ fun k hk => hmem k (Finset.mem_range.1 hk)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hsum
  obtain ⟨φ, hφA, hφ⟩ := hsum ε hε
  obtain ⟨g, hg1, hgD, hgφ⟩ := (hA T φ).1 hφA
  refine ⟨T, hTS, g, hg1, hgD, fun x => ?_⟩
  have h := ContinuousMap.dist_apply_le_dist (f := ∑ k ∈ Finset.range N, Φ (c k) (a k)) (g := φ) x
  rw [hgφ, dist_eq_norm] at h
  exact h.trans_lt hφ

/-- **Sums of Cauchy kernels are limits of functions with poles in `S`**, `n + 1 ≥ 2`: for `K` compact, `S` with a point
in each bounded component of `ℝ^{n+1} ∖ K`, and poles `aₖ ∉ K`, some `g` monogenic of class `C¹` off finitely many
points of `S` is uniformly within `ε` of `∑ₖ E(x − aₖ) cₖ` on `K`. The closure in `C(K)` of the functions monogenic off a
finite `T ⊆ S` contains `E(· − a) c` for `a` in an unbounded component of `ℝ^{n+1} ∖ K` from far out
(`mem_of_polynomialMonogenic`), and for `a` in a bounded one from near its point of `T`
(`eventually_mem_of_smoothDirac_eq_zero`), by `mem_of_isPreconnected_of_eventually_mem`; the sets are the components of `Kᶜ`
(`exists_norm_sum_sub_lt_of_forall_exists`). -/
theorem exists_norm_sum_sub_lt_of_mem_connectedComponentIn (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {S : Set 𝔼} (hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ s ∈ S, s ∈ connectedComponentIn Kᶜ a)
    {Φ : EuclideanCliffordAlgebra (n + 1) → 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ c, ∀ a ∉ K, ∀ x : K, Φ c a x =
      cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    (hΦc : ∀ c, ContinuousOn (Φ c) Kᶜ) (N : ℕ) (a : ℕ → 𝔼) (c : ℕ → EuclideanCliffordAlgebra (n + 1))
    (haK : ∀ k < N, a k ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset 𝔼, (T : Set 𝔼) ⊆ S ∧ ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 g (𝔢 '' T)ᶜ ∧ EqOn (smoothDirac g) 0 (𝔢 '' T)ᶜ ∧
      ∀ x : K, ‖(∑ k ∈ Finset.range N, Φ (c k) (a k)) x - cliffordCoordinatesL2 g x‖ < ε := by
  refine exists_norm_sum_sub_lt_of_forall_exists hn hK hΦ hΦc N a c (fun k hk => ?_) hε
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  refine ⟨connectedComponentIn Kᶜ (a k), hopen.connectedComponentIn, isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ _, mem_connectedComponentIn (haK k hk), ?_⟩
  by_cases hb : Bornology.IsBounded (connectedComponentIn Kᶜ (a k))
  · exact Or.inl (hS (a k) (haK k hk) hb)
  · exact Or.inr hb

/-- **Runge's theorem with poles** [BDS82, 18.7, p. 154], `n + 1 ≥ 2`: for `K` compact, `S` a set with a point in
each bounded component of `ℝ^{n+1} ∖ K`, and `f` monogenic of class `C¹` on an open `U ⊇ K`, some `g` monogenic of
class `C¹` off finitely many points of `S` is uniformly within `ε` of `f` on `K`: the sums of [BDS82, 18.1]
(`exists_sum_norm_sub_lt`) and `exists_norm_sum_sub_lt_of_mem_connectedComponentIn`. -/
theorem exists_norm_sub_lt_of_mem_connectedComponentIn (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {S : Set 𝔼} (hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ s ∈ S, s ∈ connectedComponentIn Kᶜ a)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ 𝔢 ⁻¹' U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset 𝔼, (T : Set 𝔼) ⊆ S ∧ ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 g (𝔢 '' T)ᶜ ∧ EqOn (smoothDirac g) 0 (𝔢 '' T)ᶜ ∧
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖ < ε := by
  choose Φ hΦ hΦc using fun c : EuclideanCliffordAlgebra (n + 1) =>
    exists_continuousOn_fundamentalSolution_mul_restrict (K := K) c
  obtain ⟨N, a, c, haK, happ⟩ := exists_sum_norm_sub_lt hK hΦ hU hKU hf hD (half_pos hε)
  obtain ⟨T, hTS, g, hg1, hgD, hg⟩ :=
    exists_norm_sum_sub_lt_of_mem_connectedComponentIn hn hK hS hΦ hΦc N a c haK (half_pos hε)
  refine ⟨T, hTS, g, hg1, hgD, fun x hx => ?_⟩
  have h' := happ ⟨x, hx⟩
  rw [← ContinuousMap.sum_apply] at h'
  calc ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖
      ≤ ‖cliffordCoordinatesL2 f x - (∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩‖ +
        ‖(∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩ - cliffordCoordinatesL2 g x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h' (hg ⟨x, hx⟩)
    _ = ε := add_halves ε

/-! ## Polynomials and derivatives of Cauchy kernels -/

/-- **A Cauchy kernel off `K` lies in a closed subspace of `C(K)` containing the monogenic polynomials and the Laurent
kernels with pole in `T`** when its pole lies in a connected open `W ⊆ Kᶜ` meeting `T` or unbounded: from near the point
of `T` (`eventually_mem_of_laurentKernelFun`) or from far out (`mem_of_polynomialMonogenic`), by
`mem_of_isPreconnected_of_eventually_mem`. -/
theorem mem_of_isPreconnected_of_mem (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {c : EuclideanCliffordAlgebra (n + 1)} {Φ : 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ a ∉ K, ∀ x : K, Φ a x = cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    (hΦc : ContinuousOn Φ Kᶜ) {M : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1))}
    (hM : IsClosed (M : Set C(K, EuclideanCliffordCoordinates (n + 1))))
    (hMP : ∀ P : CliffordPolynomial (n + 1), PolynomialMonogenic P → ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ x : K, φ x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x) → φ ∈ M)
    {T : Set 𝔼} (hMT : ∀ t ∈ T, ∀ (k : ℕ) (u : 𝔼) (c' : EuclideanCliffordAlgebra (n + 1))
      (φ : C(K, EuclideanCliffordCoordinates (n + 1))),
      (∀ x : K, φ x = cliffordCoordinatesL2 (fun z => laurentKernelFun (n + 1) k u (z - 𝔢 t) * c') x) → φ ∈ M)
    {W : Set 𝔼} (hWo : IsOpen W) (hWc : IsPreconnected W) (hWK : W ⊆ Kᶜ)
    (hWT : (∃ t ∈ T, t ∈ W) ∨ ¬ Bornology.IsBounded W) {a : 𝔼} (haW : a ∈ W) : Φ a ∈ M := by
  rcases hWT with ⟨t, htT, htW⟩ | hub
  · exact mem_of_isPreconnected_of_eventually_mem hn hK hΦ hΦc hM hWo hWc hWK htW
      (eventually_mem_of_laurentKernelFun hn hK hΦ hM (hWK htW) (hMT t htT)) haW
  · obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : 𝔼)
    obtain ⟨b, hbW, hbR⟩ : ∃ b ∈ W, max R₀ 0 < ‖b‖ := by
      by_contra h
      push Not at h
      exact hub ((Metric.isBounded_closedBall (x := (0 : 𝔼)) (r := max R₀ 0)).subset fun y hy =>
        mem_closedBall_zero_iff.2 (h y hy))
    exact mem_of_isPreconnected_of_eventually_mem hn hK hΦ hΦc hM hWo hWc hWK hbW
      (by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hbR] with b' hb' using
          mem_of_polynomialMonogenic hn hK hΦ hM hMP hR₀ hb')
      haW

/-- The generators of [BDS82, 18.8] with poles in `T`: the monogenic polynomials, and the Laurent kernels
`x ↦ qₖ(u, x − t) c`, `t ∈ T`, which are the derivatives `(−1)ᵏ/k! ⟨u, ∇⟩ᵏ E(x − t) c` of the Cauchy kernel. -/
def rungeGenerators (T : Set 𝔼) : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :=
  {g | (∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧ g = cliffordPolynomialRealize (n + 1) P) ∨
    ∃ t ∈ T, ∃ (k : ℕ) (u : 𝔼) (c : EuclideanCliffordAlgebra (n + 1)),
      g = fun z => laurentKernelFun (n + 1) k u (z - 𝔢 t) * c}

open Classical in
/-- The partial derivatives `∂_{i₁} ⋯ ∂_{iₖ} E(x − t) c` of the Cauchy kernel, in coordinates, put `0` at `t`. -/
def cauchyKernelPartial (k : ℕ) (i : Fin k → Fin (n + 1)) (t : 𝔼) (c : EuclideanCliffordAlgebra (n + 1)) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  fun z => if z = 𝔢 t then 0 else
    (𝔈).symm (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel (n + 1))) ((𝔢).symm z - t)
      (fun m => EuclideanSpace.single (i m) 1)) * c

/-- **The Laurent kernels are combinations of partial derivatives of the Cauchy kernel**:
`qₖ(u, z − t) c = ∑ᵢ (∏ⱼ −u_{iⱼ})/k! ∂_{i₁} ⋯ ∂_{iₖ} E(z − t) c`, by multilinearity of the `k`-th derivative. -/
theorem laurentKernelFun_sub_mul_eq_sum (k : ℕ) (u t : 𝔼) (c : EuclideanCliffordAlgebra (n + 1))
    (z : EuclideanPoint (n + 1)) :
    laurentKernelFun (n + 1) k u (z - 𝔢 t) * c =
      ∑ i : Fin k → Fin (n + 1), ((k.factorial : ℝ)⁻¹ * ∏ m, -u (i m)) • cauchyKernelPartial k i t c z := by
  classical
  by_cases hz : z = 𝔢 t
  · simp [laurentKernelFun, cauchyKernelPartial, hz]
  have hz' : z - 𝔢 t ≠ 0 := sub_ne_zero.2 hz
  have hu : -u = ∑ j, (-u j) • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (-u)]
    simp [EuclideanSpace.basisFun_apply]
  simp only [laurentKernelFun, cauchyKernelPartial, hz, hz', ite_false, laurentKernel,
    cliffordCoordinatesL2_cliffordTaylorTerm, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  rw [hu, ContinuousMultilinearMap.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ, map_smul, map_sum, Finset.smul_sum, Finset.sum_mul,
    smul_mul_assoc, smul_smul]

/-- The generators of [BDS82, 18.8] as in the source, `P_(r) ⊕ R_(r)(T)`: the monogenic polynomials and the partial
derivatives `∂_{i₁} ⋯ ∂_{iₖ} E(x − t) c`, `t ∈ T`. -/
def rungePartialGenerators (T : Set 𝔼) : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :=
  {g | (∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧ g = cliffordPolynomialRealize (n + 1) P) ∨
    ∃ t ∈ T, ∃ (k : ℕ) (i : Fin k → Fin (n + 1)) (c : EuclideanCliffordAlgebra (n + 1)),
      g = cauchyKernelPartial k i t c}

/-- The span of the Laurent kernels lies in that of the partial derivatives (`laurentKernelFun_sub_mul_eq_sum`). -/
theorem span_rungeGenerators_le (T : Set 𝔼) :
    Submodule.span ℝ (rungeGenerators T) ≤ Submodule.span ℝ (rungePartialGenerators T) := by
  refine Submodule.span_le.2 fun g hg => ?_
  rcases hg with ⟨P, hP, rfl⟩ | ⟨t, ht, k, u, c, rfl⟩
  · exact Submodule.subset_span (Or.inl ⟨P, hP, rfl⟩)
  · have : (fun z => laurentKernelFun (n + 1) k u (z - 𝔢 t) * c) =
        ∑ i : Fin k → Fin (n + 1), ((k.factorial : ℝ)⁻¹ * ∏ m, -u (i m)) • cauchyKernelPartial k i t c := by
      funext z
      rw [laurentKernelFun_sub_mul_eq_sum, Finset.sum_apply]
      rfl
    rw [SetLike.mem_coe, this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨t, ht, k, i, c, rfl⟩))

/-- **Runge's theorem with polynomials and derivatives of Cauchy kernels** [BDS82, 18.8, p. 154], `n + 1 ≥ 2`: for `K`
compact, `S` with a point in each bounded component of `ℝ^{n+1} ∖ K`, and `f` monogenic of class `C¹` on an open
`U ⊇ K`, a monogenic polynomial plus finitely many derivatives `⟨u, ∇⟩ᵏ E(x − t) c` with poles `t ∈ S` is uniformly
within `ε` of `f` on `K` — an element of the span of `rungeGenerators T`, `T ⊆ S` finite. The sums of Cauchy kernels
of [BDS82, 18.1] (`exists_sum_norm_sub_lt`) lie in the closure of that span (`mem_of_isPreconnected_of_mem`). -/
theorem exists_mem_span_rungeGenerators_norm_sub_lt (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {S : Set 𝔼} (hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ s ∈ S, s ∈ connectedComponentIn Kᶜ a)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ 𝔢 ⁻¹' U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset 𝔼, (T : Set 𝔼) ⊆ S ∧ ∃ g ∈ Submodule.span ℝ (rungeGenerators (T : Set 𝔼)),
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖ < ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  choose Φ hΦ hΦc using fun c : EuclideanCliffordAlgebra (n + 1) =>
    exists_continuousOn_fundamentalSolution_mul_restrict (K := K) c
  obtain ⟨N, a, c, haK, happ⟩ := exists_sum_norm_sub_lt hK hΦ hU hKU hf hD (half_pos hε)
  -- a point of `S` in each bounded component through a pole
  choose s hs using fun k => show ∃ s : 𝔼, (k < N ∧ Bornology.IsBounded (connectedComponentIn Kᶜ (a k))) →
      s ∈ S ∧ s ∈ connectedComponentIn Kᶜ (a k) from by
    by_cases h : k < N ∧ Bornology.IsBounded (connectedComponentIn Kᶜ (a k))
    · obtain ⟨s, hsS, hsW⟩ := hS (a k) (haK k h.1) h.2
      exact ⟨s, fun _ => ⟨hsS, hsW⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  set T : Finset 𝔼 :=
    ((Finset.range N).filter fun k => Bornology.IsBounded (connectedComponentIn Kᶜ (a k))).image s
  have hTS : (T : Set 𝔼) ⊆ S := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    obtain ⟨hk, hb⟩ := Finset.mem_filter.1 hk
    exact (hs k ⟨Finset.mem_range.1 hk, hb⟩).1
  -- the closure of the span in `C(K)`
  set G := Submodule.span ℝ (rungeGenerators (T : Set 𝔼))
  obtain ⟨A, hA⟩ : ∃ A : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1)), ∀ φ,
      φ ∈ A ↔ ∃ g ∈ G, ∀ x : K, φ x = cliffordCoordinatesL2 g x :=
    ⟨{ carrier := {φ | ∃ g ∈ G, ∀ x : K, φ x = cliffordCoordinatesL2 g x}
       zero_mem' := ⟨0, G.zero_mem, fun x => by simp [cliffordCoordinatesL2, cliffordCoordinates_apply]⟩
       add_mem' := by
         rintro φ ψ ⟨g, hg, hgφ⟩ ⟨h, hh, hhψ⟩
         exact ⟨g + h, G.add_mem hg hh, fun x => by
           simp [hgφ, hhψ, cliffordCoordinatesL2, cliffordCoordinates_apply, map_add]⟩
       smul_mem' := by
         rintro r φ ⟨g, hg, hgφ⟩
         exact ⟨r • g, G.smul_mem r hg, fun x => by
           simp [hgφ, cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul]⟩ }, fun _ => Iff.rfl⟩
  set M := A.topologicalClosure
  have hM : IsClosed (M : Set C(K, EuclideanCliffordCoordinates (n + 1))) := A.isClosed_topologicalClosure
  have hMP : ∀ P : CliffordPolynomial (n + 1), PolynomialMonogenic P →
      ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ x : K, φ x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x) → φ ∈ M :=
    fun P hP φ hφ => A.le_topologicalClosure ((hA φ).2 ⟨_, Submodule.subset_span (Or.inl ⟨P, hP, rfl⟩), hφ⟩)
  have hMT : ∀ t ∈ (T : Set 𝔼), ∀ (k : ℕ) (u : 𝔼) (c' : EuclideanCliffordAlgebra (n + 1))
      (φ : C(K, EuclideanCliffordCoordinates (n + 1))),
      (∀ x : K, φ x = cliffordCoordinatesL2 (fun z => laurentKernelFun (n + 1) k u (z - 𝔢 t) * c') x) → φ ∈ M :=
    fun t ht k u c' φ hφ =>
      A.le_topologicalClosure ((hA φ).2 ⟨_, Submodule.subset_span (Or.inr ⟨t, ht, k, u, c', rfl⟩), hφ⟩)
  have hmem : ∀ k < N, Φ (c k) (a k) ∈ M := by
    intro k hk
    refine mem_of_isPreconnected_of_mem hn hK (hΦ _) (hΦc _) hM hMP hMT hopen.connectedComponentIn
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ?_
      (mem_connectedComponentIn (haK k hk))
    by_cases hb : Bornology.IsBounded (connectedComponentIn Kᶜ (a k))
    · exact Or.inl ⟨s k, Finset.mem_coe.2 (Finset.mem_image.2
        ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hb⟩, rfl⟩), (hs k ⟨hk, hb⟩).2⟩
    · exact Or.inr hb
  have hsum : ∑ k ∈ Finset.range N, Φ (c k) (a k) ∈ M :=
    Submodule.sum_mem _ fun k hk => hmem k (Finset.mem_range.1 hk)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hsum
  obtain ⟨φ, hφA, hφ⟩ := hsum (ε / 2) (half_pos hε)
  obtain ⟨g, hg, hgφ⟩ := (hA φ).1 hφA
  refine ⟨T, hTS, g, hg, fun x hx => ?_⟩
  have h' := happ ⟨x, hx⟩
  rw [← ContinuousMap.sum_apply] at h'
  have h := ContinuousMap.dist_apply_le_dist (f := ∑ k ∈ Finset.range N, Φ (c k) (a k)) (g := φ) ⟨x, hx⟩
  rw [hgφ, dist_eq_norm] at h
  calc ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖
      ≤ ‖cliffordCoordinatesL2 f x - (∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩‖ +
        ‖(∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩ - cliffordCoordinatesL2 g x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h' (h.trans_lt hφ)
    _ = ε := add_halves ε

/-- **Runge's theorem with polynomials and partial derivatives of Cauchy kernels** [BDS82, 18.8, p. 154], as in the
source: the approximants of `exists_mem_span_rungeGenerators_norm_sub_lt` are monogenic polynomials plus finitely many
`∂_{i₁} ⋯ ∂_{iₖ} E(x − t) c`, `t ∈ S` (`span_rungeGenerators_le`). -/
theorem exists_mem_span_rungePartialGenerators_norm_sub_lt (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    {S : Set 𝔼} (hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ s ∈ S, s ∈ connectedComponentIn Kᶜ a)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ 𝔢 ⁻¹' U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset 𝔼, (T : Set 𝔼) ⊆ S ∧ ∃ g ∈ Submodule.span ℝ (rungePartialGenerators (T : Set 𝔼)),
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖ < ε := by
  obtain ⟨T, hTS, g, hg, h⟩ := exists_mem_span_rungeGenerators_norm_sub_lt hn hK hS hU hKU hf hD hε
  exact ⟨T, hTS, g, span_rungeGenerators_le _ hg, h⟩

/-! ## Runge's theorem on open sets -/

/-- **A compact set inside an open `Ω` lies in one whose bounded holes reach outside `Ω`** [BDS82, 18.10 (i),
p. 156]: for `K ⊆ Ω` compact, `K' = B̄(0, R) ∖ (Ωᶜ)_δ` is compact, `K ⊆ K' ⊆ Ω`, and each bounded component of
`ℝ^{n+1} ∖ K'` meets `ℝ^{n+1} ∖ Ω`: it lies in `B̄(0, R)` (`not_isBounded_connectedComponentIn_of_lt_norm`), so in the
`δ`-thickening of `Ωᶜ`, and with each of its points it contains a ball reaching `Ωᶜ`. -/
theorem exists_isCompact_superset_forall_isBounded {K Ω : Set 𝔼} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ K' : Set 𝔼, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Ω ∧ ∀ a ∉ K',
      Bornology.IsBounded (connectedComponentIn K'ᶜ a) → ∃ p ∉ Ω, p ∈ connectedComponentIn K'ᶜ a := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : 𝔼)
  refine ⟨closedBall 0 (max R 0) \ thickening δ Ωᶜ, (isCompact_closedBall 0 _).diff isOpen_thickening,
    fun x hx => ⟨closedBall_subset_closedBall (le_max_left _ _) (hR hx), ?_⟩, fun x hx => ?_, ?_⟩
  · rw [mem_thickening_iff]
    rintro ⟨p, hp, hxp⟩
    rw [dist_comm] at hxp
    exact hp (hδK (mem_cthickening_of_dist_le p x δ K hx hxp.le))
  · by_contra hxΩ
    exact hx.2 (self_subset_thickening hδ _ hxΩ)
  · intro a ha hb
    have hW : ∀ y ∈ connectedComponentIn (closedBall 0 (max R 0) \ thickening δ Ωᶜ)ᶜ a, y ∈ thickening δ Ωᶜ := by
      intro y hy
      by_contra hyt
      have hyc := connectedComponentIn_subset _ _ hy
      have hyR : max R 0 < ‖y‖ := by
        by_contra h
        exact hyc ⟨mem_closedBall_zero_iff.2 (not_lt.1 h), hyt⟩
      rw [connectedComponentIn_eq hy] at hb
      exact not_isBounded_connectedComponentIn_of_lt_norm (F := (closedBall 0 (max R 0) \ thickening δ Ωᶜ)ᶜ)
        (le_max_right _ _) (fun z hz (hz' : z ∈ closedBall 0 (max R 0) \ thickening δ Ωᶜ) =>
          (not_le.2 hz) (mem_closedBall_zero_iff.1 hz'.1)) hyR hb
    obtain ⟨p, hp, hap⟩ := mem_thickening_iff.1 (hW a (mem_connectedComponentIn ha))
    refine ⟨p, hp, (convex_ball p δ).isPreconnected.subset_connectedComponentIn
      (F := (closedBall 0 (max R 0) \ thickening δ Ωᶜ)ᶜ) (mem_ball.2 hap)
      (fun z hz (hz' : z ∈ closedBall 0 (max R 0) \ thickening δ Ωᶜ) =>
        hz'.2 (mem_thickening_iff.2 ⟨p, hp, mem_ball.1 hz⟩)) (mem_ball_self hδ)⟩

/-- A component of `Ωᶜ` meeting a component `W` of `K'ᶜ`, `K' ⊆ Ω`, lies in `W`. -/
theorem connectedComponentIn_compl_subset {K' Ω : Set 𝔼} (hK'Ω : K' ⊆ Ω) {a p : 𝔼} (hp : p ∉ Ω)
    (hpW : p ∈ connectedComponentIn K'ᶜ a) : connectedComponentIn Ωᶜ p ⊆ connectedComponentIn K'ᶜ a := by
  rw [connectedComponentIn_eq hpW]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hp)
    ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 hK'Ω))

/-- **Runge's theorem (iii)** [BDS82, 18.9, p. 155], `n + 1 ≥ 2`: for `K` compact in an open `Ω` such that no component
of `Ω ∖ K` is relatively compact in `Ω`, and `f` monogenic of class `C¹` on an open `U ⊇ K`, some `g` monogenic of
class `C¹` on `Ω` is uniformly within `ε` of `f` on `K`. Each bounded component `W` of `ℝ^{n+1} ∖ K` meets `Ωᶜ`: else it
is a component of `Ω ∖ K` with `W̄ ⊆ W ∪ K ⊆ Ω`; so Runge's theorem with poles in `Ωᶜ` applies
(`exists_norm_sub_lt_of_mem_connectedComponentIn`). -/
theorem exists_norm_sub_lt_of_isOpen (hn : 2 ≤ n + 1) {K Ω : Set 𝔼} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hrel : ∀ a ∈ Ω \ K, ¬ (IsCompact (closure (connectedComponentIn (Ω \ K) a)) ∧
      closure (connectedComponentIn (Ω \ K) a) ⊆ Ω))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ 𝔢 ⁻¹' U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 g (𝔢 '' Ω) ∧ EqOn (smoothDirac g) 0 (𝔢 '' Ω) ∧
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖ < ε := by
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ s ∈ Ωᶜ, s ∈ connectedComponentIn Kᶜ a := by
    intro a ha hb
    by_contra h
    push Not at h
    have hWΩ : connectedComponentIn Kᶜ a ⊆ Ω := fun y hy => by
      by_contra hyΩ
      exact h y hyΩ hy
    have hWK : connectedComponentIn Kᶜ a ⊆ Kᶜ := connectedComponentIn_subset _ _
    have haW := mem_connectedComponentIn (show a ∈ Kᶜ from ha)
    have hW' : connectedComponentIn (Ω \ K) a = connectedComponentIn Kᶜ a :=
      (connectedComponentIn_mono a fun y hy => hy.2).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn haW fun y hy => ⟨hWΩ hy, hWK hy⟩)
    refine hrel a ⟨hWΩ haW, ha⟩ ⟨?_, ?_⟩
    · rw [hW']
      exact hb.isCompact_closure
    · rw [hW']
      intro y hy
      by_cases hyK : y ∈ K
      · exact hKΩ hyK
      obtain ⟨z, hzV, hzW⟩ := mem_closure_iff.1 hy _ hopen.connectedComponentIn
        (mem_connectedComponentIn (show y ∈ Kᶜ from hyK))
      apply hWΩ
      rw [connectedComponentIn_eq hzW, ← connectedComponentIn_eq hzV]
      exact mem_connectedComponentIn (show y ∈ Kᶜ from hyK)
  obtain ⟨T, hTS, g, hg1, hgD, hgK⟩ :=
    exists_norm_sub_lt_of_mem_connectedComponentIn hn hK hS hU hKU hf hD hε
  have hsub : 𝔢 '' Ω ⊆ (𝔢 '' (T : Set 𝔼))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht, hxt⟩
    exact hTS ht (((𝔢).injective hxt) ▸ hx)
  exact ⟨g, hg1.mono hsub, hgD.mono hsub, hgK⟩

/-- **Runge's theorem (iv)** [BDS82, 18.12, p. 156], `n + 1 ≥ 2`: for `Ω` open, `S` with a point in each bounded
component of `ℝ^{n+1} ∖ Ω`, and `f` monogenic of class `C¹` on `Ω`, on each compact `K ⊆ Ω` some `g` monogenic of class
`C¹` off finitely many points of `S` is uniformly within `ε` of `f`. Runge's theorem with poles on a compact
`K ⊆ K' ⊆ Ω` whose bounded holes meet `Ωᶜ` (`exists_isCompact_superset_forall_isBounded`), each then containing a
component of `Ωᶜ`. -/
theorem exists_norm_sub_lt_of_isOpen_of_mem_connectedComponentIn (hn : 2 ≤ n + 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {S : Set 𝔼} (hS : ∀ p ∉ Ω, Bornology.IsBounded (connectedComponentIn Ωᶜ p) →
      ∃ s ∈ S, s ∈ connectedComponentIn Ωᶜ p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f (𝔢 '' Ω))
    (hD : EqOn (smoothDirac f) 0 (𝔢 '' Ω)) {K : Set 𝔼} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset 𝔼, (T : Set 𝔼) ⊆ S ∧ ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 g (𝔢 '' T)ᶜ ∧ EqOn (smoothDirac g) 0 (𝔢 '' T)ᶜ ∧
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖ < ε := by
  obtain ⟨K', hK', hKK', hK'Ω, hK'b⟩ := exists_isCompact_superset_forall_isBounded hK hΩ hKΩ
  obtain ⟨T, hTS, g, hg1, hgD, hgK⟩ := exists_norm_sub_lt_of_mem_connectedComponentIn hn hK'
    (fun a ha hb => by
      obtain ⟨p, hp, hpW⟩ := hK'b a ha hb
      have hC := connectedComponentIn_compl_subset hK'Ω hp hpW
      obtain ⟨s, hs, hsC⟩ := hS p hp (hb.subset hC)
      exact ⟨s, hs, hC hsC⟩)
    ((𝔢).toHomeomorph.isOpenMap _ hΩ) (fun x hx => mem_image_of_mem _ (hK'Ω hx)) hf hD hε
  exact ⟨T, hTS, g, hg1, hgD, fun x hx => hgK x (hKK' hx)⟩

/-- **The monogenic polynomials are dense in `M(Ω)`** [BDS82, 18.13–18.14, p. 157], `n + 1 ≥ 2`, when `ℝ^{n+1} ∖ Ω` has
no bounded component: for `f` monogenic of class `C¹` on `Ω` and `K ⊆ Ω` compact, a monogenic polynomial is uniformly
within `ε` of `f` on `K`. Runge's theorem on a compact `K ⊆ K' ⊆ Ω` whose bounded holes would contain a bounded
component of `Ωᶜ` (`exists_isCompact_superset_forall_isBounded`), so have none. -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_isOpen (hn : 2 ≤ n + 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩb : ∀ p ∉ Ω, ¬ Bornology.IsBounded (connectedComponentIn Ωᶜ p))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f (𝔢 '' Ω))
    (hD : EqOn (smoothDirac f) 0 (𝔢 '' Ω)) {K : Set 𝔼} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖ < ε := by
  obtain ⟨K', hK', hKK', hK'Ω, hK'b⟩ := exists_isCompact_superset_forall_isBounded hK hΩ hKΩ
  obtain ⟨P, hP, hPK⟩ := exists_polynomialMonogenic_norm_sub_lt_of_not_isBounded hn hK'
    (fun a ha hb => by
      obtain ⟨p, hp, hpW⟩ := hK'b a ha hb
      exact hΩb p hp (hb.subset (connectedComponentIn_compl_subset hK'Ω hp hpW)))
    ((𝔢).toHomeomorph.isOpenMap _ hΩ) (fun x hx => mem_image_of_mem _ (hK'Ω hx)) hf hD hε
  exact ⟨P, hP, fun x hx => hPK x (hKK' hx)⟩

/-- **The monogenic polynomials are dense in `M(Ω)`** [BDS82, 18.14, p. 157], `n + 1 ≥ 2`, for `ℝ^{n+1} ∖ Ω` connected
and unbounded: it is then its only component (`exists_polynomialMonogenic_norm_sub_lt_of_isOpen`). -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_isOpen_of_isPreconnected (hn : 2 ≤ n + 1) {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ωᶜ) (hΩu : ¬ Bornology.IsBounded Ωᶜ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f (𝔢 '' Ω))
    (hD : EqOn (smoothDirac f) 0 (𝔢 '' Ω)) {K : Set 𝔼} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧
      ∀ x ∈ K, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖ < ε :=
  exists_polynomialMonogenic_norm_sub_lt_of_isOpen hn hΩ
    (fun p hp => by rw [hΩc.connectedComponentIn hp]; exact hΩu) hf hD hK hKΩ hε

/-! ## Runge's theorem outside a compact set -/

/-- **Runge's theorem (v)** [BDS82, 18.20, p. 159], `n + 1 ≥ 2`: for `K` compact, `L` with a point in each component of
`K`, and `f` monogenic of class `C¹` off `K` with `f → 0` at infinity, on each compact `Q` off `K` some `g` monogenic of
class `C¹` off finitely many points of `L` is uniformly within `ε` of `f`. By the representation outside a compact set
(`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_isCompact`), `f = E ⋆ D(ψ f)` on `Q` with
`D(ψ f)` supported in a thin neighbourhood `w` of `K`; its Riemann sums `∑ₖ E(x − aₖ) cₖ`, `aₖ ∈ w`
(`exists_sum_fundamentalSolution_mul_approx_of_integral`), are limits of functions with poles in `L`, each component
of `w` meeting `K`, so a component of `K`, so `L` (`exists_norm_sum_sub_lt_of_forall_exists`). -/
theorem exists_norm_sub_lt_of_tendsto (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K) {L : Set 𝔼}
    (hL : ∀ κ ∈ K, ∃ l ∈ L, l ∈ connectedComponentIn K κ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f (𝔢 '' K)ᶜ)
    (hD : EqOn (smoothDirac f) 0 (𝔢 '' K)ᶜ) (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0))
    {Q : Set 𝔼} (hQ : IsCompact Q) (hQK : Disjoint Q K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset 𝔼, (T : Set 𝔼) ⊆ L ∧ ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 g (𝔢 '' T)ᶜ ∧ EqOn (smoothDirac g) 0 (𝔢 '' T)ᶜ ∧
      ∀ x ∈ Q, ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖ < ε := by
  classical
  -- in the coordinate model
  set K' := 𝔢 '' K
  set Q' := 𝔢 '' Q
  have hK' : IsCompact K' := hK.image (𝔢).continuous
  have hQ' : IsCompact Q' := hQ.image (𝔢).continuous
  have hK'o : IsOpen K'ᶜ := hK'.isClosed.isOpen_compl
  obtain ⟨δ₀, hδ₀, hδ₀Q⟩ := hK'.exists_cthickening_subset_open hQ'.isClosed.isOpen_compl
    (by rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩; exact hQK.ne_of_mem hy hx ((𝔢).injective hxy))
  set δ := δ₀ / 3
  have hδ : 0 < δ := by positivity
  have hfar : ∀ y ∈ thickening δ K', ∀ q ∈ Q', δ ≤ dist y q := fun y hy q hq => by
    by_contra h
    have h' := not_le.1 h
    obtain ⟨k, hk, hyk⟩ := mem_thickening_iff.1 hy
    have h3 : δ * 3 = δ₀ := by simp only [δ]; ring
    have : q ∈ cthickening δ₀ K' := mem_cthickening_of_dist_le q k δ₀ K' hk (by
      linarith [dist_triangle q y k, dist_comm q y])
    exact hδ₀Q this hq
  -- the cutoff `ψ = 1 − φ`
  obtain ⟨δ₁, hδ₁, -, φ, hφc, hφcpt, hφU, -, hφ1⟩ := exists_contDiff_cutoff hK' isOpen_thickening
    (self_subset_thickening hδ K')
  set H := tsupport φ
  have hH : IsCompact H := hφcpt.isCompact
  have hK'H : K' ⊆ H := fun y hy => subset_tsupport φ (by
    rw [Function.mem_support, hφ1 y (self_subset_thickening hδ₁ K' hy)]; exact one_ne_zero)
  have hψc := (contDiff_const (c := (1 : ℝ))).sub hφc
  have hψ0 : ∀ y ∈ thickening δ₁ K', 1 - φ y = 0 := fun y hy => by rw [hφ1 y hy, sub_self]
  have hψ1 : ∀ y ∉ H, 1 - φ y = 1 := fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, sub_zero]
  have hψK : tsupport (fun y => 1 - φ y) ⊆ K'ᶜ := fun y hy hyK => by
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hy
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ₁ K' hyK)] with z hz using hψ0 z hz
  -- `f` is smooth off `K`, and `ψ f` everywhere
  obtain ⟨hfs, -⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hK'o).1
    (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn hK'o hf hD)
  have hψf : CliffordSmoothOn (fun y => (1 - φ y) • f y) univ := by
    rw [cliffordSmoothOn_iff]
    exact (contDiff_infty.2 fun m => contDiff_cliffordCoordinates_smul_of_tsupport_subset hψc hK'o hψK
      (hfs.cliffordContDiffOn m)).contDiffOn
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ψ = cliffordCoordinates (smoothDirac fun y => (1 - φ y) • f y) := ⟨_, rfl⟩
  have hΨc : Continuous Ψ := by
    rw [hΨdef, ← continuousOn_univ]
    exact (cliffordSmoothOn_iff.1 (hψf.smoothDirac isOpen_univ)).continuousOn
  have hΨH : ∀ y ∉ H, Ψ y = 0 := fun y hy => by
    have hev : (fun y => (1 - φ y) • f y) =ᶠ[𝓝 y] f := by
      filter_upwards [hH.isClosed.isOpen_compl.mem_nhds hy] with z hz
      rw [hψ1 z hz, one_smul]
    rw [hΨdef, cliffordCoordinates_apply, smoothDirac_congr_of_eventuallyEq hev,
      hD (fun h => hy (hK'H h)), Pi.zero_apply, map_zero]
  have hΨs : HasCompactSupport Ψ :=
    HasCompactSupport.intro hH fun y hy => hΨH y hy
  have hHth : H ⊆ thickening δ K' := hφU
  have hΨQ : ∀ y ∈ thickening δ Q', Ψ y = 0 := fun y hy => by
    refine hΨH y fun hyH => ?_
    obtain ⟨q, hq, hyq⟩ := mem_thickening_iff.1 hy
    exact absurd hyq (not_lt.2 (hfar y (hHth hyH) q hq))
  -- the representation on `Q`
  have hrep : ∀ x ∈ Q', cliffordCoordinates f x =
      ∫ y, 𝕄 (cliffordCoordinates (fundamentalSolution (n + 1)) (x - y)) (Ψ y) := fun x hx => by
    have hxH : x ∉ H := fun h => by
      have := hfar x (hHth h) x hx
      rw [dist_self] at this
      linarith
    rw [cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_isCompact hK' hH isOpen_thickening
      (self_subset_thickening hδ₁ K') (hψc.of_le (by simp)) hψ0 hψ1 hf hD hlim hxH]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hΨdef, cliffordCoordinates_apply, cliffordMulCoord_apply]
  -- Riemann sums
  obtain ⟨N, a', c, ha'Q, ha'S, happ⟩ := exists_sum_fundamentalSolution_mul_approx_of_integral hQ' hδ hΨc hΨs hΨQ
    (half_pos hε)
  have ha'H : ∀ k < N, a' k ∈ H := fun k hk =>
    closure_minimal (s := Function.support Ψ)
      (fun y hy => by_contra fun hy' => (Function.mem_support.1 hy) (hΨH y hy')) hH.isClosed (ha'S k hk)
  -- the kernels in `C(Q)`
  choose Φ hΦ hΦc using fun c : EuclideanCliffordAlgebra (n + 1) =>
    exists_continuousOn_fundamentalSolution_mul_restrict (K := Q) c
  set w : Set 𝔼 := 𝔢 ⁻¹' thickening δ K'
  have hwo : IsOpen w := isOpen_thickening.preimage (𝔢).continuous
  have hwQ : w ⊆ Qᶜ := fun y hy hyQ => by
    have := hfar _ hy _ (mem_image_of_mem _ hyQ)
    rw [dist_self] at this
    linarith
  have hKw : K ⊆ w := fun y hy => self_subset_thickening hδ K' (mem_image_of_mem _ hy)
  have hnot : ∀ k < N, (𝔢).symm (a' k) ∉ Q := fun k hk h => ha'Q k hk ⟨_, h, by simp⟩
  obtain ⟨T, hTL, g, hg1, hgD, hg⟩ := exists_norm_sum_sub_lt_of_forall_exists hn hQ (S := L) hΦ hΦc N
    (fun k => (𝔢).symm (a' k)) c (fun k hk => by
      have haw : (𝔢).symm (a' k) ∈ w := by
        show 𝔢 ((𝔢).symm (a' k)) ∈ thickening δ K'
        rw [ContinuousLinearEquiv.apply_symm_apply]; exact hHth (ha'H k hk)
      refine ⟨connectedComponentIn w ((𝔢).symm (a' k)), hwo.connectedComponentIn,
        isPreconnected_connectedComponentIn, (connectedComponentIn_subset _ _).trans hwQ,
        mem_connectedComponentIn haw, Or.inl ?_⟩
      -- a point of `K` in the component, and with it a component of `K`
      obtain ⟨k₀, ⟨κ, hκ, rfl⟩, hd⟩ := mem_thickening_iff.1 haw
      have hball : 𝔢 ⁻¹' ball (𝔢 κ) δ ⊆ connectedComponentIn w ((𝔢).symm (a' k)) :=
        ((convex_ball (𝔢 κ) δ).linear_preimage (𝔢 : 𝔼 →ₗ[ℝ] EuclideanPoint (n + 1))).isPreconnected
          |>.subset_connectedComponentIn (by simpa [mem_ball] using hd)
          (fun z hz => mem_thickening_iff.2 ⟨𝔢 κ, mem_image_of_mem _ hκ, hz⟩)
      have hκW : κ ∈ connectedComponentIn w ((𝔢).symm (a' k)) := hball (by simp [mem_ball, hδ])
      obtain ⟨l, hlL, hlK⟩ := hL κ hκ
      refine ⟨l, hlL, ?_⟩
      rw [connectedComponentIn_eq hκW]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hκ)
        ((connectedComponentIn_subset _ _).trans hKw) hlK) (half_pos hε)
  refine ⟨T, hTL, g, hg1, hgD, fun x hx => ?_⟩
  have h1 := happ (𝔢 x) (mem_image_of_mem _ hx)
  rw [← hrep (𝔢 x) (mem_image_of_mem _ hx)] at h1
  have hsum : (∑ k ∈ Finset.range N, Φ (c k) ((𝔢).symm (a' k))) ⟨x, hx⟩ =
      𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (𝔢 x - a' k) * c k) := by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hΦ _ _ (hnot k (Finset.mem_range.1 hk)) ⟨x, hx⟩]
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_sub]
  have h2 := hg ⟨x, hx⟩
  rw [hsum] at h2
  calc ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 g x‖
      ≤ ‖cliffordCoordinates f (𝔢 x) - 𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (𝔢 x - a' k) * c k)‖ +
        ‖𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (𝔢 x - a' k) * c k) - cliffordCoordinatesL2 g x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **The monogenic polynomials are dense in `M(Ω)` for `Ω` simply connected** [BDS82, 18.15,
p. 157], `n + 1 ≥ 2`, in the source's sense: `Ω = ⋃ⱼ Hⱼ` with `Hⱼ` compact, `ℝ^{n+1} ∖ Hⱼ`
connected and `Hⱼ` inside the interior of `Hⱼ₊₁`. A compact `K ⊆ Ω` lies in some `Hⱼ₊₁`, and
Runge's theorem applies there
(`exists_polynomialMonogenic_norm_sub_lt_of_isPreconnected_compl`). -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_exhaustion (hn : 2 ≤ n + 1) {H : ℕ → Set 𝔼}
    (hH : ∀ j, IsCompact (H j)) (hHc : ∀ j, IsPreconnected (H j)ᶜ)
    (hHi : ∀ j, H j ⊆ interior (H (j + 1)))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (𝔢 '' ⋃ j, H j)) (hD : EqOn (smoothDirac f) 0 (𝔢 '' ⋃ j, H j))
    {K : Set 𝔼} (hK : IsCompact K) (hKΩ : K ⊆ ⋃ j, H j) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧ ∀ x ∈ K,
      ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖ < ε := by
  have hmono : Monotone fun j => interior (H (j + 1)) := by
    refine monotone_nat_of_le_succ fun j => interior_mono ?_
    exact (hHi (j + 1)).trans interior_subset
  have hU : (⋃ j, H j) = ⋃ j, interior (H (j + 1)) := by
    refine Subset.antisymm (iUnion_subset fun j => (hHi j).trans (subset_iUnion
      (fun j => interior (H (j + 1))) j)) (iUnion_subset fun j => ?_)
    exact interior_subset.trans (subset_iUnion H (j + 1))
  have hΩ : IsOpen (⋃ j, H j) := by rw [hU]; exact isOpen_iUnion fun j => isOpen_interior
  obtain ⟨j, hj⟩ := hK.elim_directed_cover _ (fun j => isOpen_interior) (hU ▸ hKΩ)
    hmono.directed_le
  obtain ⟨P, hP, hPK⟩ := exists_polynomialMonogenic_norm_sub_lt_of_isPreconnected_compl hn
    (hH (j + 1)) (hHc (j + 1)) ((𝔢).toHomeomorph.isOpenMap _ hΩ)
    (fun x hx => mem_image_of_mem _ (subset_iUnion H (j + 1) hx)) hf hD hε
  exact ⟨P, hP, fun x hx => hPK x (interior_subset (hj hx))⟩

end CliffordAnalysis
