/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SphericalExpansion
public import CliffordAnalysis.Harmonic.DerivativeConvergence

/-!
# Mittag-Leffler's theorem

[BDS82, 12.3.6, pp. 95–97], `n ≥ 2`: for points `aᵢ` of `ℝⁿ`, distinct and without accumulation point
(`|aᵢ| → ∞`), and functions `Gᵢ` monogenic off `aᵢ` — the prescribed singular parts — there is a function
`f` monogenic off the `aᵢ` such that `f − Gᵢ` is monogenic near each `aᵢ` (`exists_mittagLeffler`).

## The argument

The source's: on `|x| < |aᵢ|`, `Gᵢ` is monogenic, so its Taylor polynomials approximate it uniformly on
`|x| ≤ |aᵢ|/2` (`exists_polynomialMonogenic_norm_sub_lt`, from `Harmonic/SphericalExpansion.lean`); with
`Zᵢ` within `2⁻ⁱ`, `∑ (Gᵢ − Zᵢ)` converges uniformly on every ball, all but finitely many terms being
bounded by `2⁻ⁱ` there. On a ball that misses the poles of the terms it keeps
(`exists_pos_forall_ne_of_tendsto`), the sum is monogenic, as
a locally uniform limit of monogenic partial sums (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`,
`monogenicOn_tsum`); near `aⱼ` the sum is `Gⱼ − Zⱼ` plus the sum without the `j`-th term.

All functions are `C²` with `D f = 0`, the library's form of monogenicity for limits.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n

/-- **Monogenic polynomials approximate a monogenic function on a ball** [BDS82, 16.4], `n ≥ 2`: for `f`
monogenic on an open `Ω ⊇ B(0, R)` and a compact `K ⊆ B(0, R)`, some monogenic polynomial is uniformly
within `ε` of `f` on `K` — a Taylor polynomial at `0`. -/
theorem exists_polynomialMonogenic_norm_sub_lt (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hB : ball (0 : 𝔼) R ⊆ 𝔢 ⁻¹' Ω) {K : Set 𝔼} (hK : IsCompact K) (hKB : K ⊆ ball 0 R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : CliffordPolynomial n, PolynomialMonogenic P ∧
      ∀ y ∈ K, ‖cliffordCoordinatesL2 f y - cliffordCoordinatesL2 (cliffordPolynomialRealize n P) y‖ < ε := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₁, hy₁⟩
  · exact ⟨0, by unfold PolynomialMonogenic; rw [← polynomialDiracLinearMap_apply, map_zero],
      fun y hy => absurd hy (Set.notMem_empty y)⟩
  have hR : 0 < R := (dist_nonneg.trans_lt (mem_ball.1 (hKB hy₁)))
  have h0 : 𝔢 (0 : 𝔼) ∈ Ω := hB (mem_ball_self hR)
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (tendstoLocallyUniformlyOn_cliffordTaylorTerm hn hΩ hf hD hB) K hKB hK
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hU ε hε).exists
  choose Q hQ hQf using fun k => exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn
    hΩ hf hD (y₀ := 0) h0 k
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


/-- **A uniformly dominated series of monogenic functions is monogenic** [DSS92, II.0.2.2, Corollary 1], `n ≥ 2`:
for `Fₖ` `C²` with `D Fₖ = 0` on an open `Ω` and `|Fₖ| ≤ uₖ` there with `∑ uₖ < ∞`, the sum `∑ₖ Fₖ` is `C²` with
`D = 0` on `Ω`, by the Weierstrass M-test and `smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`. -/
theorem monogenicOn_tsum (hn : 2 ≤ n) {F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hF : ∀ k, CliffordContDiffOn 2 (F k) Ω ∧ Set.EqOn (smoothDirac (F k)) 0 Ω) {u : ℕ → ℝ}
    (hu : Summable u) (hbd : ∀ k, ∀ x ∈ Ω, ‖cliffordCoordinates (F k) x‖ ≤ u k) :
    CliffordContDiffOn 2 (fun x => (𝔈).symm (∑' k, cliffordCoordinates (F k) x)) Ω ∧
      Set.EqOn (smoothDirac fun x => (𝔈).symm (∑' k, cliffordCoordinates (F k) x)) 0 Ω := by
  have hT := (tendstoUniformlyOn_tsum_nat hu (f := fun k (y : 𝔼) => cliffordCoordinatesL2 (F k) y)
    (s := 𝔢 ⁻¹' Ω) fun k y hy => hbd k _ hy).tendstoLocallyUniformlyOn
  refine (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ hF ?_).1
  convert hT using 1
  · funext N y
    simp only [cliffordCoordinatesL2, cliffordCoordinates_finset_sum, Finset.sum_apply]
  · funext y
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]


theorem euclideanNorm_le_sub_add (x c : EuclideanPoint n) :
    euclideanNorm x ≤ euclideanNorm (x - c) + euclideanNorm c := by
  rw [← norm_euclideanSpaceEquiv_symm, ← norm_euclideanSpaceEquiv_symm, ← norm_euclideanSpaceEquiv_symm]
  calc ‖(𝔢).symm x‖ = ‖(𝔢).symm (x - c) + (𝔢).symm c‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _

/-- The closed Euclidean ball `|x − c| ≤ r` of the coordinate model is compact. -/
theorem isCompact_euclideanNorm_sub_le (c : EuclideanPoint n) (r : ℝ) :
    IsCompact {x : EuclideanPoint n | euclideanNorm (x - c) ≤ r} := by
  have h : {x : EuclideanPoint n | euclideanNorm (x - c) ≤ r} = 𝔢 '' closedBall ((𝔢).symm c) r := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_closedBall, dist_eq_norm]
    constructor
    · intro hx
      refine ⟨(𝔢).symm x, ?_, by simp⟩
      rw [← map_sub, norm_euclideanSpaceEquiv_symm]; exact hx
    · rintro ⟨y, hy, rfl⟩
      rw [← euclideanNorm_euclideanSpaceEquiv, map_sub, ContinuousLinearEquiv.apply_symm_apply] at hy
      exact hy
  rw [h]
  exact (isCompact_closedBall _ _).image (𝔢).continuous

/-- Points `aₖ` with `|aₖ| → ∞` are separated from any `y`: for a set `E` of indices containing
those with `aₖ = y`, a closed ball around `y` misses every `aₖ`, `k ∉ E`. -/
theorem exists_pos_forall_ne_of_tendsto {a : ℕ → EuclideanPoint n}
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop) (y : EuclideanPoint n)
    (E : Set ℕ) (hE : ∀ k ∉ E, a k ≠ y) :
    ∃ r, 0 < r ∧ ∀ k ∉ E, ∀ x, euclideanNorm (x - y) ≤ r → x ≠ a k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (eventually_ge_atTop (2 * (euclideanNorm y + 1))))
  obtain ⟨S, hSdef⟩ : ∃ S : Set 𝔼,
      S = (fun k => (𝔢).symm (a k)) '' ((Finset.range N : Set ℕ) \ E) := ⟨_, rfl⟩
  have hS : IsClosed S := by
    rw [hSdef]; exact ((Finset.range N).finite_toSet.sdiff.image _).isClosed
  have hyS : (𝔢).symm y ∉ S := by
    rw [hSdef]
    rintro ⟨k, hk, hky⟩
    exact hE k hk.2 (by simpa using congrArg 𝔢 hky)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl _ hyS
  refine ⟨min (ε / 2) 1, by positivity, fun k hk x hx hxa => ?_⟩
  by_cases hkN : k < N
  · refine hball (show dist ((𝔢).symm x) ((𝔢).symm y) < ε from ?_) ?_
    · rw [dist_eq_norm, ← map_sub, norm_euclideanSpaceEquiv_symm]
      exact hx.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    · rw [hSdef, hxa]
      exact ⟨k, ⟨Finset.mem_coe.2 (Finset.mem_range.2 hkN), hk⟩, rfl⟩
  · have h1 := hN k (not_lt.1 hkN)
    have h2 := euclideanNorm_le_sub_add x y
    have h3 : euclideanNorm (x - y) ≤ 1 := hx.trans (min_le_right _ _)
    have h4 := euclideanNorm_nonneg y
    rw [← hxa] at h1
    linarith

/-- **Mittag-Leffler's theorem** [BDS82, 12.3.6, pp. 95–97], `n ≥ 2`: for distinct points `aᵢ` of `ℝⁿ` with
`|aᵢ| → ∞` and functions `Gᵢ`, `C²` with `D Gᵢ = 0` off `aᵢ`, there is `f`, `C²` with `D f = 0` off the `aᵢ`, such that
near each `aᵢ`, `f = g + Gᵢ` with `g` `C²` and `D g = 0` on a ball around `aᵢ`: `f` has the prescribed singular parts. -/
theorem exists_mittagLeffler (hn : 2 ≤ n) (a : ℕ → EuclideanPoint n) (ha : Function.Injective a)
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop)
    (G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n)
    (hG : ∀ i, CliffordContDiffOn 2 (G i) {a i}ᶜ ∧ Set.EqOn (smoothDirac (G i)) 0 {a i}ᶜ) :
    ∃ f : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordContDiffOn 2 f (range a)ᶜ ∧ Set.EqOn (smoothDirac f) 0 (range a)ᶜ ∧
      ∀ i, ∃ r, 0 < r ∧ ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
        CliffordContDiffOn 2 g {x | euclideanNorm (x - a i) < r} ∧
        Set.EqOn (smoothDirac g) 0 {x | euclideanNorm (x - a i) < r} ∧
        ∀ x, x ≠ a i → euclideanNorm (x - a i) < r → f x = g x + G i x := by
  classical
  have hnorm0 : ∀ x : EuclideanPoint n, euclideanNorm x ≤ 0 → x = 0 := fun x hx => by
    rw [← norm_euclideanSpaceEquiv_symm] at hx
    have := norm_le_zero_iff.1 hx
    simpa using congrArg 𝔢 this
  -- the polynomial approximations
  have happrox : ∀ i, ∃ Z : CliffordPolynomial n, PolynomialMonogenic Z ∧ ∀ x, x ≠ a i →
      euclideanNorm x ≤ euclideanNorm (a i) / 2 →
      ‖cliffordCoordinates (G i) x - cliffordCoordinates (cliffordPolynomialRealize n Z) x‖ ≤ (1 / 2) ^ i := by
    intro i
    by_cases ha0 : a i = 0
    · refine ⟨0, by unfold PolynomialMonogenic; rw [← polynomialDiracLinearMap_apply, map_zero],
        fun x hx hxn => absurd (hnorm0 x (by rw [ha0] at hxn; simpa [euclideanNorm, euclideanNormSq] using hxn)) ?_⟩
      rw [← ha0]; exact hx
    · have hR : 0 < euclideanNorm (a i) := by
        rw [← norm_euclideanSpaceEquiv_symm]
        exact norm_pos_iff.2 fun h => ha0 (by simpa using congrArg 𝔢 h)
      have hB : ball (0 : 𝔼) (euclideanNorm (a i)) ⊆ 𝔢 ⁻¹' {a i}ᶜ := fun y hy h => by
        rw [mem_ball_zero_iff] at hy
        rw [mem_singleton_iff] at h
        rw [← h, euclideanNorm_euclideanSpaceEquiv] at hy
        exact lt_irrefl _ hy
      obtain ⟨Z, hZ, hZb⟩ := exists_polynomialMonogenic_norm_sub_lt hn isOpen_compl_singleton (hG i).1 (hG i).2
        hB (isCompact_closedBall (0 : 𝔼) (euclideanNorm (a i) / 2))
        (closedBall_subset_ball (by linarith)) (ε := (1 / 2) ^ i) (by positivity)
      refine ⟨Z, hZ, fun x _ hxn => ?_⟩
      have := hZb ((𝔢).symm x) (by rw [mem_closedBall_zero_iff, norm_euclideanSpaceEquiv_symm]; exact hxn)
      simp only [cliffordCoordinatesL2, ContinuousLinearEquiv.apply_symm_apply] at this
      exact this.le
  choose Z hZ hZb using happrox
  -- the corrected singular parts
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
      H = fun i x => G i x + cliffordPolynomialRealize n (-Z i) x := ⟨_, rfl⟩
  have hZm : ∀ i, SmoothMonogenic (cliffordPolynomialRealize n (-Z i)) := fun i => by
    refine polynomialMonogenic_realize_smoothMonogenic ?_
    unfold PolynomialMonogenic
    rw [← polynomialDiracLinearMap_apply, map_neg, polynomialDiracLinearMap_apply, hZ i, neg_zero]
  have hZc : ∀ i, CliffordContDiffOn 2 (cliffordPolynomialRealize n (-Z i)) univ := fun i =>
    ((hZm i).1.of_le (by norm_cast)).contDiffOn
  have hH : ∀ i, CliffordContDiffOn 2 (H i) {a i}ᶜ ∧ Set.EqOn (smoothDirac (H i)) 0 {a i}ᶜ := by
    intro i
    have hc : CliffordContDiffOn 2 (H i) {a i}ᶜ := by
      unfold CliffordContDiffOn
      rw [hHdef, cliffordCoordinates_add]
      exact (hG i).1.add ((hZc i).mono (subset_univ _))
    refine ⟨hc, fun x hx => ?_⟩
    have hd1 : DifferentiableAt ℝ (cliffordCoordinates (G i)) x :=
      ((show ContDiffOn ℝ 2 _ _ from (hG i).1).differentiableOn (by norm_num)).differentiableAt
        (isOpen_compl_singleton.mem_nhds hx)
    have hd2 : DifferentiableAt ℝ (cliffordCoordinates (cliffordPolynomialRealize n (-Z i))) x :=
      ((show ContDiffOn ℝ 2 _ _ from hZc i).differentiableOn (by norm_num)).differentiableAt
        (isOpen_univ.mem_nhds (mem_univ x))
    rw [hHdef]
    simp only
    rw [smoothDirac_add_apply hd1 hd2, (hG i).2 hx, (hZm i).2]
    simp
  have hHb : ∀ i x, x ≠ a i → euclideanNorm x ≤ euclideanNorm (a i) / 2 →
      ‖cliffordCoordinates (H i) x‖ ≤ (1 / 2) ^ i := fun i x hx hxn => by
    have := hZb i x hx hxn
    rw [hHdef]
    simp only [cliffordCoordinates_apply, map_add, map_neg, Pi.neg_apply] at this ⊢
    rwa [← sub_eq_add_neg]
  -- a ball around `y` missing every pole outside `E`
  have hsep := fun y E hE => exists_pos_forall_ne_of_tendsto (a := a) hlim y E hE
  obtain ⟨F, hFdef⟩ : ∃ F : Set ℕ → ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
      F = fun S k y => if k ∈ S then H k y else 0 := ⟨_, rfl⟩
  -- uniform bounds on closed balls missing the poles that are kept
  have hbound : ∀ (S : Set ℕ) (c : EuclideanPoint n) (r : ℝ),
      (∀ k ∈ S, ∀ x, euclideanNorm (x - c) ≤ r → x ≠ a k) → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k x, euclideanNorm (x - c) ≤ r →
        ‖cliffordCoordinates (F S k) x‖ ≤ u k := by
    intro S c r hS
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hlim.eventually (eventually_ge_atTop (2 * (euclideanNorm c + r))))
    have hcont : ∀ k, ContinuousOn (cliffordCoordinates (F S k))
        {x | euclideanNorm (x - c) ≤ r} := fun k => by
      by_cases hk : k ∈ S
      · simp only [hFdef, hk, ↓reduceIte]
        exact (show ContDiffOn ℝ 2 _ _ from (hH k).1).continuousOn.mono fun x hx => hS k hk x hx
      · simp only [hFdef, hk, ↓reduceIte]
        exact (continuousOn_const (c := (0 : EuclideanCliffordCoordinates n))).congr fun x _ => by simp [cliffordCoordinates_apply]
    choose M hM using fun k => (isCompact_euclideanNorm_sub_le c r).exists_bound_of_continuousOn (hcont k)
    refine ⟨fun k => (if k < N then M k else 0) + (1 / 2) ^ k, ?_, fun k x hx => ?_⟩
    · refine (summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_).add
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      rw [Finset.mem_range] at hk
      simp [hk]
    · by_cases hkN : k < N
      · simp only [hkN, ↓reduceIte]
        exact (hM k x hx).trans (le_add_of_nonneg_right (by positivity))
      · simp only [hkN, ↓reduceIte, zero_add]
        by_cases hk : k ∈ S
        · simp only [hFdef, hk, ↓reduceIte]
          refine hHb k x (hS k hk x hx) ?_
          have := hN k (not_lt.1 hkN)
          have := euclideanNorm_le_sub_add x c
          linarith
        · simp only [hFdef, hk, ↓reduceIte]
          simp [cliffordCoordinates_apply]
  have hopen : ∀ (c : EuclideanPoint n) (r : ℝ), IsOpen {x : EuclideanPoint n | euclideanNorm (x - c) < r} :=
    fun c r => isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  -- the sums over the kept terms are monogenic on the open ball
  have hFS : ∀ (S : Set ℕ) (c : EuclideanPoint n) (r : ℝ),
      (∀ k ∈ S, ∀ x, euclideanNorm (x - c) ≤ r → x ≠ a k) →
      CliffordContDiffOn 2 (fun x => (𝔈).symm (∑' k,
        cliffordCoordinates (F S k) x)) {x | euclideanNorm (x - c) < r} ∧
      Set.EqOn (smoothDirac fun x => (𝔈).symm (∑' k,
        cliffordCoordinates (F S k) x)) 0 {x | euclideanNorm (x - c) < r} := by
    intro S c r hS
    obtain ⟨u, hu, hub⟩ := hbound S c r hS
    refine monogenicOn_tsum hn (hopen c r) (fun k => ?_) hu fun k x hx => hub k x (le_of_lt hx)
    by_cases hk : k ∈ S
    · simp only [hFdef, hk, ↓reduceIte]
      exact ⟨(hH k).1.mono fun x hx => hS k hk x (le_of_lt hx), (hH k).2.mono fun x hx => hS k hk x (le_of_lt hx)⟩
    · simp only [hFdef, hk, ↓reduceIte]
      refine ⟨(contDiffOn_const (c := (0 : EuclideanCliffordCoordinates n))).congr fun x _ => by simp [cliffordCoordinates_apply], fun x _ => ?_⟩
      simp [smoothDirac, smoothPartial_const]
  have hcoordS : ∀ (S : Set ℕ) k x, cliffordCoordinates (F S k) x =
      if k ∈ S then cliffordCoordinates (H k) x else 0 := fun S k x => by
    by_cases hk : k ∈ S <;> simp [hFdef, hk, cliffordCoordinates_apply]
  -- the Mittag-Leffler function
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint n → EuclideanCliffordAlgebra n,
      f = fun x => (𝔈).symm (∑' k, cliffordCoordinates (F univ k) x) :=
    ⟨_, rfl⟩
  have hmono : ∀ y ∈ (range a)ᶜ, ∃ r, 0 < r ∧
      CliffordContDiffOn 2 f {x | euclideanNorm (x - y) < r} ∧
      Set.EqOn (smoothDirac f) 0 {x | euclideanNorm (x - y) < r} := by
    intro y hy
    obtain ⟨r, hr, hrs⟩ := hsep y ∅ fun k _ h => hy ⟨k, h⟩
    have hS : ∀ k ∈ (univ : Set ℕ), ∀ x, euclideanNorm (x - y) ≤ r → x ≠ a k :=
      fun k _ => hrs k (notMem_empty k)
    obtain ⟨h1, h2⟩ := hFS univ y r hS
    refine ⟨r, hr, ?_, ?_⟩
    · rw [hfdef]; exact h1
    · rw [hfdef]; exact h2
  have hy0 : ∀ (y : EuclideanPoint n) (r : ℝ), 0 < r → y ∈ {x | euclideanNorm (x - y) < r} := fun y r hr => by
    show euclideanNorm (y - y) < r
    rw [sub_self, show euclideanNorm (0 : EuclideanPoint n) = 0 by simp [euclideanNorm, euclideanNormSq]]
    exact hr
  refine ⟨f, ?_, fun y hy => ?_, fun i => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨r, hr, hc, -⟩ := hmono y hy
    exact ⟨_, hopen y r, hy0 y r hr, (show ContDiffOn ℝ 2 _ _ from hc).mono inter_subset_right⟩
  · obtain ⟨r, hr, -, hD⟩ := hmono y hy
    exact hD (hy0 y r hr)
  -- near the pole `aᵢ`
  obtain ⟨r, hr, hrs⟩ := hsep (a i) {i} fun k hk h => hk (ha h)
  have hSi : ∀ k ∈ ({i}ᶜ : Set ℕ), ∀ x, euclideanNorm (x - a i) ≤ r → x ≠ a k := fun k hk => hrs k hk
  obtain ⟨hFc, hFD⟩ := hFS {i}ᶜ (a i) r hSi
  obtain ⟨u, hu, hub⟩ := hbound {i}ᶜ (a i) r hSi
  refine ⟨r, hr, fun x => cliffordPolynomialRealize n (-Z i) x + (𝔈).symm (∑' k,
    cliffordCoordinates (F {i}ᶜ k) x), ?_, fun x hx => ?_, fun x hxi hx => ?_⟩
  · unfold CliffordContDiffOn
    rw [cliffordCoordinates_add]
    exact ((hZc i).mono (subset_univ _)).add hFc
  · have hd1 : DifferentiableAt ℝ (cliffordCoordinates (cliffordPolynomialRealize n (-Z i))) x :=
      ((show ContDiffOn ℝ 2 _ _ from hZc i).differentiableOn (by norm_num)).differentiableAt
        (isOpen_univ.mem_nhds (mem_univ x))
    have hd2 := ((show ContDiffOn ℝ 2 _ _ from hFc).differentiableOn (by norm_num)).differentiableAt
      ((hopen (a i) r).mem_nhds hx)
    rw [smoothDirac_add_apply hd1 hd2, (hZm i).2, hFD hx]
    simp
  · -- split off the `i`-th term
    have hsum : Summable fun k => cliffordCoordinates (F {i}ᶜ k) x :=
      Summable.of_norm_bounded hu fun k => hub k x hx.le
    have hsplit : ∀ k, cliffordCoordinates (H k) x =
        cliffordCoordinates (F {i}ᶜ k) x +
          if k = i then cliffordCoordinates (H i) x else 0 := fun k => by
      rw [hcoordS]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have huniv : ∀ k, cliffordCoordinates (F univ k) x = cliffordCoordinates (H k) x := fun k => by
      rw [hcoordS]; simp
    apply (𝔈).injective
    rw [hfdef]
    simp only [LinearEquiv.apply_symm_apply, map_add]
    rw [tsum_congr huniv, tsum_congr hsplit, hsum.tsum_add (summable_of_ne_finset_zero (s := {i}) fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hk]), tsum_ite_eq, hHdef]
    simp only [cliffordCoordinates_apply, map_add]
    abel

end CliffordAnalysis
