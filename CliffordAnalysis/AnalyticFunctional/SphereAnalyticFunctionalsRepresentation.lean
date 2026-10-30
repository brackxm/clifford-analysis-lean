/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereAnalyticFunctionals
public import CliffordAnalysis.FunctionTheory.OuterTermFlux

/-!
# Analytic functionals on the unit sphere are represented by their Cauchy transform

[BDS82, 28.6, pp. 217–218]: a left analytic functional `T` on `S^m` is represented by its Cauchy
transform: for `φ ∈ a_(l)(S^m; A)`, extended to an annulus `1 − ε < |y| < 1 + ε`, and `0 < η < ε`,
`⟨T, φ⟩ = ∫_{∂B(0, 1+η)} φ dσ T̂ − ∫_{∂B(0, 1−η)} φ dσ T̂`. With
`AnalyticFunctional/SphereAnalyticFunctionals.lean` (`T̂` monogenic off `S^m`, `→ 0` at infinity) and
`AnalyticFunctional/AnalyticFunctionalsSphere.lean` (`T̂_f = f`, injectivity), this gives the source's
isomorphism `a*_(l)(S^m; A) ≅ M_(r)(ℝ^{m+1} ∖ S^m; A)_{→0}` at the level of functions.

* `ballFluxMul_add_mul_left`, `ballFluxMul_zero_left`, `sphereAnalyticPairing_sub_left`,
  `sphereAnalyticPairing_sum_mul_fundamentalSolution` — the flux and the pairing are left
  `A`-linear in the germ; `norm_sphereAnalyticPairing_le` — they are bounded by its supremum on
  the two spheres.
* `IsSphereGerm.mono`, `.add`, `.const_mul`, `isSphereGerm_of_isFantappieIndicatrix`,
  `IsSphereAnalyticFunctional.map_sub_germ` — the germs and the functional's linearity.
* `IsSphereAnalyticFunctional.eq_sphereAnalyticPairing` — **`T = T_{T̂}`** [BDS82, 28.6, p. 217],
  `n + 1 ≥ 2`, for germs of width `ε ≤ 1` and `0 < η < ε/4`.

## The argument

The source omits the proof ("similar to Section 22"). Cut `φ` off outside the annulus of width
`ε/2`: the result is right monogenic off the two spheres `|y| = 1 ± ε/2` and vanishes at infinity,
so on the closed annulus of width `ε/4` it is uniformly within `δ` of a sum `∑ₖ cₖ E(aₖ − ·)` with
poles near those spheres (`exists_sum_mul_fundamentalSolution_approx_of_tendsto`, the Riemann
sums of the representation formula outside a compact set). On such sums `T` and `T_{T̂}` agree
term by term: `⟨T, E(a − ·)⟩ = T̂(a)` by definition and `⟨T_{T̂}, E(a − ·)⟩ = T̂(a)` by Cauchy's
formula (`sphereAnalyticPairing_fundamentalSolution_sub`). Both are bounded by `δ` on the
difference — `T` by its bound on germs of width `ε/4`, `T_{T̂}` because the two spheres lie in that
annulus — so `|⟨T, φ⟩ − ⟨T_{T̂}, φ⟩| ≤ L δ` for every `δ > 0`.

## Deviations from the source

As in `AnalyticFunctional/SphereAnalyticFunctionals.lean`: the functional is a map on germs with the
linearity and the bound of continuity on the inductive limit, not an element of the strong dual,
and the continuity of the isomorphism for the strong topology is not formalized. The radius is
`η < ε/4` rather than any `η < ε`: the pairing does not depend on `η` (`sphereAnalyticPairing_eq`),
so this is no loss. The source's Laurent decomposition of `T̂` through the kernels
`K_{k,m+1,ω}` (28.2) is `AnalyticFunctional/SphereAnalyticFunctionalsLaurent.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The flux is left `A`-linear in its left factor**: for `g₁`, `g₂`, `f` continuous on the
sphere, `∫ (g₁ + a g₂) dσ f = ∫ g₁ dσ f + a ∫ g₂ dσ f`. -/
theorem ballFluxMul_add_mul_left {c : 𝕏} {R : ℝ} (hR : 0 ≤ R) {g₁ g₂ f : 𝕏 → 𝔸}
    (hg₁ : ContinuousOn (cliffordCoordinates g₁) {y | euclideanNorm (y - c) = R})
    (hg₂ : ContinuousOn (cliffordCoordinates g₂) {y | euclideanNorm (y - c) = R})
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) (a : 𝔸) :
    ballFluxMul c R (fun y => g₁ y + a * g₂ y) f =
      ballFluxMul c R g₁ f + 𝕄 (𝔈 a) (ballFluxMul c R g₂ f) := by
  unfold ballFluxMul
  have i₁ := integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR hg₁ hf)
  have i₂ := integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR hg₂ hf)
  rw [← (𝕄 (𝔈 a)).integral_comp_comm i₂, ← integral_add i₁ ((𝕄 (𝔈 a)).integrable_comp i₂)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, add_mul, mul_assoc, map_add, smul_add, map_smul,
    cliffordMulCoord_apply]

/-- The flux of `0` vanishes. -/
theorem ballFluxMul_zero_left (c : 𝕏) (R : ℝ) (f : 𝕏 → 𝔸) :
    ballFluxMul c R (fun _ => (0 : 𝔸)) f = 0 := by
  unfold ballFluxMul
  simp [cliffordCoordinates_apply]

/-- Germs of width `ε` are germs of every smaller width. -/
theorem IsSphereGerm.mono {ε ε' : ℝ} (hεε' : ε' ≤ ε) {φ : 𝕏 → 𝔸} (hφ : IsSphereGerm ε φ) :
    IsSphereGerm ε' φ := by
  have hsub : sphereAnnulus n ε' ⊆ sphereAnnulus n ε := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨hφ.1.mono hsub, fun t ht => hφ.2 t (hsub ht)⟩

/-- Germs are closed under sums. -/
theorem IsSphereGerm.add {ε : ℝ} {φ ψ : 𝕏 → 𝔸} (hφ : IsSphereGerm ε φ) (hψ : IsSphereGerm ε ψ) :
    IsSphereGerm ε fun y => φ y + ψ y := by
  have hA := isOpen_sphereAnnulus (n := n) ε
  refine ⟨by rw [CliffordContDiffOn, cliffordCoordinates_add]; exact hφ.1.add hψ.1,
    fun t ht => ?_⟩
  rw [smoothRightDirac_add_apply ((hφ.1.differentiableOn (by norm_num) t ht).differentiableAt
    (hA.mem_nhds ht)) ((hψ.1.differentiableOn (by norm_num) t ht).differentiableAt
    (hA.mem_nhds ht)), hφ.2 t ht, hψ.2 t ht, add_zero]

/-- Germs are closed under left multiplication by constants. -/
theorem IsSphereGerm.const_mul {ε : ℝ} {φ : 𝕏 → 𝔸} (hφ : IsSphereGerm ε φ) (c : 𝔸) :
    IsSphereGerm ε fun y => c * φ y := by
  have hA := isOpen_sphereAnnulus (n := n) ε
  have hco : cliffordCoordinates (fun y => c * φ y) =
      fun y => 𝕄 (𝔈 c) (cliffordCoordinates φ y) := funext fun y => by
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
  refine ⟨by rw [CliffordContDiffOn, hco]; exact (𝕄 (𝔈 c)).contDiff.comp_contDiffOn hφ.1,
    fun t ht => ?_⟩
  rw [smoothRightDirac_const_mul_apply ((hφ.1.differentiableOn (by norm_num) t
    ht).differentiableAt (hA.mem_nhds ht)), hφ.2 t ht, mul_zero]

/-- An indicatrix off a compact set avoiding the closed annulus is a germ. -/
theorem isSphereGerm_of_isFantappieIndicatrix {ε : ℝ} {K : Set 𝕏}
    (hK : K ⊆ sphereAnnulusCompl n ε) {u : 𝕏 → 𝔸} (hu : IsFantappieIndicatrix K u) :
    IsSphereGerm ε u := by
  have hsub : sphereAnnulus n ε ⊆ Kᶜ := fun y hy hyK =>
    Set.disjoint_left.1 (disjoint_sphereAnnulus_sphereAnnulusCompl ε) hy (hK hyK)
  exact ⟨hu.1.mono hsub, fun t ht => hu.2.1 t (hsub ht)⟩

/-- `𝕄 (𝔈 (−1)) v = −v`. -/
private theorem cliffordMulCoord_neg_one (v : ℭ) : 𝕄 (𝔈 (-1 : 𝔸)) v = -v := by
  rw [← (𝔈).apply_symm_apply v, cliffordMulCoord_apply, neg_one_mul, map_neg]

/-- `φ − ψ = φ + (−1) ψ`. -/
private theorem fun_sub_eq_add_neg_one_mul (φ ψ : 𝕏 → 𝔸) :
    (fun y => φ y - ψ y) = fun y => φ y + (-1 : 𝔸) * ψ y :=
  funext fun y => by rw [neg_one_mul, sub_eq_add_neg]

/-- **`T (φ − ψ) = T φ − T ψ`** on germs. -/
theorem IsSphereAnalyticFunctional.map_sub_germ {T : (𝕏 → 𝔸) → ℭ}
    (hT : IsSphereAnalyticFunctional T)
    {ε : ℝ} (hε : 0 < ε) {φ ψ : 𝕏 → 𝔸} (hφ : IsSphereGerm ε φ) (hψ : IsSphereGerm ε ψ) :
    T (fun y => φ y - ψ y) = T φ - T ψ := by
  rw [fun_sub_eq_add_neg_one_mul, hT.map_add ε hε _ _ hφ (hψ.const_mul _),
    hT.map_mul_left ε hε ψ hψ,
    cliffordMulCoord_neg_one, sub_eq_add_neg]

/-- The pairing of a finite sum `∑ₖ cₖ E(aₖ − ·)`, poles in a compact `K` off the spheres. -/
theorem sphereAnalyticPairing_sum_mul_fundamentalSolution (hn : 2 ≤ n + 1) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) {K : Set 𝕏} (hK : IsCompact K)
    (hKS : ∀ y ∈ K, euclideanNorm y ≠ 1 + η ∧ euclideanNorm y ≠ 1 - η) {f : 𝕏 → 𝔸}
    (hfp : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - 0) = 1 + η})
    (hfm : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - 0) = 1 - η})
    (N : ℕ) {a : ℕ → 𝕏} (c : ℕ → 𝔸) (ha : ∀ k < N, a k ∈ K) :
    sphereAnalyticPairing η f
        (fun x => ∑ k ∈ Finset.range N, c k * fundamentalSolution (n + 1) (a k - x)) =
      ∑ k ∈ Finset.range N,
        𝕄 (𝔈 (c k)) (sphereAnalyticPairing η f fun x => fundamentalSolution (n + 1) (a k - x)) := by
  have hcont : ∀ (R : ℝ), (∀ y ∈ K, euclideanNorm y ≠ R) → ∀ u : 𝕏 → 𝔸,
      IsFantappieIndicatrix K u → ContinuousOn (cliffordCoordinates u)
        {y | euclideanNorm (y - 0) = R} := fun R hR u hu =>
    hu.1.continuousOn.mono fun y hy hyK => hR y hyK (by simpa using hy)
  induction N with
  | zero =>
    simp [sphereAnalyticPairing, ballFluxMul_zero_left]
  | succ N ih =>
    have ha' : ∀ k < N, a k ∈ K := fun k hk => ha k (by omega)
    have hS := isFantappieIndicatrix_sum hn hK N c ha'
    have hE := isFantappieIndicatrix_fundamentalSolution_sub hn (ha N (by omega))
    simp only [Finset.sum_range_succ]
    have ih' := ih ha'
    simp only [sphereAnalyticPairing] at ih' ⊢
    rw [ballFluxMul_add_mul_left (by linarith) (hcont _ (fun y hy => (hKS y hy).1) _ hS)
        (hcont _ (fun y hy => (hKS y hy).1) _ hE) hfp,
      ballFluxMul_add_mul_left (by linarith) (hcont _ (fun y hy => (hKS y hy).2) _ hS)
        (hcont _ (fun y hy => (hKS y hy).2) _ hE) hfm, map_sub, ← ih']
    abel

/-- **The pairing is additive in the germ**: `⟨T_f, g₁ − g₂⟩ = ⟨T_f, g₁⟩ − ⟨T_f, g₂⟩`, for data
continuous on the two spheres. -/
theorem sphereAnalyticPairing_sub_left {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) {f g₁ g₂ : 𝕏 → 𝔸}
    (hg₁ : ∀ R, R = 1 + η ∨ R = 1 - η →
      ContinuousOn (cliffordCoordinates g₁) {y | euclideanNorm (y - 0) = R})
    (hg₂ : ∀ R, R = 1 + η ∨ R = 1 - η →
      ContinuousOn (cliffordCoordinates g₂) {y | euclideanNorm (y - 0) = R})
    (hf : ∀ R, R = 1 + η ∨ R = 1 - η →
      ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - 0) = R}) :
    sphereAnalyticPairing η f (fun y => g₁ y - g₂ y) =
      sphereAnalyticPairing η f g₁ - sphereAnalyticPairing η f g₂ := by
  simp only [sphereAnalyticPairing]
  rw [fun_sub_eq_add_neg_one_mul,
    ballFluxMul_add_mul_left (by linarith) (hg₁ _ (Or.inl rfl)) (hg₂ _ (Or.inl rfl))
      (hf _ (Or.inl rfl)),
    ballFluxMul_add_mul_left (by linarith) (hg₁ _ (Or.inr rfl)) (hg₂ _ (Or.inr rfl))
      (hf _ (Or.inr rfl)), cliffordMulCoord_neg_one, cliffordMulCoord_neg_one]
  abel

/-- **The pairing is bounded by the germ on the two spheres**: for `|g| ≤ δ` and `|f| ≤ F` on
`|y| = 1 ± η`, `|⟨T_f, g⟩| ≤ K δ F`, `K` depending on `η` only. -/
theorem norm_sphereAnalyticPairing_le {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) {f g : 𝕏 → 𝔸}
    {δ F : ℝ} (hg : ∀ y, (euclideanNorm y = 1 + η ∨ euclideanNorm y = 1 - η) →
      ‖cliffordCoordinates g y‖ ≤ δ)
    (hf : ∀ y, (euclideanNorm y = 1 + η ∨ euclideanNorm y = 1 - η) →
      ‖cliffordCoordinates f y‖ ≤ F) :
    ‖sphereAnalyticPairing η f g‖ ≤ ((1 + η) ^ n + (1 - η) ^ n) *
      (sphereMeasure (n + 1)).real univ * (‖𝕄‖ ^ 2 * ‖cliffordVectorCoord (n + 1)‖) * δ * F := by
  have hpt : ∀ R, 0 ≤ R → ∀ u : unitSphere (n + 1), euclideanNorm (0 + R • 𝔢 u) = R :=
    fun R hR u => by rw [zero_add]; exact euclideanNorm_smul_euclideanSpaceEquiv hR u
  have hplus := norm_ballFluxMul_le_mul (c := 0) (R := 1 + η) (g := g) (f := f)
    (fun u => hg _ (Or.inl (hpt _ (by linarith) u)))
    (fun u => hf _ (Or.inl (hpt _ (by linarith) u)))
  have hminus := norm_ballFluxMul_le_mul (c := 0) (R := 1 - η) (g := g) (f := f)
    (fun u => hg _ (Or.inr (hpt _ (by linarith) u)))
    (fun u => hf _ (Or.inr (hpt _ (by linarith) u)))
  rw [abs_of_nonneg (by linarith)] at hplus
  rw [abs_of_nonneg (by linarith)] at hminus
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ _ := add_le_add hplus hminus
    _ = _ := by ring

/-- A closed set on which the Euclidean norm is bounded is compact. -/
private theorem isCompact_of_euclideanNorm_le {S : Set 𝕏} (hS : IsClosed S) {B : ℝ}
    (hB : ∀ y ∈ S, euclideanNorm y ≤ B) : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded hS ((Metric.isBounded_closedBall (x := (0 : 𝕏))
    (r := B)).subset fun y hy => ?_)
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_euclideanNorm y).trans (hB y hy)

/-- **[BDS82, 28.6, p. 217]: an analytic functional on `S^n` is represented by its Cauchy
transform**, `n + 1 ≥ 2`: for a germ `φ` of width `ε ≤ 1` and `0 < η < ε/4`,
`⟨T, φ⟩ = ∫_{|y| = 1 + η} φ dσ T̂ − ∫_{|y| = 1 − η} φ dσ T̂`, that is `T = T_{T̂}`. -/
theorem IsSphereAnalyticFunctional.eq_sphereAnalyticPairing (hn : 2 ≤ n + 1)
    {T : (𝕏 → 𝔸) → ℭ} (hT : IsSphereAnalyticFunctional T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {φ : 𝕏 → 𝔸} (hφ : IsSphereGerm ε φ) {η : ℝ} (hη : 0 < η) (hηε : η < ε / 4) :
    T φ = sphereAnalyticPairing η (sphereCauchyTransform T) φ := by
  set F := sphereCauchyTransform T with hFdef
  have hFm := hT.smoothMonogenicOnNhd_sphereCauchyTransform hn
  have hFlim := hT.tendsto_sphereCauchyTransform hn
  have hFcoord : ∀ a, cliffordCoordinates F a = T fun t => fundamentalSolution (n + 1) (a - t) :=
    fun a => by simp [hFdef, sphereCauchyTransform, cliffordCoordinates_apply]
  have hε₀ : 0 < ε / 4 := by positivity
  obtain ⟨Q₀, -, hQ₀A, C, hC0, hC⟩ := hT.bound (ε / 4) hε₀ (by linarith)
  -- the sets
  set K₀ : Set 𝕏 := {y | euclideanNorm y = 1 - ε / 2} ∪ {y | euclideanNorm y = 1 + ε / 2}
  set U : Set 𝕏 := {y | |euclideanNorm y - (1 - ε / 2)| < ε / 8} ∪
    {y | |euclideanNorm y - (1 + ε / 2)| < ε / 8}
  set K' : Set 𝕏 := {y | |euclideanNorm y - (1 - ε / 2)| ≤ ε / 8} ∪
    {y | |euclideanNorm y - (1 + ε / 2)| ≤ ε / 8}
  set Q : Set 𝕏 := {y | |euclideanNorm y - 1| ≤ ε / 4}
  have hcN := continuous_euclideanNorm (n := n + 1)
  have hK₀ : IsCompact K₀ := isCompact_of_euclideanNorm_le
    ((isClosed_eq hcN continuous_const).union (isClosed_eq hcN continuous_const))
    (B := 2) fun y hy => by rcases hy with h | h <;> simp only [mem_ofPred_eq] at h <;> linarith
  have hK' : IsCompact K' := isCompact_of_euclideanNorm_le
    ((isClosed_le ((hcN.sub continuous_const).abs) continuous_const).union
      (isClosed_le ((hcN.sub continuous_const).abs) continuous_const))
    (B := 2) fun y hy => by
      rcases hy with h | h <;> simp only [mem_ofPred_eq, abs_le] at h <;> linarith
  have hQ : IsCompact Q := isCompact_of_euclideanNorm_le
    (isClosed_le ((hcN.sub continuous_const).abs) continuous_const) (B := 2) fun y hy => by
      simp only [Q, mem_ofPred_eq, abs_le] at hy; linarith
  have hU : IsOpen U := (isOpen_lt ((hcN.sub continuous_const).abs) continuous_const).union
    (isOpen_lt ((hcN.sub continuous_const).abs) continuous_const)
  have hK₀U : K₀ ⊆ U := fun y hy => by
    rcases hy with h | h <;> [left; right] <;> simp only [mem_ofPred_eq] at h ⊢ <;>
      rw [h, sub_self, abs_zero] <;> positivity
  have hUK' : U ⊆ K' :=
    union_subset_union (fun _ h => (mem_ofPred.1 h).le) (fun _ h => (mem_ofPred.1 h).le)
  have hQU : Disjoint Q U := by
    rw [Set.disjoint_left]
    intro y hyQ hyU
    simp only [Q, mem_ofPred_eq, abs_le] at hyQ
    rcases hyU with h | h <;> simp only [mem_ofPred_eq, abs_lt] at h <;> linarith
  have hK'Ω : K' ⊆ sphereAnnulusCompl n (ε / 4) := fun y hy => by
    rcases hy with h | h <;> simp only [mem_ofPred_eq, abs_le] at h
    · left; show euclideanNorm y < 1 - ε / 4; linarith
    · right; show 1 + ε / 4 < euclideanNorm y; linarith
  have hK'S : ∀ y ∈ K', euclideanNorm y ≠ 1 + η ∧ euclideanNorm y ≠ 1 - η := fun y hy => by
    rcases hy with h | h <;> simp only [mem_ofPred_eq, abs_le] at h <;>
      exact ⟨by intro h'; linarith, by intro h'; linarith⟩
  have hQann : Q ⊆ sphereAnnulus n (ε / 2) := fun y hy => by
    simp only [Q, mem_ofPred_eq, abs_le] at hy
    exact ⟨by linarith, by linarith⟩
  have hQ₀Q : Q₀ ⊆ Q := fun y hy => by
    obtain ⟨h1, h2⟩ := hQ₀A hy
    simp only [Q, mem_ofPred_eq, abs_le]; constructor <;> linarith
  have hsphQ : ∀ y, (euclideanNorm y = 1 + η ∨ euclideanNorm y = 1 - η) → y ∈ Q := by
    intro y hy
    simp only [Q, mem_ofPred_eq, abs_le]
    rcases hy with h | h <;> rw [h] <;> constructor <;> linarith
  -- the germ cut off outside the annulus of width `ε/2`
  set u : 𝕏 → 𝔸 := (sphereAnnulus n (ε / 2)).indicator φ with hudef
  have hA2 := isOpen_sphereAnnulus (n := n) (ε / 2)
  have hA2A : sphereAnnulus n (ε / 2) ⊆ sphereAnnulus n ε := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hout : IsOpen ({y : 𝕏 | euclideanNorm y < 1 - ε / 2} ∪
      {y | 1 + ε / 2 < euclideanNorm y}) :=
    (isOpen_lt hcN continuous_const).union (isOpen_lt continuous_const hcN)
  have hloc : ∀ t ∉ K₀, (u =ᶠ[𝓝 t] φ ∧ t ∈ sphereAnnulus n ε) ∨ u =ᶠ[𝓝 t] fun _ => 0 := by
    intro t ht
    by_cases htA : t ∈ sphereAnnulus n (ε / 2)
    · left
      refine ⟨?_, hA2A htA⟩
      filter_upwards [hA2.mem_nhds htA] with y hy
      exact indicator_of_mem hy _
    · right
      have htO : t ∈ ({y : 𝕏 | euclideanNorm y < 1 - ε / 2} ∪
          {y | 1 + ε / 2 < euclideanNorm y}) := by
        simp only [sphereAnnulus, mem_ofPred_eq, not_and_or, not_lt] at htA
        simp only [K₀, mem_union, mem_ofPred_eq, not_or] at ht
        rcases htA with h | h
        · left; show euclideanNorm t < 1 - ε / 2; exact lt_of_le_of_ne h ht.1
        · right; show 1 + ε / 2 < euclideanNorm t; exact lt_of_le_of_ne h (Ne.symm ht.2)
      filter_upwards [hout.mem_nhds htO] with y hy
      refine indicator_of_notMem (fun hyA => ?_) _
      rcases hy with h | h
      · exact absurd hyA.1 (not_lt.2 (by simp only [mem_ofPred_eq] at h; linarith))
      · exact absurd hyA.2 (not_lt.2 (by simp only [mem_ofPred_eq] at h; linarith))
  have hAo := isOpen_sphereAnnulus (n := n) ε
  have hu : CliffordContDiffOn 1 u K₀ᶜ := fun t ht => ContDiffAt.contDiffWithinAt <| by
    rcases hloc t ht with ⟨hev, htA⟩ | hev
    · have h1 : ContDiffAt ℝ 1 (cliffordCoordinates φ) t := hφ.1.contDiffAt (hAo.mem_nhds htA)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      simp only [cliffordCoordinates_apply, hy]
    · refine (contDiffAt_const (c := (0 : ℭ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      simp only [cliffordCoordinates_apply, hy, map_zero]
  have huD : ∀ t ∉ K₀, smoothRightDirac u t = 0 := fun t ht => by
    rcases hloc t ht with ⟨hev, htA⟩ | hev
    · rw [smoothRightDirac_congr_of_eventuallyEq hev]; exact hφ.2 t htA
    · rw [smoothRightDirac_congr_of_eventuallyEq hev]
      simp [smoothRightDirac, smoothPartial_const]
  have hulim : Tendsto (cliffordCoordinates u) (cocompact 𝕏) (𝓝 0) := by
    have hfar : (closedBall (0 : 𝕏) 2)ᶜ ∈ cocompact 𝕏 :=
      (isCompact_closedBall _ _).compl_mem_cocompact
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfar] with y hy
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
    have h2 := norm_le_euclideanNorm y
    have hyA : y ∉ sphereAnnulus n (ε / 2) := fun hyA => by linarith [hyA.2]
    rw [cliffordCoordinates_apply, hudef, indicator_of_notMem hyA, map_zero]
  -- continuity on the spheres
  have hsph_ne : ∀ R, R = 1 + η ∨ R = 1 - η → ∀ y : 𝕏, euclideanNorm (y - 0) = R →
      euclideanNorm y ≠ 1 ∧ y ∈ sphereAnnulus n ε ∧ y ∉ K' := by
    intro R hR y hy
    rw [sub_zero] at hy
    refine ⟨by rcases hR with h | h <;> intro h' <;> linarith, ?_, ?_⟩
    · show 1 - ε < euclideanNorm y ∧ euclideanNorm y < 1 + ε
      rcases hR with h | h <;> constructor <;> linarith
    · intro hyK
      rcases hR with h | h
      exacts [(hK'S y hyK).1 (hy.trans h), (hK'S y hyK).2 (hy.trans h)]
  have hFc : ∀ R, R = 1 + η ∨ R = 1 - η →
      ContinuousOn (cliffordCoordinates F) {y | euclideanNorm (y - 0) = R} := fun R hR y hy =>
    ((hFm y (hsph_ne R hR y hy).1).1.continuousAt).continuousWithinAt
  have hφc : ∀ R, R = 1 + η ∨ R = 1 - η →
      ContinuousOn (cliffordCoordinates φ) {y | euclideanNorm (y - 0) = R} :=
    fun R hR => hφ.1.continuousOn.mono fun y hy => (hsph_ne R hR y hy).2.1
  -- a bound for `T̂` on the two spheres
  have hS2 : IsCompact ({y : 𝕏 | euclideanNorm y = 1 + η} ∪ {y | euclideanNorm y = 1 - η}) :=
    isCompact_of_euclideanNorm_le ((isClosed_eq hcN continuous_const).union
      (isClosed_eq hcN continuous_const)) (B := 2) fun y hy => by
        rcases hy with h | h <;> simp only [mem_ofPred_eq] at h <;> linarith
  have hFS2 : ContinuousOn (cliffordCoordinates F)
      ({y : 𝕏 | euclideanNorm y = 1 + η} ∪ {y | euclideanNorm y = 1 - η}) := by
    intro y hy
    have hy1 : euclideanNorm y ≠ 1 := by
      rcases hy with h | h <;> simp only [mem_ofPred_eq] at h <;> intro h' <;> linarith
    exact ((hFm y hy1).1.continuousAt).continuousWithinAt
  obtain ⟨Fb, hFb⟩ := hS2.exists_bound_of_continuousOn hFS2
  set L := C + ((1 + η) ^ n + (1 - η) ^ n) * (sphereMeasure (n + 1)).real univ *
    (‖𝕄‖ ^ 2 * ‖cliffordVectorCoord (n + 1)‖) * max Fb 0 with hLdef
  have hL : 0 ≤ L := by
    have : 0 ≤ (1 - η) ^ n := pow_nonneg (by linarith) _
    have : 0 ≤ (sphereMeasure (n + 1)).real univ := measureReal_nonneg
    have : 0 ≤ max Fb 0 := le_max_right _ _
    positivity
  -- the estimate for every `δ`
  have hest : ∀ δ > 0, ‖T φ - sphereAnalyticPairing η F φ‖ ≤ L * δ := by
    intro δ hδ
    obtain ⟨N, a, c, haU, happrox⟩ :=
      exists_sum_mul_fundamentalSolution_approx_of_tendsto hn hK₀ hU hK₀U hQ hQU hu huD hulim hδ
    set S : 𝕏 → 𝔸 := fun x => ∑ k ∈ Finset.range N, c k * fundamentalSolution (n + 1) (a k - x)
      with hSdef
    have ha' : ∀ k < N, a k ∈ K' := fun k hk => hUK' (haU k hk)
    have hSind := isFantappieIndicatrix_sum hn hK' N c ha'
    have hSg : IsSphereGerm (ε / 4) S := isSphereGerm_of_isFantappieIndicatrix hK'Ω hSind
    have hφg : IsSphereGerm (ε / 4) φ := hφ.mono (by linarith)
    have hSc : ∀ R, R = 1 + η ∨ R = 1 - η →
        ContinuousOn (cliffordCoordinates S) {y | euclideanNorm (y - 0) = R} :=
      fun R hR => hSind.1.continuousOn.mono fun y hy => (hsph_ne R hR y hy).2.2
    -- `T S = ⟨T_{T̂}, S⟩`
    have hTS : T S = sphereAnalyticPairing η F S := by
      rw [hSdef, (hT.isIndicatrixFunctional hε₀ (by linarith)).map_sum hn hK' hK'Ω N c ha',
        sphereAnalyticPairing_sum_mul_fundamentalSolution hn hη.le (by linarith) hK' hK'S
          (hFc _ (Or.inl rfl)) (hFc _ (Or.inr rfl)) N c ha']
      refine Finset.sum_congr rfl fun k hk => ?_
      have hside : euclideanNorm (a k) < 1 - η ∨ 1 + η < euclideanNorm (a k) := by
        rcases ha' k (Finset.mem_range.1 hk) with h | h <;>
          simp only [mem_ofPred_eq, abs_le] at h <;> [left; right] <;> linarith
      rw [sphereAnalyticPairing_fundamentalSolution_sub hη (by linarith) hFm hFlim hside,
        hFcoord]
    -- the difference `φ − S` is small on `Q`
    have hsmall : ∀ x ∈ Q, ‖cliffordCoordinates (fun y => φ y - S y) x‖ ≤ δ := fun x hx => by
      have h := happrox x hx
      rw [cliffordCoordinates_apply, show u x = φ x from indicator_of_mem (hQann hx) _] at h
      rw [cliffordCoordinates_apply, map_sub]; exact h.le
    have hdiff : IsSphereGerm (ε / 4) fun y => φ y - S y := by
      rw [fun_sub_eq_add_neg_one_mul]; exact hφg.add (hSg.const_mul (-1))
    have h1 : ‖T (fun y => φ y - S y)‖ ≤ C * δ :=
      hC _ hdiff δ fun x hx => hsmall x (hQ₀Q hx)
    have h2 := norm_sphereAnalyticPairing_le (f := F) (g := fun y => φ y - S y) hη.le
      (by linarith) (δ := δ) (F := max Fb 0) (fun y hy => hsmall y (hsphQ y hy))
      (fun y hy => (hFb y hy).trans (le_max_left _ _))
    rw [hT.map_sub_germ hε₀ hφg hSg] at h1
    rw [sphereAnalyticPairing_sub_left hη.le (by linarith) hφc hSc hFc] at h2
    rw [show T φ - sphereAnalyticPairing η F φ =
        (T φ - T S) - (sphereAnalyticPairing η F φ - sphereAnalyticPairing η F S) by
      rw [hTS]; abel]
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ C * δ + ((1 + η) ^ n + (1 - η) ^ n) * (sphereMeasure (n + 1)).real univ *
          (‖𝕄‖ ^ 2 * ‖cliffordVectorCoord (n + 1)‖) * δ * max Fb 0 := add_le_add h1 h2
      _ = L * δ := by rw [hLdef]; ring
  -- hence equality
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun e he => ?_))
  have hL1 : (0 : ℝ) < L + 1 := by linarith
  refine (hest _ (div_pos he hL1)).trans ?_
  rw [zero_add, mul_div_assoc', div_le_iff₀ hL1]
  nlinarith

end CliffordAnalysis
