/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentAnnulus
public import CliffordAnalysis.AnalyticFunctional.SphericalTransformSeries
public import CliffordAnalysis.Harmonic.DerivativeConvergence
public import CliffordAnalysis.Harmonic.SphericalExpansion

/-!
# The Laurent parts in an annulus, and the adjoint

[BDS82, 13.12, pp. 107–108] expands a function `f` monogenic in `R₁ < |x| < R₂` as
`f = f₁ + f₂`, `f₁ = ∑ₖ Aₖ` and `f₂ = ∑ₖ I* Bₖ` its two Laurent series, "normally convergent in
`B(0, R₂)` and outside `B(0, R₁)` respectively".  The library's Laurent theorem
(`exists_hasSum_laurent_open_annulus`, [BDS82, 12.2.2]) gives the series on the annulus with
summable bounds on each sphere `|x| = ρ` inside it; here the bounds are carried inward and
outward by homogeneity — `|Aₖ(y)| ≤ |Aₖ(ρω)|` for `|y| ≤ ρ` (`exists_norm_realize_le`) and
`|I* Bₖ(y)| ≤ (ρ/|y|)ⁿ |I* Bₖ(ρω)|` for `|y| ≥ ρ` (`exists_norm_outerTerm_le`) — so the inner
series converges locally uniformly in `B(0, R₂)` and the outer one in `|x| > R₁`.  The inner sum
is monogenic by 11.3.6 (`monogenic_tsum_realize_of_norm_le`), the outer one by the Weierstrass
theorem for series (`monogenic_tsum_of_norm_le_outer`), its terms being inversions of monogenic
polynomials (`outerTerm_eq_smoothInversion`, `outerTerm_monogenic`), and the outer
sum vanishes at infinity like `|x|^{−n}` (`exists_laurent_split`).

With the splitting, the weighted sum of `exists_hasSum_adjoint`, a variant of the adjoint `f̃` of
13.12 with the weights on `(I* ·)‾`, is right monogenic in the inverted annulus
`1/R₂ < |u| < 1/R₁` without further hypotheses (`exists_hasSum_adjoint_annulus`); the source's
`f̃` itself is `(I* f)‾` (`AnalyticFunctional/SphericalTransformAdjoint.lean`).
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- The outer Laurent term `x B(x)/|x|^{n+1+2k}` is the inversion `I* B`. -/
theorem outerTerm_eq_smoothInversion {k : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ homogeneousCliffordSubmodule (n + 1) k) (x : EuclideanPoint (n + 1)) :
    (euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) B x) =
      smoothInversion (cliffordPolynomialRealize (n + 1) B) x :=
  (smoothInversion_realize_eq hB x).symm

/-- An inner term inside the sphere of radius `ρ` is bounded by its value at some point of that
sphere: `|A(y)| = (|y|/ρ)ᵏ |A(ρω)| ≤ |A(ρω)|`. -/
theorem exists_norm_realize_le {k : ℕ} {A : CliffordPolynomial (n + 1)}
    (hA : A ∈ homogeneousCliffordSubmodule (n + 1) k) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ ≤ ρ) :
    ∃ ω : unitSphere (n + 1), ‖𝔈 (cliffordPolynomialRealize (n + 1) A (𝔢 y))‖ ≤
      ‖𝔈 (cliffordPolynomialRealize (n + 1) A (ρ • 𝔢 ω))‖ := by
  obtain ⟨ω, hω⟩ := exists_eq_norm_smul_unitSphere (by omega : 1 ≤ n + 1) y
  refine ⟨ω, ?_⟩
  have h1 : 𝔢 y = ‖y‖ • 𝔢 ω := by
    conv_lhs => rw [hω]
    exact map_smul _ _ _
  rw [h1, realize_smul_eq_smul_sphereRestrict hA, realize_smul_eq_smul_sphereRestrict hA, map_smul,
    map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (pow_nonneg hρ _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy k) (norm_nonneg _)

/-- An outer term outside the sphere of radius `ρ` decays from its value on that sphere:
`|G(y)| ≤ (ρ/|y|)ⁿ |G(ρω)|`, `G` homogeneous of degree `−(n + k)`. -/
theorem exists_norm_outerTerm_le {k : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ homogeneousCliffordSubmodule (n + 1) k) {ρ : ℝ} (hρ : 0 < ρ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ρ ≤ ‖y‖) :
    ∃ ω : unitSphere (n + 1),
      ‖𝔈 ((euclideanNorm (𝔢 y) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (𝔢 y) * cliffordPolynomialRealize (n + 1) B (𝔢 y)))‖ ≤
        (ρ / ‖y‖) ^ n * ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) B (ρ • 𝔢 ω)))‖ := by
  have hy0 : 0 < ‖y‖ := hρ.trans_le hy
  obtain ⟨ω, hω⟩ := exists_eq_norm_smul_unitSphere (by omega : 1 ≤ n + 1) y
  refine ⟨ω, ?_⟩
  have h1 : 𝔢 y = ‖y‖ • 𝔢 ω := by
    conv_lhs => rw [hω]
    exact map_smul _ _ _
  rw [h1, outerTerm_eq hB hy0, outerTerm_eq hB hρ, map_smul, map_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hy0.le _)),
    Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hρ.le _)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have e1 : (ρ / ‖y‖) ^ n * (ρ ^ (n + k))⁻¹ = (‖y‖ ^ n)⁻¹ * (ρ ^ k)⁻¹ := by
    rw [div_pow, pow_add]
    field_simp
  have e2 : (‖y‖ ^ (n + k))⁻¹ = (‖y‖ ^ n)⁻¹ * (‖y‖ ^ k)⁻¹ := by
    rw [pow_add, mul_inv]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hρ k) (pow_le_pow_left₀ hρ.le hy k))
    (inv_nonneg.2 (pow_nonneg hy0.le _))

/-- **An outer Laurent term is monogenic** off the origin: `x B(x)/|x|^{n+1+2k}` is the inversion
of the monogenic `B` (`outerTerm_eq_smoothInversion`), here in `|x| > R ≥ 0`. -/
theorem outerTerm_monogenic {k : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ homogeneousMonogenicSubmodule (n + 1) k) {R : ℝ} (hR : 0 ≤ R) :
    CliffordContDiffOn 2 (fun x => (euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) B x)) {y | R < euclideanNorm y} ∧
      EqOn (smoothDirac fun x => (euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) B x)) 0 {y | R < euclideanNorm y} := by
  have hΩ : IsOpen {y : EuclideanPoint (n + 1) | R < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hGk : (fun x => (euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
      (ι x * cliffordPolynomialRealize (n + 1) B x)) =
      smoothInversion (cliffordPolynomialRealize (n + 1) B) :=
    funext (outerTerm_eq_smoothInversion ((mem_homogeneousMonogenicSubmodule _).1 hB).1)
  have hmon := (polynomialMonogenic_realize_smoothMonogenic
    ((mem_homogeneousMonogenicSubmodule _).1 hB).2).smoothInversion
  rw [hGk]
  obtain ⟨hs, hd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 fun y hy => hmon y fun h0 => by
    rw [Set.mem_singleton_iff.mp h0] at hy
    simp [euclideanNorm, euclideanNormSq] at hy
    linarith
  exact ⟨hs.cliffordContDiffOn 2, hd⟩

/-- **The inner Laurent series is monogenic in the ball** [BDS82, 13.12, p. 107]: if the terms
`Aₖ` are bounded on `|y| ≤ ρ` by a summable sequence for every `R₀ < ρ < R₂`, then `∑ₖ Aₖ`
converges locally uniformly in `B(0, R₂)` to a monogenic function
(`monogenic_and_taylor_of_tendstoLocallyUniformlyOn`). -/
theorem monogenic_tsum_realize_of_norm_le (hn : 2 ≤ n) {A : ℕ → CliffordPolynomial (n + 1)}
    (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k) {R₀ R₂ : ℝ} (h0 : 0 ≤ R₀)
    (h02 : R₀ < R₂)
    (hin : ∀ ρ ∈ Ioo R₀ R₂, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ,
        ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k)) y‖ ≤ C k) :
    CliffordContDiffOn 2 (fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2
        (cliffordPolynomialRealize (n + 1) (A k)) ((𝔢).symm x))) ((𝔢).symm ⁻¹' ball 0 R₂) ∧
      EqOn (smoothDirac fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2
        (cliffordPolynomialRealize (n + 1) (A k)) ((𝔢).symm x))) 0 ((𝔢).symm ⁻¹' ball 0 R₂) := by
  have hf₁L2 : cliffordCoordinatesL2 (fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2
      (cliffordPolynomialRealize (n + 1) (A k)) ((𝔢).symm x))) = fun x => ∑' k,
        cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k)) x := by
    funext x
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  refine (monogenic_and_taylor_of_tendstoLocallyUniformlyOn (by omega : 2 ≤ n + 1) hA
    (h0.trans_lt h02) ?_).1
  rw [hf₁L2]
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  have hxR : ‖x‖ < R₂ := by simpa using hx
  have hm : max ‖x‖ R₀ < R₂ := max_lt hxR h02
  obtain ⟨C, hCs, hCb⟩ := hin ((max ‖x‖ R₀ + R₂) / 2)
    ⟨by linarith [le_max_right ‖x‖ R₀], by linarith⟩
  refine ⟨closedBall 0 ((max ‖x‖ R₀ + R₂) / 2), mem_nhdsWithin_of_mem_nhds
    (mem_of_superset (isOpen_ball.mem_nhds (by
      rw [mem_ball, dist_zero_right]; linarith [le_max_left ‖x‖ R₀])) ball_subset_closedBall),
    tendstoUniformlyOn_tsum_nat hCs fun k y hy => hCb k y hy⟩

/-- **The outer Laurent series is monogenic outside the ball** [BDS82, 13.12, p. 107]: if the
terms `Gₖ` are monogenic in `|y| > R₁` and bounded on `|y| ≥ ρ` by `(ρ/|y|)ⁿ Cₖ`, `C` summable,
for every `R₁ < ρ < R₂`, then `∑ₖ Gₖ` converges locally uniformly in `|y| > R₁` to a monogenic
function (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`). -/
theorem monogenic_tsum_of_norm_le_outer (hn : 2 ≤ n)
    {G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (h12 : R₁ < R₂)
    (hGm : ∀ k, CliffordContDiffOn 2 (G k) {y | R₁ < euclideanNorm y} ∧
      EqOn (smoothDirac (G k)) 0 {y | R₁ < euclideanNorm y})
    (hout : ∀ ρ ∈ Ioo R₁ R₂, ∃ C : ℕ → ℝ, Summable C ∧ (∀ k, 0 ≤ C k) ∧ ∀ k,
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ρ ≤ ‖y‖ →
        ‖cliffordCoordinatesL2 (G k) y‖ ≤ (ρ / ‖y‖) ^ n * C k) :
    CliffordContDiffOn 2 (fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2 (G k) ((𝔢).symm x)))
        {y | R₁ < euclideanNorm y} ∧
      EqOn (smoothDirac fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2 (G k) ((𝔢).symm x))) 0
        {y | R₁ < euclideanNorm y} := by
  have hf₂L2 : cliffordCoordinatesL2 (fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2 (G k)
      ((𝔢).symm x))) = fun x => ∑' k, cliffordCoordinatesL2 (G k) x := by
    funext x
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  have hpart : ∀ N, cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, G k x) =
      fun y => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (G k) y := fun N => by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  refine (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum (by omega : 2 ≤ n + 1)
    (isOpen_lt continuous_const continuous_euclideanNorm) hGm ?_).1
  simp_rw [hpart]
  rw [hf₂L2]
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun y hy => ?_
  have hyR : R₁ < ‖y‖ := by
    simpa [euclideanNorm_euclideanSpaceEquiv] using hy
  have hm : R₁ < min ‖y‖ R₂ := lt_min hyR h12
  obtain ⟨C, hCs, hC0, hCb⟩ := hout ((R₁ + min ‖y‖ R₂) / 2)
    ⟨by linarith, by linarith [min_le_right ‖y‖ R₂]⟩
  refine ⟨{z | (R₁ + min ‖y‖ R₂) / 2 < ‖z‖}, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const continuous_norm).mem_nhds (by
      show _ < ‖y‖; linarith [min_le_left ‖y‖ R₂])),
    tendstoUniformlyOn_tsum_nat hCs fun k z hz => ?_⟩
  have hz' : (R₁ + min ‖y‖ R₂) / 2 ≤ ‖z‖ := le_of_lt hz
  refine (hCb k z hz').trans ?_
  have hq : ((R₁ + min ‖y‖ R₂) / 2 / ‖z‖) ^ n ≤ 1 := pow_le_one₀
    (div_nonneg (by linarith) (norm_nonneg _))
    ((div_le_one (lt_of_lt_of_le (by linarith) hz')).2 hz')
  calc ((R₁ + min ‖y‖ R₂) / 2 / ‖z‖) ^ n * C k ≤ 1 * C k :=
        mul_le_mul_of_nonneg_right hq (hC0 k)
    _ = C k := one_mul _

/-- **The Laurent parts of a monogenic function in an annulus, as functions** [BDS82, 12.2.2,
p. 90; 13.12, p. 107], `n + 1 ≥ 3`: for `f` monogenic of class `C¹` in `R₁ < |x| < R₂`,
`f = f₁ + f₂` there, with `f₁ = ∑ₖ Aₖ` monogenic in all of `B(0, R₂)` and `f₂ = ∑ₖ I* Bₖ`
monogenic in all of `|x| > R₁` and vanishing at infinity. -/
theorem exists_laurent_split (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂)) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (CliffordContDiffOn 2 f₁ ((𝔢).symm ⁻¹' ball 0 R₂) ∧
        EqOn (smoothDirac f₁) 0 ((𝔢).symm ⁻¹' ball 0 R₂)) ∧
      (CliffordContDiffOn 2 f₂ {y | R₁ < euclideanNorm y} ∧
        EqOn (smoothDirac f₂) 0 {y | R₁ < euclideanNorm y}) ∧
      Tendsto (cliffordCoordinates f₂) (cocompact _) (𝓝 0) ∧
      EqOn f (fun x => f₁ x + f₂ x) (euclideanAnnulus 0 R₁ R₂) := by
  obtain ⟨A, B, hAB, hC, hsum⟩ := exists_hasSum_laurent_open_annulus hn h1 h12 hf hD
  have hAh : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
  have hBh : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1
  obtain ⟨G, hG⟩ : ∃ G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      G = fun k x => (euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x) := ⟨_, rfl⟩
  obtain ⟨ω₀, -⟩ := exists_eq_norm_smul_unitSphere (by omega : 1 ≤ n + 1)
    (0 : EuclideanSpace ℝ (Fin (n + 1)))
  -- the per-sphere bounds, carried inside and outside by homogeneity
  have hin : ∀ ρ ∈ Ioo R₁ R₂, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ,
        ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k)) y‖ ≤ C k := by
    intro ρ hρ
    obtain ⟨C, hCs, hCb⟩ := hC ρ hρ
    refine ⟨C, hCs, fun k y hy => ?_⟩
    obtain ⟨ω, hω⟩ := exists_norm_realize_le (hAh k) (h1.le.trans hρ.1.le)
      (mem_closedBall_zero_iff.1 hy)
    rw [cliffordCoordinatesL2, cliffordCoordinates_apply]
    exact hω.trans (hCb k ω).1
  have hout : ∀ ρ ∈ Ioo R₁ R₂, ∃ C : ℕ → ℝ, Summable C ∧ (∀ k, 0 ≤ C k) ∧ ∀ k,
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ρ ≤ ‖y‖ →
        ‖cliffordCoordinatesL2 (G k) y‖ ≤ (ρ / ‖y‖) ^ n * C k := by
    intro ρ hρ
    obtain ⟨C, hCs, hCb⟩ := hC ρ hρ
    refine ⟨C, hCs, fun k => (norm_nonneg _).trans (hCb k ω₀).1, fun k y hy => ?_⟩
    obtain ⟨ω, hω⟩ := exists_norm_outerTerm_le (hBh k) (h1.trans hρ.1) hy
    rw [cliffordCoordinatesL2, cliffordCoordinates_apply, hG]
    exact hω.trans (mul_le_mul_of_nonneg_left (hCb k ω).2
      (pow_nonneg (div_nonneg (h1.trans hρ.1).le (norm_nonneg _)) _))
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f₁ = fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2
        (cliffordPolynomialRealize (n + 1) (A k)) ((𝔢).symm x)) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f₂ = fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2 (G k) ((𝔢).symm x)) := ⟨_, rfl⟩
  have hmono₁ := hf₁ ▸ monogenic_tsum_realize_of_norm_le hn (fun k => (hAB k).1) h1.le h12 hin
  have hmono₂ := hf₂ ▸ monogenic_tsum_of_norm_le_outer hn h1 h12
    (fun k => by subst hG; exact outerTerm_monogenic (hAB k).2 h1.le) hout
  refine ⟨f₁, f₂, hmono₁, hmono₂, ?_, fun x hx => ?_⟩
  · -- the outer part vanishes at infinity
    obtain ⟨C, hCs, hC0, hCb⟩ := hout ((R₁ + R₂) / 2) ⟨by linarith, by linarith⟩
    have hEn : Tendsto (fun u : EuclideanPoint (n + 1) => euclideanNorm u) (cocompact _) atTop := by
      refine tendsto_atTop_mono (fun u => ?_) tendsto_norm_cocompact_atTop
      rw [euclideanNorm, ← Real.sqrt_sq (norm_nonneg u)]
      exact Real.sqrt_le_sqrt (sq_norm_le_euclideanNormSq u)
    have hbound : ∀ᶠ x in cocompact (EuclideanPoint (n + 1)), ‖cliffordCoordinates f₂ x‖ ≤
        ((R₁ + R₂) / 2 / euclideanNorm x) ^ n * ∑' k, C k := by
      filter_upwards [hEn.eventually_ge_atTop ((R₁ + R₂) / 2)] with x hx
      have hx' : (R₁ + R₂) / 2 ≤ ‖(𝔢).symm x‖ := by
        rwa [← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply]
      have hb := fun k => hCb k ((𝔢).symm x) hx'
      have hsn : Summable fun k => ‖cliffordCoordinatesL2 (G k) ((𝔢).symm x)‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hCs.mul_left _)
      have hval : cliffordCoordinates f₂ x = ∑' k, cliffordCoordinatesL2 (G k) ((𝔢).symm x) := by
        rw [hf₂, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
      rw [hval, ← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun k => ?_) (hCs.mul_left _))
      rw [← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply] at hb
      exact hb k
    have hlim : Tendsto (fun x : EuclideanPoint (n + 1) =>
        ((R₁ + R₂) / 2 / euclideanNorm x) ^ n * ∑' k, C k) (cocompact _) (𝓝 0) := by
      have h0 := ((tendsto_const_nhds (x := (R₁ + R₂) / 2)).div_atTop hEn).pow n
      rw [zero_pow (by omega)] at h0
      simpa using h0.mul_const (∑' k, C k)
    exact squeeze_zero_norm' hbound hlim
  · -- on the annulus the two parts add up to `f`
    obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
    apply (𝔈).injective
    rw [map_add, hf₁, hf₂]
    simp only [LinearEquiv.apply_symm_apply]
    have e₁ : (fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k))
        ((𝔢).symm x)) = fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x) := by
      funext k
      rw [cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply]
    have e₂ : (fun k => cliffordCoordinatesL2 (G k) ((𝔢).symm x)) = fun k =>
        𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x)) := by
      funext k
      rw [cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply,
        hG]
    rw [e₁, e₂, ha.tsum_eq, hb.tsum_eq, hab, cliffordCoordinates_apply]

/-- **The adjoint of a monogenic function in an annulus** [BDS82, 13.12, Definition and the remark
after it, pp. 107–108], `n + 1 ≥ 3`: for `f` monogenic of class `C¹` in `R₁ < |x| < R₂`, split
`f = f₁ + f₂` into its Laurent parts (`exists_laurent_split`); the weighted sum
`∑ₖ (n − 1)/(n + 2k − 1) s(Pₖ f₁) + ∑ₖ (n − 1)/(n + 2k − 1) s(I* Bₖ)`, `s = (I* ·)‾`, a variant of
the source's `f̃` (which is `(I* f)‾`), converges on the inverted annulus `1/R₂ < |u| < 1/R₁` to a
right monogenic function (`exists_hasSum_adjoint`). -/
theorem exists_hasSum_adjoint_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂)) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      EqOn f (fun x => f₁ x + f₂ x) (euclideanAnnulus 0 R₁ R₂) ∧
      ∃ P B : ℕ → CliffordPolynomial (n + 1), (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
        B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
        (∀ k, cliffordPolynomialRealize (n + 1) (P k) =
          ((((n + 1 : ℕ) : ℝ) - 2) / ((n + 1 : ℕ) + 2 * k - 2) * ((k.factorial : ℝ))⁻¹) •
            cliffordTaylorTerm f₁ 0 k) ∧
        (∀ y, R₁ < euclideanNorm y → HasSum (fun k => 𝔈
          (smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) y))
          (cliffordCoordinates f₂ y)) ∧
        ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          SmoothRightMonogenicOnNhd F {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} ∧
          ∀ u : EuclideanPoint (n + 1), R₂⁻¹ < euclideanNorm u → euclideanNorm u < R₁⁻¹ →
            HasSum (fun k : ℕ => 𝔈
              (sphericalTransform (cliffordPolynomialRealize (n + 1) (P k)) u +
                ((((n + 1 : ℕ) : ℝ) - 2) / ((n + 1 : ℕ) + 2 * k - 2)) •
                  sphericalTransform (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))) u))
              (𝔈 (F u)) := by
  obtain ⟨f₁, f₂, ⟨hc₁, hd₁⟩, ⟨hc₂, hd₂⟩, hlim, heq⟩ := exists_laurent_split hn h1 h12 hf hD
  refine ⟨f₁, f₂, heq, exists_hasSum_adjoint (by omega) (isOpen_ball.preimage (𝔢).symm.continuous)
    hc₁ hd₁ h1 (h1.trans h12) (fun y hy => ?_) hc₂ hd₂ hlim⟩
  simpa using hy

end CliffordAnalysis
