/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBorelConverse

/-!
# The Fourier–Borel transform on an annulus

[BDS82, 32.18–32.19, pp. 279–282], `n + 1 ≥ 3`, at the level of functions, in the case `R₁ > R₂`:
`T ∈ M_(r)(R₁, R₂)` is left monogenic in the annulus `R₂ < |u| < R₁` [BDS82, 32.2, p. 265], and the
source's `σ(T) = σ₊(T) + σ₋(T)` of 32.14 [BDS82, p. 276] is `−σ(T)(y) = ∫_{|u|=ρ} H(u, y) dσ_u T(u)
− ∫_{|u|=ρ} H(y, u) dσ_u T(u)`, `R₂ < ρ < R₁`, i.e. `−fourierBorel ρ ρ T` with `fourierBorel` of
`Transform/FourierBorelGrowth.lean`. We prove:

* **Theorem 32.18 (i), "if", case `R₁ > R₂`**
  (`exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus`): if `f` has the Laurent expansion
  `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}` and for every `η > 0`
  `‖Aₖ|_S‖ ≤ K (1+η)ᵏ/(k! R₁ᵏ)`, `‖(x Bₖ)|_S‖ ≤ K ((1+η) R₂)ᵏ/k!`, then `f = −fourierBorel ρ ρ T`
  for every `R₂ < ρ < R₁`, with `T` left monogenic in the annulus with Laurent series
  `T = −∑ (k!/σ(Sⁿ)) Aₖ + ∑ (k!/σ(Sⁿ)) x Bₖ(x)/|x|^{n+1+2k}` there;
* **Theorem 32.18 (i), "only if", case `R₁ > R₂`**
  (`exists_laurent_coeff_le_neg_fourierBorel_annulus`): for `T` left monogenic in the annulus,
  `−fourierBorel ρ ρ T` has such a Laurent expansion;
* **Theorem 32.19 (i), case `R₁ > R₂`** (`exists_neg_fourierBorel_eq_of_exp_type_annulus`,
  `exp_type_iff_exists_neg_fourierBorel_eq_annulus`): a left monogenic `f` on `ℝ^{n+1} ∖ {0}`
  satisfies `|f(x)| ≤ C_ε exp((1 + ε)(|x|/R₁ + R₂/|x|))` for every `ε > 0` if and only if
  `f = −fourierBorel ρ ρ T` for some `T` left monogenic in the annulus and `R₂ < ρ < R₁`;
* **Theorems 32.18 (ii), "if", and 32.19 (ii), case `R₁ ≥ R₂`**
  (`exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus_lt`,
  `exp_type_lt_iff_exists_neg_fourierBorel_eq_annulus`): the strict versions, with
  `T ∈ M̄_(r)(R₁, R₂) = lim ind M_(r)(R₁ + κ, R₂ − κ)` [BDS82, 32.15, p. 277] a function left
  monogenic in some annulus `R₂ − κ < |u| < R₁ + κ`, and `\overline{Exp}_(r)(R₁, R₂)` the bound
  `|f(x)| ≤ C exp((1 − δ)(|x|/R₁ + R₂/|x|))` for some `0 < δ < 1` [BDS82, 32.12.2, p. 274].

## The argument

The source: "the cases `T ∈ M_(r)(R₁, R₂)` with `R₁ > R₂` and `T ∈ M̄_(r)(R₁, R₂)` are treated along
the same lines" [BDS82, p. 280]. Here the case `R₁ ≤ R₂` of `Transform/FourierBorelConverse.lean` is
applied twice, to the coefficient pairs `(Aₖ, 0)` with radii `R₁, R₁` and `(0, Bₖ)` with radii
`R₂, R₂`: this gives `T₁` monogenic in `|u| < R₁` with Taylor series `∑ (k!/σ(Sⁿ)) Aₖ` and `T₂`
monogenic in `|u| > R₂`, `T₂ → 0` at infinity, with Laurent series
`−∑ (k!/σ(Sⁿ)) x Bₖ(x)/|x|^{n+1+2k}`, and `T = −(T₁ + T₂)`. The transform is linear in `T`
(`fourierBorel_smul_add`); on the sphere `|u| = ρ` the term `∫ H(u, y) dσ_u T₁(u)` vanishes by
Cauchy's theorem (`fourierBorelPlus_eq_zero_of_ball`) and `∫ H(y, u) dσ_u T₂(u)` by the decay of
`T₂` (`fourierBorelMinus_eq_zero_of_exterior`), and the remaining terms are computed term by term
(`hasSum_fourierBorelMinus`, `hasSum_fourierBorelPlus`). The converse directions are Theorem 32.17
(`fourierBorel_exp_type`, `fourierBorel_exp_type_lt`) with `ρ₁ = ρ₂ = ρ`, and 32.11.3, 32.12.3
(`exists_laurent_coeff_le_of_exp_type`, `exists_laurent_coeff_le_of_exp_type_lt`). The strict
"if" is (i) for the radii `R₁/(1 − δ) > R₁` and `(1 − δ) R₂ < R₂`.

## Deviations

As in `Transform/FourierBorelConverse.lean`: the library's kernel `x/|x|^{n+1}` is the negative of
the source's `x̄/|x|^{m+1}` [BDS82, 15.8.1, p. 132], so the coefficients of `T` are `−k!/σ(Sⁿ)` and
`k!/σ(Sⁿ)` times those of `f` (the signs opposite to the case `R₁ ≤ R₂`, from the source's sign of
`σ₊` and `σ₋` in 32.14); the modules, their sequence spaces and topologies are not formed,
membership is spelled out, and the equalities of 32.19 are ones of sets of functions, not
topological isomorphisms. `M̄_(r)(R₁, R₂)` is not formed as an inductive limit: a germ is
represented by a function on one annulus `R₂ − κ < |u| < R₁ + κ`. The `L²` norms on the unit sphere
stand for the source's sup norms, as in `FunctionTheory/PuncturedLaurentGrowth.lean`. The "only if"
of 32.18 (i) goes through the growth of 32.17, as in `Transform/FourierBorelGrowth.lean`, not
through the source's term-by-term computation. Values are in coordinates, as for `ballFluxMul`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Real
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## Linearity of the transform -/

/-- The flux is linear in `f`: `∫ g dσ r (f₁ + f₂) = r (∫ g dσ f₁ + ∫ g dσ f₂)`, for data
continuous on the sphere. -/
theorem ballFluxMul_smul_add_right {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    {g f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContinuousOn (cliffordCoordinates g) {y | euclideanNorm (y - c) = R})
    (hf₁ : ContinuousOn (cliffordCoordinates f₁) {y | euclideanNorm (y - c) = R})
    (hf₂ : ContinuousOn (cliffordCoordinates f₂) {y | euclideanNorm (y - c) = R}) (r : ℝ) :
    ballFluxMul c R g (fun y => r • (f₁ y + f₂ y)) =
      r • (ballFluxMul c R g f₁ + ballFluxMul c R g f₂) := by
  unfold ballFluxMul
  rw [← integral_add (integrable_sphereMeasure_of_continuous
      (continuous_ballFluxMul_integrand hR hg hf₁))
    (integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR hg hf₂)),
    ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, mul_smul_comm, mul_add, map_smul, map_add, smul_add,
    smul_comm r]

/-- `u ↦ H(u, y)` is continuous, `y ≠ 0`. -/
theorem continuousOn_laurentExpKernelFun_left (hn : 2 ≤ n) {y : EuclideanPoint (n + 1)}
    (hy : y ≠ 0) (s : Set (EuclideanPoint (n + 1))) :
    ContinuousOn (cliffordCoordinates fun u => laurentExpKernelFun (n + 1) ((𝔢).symm u) y) s := by
  rw [laurentExpKernelFun_symm_eq_laurentSeries hy]
  have hy' : (𝔢).symm y ≠ 0 := fun h0 => hy ((𝔢).symm.map_eq_zero_iff.1 h0)
  exact (laurentSeries_inv_factorial_monogenic (by omega) hy').1.continuousOn.mono
    (subset_univ _)

/-- `u ↦ H(y, u)` is continuous on `ℝ^{n+1} ∖ {0}`. -/
theorem continuousOn_laurentExpKernelFun_right (hn : 2 ≤ n) (y : EuclideanPoint (n + 1)) :
    ContinuousOn (cliffordCoordinates (laurentExpKernelFun (n + 1) ((𝔢).symm y))) {0}ᶜ := by
  have hR := (laurentExpKernelFun_smoothMonogenic (n := n + 1) (by omega) ((𝔢).symm y)).2
  have hs : CliffordSmoothOn (laurentExpKernelFun (n + 1) ((𝔢).symm y)) {0}ᶜ :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt isOpen_compl_singleton).2 fun x hx =>
      (hR x hx).1
  exact (hs.cliffordContDiffOn 1).continuousOn

/-- **`σ` is linear** [BDS82, 32.14, p. 276]: `σ(r (T₁ + T₂)) = r (σ(T₁) + σ(T₂))` on one sphere
`|u| = ρ`, for `T₁`, `T₂` continuous there, `y ≠ 0`. -/
theorem fourierBorel_smul_add (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T₁ T₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (h₁ : ContinuousOn (cliffordCoordinates T₁) {u | euclideanNorm u = ρ})
    (h₂ : ContinuousOn (cliffordCoordinates T₂) {u | euclideanNorm u = ρ}) (r : ℝ)
    {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    fourierBorel ρ ρ (fun u => r • (T₁ u + T₂ u)) y =
      r • (fourierBorel ρ ρ T₁ y + fourierBorel ρ ρ T₂ y) := by
  have hS : {u : EuclideanPoint (n + 1) | euclideanNorm (u - 0) = ρ} =
      {u | euclideanNorm u = ρ} := by simp
  have hS0 : {u : EuclideanPoint (n + 1) | euclideanNorm (u - 0) = ρ} ⊆ {0}ᶜ := fun u hu => by
    have hu' : euclideanNorm (u - 0) = ρ := hu
    rw [sub_zero] at hu'
    exact ne_zero_of_euclideanNorm_pos (hu' ▸ hρ)
  unfold fourierBorel fourierBorelPlus fourierBorelMinus
  rw [ballFluxMul_smul_add_right hρ.le (continuousOn_laurentExpKernelFun_left hn hy _)
      (hS ▸ h₁) (hS ▸ h₂),
    ballFluxMul_smul_add_right hρ.le ((continuousOn_laurentExpKernelFun_right hn y).mono hS0)
      (hS ▸ h₁) (hS ▸ h₂)]
  simp only [smul_add, smul_sub]
  abel

/-! ## Theorem 32.18 (i), case `R₁ > R₂` -/

/-- **Theorem 32.18 (i), "if", case `R₁ > R₂`** [BDS82, 32.18, pp. 279–280], `n + 1 ≥ 3`: let `f`
have the Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}` with, for every
`η > 0`, `‖Aₖ|_S‖ ≤ K (1+η)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1+η) R₂)ᵏ/k!`, `0 < R₂ < R₁`. Then
`f = σ(T)` for a `T ∈ M_(r)(R₁, R₂)`: `T` is left monogenic in the annulus `R₂ < |u| < R₁` with
Laurent series `T = −∑ (k!/σ(Sⁿ)) Aₖ + ∑ (k!/σ(Sⁿ)) x Bₖ(x)/|x|^{n+1+2k}` there, and
`σ(T)(y) = −fourierBorel ρ ρ T y = f(y)` for all `R₂ < ρ < R₁`, `y ≠ 0`. -/
theorem exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hsum : ∀ x, 0 < euclideanNorm x → ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates f x)
    {R₁ R₂ : ℝ} (hR₂ : 0 < R₂) (hR₂₁ : R₂ < R₁)
    (hc : ∀ η > 0, ∃ K, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 + η) ^ k / (k ! * R₁ ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 + η) * R₂) ^ k / k !) :
    ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd T {u | R₂ < euclideanNorm u ∧ euclideanNorm u < R₁} ∧
      (∀ x, R₂ < euclideanNorm x → euclideanNorm x < R₁ → ∃ a b,
        HasSum (fun k => (-((k ! : ℝ) / (sphereMeasure (n + 1)).real univ)) •
          𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => ((k ! : ℝ) / (sphereMeasure (n + 1)).real univ) •
          𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
            (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates T x) ∧
      ∀ ρ, R₂ < ρ → ρ < R₁ → ∀ y, 0 < euclideanNorm y →
        -fourierBorel ρ ρ T y = cliffordCoordinates f y := by
  have hR₁ : 0 < R₁ := hR₂.trans hR₂₁
  obtain ⟨area, hareadef⟩ : ∃ s, s = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have harea : 0 < area := hareadef ▸ sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [← hareadef]
  have hzero : ∀ (k : ℕ) (x : EuclideanPoint (n + 1)), 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
      (ι x * cliffordPolynomialRealize (n + 1) ((0 : ℕ → CliffordPolynomial (n + 1)) k) x)) = 0 :=
    fun k x => by simp
  -- the inner part `T₁`
  have hsum₁ : ∀ x, 0 < euclideanNorm x → ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) ((0 : ℕ → CliffordPolynomial (n + 1)) k) x))) b ∧
      a + b = cliffordCoordinates
        (fun x => (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x))) x := by
    intro x hx
    obtain ⟨a, b, ha, -, -⟩ := hsum x hx
    refine ⟨a, 0, ha, by simpa only [hzero] using hasSum_zero, ?_⟩
    rw [add_zero, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply, ha.tsum_eq]
  obtain ⟨T₁, hm₁, -, -, hTA, -, -⟩ := exists_fourierBorel_eq_of_laurent_coeff_le hn
    (fun k => ⟨(hAB k).1, Submodule.zero_mem _⟩) hsum₁ hR₁ le_rfl fun η hη => by
      obtain ⟨K, hK⟩ := hc η hη
      refine ⟨max K 0, fun k => ⟨(hK k).1.trans ?_, ?_⟩⟩
      · gcongr
        exact le_max_left _ _
      · simp only [polynomialPosition, map_zero, norm_zero]
        positivity
  -- the outer part `T₂`
  have hsum₂ : ∀ x, 0 < euclideanNorm x → ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1)
        ((0 : ℕ → CliffordPolynomial (n + 1)) k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates (fun x => (𝔈).symm
        (∑' k, 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x)))) x := by
    intro x hx
    obtain ⟨a, b, -, hb, -⟩ := hsum x hx
    refine ⟨0, b, by simp [hasSum_zero], hb, ?_⟩
    rw [zero_add, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply, hb.tsum_eq]
  obtain ⟨T₂, -, hm₂, hlim₂, -, hTB, -⟩ := exists_fourierBorel_eq_of_laurent_coeff_le hn
    (fun k => ⟨Submodule.zero_mem _, (hAB k).2⟩) hsum₂ hR₂ le_rfl fun η hη => by
      obtain ⟨K, hK⟩ := hc η hη
      refine ⟨max K 0, fun k => ⟨?_, (hK k).2.trans ?_⟩⟩
      · simp only [map_zero, norm_zero]
        positivity
      · gcongr
        exact le_max_left _ _
  rw [← hareadef] at hTA hTB
  have hU₁ : IsOpen {u : EuclideanPoint (n + 1) | euclideanNorm u < R₁} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  have hU₂ : IsOpen {u : EuclideanPoint (n + 1) | R₂ < euclideanNorm u} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hT₁c := (smoothMonogenicOnNhd_iff_of_isOpen hU₁).1 hm₁
  have hT₂c := (smoothMonogenicOnNhd_iff_of_isOpen hU₂).1 hm₂
  refine ⟨fun u => (-1 : ℝ) • (T₁ u + T₂ u),
    fun x hx => ((hm₁ x hx.2).add (hm₂ x hx.1)).real_smul _, fun x hx1 hx2 =>
      ⟨-cliffordCoordinates T₁ x, -cliffordCoordinates T₂ x, ?_, ?_, ?_⟩, ?_⟩
  · exact (hTA x hx2).neg.congr_fun fun k => by rw [neg_smul]
  · exact (hTB x hx1).neg.congr_fun fun k => by rw [neg_smul, neg_neg]
  · simp only [cliffordCoordinates_apply, map_add, neg_one_smul, neg_add, map_neg]
  -- `σ(T) = f`
  intro ρ h1 h2 y hy
  have hρ : 0 < ρ := hR₂.trans h1
  have hy0 := ne_zero_of_euclideanNorm_pos hy
  have hc₁ : ContinuousOn (cliffordCoordinates T₁) {u | euclideanNorm u = ρ} :=
    (hT₁c.1.cliffordContDiffOn 1).continuousOn.mono fun u (hu : euclideanNorm u = ρ) =>
      show euclideanNorm u < R₁ from hu ▸ h2
  have hc₂ : ContinuousOn (cliffordCoordinates T₂) {u | euclideanNorm u = ρ} :=
    (hT₂c.1.cliffordContDiffOn 1).continuousOn.mono fun u (hu : euclideanNorm u = ρ) =>
      show R₂ < euclideanNorm u from hu ▸ h1
  rw [fourierBorel_smul_add hn hρ hc₁ hc₂ _ hy0]
  have hP₁ : fourierBorelPlus ρ T₁ y = 0 := fourierBorelPlus_eq_zero_of_ball hn hρ hU₁
    (fun u (hu : euclideanNorm (u - 0) ≤ ρ) => show euclideanNorm u < R₁ by
      rw [sub_zero] at hu; exact hu.trans_lt h2)
    (hT₁c.1.cliffordContDiffOn 1) hT₁c.2 hy0
  have hM₂ : fourierBorelMinus ρ T₂ y = 0 := fourierBorelMinus_eq_zero_of_exterior hn hR₂.le h1
    (hT₂c.1.cliffordContDiffOn 1) hT₂c.2 hlim₂ y
  -- the two remaining terms, term by term
  have hcoef : ∀ k : ℕ, area / (k ! : ℝ) * ((k ! : ℝ) / area) = 1 := fun k => by
    have : (0 : ℝ) < k ! := by positivity
    field_simp
  have hM₁ := hasSum_fourierBorelMinus hn hρ hU₁
    (fun u (hu : euclideanNorm (u - 0) ≤ ρ) => show euclideanNorm u < R₁ by
      rw [sub_zero] at hu; exact hu.trans_lt h2)
    (hT₁c.1.cliffordContDiffOn 1) hT₁c.2
    (A := fun k => ((k ! : ℝ) / area) • A k) (fun k => Submodule.smul_mem _ _ (hAB k).1)
    (fun y hy => by
      simpa only [map_smul, Pi.smul_apply] using hTA y (hy.trans h2)) y
  have hP₂ := hasSum_fourierBorelPlus hn hρ hU₂
    (fun u (hu : ρ ≤ euclideanNorm (u - 0)) => show R₂ < euclideanNorm u by
      rw [sub_zero] at hu; exact h1.trans_le hu)
    (hT₂c.1.cliffordContDiffOn 1) hT₂c.2 hlim₂
    (B := fun k => (-((k ! : ℝ) / area)) • B k) (fun k => Submodule.smul_mem _ _ (hAB k).2)
    (fun x hx => by
      simpa only [map_smul, Pi.smul_apply, mul_smul_comm, smul_comm (euclideanNorm x ^ _)⁻¹]
        using hTB x (h1.trans hx)) hy0
  rw [← hareadef] at hM₁ hP₂
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hsum y hy
  have hα' : fourierBorelMinus ρ T₁ y = -α := by
    refine hM₁.unique ?_
    convert hα.neg using 2 with k
    simp only [map_smul, Pi.smul_apply, smul_smul, neg_mul, neg_smul, hcoef, one_smul]
  have hβ' : fourierBorelPlus ρ T₂ y = β := by
    refine hP₂.unique ?_
    convert hβ using 2 with k
    simp only [map_smul, Pi.smul_apply, mul_smul_comm, smul_smul, neg_mul, mul_neg, neg_neg,
      smul_comm (euclideanNorm y ^ _)⁻¹]
    rw [← mul_assoc, hcoef, one_mul]
  simp only [fourierBorel, hP₁, hM₂, hα', hβ', ← hαβ]
  module

/-- **Theorem 32.18 (i), "only if", case `R₁ > R₂`** [BDS82, 32.18, pp. 279–280], `n + 1 ≥ 3`: for
`T` left monogenic in the annulus `R₂ < |u| < R₁` (`T ∈ M_(r)(R₁, R₂)`) and `R₂ < ρ < R₁`,
`σ(T) = −fourierBorel ρ ρ T` has a Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on
`ℝ^{n+1} ∖ {0}` with `‖Aₖ|_S‖ ≤ K (1 + η)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1 + η) R₂)ᵏ/k!` for
every `η > 0`: `exists_laurent_coeff_le_fourierBorel` with `ρ₁ = ρ₂ = ρ`, the signs changed. -/
theorem exists_laurent_coeff_le_neg_fourierBorel_annulus (hn : 2 ≤ n) {R₁ R₂ ρ : ℝ}
    (hR₂ : 0 < R₂) (h1 : R₂ < ρ) (h2 : ρ < R₁)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : SmoothMonogenicOnNhd T {u | R₂ < euclideanNorm u ∧ euclideanNorm u < R₁}) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ x, 0 < euclideanNorm x → ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = -fourierBorel ρ ρ T x) ∧
      ∀ η > 0, ∃ K, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 + η) ^ k / (k ! * R₁ ^ k) ∧
        ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 + η) * R₂) ^ k / k ! := by
  have hU : IsOpen {u : EuclideanPoint (n + 1) | R₂ < euclideanNorm u ∧ euclideanNorm u < R₁} :=
    (isOpen_lt continuous_const continuous_euclideanNorm).inter
      (isOpen_lt continuous_euclideanNorm continuous_const)
  have hTc := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hT
  obtain ⟨A, B, hAB, hsum, hbd⟩ := exists_laurent_coeff_le_fourierBorel hn hR₂ (hR₂.trans h1) h2
    h1 hU hU (fun u hu => ⟨h1.trans_le hu.1, hu.2⟩) (fun u hu => ⟨hu.1, hu.2.trans_lt h2⟩)
    (hTc.1.cliffordContDiffOn 1) hTc.2 (hTc.1.cliffordContDiffOn 1) hTc.2
  refine ⟨fun k => -A k, fun k => -B k, fun k => ⟨neg_mem (hAB k).1, neg_mem (hAB k).2⟩,
    fun x hx => ?_, fun η hη => ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
    refine ⟨-a, -b, ?_, ?_, by rw [← hab, neg_add]⟩
    · simpa only [map_neg, Pi.neg_apply] using ha.neg
    · simpa only [map_neg, Pi.neg_apply, mul_neg, smul_neg] using hb.neg
  · obtain ⟨K, hK⟩ := hbd η hη
    exact ⟨K, fun k => by
      simpa only [polynomialPosition, map_neg, norm_neg] using hK k⟩

/-! ## Theorem 32.19 (i), case `R₁ > R₂` -/

/-- **`Exp_(r)(R₁, R₂) ⊂ σ(M_(r)(R₁, R₂))`, case `R₁ > R₂`** [BDS82, 32.19, proof, pp. 281–282],
`n + 1 ≥ 3`: for `f` left monogenic of class `C¹` on `ℝ^{n+1} ∖ {0}` with, for every `ε > 0`,
`|f(x)| ≤ C_ε exp((1 + ε)(|x|/R₁ + R₂/|x|))`, `0 < R₂ < R₁`, there is `T` left monogenic in the
annulus `R₂ < |u| < R₁` with `σ(T) = −fourierBorel ρ ρ T = f` for all `R₂ < ρ < R₁`: the
coefficient bounds of 32.11.3 (`exists_laurent_coeff_le_of_exp_type`) and the "if" half of
32.18 (i) (`exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus`). -/
theorem exists_neg_fourierBorel_eq_of_exp_type_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x})
    {R₁ R₂ : ℝ} (hR₂ : 0 < R₂) (hR₂₁ : R₂ < R₁)
    (hg : ∀ ε > 0, ∃ C, ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤
        C * exp ((1 + ε) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x))) :
    ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd T {u | R₂ < euclideanNorm u ∧ euclideanNorm u < R₁} ∧
      ∀ ρ, R₂ < ρ → ρ < R₁ → ∀ y, 0 < euclideanNorm y →
        -fourierBorel ρ ρ T y = cliffordCoordinates f y := by
  obtain ⟨A, B, hAB, hbd, hsum⟩ := exists_hasSum_laurent_punctured hn hf hD
  obtain ⟨T, h1, -, h3⟩ := exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus hn hAB hsum hR₂
    hR₂₁ fun η hη => exists_laurent_coeff_le_of_exp_type hn hf hD hAB hbd hsum
      (hR₂.trans hR₂₁) hR₂ hg hη
  exact ⟨T, h1, h3⟩

/-- **Theorem 32.19 (i), case `R₁ > R₂`**: `σ(M_(r)(R₁, R₂)) = Exp_(r)(R₁, R₂)`
[BDS82, 32.19, pp. 280–282], `n + 1 ≥ 3`, as sets of functions: a left monogenic `f` of class
`C¹` on `ℝ^{n+1} ∖ {0}` satisfies `|f(x)| ≤ C_ε exp((1 + ε)(|x|/R₁ + R₂/|x|))` for every `ε > 0` if
and only if `f = σ(T) = −fourierBorel ρ ρ T` for some `T` left monogenic in the annulus
`R₂ < |u| < R₁` and some `R₂ < ρ < R₁`: Theorem 32.17 (i) (`fourierBorel_exp_type`) and
`exists_neg_fourierBorel_eq_of_exp_type_annulus`. -/
theorem exp_type_iff_exists_neg_fourierBorel_eq_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x})
    {R₁ R₂ : ℝ} (hR₂ : 0 < R₂) (hR₂₁ : R₂ < R₁) :
    (∀ ε > 0, ∃ C, ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤ C * exp ((1 + ε) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x)))
      ↔ ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd T {u | R₂ < euclideanNorm u ∧ euclideanNorm u < R₁} ∧
        ∃ ρ, R₂ < ρ ∧ ρ < R₁ ∧ ∀ y, 0 < euclideanNorm y →
          -fourierBorel ρ ρ T y = cliffordCoordinates f y := by
  constructor
  · intro hg
    obtain ⟨T, h1, h2⟩ := exists_neg_fourierBorel_eq_of_exp_type_annulus hn hf hD hR₂ hR₂₁ hg
    exact ⟨T, h1, (R₁ + R₂) / 2, by linarith, by linarith,
      h2 _ (by linarith) (by linarith)⟩
  · rintro ⟨T, hT, ρ, h1, h2, hσ⟩ ε hε
    have hU : IsOpen {u : EuclideanPoint (n + 1) | R₂ < euclideanNorm u ∧ euclideanNorm u < R₁} :=
      (isOpen_lt continuous_const continuous_euclideanNorm).inter
        (isOpen_lt continuous_euclideanNorm continuous_const)
    have hTc := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hT
    obtain ⟨C, hC⟩ := fourierBorel_exp_type hn hR₂ (hR₂.trans h1) h2 h1 hU hU
      (fun u hu => ⟨h1.trans_le hu.1, hu.2⟩) (fun u hu => ⟨hu.1, hu.2.trans_lt h2⟩)
      (hTc.1.cliffordContDiffOn 1) hTc.2 (hTc.1.cliffordContDiffOn 1) hTc.2 ε hε
    exact ⟨C, fun x hx => hσ x hx ▸ (norm_neg (fourierBorel ρ ρ T x)).symm ▸ hC x hx⟩

/-! ## The strict versions 32.18 (ii) and 32.19 (ii), case `R₁ ≥ R₂` -/

/-- **Theorem 32.18 (ii), "if", case `R₁ ≥ R₂`** [BDS82, 32.18, pp. 279–280], `n + 1 ≥ 3`: let `f`
have the Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}` with, for some
`0 < δ < 1`, `‖Aₖ|_S‖ ≤ K (1 − δ)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1 − δ) R₂)ᵏ/k!`,
`0 < R₂ ≤ R₁`. Then `f = σ(T)` for a `T ∈ M̄_(r)(R₁, R₂)`: there is `0 < κ < R₂` and `T` left
monogenic in the annulus `R₂ − κ < |u| < R₁ + κ` with `−fourierBorel ρ ρ T y = f(y)` for all
`R₂ − κ < ρ < R₁ + κ`, `y ≠ 0`: the "if" half of 32.18 (i) for the radii `R₁/(1 − δ)` and
`(1 − δ) R₂` (`exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus`). -/
theorem exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus_lt (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hsum : ∀ x, 0 < euclideanNorm x → ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates f x)
    {R₁ R₂ : ℝ} (hR₂ : 0 < R₂) (hR₂₁ : R₂ ≤ R₁)
    (hc : ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ K, ∀ k,
      ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 - δ) ^ k / (k ! * R₁ ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 - δ) * R₂) ^ k / k !) :
    ∃ κ, 0 < κ ∧ κ < R₂ ∧ ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd T {u | R₂ - κ < euclideanNorm u ∧ euclideanNorm u < R₁ + κ} ∧
      ∀ ρ, R₂ - κ < ρ → ρ < R₁ + κ → ∀ y, 0 < euclideanNorm y →
        -fourierBorel ρ ρ T y = cliffordCoordinates f y := by
  obtain ⟨δ, hδ0, hδ1, K, hK⟩ := hc
  have hR₁ : 0 < R₁ := hR₂.trans_le hR₂₁
  have hl : 0 < 1 - δ := by linarith
  have hl1 : 1 - δ < 1 := by linarith
  -- the radii `R₁/(1 − δ)` and `(1 − δ) R₂`
  have hR₁' : R₁ < R₁ / (1 - δ) := by rw [lt_div_iff₀ hl]; nlinarith
  have hR₂' : (1 - δ) * R₂ < R₂ := by nlinarith
  have hR₂'0 : 0 < (1 - δ) * R₂ := by positivity
  have hK0 : 0 ≤ K := by
    have h := (hK 0).1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
    exact (norm_nonneg _).trans h
  have hc' : ∀ η > 0, ∃ K', ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤
      K' * (1 + η) ^ k / (k ! * (R₁ / (1 - δ)) ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤
        K' * ((1 + η) * ((1 - δ) * R₂)) ^ k / k ! := by
    intro η hη
    refine ⟨K, fun k => ⟨?_, ?_⟩⟩
    · have hk : (0 : ℝ) < k ! := by positivity
      have he : K * (1 - δ) ^ k / (k ! * R₁ ^ k) = K / (k ! * (R₁ / (1 - δ)) ^ k) := by
        rw [div_pow]
        field_simp
      exact ((hK k).1.trans he.le).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hK0 (one_le_pow₀ (by linarith))) (by positivity))
    · exact (hK k).2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR₂'0.le (le_mul_of_one_le_left hR₂'0.le (by linarith)) k) hK0)
        (by positivity))
  obtain ⟨T, hT, -, hσ⟩ := exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus hn hAB hsum
    hR₂'0 (hR₂'.trans_le (hR₂₁.trans hR₁'.le)) hc'
  refine ⟨min (R₁ / (1 - δ) - R₁) (R₂ - (1 - δ) * R₂), lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith), T, fun x hx => hT x ⟨?_, ?_⟩,
    fun ρ h1 h2 => hσ ρ ?_ ?_⟩
  · linarith [hx.1, min_le_right (R₁ / (1 - δ) - R₁) (R₂ - (1 - δ) * R₂)]
  · linarith [hx.2, min_le_left (R₁ / (1 - δ) - R₁) (R₂ - (1 - δ) * R₂)]
  · linarith [min_le_right (R₁ / (1 - δ) - R₁) (R₂ - (1 - δ) * R₂)]
  · linarith [min_le_left (R₁ / (1 - δ) - R₁) (R₂ - (1 - δ) * R₂)]

/-- **Theorem 32.19 (ii), case `R₁ ≥ R₂`**: `σ(M̄_(r)(R₁, R₂)) = \overline{Exp}_(r)(R₁, R₂)`
[BDS82, 32.19, pp. 280–282], `n + 1 ≥ 3`, as sets of functions: a left monogenic `f` of class `C¹`
on `ℝ^{n+1} ∖ {0}` satisfies `|f(x)| ≤ C exp((1 − δ)(|x|/R₁ + R₂/|x|))` for some `0 < δ < 1`
[BDS82, 32.12.2, p. 274] if and only if `f = σ(T) = −fourierBorel ρ ρ T` for some `0 < κ < R₂`,
`T` left monogenic in the annulus `R₂ − κ < |u| < R₁ + κ` (a germ of `M̄_(r)(R₁, R₂)`) and some
`R₂ − κ < ρ < R₁ + κ`: Theorem 32.17 (ii) (`fourierBorel_exp_type_lt`), and 32.12.3
(`exists_laurent_coeff_le_of_exp_type_lt`) with the "if" half of 32.18 (ii)
(`exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus_lt`), the source's "(ii) follows from
(i) by taking inductive limits". -/
theorem exp_type_lt_iff_exists_neg_fourierBorel_eq_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x})
    {R₁ R₂ : ℝ} (hR₂ : 0 < R₂) (hR₂₁ : R₂ ≤ R₁) :
    (∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ C, ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤ C * exp ((1 - δ) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x)))
      ↔ ∃ κ, 0 < κ ∧ κ < R₂ ∧ ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd T {u | R₂ - κ < euclideanNorm u ∧ euclideanNorm u < R₁ + κ} ∧
        ∃ ρ, R₂ - κ < ρ ∧ ρ < R₁ + κ ∧ ∀ y, 0 < euclideanNorm y →
          -fourierBorel ρ ρ T y = cliffordCoordinates f y := by
  have hR₁ : 0 < R₁ := hR₂.trans_le hR₂₁
  constructor
  · rintro ⟨δ, hδ0, hδ1, C, hC⟩
    obtain ⟨A, B, hAB, hbd, hsum⟩ := exists_hasSum_laurent_punctured hn hf hD
    obtain ⟨κ, hκ, hκR, T, hT, hσ⟩ := exists_neg_fourierBorel_eq_of_laurent_coeff_le_annulus_lt
      hn hAB hsum hR₂ hR₂₁
      (exists_laurent_coeff_le_of_exp_type_lt hn hf hD hAB hbd hsum hR₁ hR₂ hδ0 hδ1 hC)
    exact ⟨κ, hκ, hκR, T, hT, R₂, by linarith, by linarith, hσ R₂ (by linarith) (by linarith)⟩
  · rintro ⟨κ, hκ, hκR, T, hT, ρ, h1, h2, hσ⟩
    have hU : IsOpen
        {u : EuclideanPoint (n + 1) | R₂ - κ < euclideanNorm u ∧ euclideanNorm u < R₁ + κ} :=
      (isOpen_lt continuous_const continuous_euclideanNorm).inter
        (isOpen_lt continuous_euclideanNorm continuous_const)
    have hTc := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hT
    have hρ : 0 < ρ := (sub_pos.2 hκR).trans h1
    obtain ⟨δ, hδ0, hδ1, C, hC⟩ := fourierBorel_exp_type_lt hn hR₁ hκ hκR hρ h2 h1 hU hU
      (fun u hu => ⟨h1.trans_le hu.1, hu.2⟩) (fun u hu => ⟨hu.1, hu.2.trans_lt h2⟩)
      (hTc.1.cliffordContDiffOn 1) hTc.2 (hTc.1.cliffordContDiffOn 1) hTc.2
    exact ⟨δ, hδ0, hδ1, C, fun x hx => hσ x hx ▸ (norm_neg (fourierBorel ρ ρ T x)).symm ▸ hC x hx⟩

end CliffordAnalysis
