/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.RadialMeansPairing
public import Mathlib.Algebra.Order.Chebyshev

/-!
# `ML₂(∂B)` is complete, and `τ_{e₀}(fλ, fλ)_R ≤ |λ|₀² ‖f‖²_R`

[BDS82, 24.16, p. 191] states that for `f ∈ ML₂(∂B_R; A)` and `λ ∈ A`,
`τ_{e₀}(fλ, fλ)_R ≤ |λ|₀² ‖f‖²_R`. [BDS82, 24.17, pp. 192–193] proves that `ML₂(∂B_R; A)` with
the norm `‖f‖_R` is complete: a Cauchy sequence `(f_j)` has a limit `f ∈ ML₂(∂B_R; A)` with
`‖f_j − f‖_R → 0`, which, with [BDS82, 24.3, 24.14], makes it a unitary right Hilbert `A`-module
with reproducing kernel.

Here `R = 1` and the notation is that of `AnalyticFunctional/RadialMeansPairing.lean`: `MemML2Sphere
g` is `g ∈ ML₂(∂B; A)`, `hardyPairing f g` is `(f, g)_R`, and `τ_{e₀} = 2ⁿ [·]₀`, so that `‖g‖²_R =
τ_{e₀}(g, g)_R = 2ⁿ [(g, g)_R]₀` (`tendsto_sphereIntegralSq_hardyPairing_self`). The source's `|a|₀²
= 2ⁿ ∑_A a_A²` [BDS82, 24.16, p. 191] is `2ⁿ [ā a]₀`.

## Main results

* `cliffordScalarCoord_conj_mul_mul_le` — **`|aλ|₀ ≤ |a|₀ |λ|₀`** in the normalization
  `|a|₀² = 2ⁿ [ā a]₀`: `aλ = ∑_T λ_T a e_T`, each `a ↦ a e_T` an isometry of the coordinates.
* `MemML2Sphere.mul_right` — with `f`, also `fλ` lies in `ML₂(∂B; A)`.
* `hardyNormSq_mul_right_le` — **`τ_{e₀}(fλ, fλ)_R ≤ |λ|₀² ‖f‖²_R`** [BDS82, 24.16, p. 191].
* `hardyNorm`, `hardyNorm_eq_of_tendsto` — the norm `‖g‖_R = (2ⁿ [(g, g)_R]₀)^{1/2}`; if the
  traces of `g` converge to `F` in `L²(S^{n−1}; Cl_{0,n})`, then `‖g‖_R = 2^{n/2} ‖F‖`.
* `MemML2Sphere.exists_mem_hardyL2`, `exists_memML2Sphere_of_mem_hardyL2` — **`g ↦ F` identifies
  `ML₂(∂B; A)` with the closed subspace `M²` of `L²(S^{n−1}; Cl_{0,n})`**, up to the factor
  `2^{n/2}` in the norms.
* `MemML2Sphere.exists_tendsto_hardyNorm_of_cauchy` — **completeness** [BDS82, 24.17,
  pp. 192–193]: a sequence in `ML₂(∂B; A)`, Cauchy for `‖·‖_R`, has a limit `g ∈ ML₂(∂B; A)`
  with `‖f_j − g‖_R → 0`.

## Deviations

The source's `ℝ^{m+1}` with values in `A` is `ℝⁿ` with values in `Cl_{0,n}`, `n ≥ 2`, and
monogenic in the ball is read as in `MemML2Sphere`. The source proves completeness through the
uniform bound on compact sets [BDS82, 24.15], the completeness of the monogenic functions for
locally uniform convergence, and the monotonicity of the sphere integrals; here it goes through
the boundary values: the norm `‖·‖_R` is `2^{n/2}` times the `L²` norm of the boundary value
(`hardyPairing_eq_cliffordSphereInnerL2`), the boundary values of a Cauchy sequence converge in
the closed `M²` (`mem_hardyL2_of_tendsto`), and every element of `M²` is the boundary value of a
monogenic function in the ball, [DSS92, II.1.8.2, Theorem 2, p. 197]
(`exists_monogenic_tendsto_of_mem_hardyL2`). The functions of `ML₂(∂B; A)` are not identified
when they agree in the ball, so the completeness is stated for sequences, as in the source's
proof, and not as a `CompleteSpace` instance. The rest of [BDS82, 24.17]: the module axioms and
definiteness are in `AnalyticFunctional/RadialMeansPairing.lean`, the reproducing kernel in
`Hardy/Evaluation.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## `|aλ|₀ ≤ |a|₀ |λ|₀` -/

/-- The Euclidean norm of the coordinates is `[ā a]₀^{1/2}`. -/
theorem norm_cliffordEuclideanCoord_sq (a : EuclideanCliffordAlgebra n) :
    ‖cliffordEuclideanCoord n a‖ ^ 2 = cliffordScalarCoord n (cliffordConj a * a) := by
  rw [← real_inner_self_eq_norm_sq, inner_cliffordEuclideanCoord]

/-- Right multiplication by a monomial preserves the norm of the coordinates. -/
theorem norm_cliffordEuclideanCoord_mul_monomial (a : EuclideanCliffordAlgebra n)
    (T : Finset (Fin n)) :
    ‖cliffordEuclideanCoord n (a * euclideanCliffordMonomial n T)‖ =
      ‖cliffordEuclideanCoord n a‖ := by
  rw [← coe_monomialUnitary T, ← cliffordMulRightIsometry_cliffordEuclideanCoord,
    LinearIsometryEquiv.norm_map]

/-- **`|aλ|₀ ≤ |a|₀ |λ|₀`**, in the normalization `|a|₀² = 2ⁿ [ā a]₀` of [BDS82, 24.16, p. 191]
(the inequality behind the bound stated there):
`[(aλ)‾ (aλ)]₀ ≤ 2ⁿ [λ̄ λ]₀ [ā a]₀`. With `λ = ∑_T λ_T e_T`, the coordinates of `aλ` are
`∑_T λ_T` times those of `a e_T`, which have the norm of those of `a`, and
`(∑_T |λ_T|)² ≤ 2ⁿ ∑_T λ_T²`. -/
theorem cliffordScalarCoord_conj_mul_mul_le (a c : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj (a * c) * (a * c)) ≤
      2 ^ n * cliffordScalarCoord n (cliffordConj c * c) *
        cliffordScalarCoord n (cliffordConj a * a) := by
  classical
  set v := cliffordEuclideanCoord n
  set e := fun T => (euclideanCliffordBasis n).repr c T
  have hc : c = ∑ T, e T • euclideanCliffordMonomial n T := by
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr c]
    simp only [euclideanCliffordBasis_eq_monomial, e]
  have hnorm : ‖v (a * c)‖ ≤ (∑ T, |e T|) * ‖v a‖ := by
    rw [hc, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
    rw [mul_smul_comm, map_smul, norm_smul, Real.norm_eq_abs,
      norm_cliffordEuclideanCoord_mul_monomial]
  have hsum : (∑ T, |e T|) ^ 2 ≤ 2 ^ n * cliffordScalarCoord n (cliffordConj c * c) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun T => |e T|)
    simp only [sq_abs, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h
    rw [cliffordScalarCoord_cliffordConj_mul_self]
    exact_mod_cast h
  rw [← norm_cliffordEuclideanCoord_sq (a * c), ← norm_cliffordEuclideanCoord_sq a]
  calc ‖v (a * c)‖ ^ 2 ≤ ((∑ T, |e T|) * ‖v a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (∑ T, |e T|) ^ 2 * ‖v a‖ ^ 2 := by ring
    _ ≤ 2 ^ n * cliffordScalarCoord n (cliffordConj c * c) * ‖v a‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

/-! ## `τ_{e₀}(fλ, fλ)_R ≤ |λ|₀² ‖f‖²_R` -/

/-- With `f`, also `fλ` lies in `ML₂(∂B; A)` [BDS82, 24.16, p. 191]: right multiplication by a
constant commutes with `D`. -/
theorem MemML2Sphere.mul_right {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : MemML2Sphere f) (c : EuclideanCliffordAlgebra n) :
    MemML2Sphere fun x => f x * c := by
  obtain ⟨Ω, hΩ, hf2, hD, hB, hb⟩ := hf
  refine ⟨Ω, hΩ, ?_, fun x hx => ?_, hB, hb.mul_right c⟩
  · show ContDiffOn ℝ 2 (cliffordCoordinates fun x => LinearMap.mulRight ℝ c (f x)) Ω
    rw [cliffordCoordinates_comp_linearMap]
    exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn hf2
  · have hf1 : CliffordContDiffOn 1 f Ω := ContDiffOn.of_le hf2 (by norm_num)
    rw [Pi.zero_apply, smoothDirac_mul_const_apply (hf1.differentiableAt hΩ hx), hD hx,
      Pi.zero_apply, zero_mul]

open MeasureTheory in
/-- **The printed sphere integrals of [BDS82, 24.16, p. 191] fail**, `n ≥ 1`:
`∫_{∂B_r} |f + gλ|₀² dS = 2ⁿ ∑_A ∫_{∂B_r} (f_A + ∑_{B△C=A} g_B λ_C)² dS` fails for `f = 1` and
`g = λ = e₁`, where `f + gλ = 0` but the `A = ∅` term is `2ⁿ ∫_{∂B_r} 2² dS > 0`: the inner sum
needs the signs of `e_B e_C = ±e_{B△C}`. -/
theorem exists_sphereIntegralSq_add_mul_ne (hn : 0 < n) :
    ∃ (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) (c : EuclideanCliffordAlgebra n),
      ∀ r : ℝ, 0 < r → sphereIntegralSq (fun x => f x + g x * c) r ≠
        2 ^ n * ∑ A, r ^ (n - 1) * ∫ ω, (cliffordCoordinatesL2 f (r • (ω : 𝔼)) A +
          ∑ B, ∑ C ∈ Finset.univ.filter (fun C => symmDiff B C = A),
            cliffordCoordinatesL2 g (r • (ω : 𝔼)) B *
              euclideanCliffordCoordinateEquiv n c C) ^ 2 ∂sphereMeasure n := by
  set e := CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector (⟨0, hn⟩ : Fin n))
  have hsq : e * e = -1 := (standardCliffordFrame n).gen_sq _
  have he : ∀ C, euclideanCliffordCoordinateEquiv n e C = Finsupp.single {⟨0, hn⟩} (1 : ℝ) C := by
    intro C
    rw [show e = euclideanCliffordBasis n {⟨0, hn⟩} from (euclideanCliffordBasis_singleton _).symm,
      euclideanCliffordCoordinateEquiv, LinearEquiv.trans_apply, Module.Basis.repr_self]
    rfl
  have h1 : ∀ A, euclideanCliffordCoordinateEquiv n 1 A = Finsupp.single ∅ (1 : ℝ) A := by
    intro A
    simp [euclideanCliffordCoordinateEquiv, euclideanCliffordBasis_repr_one_eq_single]
  refine ⟨fun _ => 1, fun _ => e, e, fun r hr => ?_⟩
  simp only [hsq, add_neg_cancel, cliffordCoordinatesL2, cliffordCoordinates_apply, he, h1,
    integral_const, smul_eq_mul]
  rw [sphereIntegralSq]
  simp only [sphereIntegrand, cliffordCoordinatesL2, cliffordCoordinates_apply, map_zero]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, integral_zero]
  refine ne_of_lt ?_
  have hσ := sphereMeasure_real_univ_pos hn
  have hnn : ∀ A : Finset (Fin n), 0 ≤ ∑ B, ∑ C ∈ Finset.univ.filter (fun C => symmDiff B C = A),
      Finsupp.single {(⟨0, hn⟩ : Fin n)} (1 : ℝ) B * Finsupp.single {⟨0, hn⟩} (1 : ℝ) C :=
    fun A => Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun C _ =>
      mul_nonneg (by simp [Finsupp.single_apply]; split_ifs <;> norm_num)
        (by simp [Finsupp.single_apply]; split_ifs <;> norm_num)
  refine mul_pos (by positivity) (Finset.sum_pos' (fun A _ => by positivity)
    ⟨∅, Finset.mem_univ _, mul_pos (pow_pos hr _) (mul_pos hσ ?_)⟩)
  have := hnn ∅
  simp only [Finsupp.single_eq_same]
  positivity

/-- **`τ_{e₀}(fλ, fλ)_R ≤ |λ|₀² ‖f‖²_R`** [BDS82, 24.16, p. 191], `n ≥ 2`: for
`f ∈ ML₂(∂B; A)` and `λ ∈ Cl_{0,n}`, `2ⁿ [(fλ, fλ)_R]₀ ≤ 2ⁿ [λ̄ λ]₀ · 2ⁿ [(f, f)_R]₀`. On each
sphere `∫_{∂B_r} |fλ|₀² dS ≤ |λ|₀² ∫_{∂B_r} |f|₀² dS` (`cliffordScalarCoord_conj_mul_mul_le`),
and both sides converge as `r → 1⁻`. -/
theorem hardyNormSq_mul_right_le (hn : 2 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : MemML2Sphere f) (c : EuclideanCliffordAlgebra n) :
    2 ^ n * cliffordScalarCoord n (hardyPairing (fun x => f x * c) (fun x => f x * c)) ≤
      2 ^ n * cliffordScalarCoord n (cliffordConj c * c) *
        (2 ^ n * cliffordScalarCoord n (hardyPairing f f)) := by
  have h1 := tendsto_sphereIntegralSq_hardyPairing_self hn (hf.mul_right c)
  have h2 := (tendsto_sphereIntegralSq_hardyPairing_self hn hf).const_mul
    (2 ^ n * cliffordScalarCoord n (cliffordConj c * c))
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  refine sphereIntegralSq_le_of_integrand_le hr.1.le
    (integrable_sphereIntegrand hf.continuousOn hr.1.le hr.2) fun ω => ?_
  rw [sphereIntegrand_eq, sphereIntegrand_eq]
  have h := cliffordScalarCoord_conj_mul_mul_le (radialTrace f r ω) c
  have h0 : (0 : ℝ) ≤ 2 ^ n := by positivity
  calc (2 : ℝ) ^ n * cliffordScalarCoord n
        (cliffordConj (radialTrace (fun x => f x * c) r ω) *
          radialTrace (fun x => f x * c) r ω)
      = 2 ^ n * cliffordScalarCoord n
          (cliffordConj (radialTrace f r ω * c) * (radialTrace f r ω * c)) := rfl
    _ ≤ 2 ^ n * (2 ^ n * cliffordScalarCoord n (cliffordConj c * c) *
          cliffordScalarCoord n (cliffordConj (radialTrace f r ω) * radialTrace f r ω)) :=
        mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

/-! ## The norm through the boundary values -/

/-- **The norm `‖g‖_R = τ_{e₀}(g, g)_R^{1/2}`** [BDS82, 24.13, p. 189; 24.16, p. 191], with
`τ_{e₀}(g, g)_R = 2ⁿ [(g, g)_R]₀`; for `g ∈ ML₂(∂B; A)`, `‖g‖²_R = lim_{r → 1⁻} ∫_{∂B_r} |g|₀² dS`
(`tendsto_sphereIntegralSq_hardyPairing_self`). -/
def hardyNorm (g : EuclideanPoint n → EuclideanCliffordAlgebra n) : ℝ :=
  Real.sqrt (2 ^ n * cliffordScalarCoord n (hardyPairing g g))

/-- **The norm is that of the boundary value** [BDS82, 24.16, p. 191]: if the traces of `g`
converge to `F` in `L²(S^{n−1}; Cl_{0,n})` as `r → 1⁻`, then `‖g‖_R = 2^{n/2} ‖F‖`. -/
theorem hardyNorm_eq_of_tendsto {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (G : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hG : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      G r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {F : CliffordSphereL2 n} (h : Tendsto (fun r => sphereContinuousL2 n (G r)) (𝓝[<] 1) (𝓝 F)) :
    hardyNorm g = Real.sqrt (2 ^ n) * ‖F‖ := by
  rw [hardyNorm, hardyPairing_eq_cliffordSphereInnerL2 G G hG hG h h,
    cliffordScalarCoord_cliffordSphereInnerL2, real_inner_self_eq_norm_sq,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- The traces of a difference are the differences of the traces. -/
theorem tendsto_sphereContinuousL2_sub {g₁ g₂ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (G₁ G₂ : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hG₁ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      G₁ r ω = cliffordCoordinatesL2 g₁ (r • (ω : 𝔼)))
    (hG₂ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      G₂ r ω = cliffordCoordinatesL2 g₂ (r • (ω : 𝔼)))
    {F₁ F₂ : CliffordSphereL2 n}
    (h₁ : Tendsto (fun r => sphereContinuousL2 n (G₁ r)) (𝓝[<] 1) (𝓝 F₁))
    (h₂ : Tendsto (fun r => sphereContinuousL2 n (G₂ r)) (𝓝[<] 1) (𝓝 F₂)) :
    (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      (G₁ r - G₂ r) ω = cliffordCoordinatesL2 (fun x => g₁ x - g₂ x) (r • (ω : 𝔼))) ∧
    Tendsto (fun r => sphereContinuousL2 n (G₁ r - G₂ r)) (𝓝[<] 1) (𝓝 (F₁ - F₂)) := by
  refine ⟨fun r hr0 hr1 ω => ?_, ?_⟩
  · rw [ContinuousMap.sub_apply, hG₁ r hr0 hr1, hG₂ r hr0 hr1]
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_sub]
  · simpa only [map_sub] using h₁.sub h₂

/-- The traces of `g ∈ ML₂(∂B; A)`, `n ≥ 2`, converge in `L²(S^{n−1}; Cl_{0,n})` to an element
of the Hardy space `M²` [DSS92, II.1.8.2, Theorem 2, p. 197], and `‖g‖_R = 2^{n/2} ‖F‖`. -/
theorem MemML2Sphere.exists_mem_hardyL2 (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : MemML2Sphere g) :
    ∃ F ∈ hardyL2 n, Tendsto (fun r => sphereContinuousL2 n (radialTraceMap g hg.continuousOn r))
      (𝓝[<] 1) (𝓝 F) ∧ hardyNorm g = Real.sqrt (2 ^ n) * ‖F‖ := by
  obtain ⟨F, hF⟩ := hg.exists_tendsto hn hg.continuousOn
  have hG := fun r (hr0 : 0 < r) (hr1 : r < 1) ω =>
    radialTraceMap_apply hg.continuousOn hr0 hr1 ω
  obtain ⟨Ω, hΩ, hg2, hD, hB, -⟩ := id hg
  exact ⟨F, mem_hardyL2_of_tendsto hn hΩ hg2 hD hB _ hG hF, hF, hardyNorm_eq_of_tendsto _ hG hF⟩

/-- **Every element of `M²` is the boundary value of an element of `ML₂(∂B; A)`** [DSS92,
II.1.8.2, Theorem 2, p. 197], `n ≥ 2`: for `F ∈ M²` there is `g ∈ ML₂(∂B; A)` whose traces
converge to `F`; the sphere integrals `r^{n−1} 2ⁿ ‖g_r‖²` converge to `2ⁿ ‖F‖²`. -/
theorem exists_memML2Sphere_of_mem_hardyL2 (hn : 2 ≤ n) {F : CliffordSphereL2 n}
    (hF : F ∈ hardyL2 n) :
    ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n, MemML2Sphere g ∧
      ∃ G : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
        (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
          G r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) ∧
        Tendsto (fun r => sphereContinuousL2 n (G r)) (𝓝[<] 1) (𝓝 F) := by
  obtain ⟨g, hg2, hD, G, hG, hlim⟩ := exists_monogenic_tendsto_of_mem_hardyL2 hn hF
  have hΩ : IsOpen {y : EuclideanPoint n | euclideanNorm y < 1} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  have hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' {y | euclideanNorm y < 1} :=
    fun y hy => by simpa [euclideanNorm_euclideanSpaceEquiv] using hy
  have hc := continuousOn_cliffordCoordinatesL2_of_cliffordContDiffOn hg2 hB
  refine ⟨g, ⟨_, hΩ, hg2, hD, hB,
    (hasBoundedSphereIntegrals_iff_exists_tendsto hn hΩ hg2 hD hB).2 ?_⟩, G, hG, hlim⟩
  refine ⟨1 * (2 ^ n * ‖F‖ ^ 2), ?_⟩
  have hp : Tendsto (fun r : ℝ => r ^ (n - 1)) (𝓝[<] 1) (𝓝 1) := by
    have h' := ((continuous_pow (n - 1)).tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using h'
  have hN := hlim.norm.pow 2
  refine (hp.mul (hN.const_mul (2 ^ n))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  have hcr := continuous_sphereCoordinates_radialTrace hc hr.1.le hr.2
  have hGr : G r = ⟨sphereCoordinates (radialTrace g r), hcr⟩ :=
    ContinuousMap.ext fun ω => hG r hr.1 hr.2 ω
  rw [hGr, norm_sq_sphereContinuousL2, sphereIntegralSq_eq]

/-! ## Completeness -/

/-- **`ML₂(∂B; A)` is complete** [BDS82, 24.17, pp. 192–193], `n ≥ 2`: if `f_j ∈ ML₂(∂B; A)` and
for every `ε > 0` there is `N` with `‖f_j − f_k‖_R ≤ ε` for `j, k ≥ N`, then there is
`g ∈ ML₂(∂B; A)` with `‖f_j − g‖_R → 0`. The boundary values `F_j` form a Cauchy sequence in
`L²(S^{n−1}; Cl_{0,n})` (`hardyNorm_eq_of_tendsto`), whose limit lies in the closed `M²` and is
the boundary value of some `g ∈ ML₂(∂B; A)` (`exists_memML2Sphere_of_mem_hardyL2`). -/
theorem MemML2Sphere.exists_tendsto_hardyNorm_of_cauchy (hn : 2 ≤ n)
    {f : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : ∀ j, MemML2Sphere (f j))
    (hcau : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, hardyNorm (fun x => f j x - f k x) ≤ ε) :
    ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n, MemML2Sphere g ∧
      Tendsto (fun j => hardyNorm (fun x => f j x - g x)) atTop (𝓝 0) := by
  choose F hFmem hF _ using fun j => (hf j).exists_mem_hardyL2 hn
  have hG := fun j r (hr0 : 0 < r) (hr1 : r < 1) ω =>
    radialTraceMap_apply (hf j).continuousOn hr0 hr1 ω
  have hs : (0 : ℝ) < Real.sqrt (2 ^ n) := Real.sqrt_pos.2 (by positivity)
  have hdist : ∀ j k, hardyNorm (fun x => f j x - f k x) = Real.sqrt (2 ^ n) * ‖F j - F k‖ :=
    fun j k => by
      obtain ⟨hGs, hlim⟩ := tendsto_sphereContinuousL2_sub _ _ (hG j) (hG k) (hF j) (hF k)
      exact hardyNorm_eq_of_tendsto _ hGs hlim
  have hcs : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcau (Real.sqrt (2 ^ n) * (ε / 2)) (mul_pos hs (half_pos hε))
    refine ⟨N, fun j hj k hk => ?_⟩
    have h := hN j hj k hk
    rw [hdist, mul_le_mul_iff_right₀ hs] at h
    rw [dist_eq_norm]
    linarith
  obtain ⟨F₀, hF₀⟩ := cauchySeq_tendsto_of_complete hcs
  have hF₀mem : F₀ ∈ hardyL2 n :=
    isClosed_hardyL2.mem_of_tendsto hF₀ (Eventually.of_forall hFmem)
  obtain ⟨g, hg, G, hGg, hGlim⟩ := exists_memML2Sphere_of_mem_hardyL2 hn hF₀mem
  refine ⟨g, hg, ?_⟩
  have hd : ∀ j, hardyNorm (fun x => f j x - g x) = Real.sqrt (2 ^ n) * ‖F j - F₀‖ := fun j => by
    obtain ⟨hGs, hlim⟩ := tendsto_sphereContinuousL2_sub _ _ (hG j) hGg (hF j) hGlim
    exact hardyNorm_eq_of_tendsto _ hGs hlim
  simp only [hd]
  have h0 : Tendsto (fun j => ‖F j - F₀‖) atTop (𝓝 0) := by
    simpa using (hF₀.sub_const F₀).norm
  simpa using h0.const_mul (Real.sqrt (2 ^ n))

end CliffordAnalysis
