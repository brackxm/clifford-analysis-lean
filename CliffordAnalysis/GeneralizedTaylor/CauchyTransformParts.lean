/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CauchyTransform
public import CliffordAnalysis.GeneralizedTaylor.LaurentCoefficientLimit

/-!
# The weak limits of the two parts of the Cauchy transform of order `k`

[DSS92, II.5.4, Theorem 5.4.4, p. 279; Theorem 5.4.2, p. 276; Examples 5.4.3 (2), (3), pp. 277–279],
for a one-dimensional axis, read in the `(x₀, x)` model. After defining the Cauchy transform of
order `k`, `C_k(F) = F ⋆ Q_k`, the source states that, "as in Example (2), the computation done in
Example (3) yields, by convolution, that all weak limits of the corresponding restrictions exist and
that the generalized Laurent coefficient is `L_k(C_k(F)) = Γ(k + p/2) Γ(m/2)/(Γ(p/2) Γ(k + m/2)) F ⊗
Pₖ(ξ)`": the restriction of `C_k(F)` to `S_ρ × U` splits as `C¹_ρ − ξ C²_ρ`, and the limits `lim
ρ^{k+p−1} C^i_ρ` in the weak topology are the hypotheses of Theorem 5.4.2. This module carries out
that convolution for `q = 1`, the transform `generalizedCauchyTransform` of
`GeneralizedTaylor/CauchyTransform.lean` (`F` continuous on `[a, b]`):

* **A double approximate identity**: for `K` integrable and continuous, `F`, `Φ` continuous and
  `[a, b] ⊂ (−R, R)`, `∫_a^b F(s) ∫_{−R}^{R} ρ⁻¹ K((t − s)/ρ) Φ(t) dt ds →
  (∫ K) ∫_a^b F(s) Φ(s) ds` as `ρ → 0+` (`tendsto_integral_Ioc_integral_Ioo_smul`).
* **The two parts**: `C^i_ρ(t) = ∫_a^b F(s) f^i_ρ(t − s) ds` with the parts `f^i_ρ` of
  `Eₖ(·, ρξ)` (`generalizedCauchyTransformFirstPart`, `generalizedCauchyTransformSecondPart`), and,
  for `|ξ| = 1`, `ρ ≠ 0`, `C_k(F)(t, ρξ) = C¹_ρ(t) − ξ C²_ρ(t)`
  (`generalizedCauchyTransform_smul_unit`).
* **Their weak limits**: for continuous test functions `Φ` and `[a, b] ⊂ (−R, R)`,
  `ρ^{k+n−1} ∫_{−R}^{R} Φ(t) C¹_ρ(t) dt → 0` for `n + 2k ≥ 2`
  (`tendsto_integral_mul_generalizedCauchyTransformFirstPart`) and
  `ρ^{k+n−1} ∫_{−R}^{R} Φ(t) C²_ρ(t) dt → c_{n,k} ∫_a^b F(s) Φ(s) Pₖ(ξ) ds` for `n + 2k ≥ 1`
  (`tendsto_integral_mul_generalizedCauchyTransformSecondPart`), by Fubini
  (`smul_integral_clm_integral_eq`) and the double approximate identity with
  `K₁(v) = v (1 + v²)^{−a}`, `K₂(v) = (1 + v²)^{−a}`.
* **The hypotheses of Theorem 5.4.2**: along any `ρⱼ → 0+`, for every test function
  `θ ∈ C([−R, R])` and the pairing `generalizedLaurentPairing` of
  `GeneralizedTaylor/LaurentCoefficientLimit.lean`, `ρⱼ^{k+n−1} ⟨θ, C¹_{ρⱼ}⟩ → 0` and `ρⱼ^{k+n−1}
  ⟨θ, C²_{ρⱼ}⟩ → c_{n,k} ∫_a^b F(s) θ(s) Pₖ(ξ)
  ds` (`tendsto_generalizedLaurentPairing_generalizedCauchyTransformFirstPart`,
  `tendsto_generalizedLaurentPairing_generalizedCauchyTransformSecondPart`): the weak limits exist,
  `f¹_0 = 0` and `f²_0 = c_{n,k} F ⊗ Pₖ`, the source's value of `L_k(C_k(F))`.

## Deviations from the source

As in `GeneralizedTaylor/CauchyTransform.lean`: `q = 1`, `K = [a, b]`, a continuous real density in
place of an analytic functional, the kernel `Eₖ` without `−1/A_m` (so the constant is `c_{n,k}`, the
source's constant times `A_{n+1}/A_n`), continuous Clifford-valued test functions on an interval
`(−R, R)` in place of the analytic `M_r^+(p, k; C)`-valued ones on a neighbourhood of `K`, and the
limits pointwise in `ξ`, before the integration over `S^{n−1}`. The source's weak topology of `A'(U,
M_r^+(p, k; C))` is read as convergence against every test function, along sequences `ρⱼ → 0+` for
the pairing of Theorem 5.4.2 and along `ρ → 0+` for the integrals.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## A double approximate identity -/

section DoubleApproximateIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **An approximate identity integrated against a density**: for `K` integrable and
continuous, `F`, `Φ` continuous and `[a, b] ⊂ (−R, R)`, as `ρ → 0+`,
`∫_a^b F(s) ∫_{−R}^{R} ρ⁻¹ K((t − s)/ρ) Φ(t) dt ds → (∫ K) ∫_a^b F(s) Φ(s) ds`. -/
theorem tendsto_integral_Ioc_integral_Ioo_smul {K : ℝ → ℝ} (hK : Integrable K)
    (cK : Continuous K) {F : ℝ → ℝ} (hF : Continuous F) {Φ : ℝ → E} (hΦ : Continuous Φ)
    {a b R : ℝ} (haR : -R < a) (hbR : b < R) :
    Tendsto (fun ρ => ∫ s in Ioc a b, ∫ t in Ioo (-R) R, F s • (ρ⁻¹ * K ((t - s) / ρ)) • Φ t)
      (𝓝[>] 0) (𝓝 ((∫ v, K v) • ∫ s in Ioc a b, F s • Φ s)) := by
  set G : ℝ → ℝ × ℝ → E := fun ρ q => F q.1 • (ρ⁻¹ * K ((q.2 - q.1) / ρ)) • Φ q.2 with hG
  have cG : ∀ ρ, Continuous (G ρ) := fun ρ => by
    have hq : Continuous fun q : ℝ × ℝ => (q.2 - q.1) / ρ := by fun_prop
    exact (hF.comp continuous_fst).smul
      ((continuous_const.mul (cK.comp hq)).smul (hΦ.comp continuous_snd))
  have hsub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have hsubR : Ioo (-R) R ⊆ Icc (-R) R := Ioo_subset_Icc_self
  have hJ : ∀ ρ s, ∫ t in Ioo (-R) R, F s • (ρ⁻¹ * K ((t - s) / ρ)) • Φ t =
      F s • ∫ t in Ioo (-R) R, (ρ⁻¹ * K ((t - s) / ρ)) • Φ t := fun ρ s => integral_smul _ _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hΦ.continuousOn
  have hM' : ∀ t ∈ Icc (-R) R, ‖Φ t‖ ≤ max M 0 := fun t ht => (hM t ht).trans (le_max_left _ _)
  have hlim : Tendsto (fun ρ => ∫ s in Ioc a b, ∫ t in Ioo (-R) R, G ρ (s, t)) (𝓝[>] 0)
      (𝓝 (∫ s in Ioc a b, F s • ((∫ v, K v) • Φ s))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => |F s| * ((∫ v, |K v|) * max M 0)) ?_ ?_
      ((hF.abs.mul continuous_const).integrableOn_Icc.mono_set hsub) ?_
    · exact Eventually.of_forall fun ρ =>
        (integrable_prod_restrict_of_continuous (cG ρ) hsub hsubR).integral_prod_left
          |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      refine Eventually.of_forall fun s => ?_
      simp only [hG]
      rw [hJ, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_Ioo_inv_mul_comp_sub_div_smul_le hK hρ (le_max_right _ _) hM')
        (abs_nonneg _)
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      have hs' : s ∈ Ioo (-R) R := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [hG]
      simp_rw [hJ]
      exact (tendsto_integral_Ioo_inv_mul_comp_sub_div_smul hK hΦ hs').const_smul (F s)
  simp_rw [smul_comm (F _) (∫ v, K v)] at hlim
  rw [integral_smul] at hlim
  exact hlim

end DoubleApproximateIdentity

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The two parts -/

/-- **The first part of `C_k(F)` on `S_ρ × ℝ`** [DSS92, II.5.4, Theorem 5.4.4, p. 279]:
`C¹_ρ(t) = ∫_a^b F(s) f¹_ρ(t − s) ds`, `f¹_ρ(u) = u ρᵏ (u² + ρ²)^{−a} Pₖ(ξ)`, in coordinates. -/
def generalizedCauchyTransformFirstPart (k : ℕ) (P : CliffordPolynomial n) (F : ℝ → ℝ) (a b : ℝ)
    (ξ : EuclideanPoint n) (ρ t : ℝ) : EuclideanCliffordCoordinates n :=
  ∫ s in a..b, F s • 𝔈 (generalizedCKFirstPart k P ξ ρ (t - s))

/-- **The second part of `C_k(F)` on `S_ρ × ℝ`** [DSS92, II.5.4, Theorem 5.4.4, p. 279]:
`C²_ρ(t) = ∫_a^b F(s) f²_ρ(t − s) ds`, `f²_ρ(u) = ρ^{k+1} (u² + ρ²)^{−a} Pₖ(ξ)`, in
coordinates. -/
def generalizedCauchyTransformSecondPart (k : ℕ) (P : CliffordPolynomial n) (F : ℝ → ℝ) (a b : ℝ)
    (ξ : EuclideanPoint n) (ρ t : ℝ) : EuclideanCliffordCoordinates n :=
  ∫ s in a..b, F s • 𝔈 (generalizedCKSecondPart k P ξ ρ (t - s))

/-- `u ↦ (u² + ρ²)^{−a}` is continuous for `ρ ≠ 0`. -/
theorem continuous_sq_add_sq_rpow {ρ : ℝ} (hρ : ρ ≠ 0) (a : ℝ) :
    Continuous fun u : ℝ => (u ^ 2 + ρ ^ 2) ^ a :=
  (by fun_prop : Continuous fun u : ℝ => u ^ 2 + ρ ^ 2).rpow_const fun u =>
    Or.inl (by positivity)

/-- **The splitting `C_k(F) = C¹ − ξ C²` on `S_ρ × ℝ`** [DSS92, II.5.4, Theorem 5.4.4, p. 279]:
for `Pₖ` homogeneous of degree `k`, `|ξ| = 1`, `ρ ≠ 0` and `F` continuous,
`C_k(F)(t, ρξ) = C¹_ρ(t) − ξ C²_ρ(t)`, in coordinates. -/
theorem generalizedCauchyTransform_smul_unit {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {ξ : EuclideanPoint n}
    (hξ : euclideanNormSq ξ = 1) {ρ : ℝ} (hρ : ρ ≠ 0) {F : ℝ → ℝ} (hF : Continuous F)
    (a b t : ℝ) :
    𝔈 (generalizedCauchyTransform k P F a b (t, ρ • ξ)) =
      generalizedCauchyTransformFirstPart k P F a b ξ ρ t -
        cliffordMulCoord n (𝔈 (ιₙ ξ)) (generalizedCauchyTransformSecondPart k P F a b ξ ρ
            t) := by
  have hc : ∀ g : ℝ → ℝ, Continuous g →
      Continuous fun s => F s • (g (t - s) • 𝔈 (cliffordPolynomialRealize n P ξ)) :=
    fun g hg => hF.smul ((hg.comp (by fun_prop)).smul continuous_const)
  have h1 := hc (fun u => u * ρ ^ k * (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
    ((continuous_id.mul continuous_const).mul (continuous_sq_add_sq_rpow hρ _))
  have h2 := hc (fun u => ρ ^ (k + 1) * (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
    (continuous_const.mul (continuous_sq_add_sq_rpow hρ _))
  have h2' : Continuous fun s => cliffordMulCoord n (𝔈 (ιₙ ξ))
      (F s • ((ρ ^ (k + 1) * ((t - s) ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) •
        𝔈 (cliffordPolynomialRealize n P ξ))) :=
    (cliffordMulCoord n (𝔈 (ιₙ ξ))).continuous.comp h2
  simp only [generalizedCauchyTransform, generalizedCauchyTransformFirstPart,
      generalizedCauchyTransformSecondPart, generalizedCKFirstPart,
      generalizedCKSecondPart,
    map_smul, LinearEquiv.apply_symm_apply]
  rw [← (cliffordMulCoord n (𝔈 (ιₙ ξ))).intervalIntegral_comp_comm
    (h2.intervalIntegrable _ _), ← intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
    (h2'.intervalIntegrable _ _)]
  congr 1
  funext s
  rw [ckCoordinates, generalizedCauchyKernel_smul_unit hP hξ]
  simp only [generalizedCKFirstPart, generalizedCKSecondPart, map_sub, map_smul, smul_sub,
      cliffordMulCoord_apply_coords,
    LinearEquiv.symm_apply_apply, mul_smul_comm]

/-! ## The weak limits -/

/-- **The pairing as a double integral**: for `g`, `F`, `Φ` continuous and `a ≤ b`,
`c ∫_{−R}^{R} Φ(t) ∫_a^b F(s) g(t − s) w ds dt = ∫_a^b ∫_{−R}^{R} F(s) c g(t − s) Φ(t) w dt ds`,
in coordinates. -/
theorem smul_integral_clm_integral_eq {g : ℝ → ℝ} (hg : Continuous g) {F : ℝ → ℝ}
    (hF : Continuous F) {Φ : ℝ → EuclideanCliffordCoordinates n} (hΦ : Continuous Φ)
    (w : EuclideanCliffordCoordinates n) (c : ℝ) {a b R : ℝ} (hab : a ≤ b) :
    c • ∫ t in Ioo (-R) R, cliffordMulCoord n (Φ t) (∫ s in a..b, F s • (g (t - s) • w)) =
      ∫ s in Ioc a b, ∫ t in Ioo (-R) R,
        F s • (c * g (t - s)) • cliffordMulCoord n (Φ t) w := by
  have hin : ∀ t, cliffordMulCoord n (Φ t) (∫ s in a..b, F s • (g (t - s) • w)) =
      ∫ s in Ioc a b, F s • g (t - s) • cliffordMulCoord n (Φ t) w := by
    intro t
    have hc : Continuous fun s => F s • (g (t - s) • w) :=
      hF.smul ((hg.comp (by fun_prop)).smul continuous_const)
    rw [← (cliffordMulCoord n (Φ t)).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
      intervalIntegral.integral_of_le hab]
    simp only [map_smul]
  simp_rw [hin]
  rw [← integral_smul]
  have e : ∀ t, c • ∫ s in Ioc a b, F s • g (t - s) • cliffordMulCoord n (Φ t) w =
      ∫ s in Ioc a b, F s • (c * g (t - s)) • cliffordMulCoord n (Φ t) w := by
    intro t
    rw [← integral_smul]
    simp only [smul_smul]
    congr 1
    funext s
    congr 1
    ring
  simp_rw [e]
  have hG : Continuous fun q : ℝ × ℝ =>
      F q.2 • (c * g (q.1 - q.2)) • cliffordMulCoord n (Φ q.1) w :=
    (hF.comp continuous_snd).smul ((continuous_const.mul (hg.comp (by fun_prop))).smul
      ((cliffordMulCoord n).continuous₂.comp₂ (hΦ.comp continuous_fst) continuous_const))
  exact integral_integral_swap (f := fun t s => F s • (c * g (t - s)) •
    cliffordMulCoord n (Φ t) w)
    (integrable_prod_restrict_of_continuous hG Ioo_subset_Icc_self Ioc_subset_Icc_self)

/-- **The second part has Laurent coefficient `c_{n,k} F ⊗ Pₖ`**
[DSS92, II.5.4, Theorem 5.4.4, p. 279; Examples 5.4.3 (2), (3), pp. 277–279], `q = 1`: for
`n + 2k ≥ 1`, `F`, `Φ` continuous and `[a, b] ⊂ (−R, R)`, as `ρ → 0+`,
`ρ^{k+n−1} ∫_{−R}^{R} Φ(t) C²_ρ(t) dt → c_{n,k} ∫_a^b F(s) Φ(s) Pₖ(ξ) ds`, in coordinates. -/
theorem tendsto_integral_mul_generalizedCauchyTransformSecondPart {k : ℕ} (hnk : 1 ≤ n + 2 * k)
    (P : CliffordPolynomial n) (ξ : EuclideanPoint n) {F : ℝ → ℝ} (hF : Continuous F)
    {Φ : ℝ → EuclideanCliffordCoordinates n} (hΦ : Continuous Φ) {a b R : ℝ} (hab : a ≤ b)
    (haR : -R < a) (hbR : b < R) :
    Tendsto (fun ρ : ℝ => ρ ^ ((k : ℝ) + n - 1) •
        ∫ t in Ioo (-R) R, cliffordMulCoord n (Φ t)
            (generalizedCauchyTransformSecondPart k P F a b ξ ρ t))
      (𝓝[>] 0) (𝓝 (generalizedLaurentConstant n k • ∫ s in a..b,
        F s • cliffordMulCoord n (Φ s) (𝔈 (cliffordPolynomialRealize n P ξ)))) := by
  have h1 : (1 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
  have iK := integrable_one_add_sq_rpow_neg (a := ((n : ℝ) + 1) / 2 + k) (by linarith)
  have cK : Continuous fun v : ℝ => (1 + v ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)) :=
    (by fun_prop : Continuous fun v : ℝ => 1 + v ^ 2).rpow_const fun v =>
      Or.inl (by positivity)
  have hΦw : Continuous fun t =>
      cliffordMulCoord n (Φ t) (𝔈 (cliffordPolynomialRealize n P ξ)) :=
    (cliffordMulCoord n).continuous₂.comp₂ hΦ continuous_const
  have h := tendsto_integral_Ioc_integral_Ioo_smul iK cK hF hΦw haR hbR
  rw [integral_eq_generalizedLaurentConstant hnk, ← intervalIntegral.integral_of_le hab] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  simp only [generalizedCauchyTransformSecondPart, generalizedCKSecondPart, map_smul]
  rw [smul_integral_clm_integral_eq (g := fun u => ρ ^ (k + 1) *
    (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
    (continuous_const.mul (continuous_sq_add_sq_rpow hρ.ne' _)) hF hΦ _ _ hab]
  simp only [rpow_mul_generalizedCKSecondCoeff hρ]

/-- **The first part has no Laurent coefficient**
[DSS92, II.5.4, Theorem 5.4.4, p. 279; Examples 5.4.3 (3), pp. 278–279], `q = 1`: for
`n + 2k ≥ 2`, `F`, `Φ` continuous and `[a, b] ⊂ (−R, R)`, as `ρ → 0+`,
`ρ^{k+n−1} ∫_{−R}^{R} Φ(t) C¹_ρ(t) dt → 0`, in coordinates. -/
theorem tendsto_integral_mul_generalizedCauchyTransformFirstPart {k : ℕ} (hnk : 2 ≤ n + 2 * k)
    (P : CliffordPolynomial n) (ξ : EuclideanPoint n) {F : ℝ → ℝ} (hF : Continuous F)
    {Φ : ℝ → EuclideanCliffordCoordinates n} (hΦ : Continuous Φ) {a b R : ℝ} (hab : a ≤ b)
    (haR : -R < a) (hbR : b < R) :
    Tendsto (fun ρ : ℝ => ρ ^ ((k : ℝ) + n - 1) •
        ∫ t in Ioo (-R) R, cliffordMulCoord n (Φ t)
            (generalizedCauchyTransformFirstPart k P F a b ξ ρ t))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : (2 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
  obtain ⟨iK, zK⟩ := integrable_mul_one_add_sq_rpow_neg (a := ((n : ℝ) + 1) / 2 + k)
    (by linarith)
  have cK : Continuous fun v : ℝ => v * (1 + v ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)) :=
    continuous_id.mul ((by fun_prop : Continuous fun v : ℝ => 1 + v ^ 2).rpow_const fun v =>
      Or.inl (by positivity))
  have hΦw : Continuous fun t =>
      cliffordMulCoord n (Φ t) (𝔈 (cliffordPolynomialRealize n P ξ)) :=
    (cliffordMulCoord n).continuous₂.comp₂ hΦ continuous_const
  have h := tendsto_integral_Ioc_integral_Ioo_smul iK cK hF hΦw haR hbR
  rw [zK, zero_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  simp only [generalizedCauchyTransformFirstPart, generalizedCKFirstPart, map_smul]
  rw [smul_integral_clm_integral_eq (g := fun u => u * ρ ^ k *
    (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
    ((continuous_id.mul continuous_const).mul (continuous_sq_add_sq_rpow hρ.ne' _)) hF hΦ _ _ hab]
  simp only [rpow_mul_generalizedCKFirstCoeff hρ]

/-! ## The hypotheses of Theorem 5.4.2 -/

/-- `t ↦ ∫_a^b F(s) g(t − s) w ds` is continuous. -/
theorem continuous_intervalIntegral_comp_sub_smul {g : ℝ → ℝ} (hg : Continuous g) {F : ℝ → ℝ}
    (hF : Continuous F) (w : EuclideanCliffordCoordinates n) (a b : ℝ) :
    Continuous fun t => ∫ s in a..b, F s • (g (t - s) • w) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s => F s • (g (t - s) • w))
    ((hF.comp continuous_snd).smul ((hg.comp (by fun_prop)).smul continuous_const)) a b

/-- The first part is integrable on `(−R, R)` for `ρ ≠ 0`. -/
theorem integrableOn_generalizedCauchyTransformFirstPart {k : ℕ} (P : CliffordPolynomial n)
    (ξ : EuclideanPoint n)
    {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) :
    IntegrableOn (generalizedCauchyTransformFirstPart k P F a b ξ ρ) (Ioo (-R) R) := by
  have h := continuous_intervalIntegral_comp_sub_smul (g := fun u => u * ρ ^ k *
    (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
    ((continuous_id.mul continuous_const).mul (continuous_sq_add_sq_rpow hρ _)) hF
    (𝔈 (cliffordPolynomialRealize n P ξ)) a b
  have e : generalizedCauchyTransformFirstPart k P F a b ξ ρ = fun t => ∫ s in a..b, F s •
      ((fun u => u * ρ ^ k * (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) (t - s) •
        𝔈 (cliffordPolynomialRealize n P ξ)) := by
    funext t; simp only [generalizedCauchyTransformFirstPart, generalizedCKFirstPart, map_smul]
  rw [e]
  exact h.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- The second part is integrable on `(−R, R)` for `ρ ≠ 0`. -/
theorem integrableOn_generalizedCauchyTransformSecondPart {k : ℕ} (P : CliffordPolynomial n)
    (ξ : EuclideanPoint n)
    {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) :
    IntegrableOn (generalizedCauchyTransformSecondPart k P F a b ξ ρ) (Ioo (-R) R) := by
  have h := continuous_intervalIntegral_comp_sub_smul (g := fun u => ρ ^ (k + 1) *
    (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
    (continuous_const.mul (continuous_sq_add_sq_rpow hρ _)) hF
    (𝔈 (cliffordPolynomialRealize n P ξ)) a b
  have e : generalizedCauchyTransformSecondPart k P F a b ξ ρ = fun t => ∫ s in a..b, F s •
      ((fun u => ρ ^ (k + 1) * (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) (t - s) •
        𝔈 (cliffordPolynomialRealize n P ξ)) := by
    funext t; simp only [generalizedCauchyTransformSecondPart, generalizedCKSecondPart, map_smul]
  rw [e]
  exact h.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- **The weak limit of the first part** [DSS92, II.5.4, Theorem 5.4.4, p. 279, "all weak limits
of the corresponding restrictions exist"; Theorem 5.4.2, p. 276], `q = 1`: along `ρⱼ → 0+`,
`ρⱼ^{k+n−1} ⟨θ, C¹_{ρⱼ}⟩ → 0` for every test function `θ ∈ C([−R, R])`, `n + 2k ≥ 2`: the
hypothesis on `f¹` of `tendsto_generalizedLaurentPairing`, with `f¹_0 = 0`. -/
theorem tendsto_generalizedLaurentPairing_generalizedCauchyTransformFirstPart {k : ℕ}
    (hnk : 2 ≤ n + 2 * k)
    (P : CliffordPolynomial n) (ξ : EuclideanPoint n) {F : ℝ → ℝ} (hF : Continuous F)
    {a b R : ℝ} (hab : a ≤ b) (haR : -R < a) (hbR : b < R) (hR : -R ≤ R) {ρ : ℕ → ℝ}
    (hρ : ∀ j, 0 < ρ j) (hρ0 : Tendsto ρ atTop (𝓝[>] 0))
    (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) :
    Tendsto (fun j => ρ j ^ ((k : ℝ) + n - 1) • generalizedLaurentPairing hR
        (integrableOn_generalizedCauchyTransformFirstPart (k := k) P ξ hF a b (hρ j).ne' R) θ) atTop
            (𝓝 0) := by
  simp only [generalizedLaurentPairing_apply]
  exact (tendsto_integral_mul_generalizedCauchyTransformFirstPart hnk P ξ hF
      θ.continuous.Icc_extend' hab haR
    hbR).comp hρ0

/-- **The weak limit of the second part is `c_{n,k} F ⊗ Pₖ`** [DSS92, II.5.4, Theorem 5.4.4,
p. 279, "`L_k(C_k(F)) = … F ⊗ Pₖ(ξ)`"; Theorem 5.4.2, p. 276], `q = 1`: along `ρⱼ → 0+`,
`ρⱼ^{k+n−1} ⟨θ, C²_{ρⱼ}⟩ → c_{n,k} ∫_a^b F(s) θ(s) Pₖ(ξ) ds` for every test function
`θ ∈ C([−R, R])`, `n + 2k ≥ 1`: the hypothesis on `f²` of `tendsto_generalizedLaurentPairing`, with
`f²_0 = c_{n,k} F ⊗ Pₖ`. -/
theorem tendsto_generalizedLaurentPairing_generalizedCauchyTransformSecondPart {k : ℕ}
    (hnk : 1 ≤ n + 2 * k)
    (P : CliffordPolynomial n) (ξ : EuclideanPoint n) {F : ℝ → ℝ} (hF : Continuous F)
    {a b R : ℝ} (hab : a ≤ b) (haR : -R < a) (hbR : b < R) (hR : -R ≤ R) {ρ : ℕ → ℝ}
    (hρ : ∀ j, 0 < ρ j) (hρ0 : Tendsto ρ atTop (𝓝[>] 0))
    (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) :
    Tendsto (fun j => ρ j ^ ((k : ℝ) + n - 1) • generalizedLaurentPairing hR
        (integrableOn_generalizedCauchyTransformSecondPart (k := k) P ξ hF a b (hρ j).ne' R)
            θ) atTop
      (𝓝 (generalizedLaurentConstant n k • ∫ s in a..b,
        F s • cliffordMulCoord n (IccExtend hR θ s) (𝔈 (cliffordPolynomialRealize n P ξ)))) := by
  simp only [generalizedLaurentPairing_apply]
  exact (tendsto_integral_mul_generalizedCauchyTransformSecondPart hnk P ξ hF
      θ.continuous.Icc_extend' hab haR
    hbR).comp hρ0

end CliffordAnalysis
