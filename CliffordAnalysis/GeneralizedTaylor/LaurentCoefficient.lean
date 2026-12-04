/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.Integral

/-!
# The generalized Laurent coefficients of the generalized Cauchy kernels

[DSS92, II.5.4, Examples 5.4.3 (1) and (3), pp. 277–279; Theorem 5.4.2, p. 276], for a
one-dimensional axis, read in the `(x₀, x)` model. The source splits `ℝ^m = ℝ^p × ℝ^q`, writes
the restriction of a function to `S_ρ × U`, `x = ρξ`, as `f_ρ = f¹_ρ − ξ f²_ρ`, and computes the
generalized Laurent coefficient of order `k` as the weak limit
`L_k(f) = lim_{ρ → 0} ρ^{k+p−1} f²_ρ` (Theorem 5.4.2). For the kernel
`Q_k(x + y) = −(1/A_m) (x + y)/|x + y|^{2k+m} P_k(x)` it finds
`L_k(Q_k) = Γ(k + p/2) Γ(m/2)/(Γ(p/2) Γ(k + m/2)) δ(y) P_k(ξ)` (Example (3)), and `L_0(E) = δ(y)`
for the Cauchy kernel `E` (Example (1)).

Here `q = 1`, `p = n`, the axis is `x₀` and the kernel is the library's `Eₖ(x₀, x) = x̄
Pₖ(x)/|x|^{n+1+2k}` (`GeneralizedPower/GeneralizedCauchyKernel.lean`), without the factor `−1/A_m`. For `|ξ| =
1`,

`Eₖ(t, ρξ) = f¹_ρ(t) − ξ f²_ρ(t)`,  `f¹_ρ(t) = t ρᵏ (t² + ρ²)^{−a} Pₖ(ξ)`,
`f²_ρ(t) = ρ^{k+1} (t² + ρ²)^{−a} Pₖ(ξ)`,  `a = (n + 1)/2 + k`
  (`generalizedCauchyKernel_smul_unit`),

the source's `Q¹_{k,ρ}`, `Q²_{k,ρ}` (p. 278), and for every continuous Clifford-valued `φ` on `ℝ`
and `R > 0`, as `ρ → 0+`,

* `ρ^{k+n−1} ∫_{−R}^{R} φ(t) f²_ρ(t) dt → c_{n,k} φ(0) Pₖ(ξ)`
  (`tendsto_integral_mul_generalizedCKSecondPart`),
* `ρ^{k+n−1} ∫_{−R}^{R} φ(t) f¹_ρ(t) dt → 0` for `n + 2k ≥ 2`
  (`tendsto_integral_mul_generalizedCKFirstPart`),
* `ρ^{k+n−1} ∫_{−R}^{R} φ(t) Eₖ(t, ρξ) dt → −c_{n,k} φ(0) ξ Pₖ(ξ)` for `n + 2k ≥ 2`
  (`tendsto_integral_mul_generalizedCauchyKernel`),

with `c_{n,k} = ∫_ℝ (1 + s²)^{−a} ds = √π Γ(k + n/2)/Γ(k + (n+1)/2)` (`generalizedLaurentConstant`,
`integral_eq_generalizedLaurentConstant`): the Laurent coefficient of `Eₖ` is `c_{n,k} δ ⊗ Pₖ`. With
the source's normalization `1/A_{n+1}`, `A_j = 2π^{j/2}/Γ(j/2)` the area of `S^{j−1}`, the constant
is `c_{n,k}/A_{n+1} = Γ(k + n/2) Γ((n+1)/2)/(Γ(n/2) Γ(k + (n+1)/2)) · 1/A_n`, the source's
constant of Example (3) times its `1/A_p`; for `k = 0` it is `1/A_n`, and integrating
`−ξ · ξ = 1` over `S^{n−1}` against the source's `dσ = ρ^{p−1} ξ dΣ dy` gives `L_0(E) = δ`.

## The argument

The substitution `t = ρs` turns `ρ^{k+n−1} f²_ρ(t) dt` into `(1 + s²)^{−a} Pₖ(ξ) ds` and
`ρ^{k+n−1} f¹_ρ(t) dt` into `s (1 + s²)^{−a} Pₖ(ξ) ds`; the kernels are integrable on `ℝ` for
`a > 1/2`, resp. `a > 1` (`integrable_one_add_sq_rpow_neg`, `integrable_mul_one_add_sq_rpow_neg`),
and dominated convergence gives an approximate identity on `(−R, R)`
(`tendsto_integral_inv_mul_comp_div_smul`). The second kernel is odd, so its integral is `0`;
the first is evaluated by the Beta integral of `GeneralizedPower/Integral.lean`.

## Deviations

The source's test functions are analytic on a neighbourhood of `Ū`, `U ⊂ ℝ^q` a neighbourhood of
the compact set `K`, valued in `M_r^+(p, k; C)`, and paired with `f` through an integral over
`S^{p−1}`; here `q = 1`, `U = (−R, R)`, `K = {0}`, the test functions are continuous on `ℝ` and
Clifford-valued, and the limit is taken pointwise in `ξ`, before the integration over the sphere; as
elsewhere in the library, the Clifford-valued integrals and limits are taken in the canonical
coordinates `euclideanCliffordCoordinateEquiv`. The weak topology of the analytic functionals is not
formalized; the general `f` of Theorem 5.4.2 is in `GeneralizedTaylor/LaurentCoefficientLimit.lean`.
For `n = 1`, `k = 0` the `f¹` limit is a principal value, in general not `0` (`φ(t) = t` gives
`2R`), so `n + 2k ≥ 2` is assumed for it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## An approximate identity on an interval -/

section ApproximateIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The substitution `t = ρs` on `(−R, R)`. -/
theorem integral_inv_mul_comp_div_smul_Ioo {K : ℝ → ℝ} {φ : ℝ → E} {R ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in Ioo (-R) R, (ρ⁻¹ * K (t / ρ)) • φ t =
      ∫ s, K s • (Ioo (-R) R).indicator φ (ρ * s) := by
  rw [← integral_indicator measurableSet_Ioo]
  have h := Measure.integral_comp_div (fun s => K s • (Ioo (-R) R).indicator φ (ρ * s)) ρ
  rw [abs_of_pos hρ] at h
  have e : ∀ t, (Ioo (-R) R).indicator (fun t => (ρ⁻¹ * K (t / ρ)) • φ t) t =
      ρ⁻¹ • (K (t / ρ) • (Ioo (-R) R).indicator φ (ρ * (t / ρ))) := by
    intro t
    rw [mul_div_cancel₀ t hρ.ne', Set.indicator_smul_apply, smul_smul]
  simp_rw [e]
  rw [integral_smul, h, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

/-- **An approximate identity on `(−R, R)`**: for `K` integrable on `ℝ` and `φ` continuous,
`∫_{−R}^{R} ρ⁻¹ K(t/ρ) φ(t) dt → (∫ K) φ(0)` as `ρ → 0+`. -/
theorem tendsto_integral_inv_mul_comp_div_smul {K : ℝ → ℝ} (hK : Integrable K) {φ : ℝ → E}
    (hφ : Continuous φ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ρ => ∫ t in Ioo (-R) R, (ρ⁻¹ * K (t / ρ)) • φ t) (𝓝[>] 0)
      (𝓝 ((∫ s, K s) • φ 0)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hM' : ∀ ρ s, ‖(Ioo (-R) R).indicator φ (ρ * s)‖ ≤ M := by
    intro ρ s
    by_cases h : ρ * s ∈ Ioo (-R) R
    · rw [Set.indicator_of_mem h]; exact hM _ (Ioo_subset_Icc_self h)
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact (norm_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩)
  have hlim : Tendsto (fun ρ => ∫ s, K s • (Ioo (-R) R).indicator φ (ρ * s)) (𝓝[>] 0)
      (𝓝 (∫ s, K s • φ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => |K s| * M) ?_ ?_
      (hK.abs.mul_const M) ?_
    · refine Eventually.of_forall fun ρ => hK.aestronglyMeasurable.smul ?_
      have : (fun s => (Ioo (-R) R).indicator φ (ρ * s)) =
          ((fun s => ρ * s) ⁻¹' Ioo (-R) R).indicator (fun s => φ (ρ * s)) := by
        ext s; simp [Set.indicator]
      rw [this]
      exact ((hφ.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).indicator
        (measurableSet_Ioo.preimage (measurable_const.mul measurable_id))
    · refine Eventually.of_forall fun ρ => Eventually.of_forall fun s => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM' ρ s) (abs_nonneg _)
    · refine Eventually.of_forall fun s => ?_
      refine Tendsto.const_smul ?_ (K s)
      have h0 : Tendsto (fun ρ : ℝ => ρ * s) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ρ : ℝ => ρ * s) (𝓝 0) (𝓝 (0 * s)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
          (Ioo (-R) R).indicator φ (ρ * s) = φ (ρ * s) :=
        (h0.eventually (Ioo_mem_nhds (show -R < (0 : ℝ) by linarith) hR)).mono
          fun ρ (h : ρ * s ∈ Ioo (-R) R) => Set.indicator_of_mem h φ
      exact Tendsto.congr' (EventuallyEq.symm hev) ((hφ.tendsto 0).comp h0)
  rw [integral_smul_const] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (integral_inv_mul_comp_div_smul_Ioo hρ).symm

end ApproximateIdentity

/-! ## The two kernels -/

/-- `(1 + s²)^{−a}` is integrable on `ℝ` for `a > 1/2`. -/
theorem integrable_one_add_sq_rpow_neg {a : ℝ} (ha : 1 / 2 < a) :
    Integrable fun s : ℝ => (1 + s ^ 2) ^ (-a) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * a)
    (by simp; linarith)
  refine h.congr (Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-- `s (1 + s²)^{−a}` is integrable on `ℝ` for `a > 1`, with integral `0`. -/
theorem integrable_mul_one_add_sq_rpow_neg {a : ℝ} (ha : 1 < a) :
    Integrable (fun s : ℝ => s * (1 + s ^ 2) ^ (-a)) ∧
      ∫ s : ℝ, s * (1 + s ^ 2) ^ (-a) = 0 := by
  have hI := integrable_one_add_sq_rpow_neg (a := a - 1 / 2) (by linarith)
  have hint : Integrable (fun s : ℝ => s * (1 + s ^ 2) ^ (-a)) := by
    refine hI.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
    have hp : 0 < 1 + s ^ 2 := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hp _)]
    have hs : |s| ≤ (1 + s ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    calc |s| * (1 + s ^ 2) ^ (-a) ≤ (1 + s ^ 2) ^ (1 / 2 : ℝ) * (1 + s ^ 2) ^ (-a) :=
          mul_le_mul_of_nonneg_right hs (rpow_nonneg hp.le _)
      _ = (1 + s ^ 2) ^ (-(a - 1 / 2)) := by rw [← rpow_add hp]; ring_nf
  refine ⟨hint, ?_⟩
  have h := integral_neg_eq_self (fun s : ℝ => s * (1 + s ^ 2) ^ (-a)) volume
  simp only [neg_mul, even_two, Even.neg_pow, integral_neg] at h
  linarith

/-- **The Beta integral on the line** `∫_ℝ (1 + s²)^{−a} ds = √π Γ(a − 1/2)/Γ(a)`, `a > 1/2`. -/
theorem integral_one_add_sq_rpow_neg {a : ℝ} (ha : 1 / 2 < a) :
    ∫ s : ℝ, (1 + s ^ 2) ^ (-a) = √π * Gamma (a - 1 / 2) / Gamma a := by
  have h := (integral_rpow_mul_one_add_sq_rpow_neg (β := 0) (a := a) (by norm_num)
    (by norm_num; linarith)).2
  have e := integral_comp_abs (f := fun s : ℝ => (1 + s ^ 2) ^ (-a))
  simp only [sq_abs] at e
  rw [e]
  simp only [rpow_zero, one_mul, zero_add] at h
  rw [h, Gamma_one_half_eq]
  have : 0 < Gamma a := Gamma_pos_of_pos (by linarith)
  field_simp

/-- `ρ^{2a} (t² + ρ²)^{−a} = (1 + (t/ρ)²)^{−a}` for `ρ > 0`. -/
theorem one_add_div_sq_rpow_neg {ρ : ℝ} (hρ : 0 < ρ) (a t : ℝ) :
    (1 + (t / ρ) ^ 2) ^ (-a) = ρ ^ (2 * a) * (t ^ 2 + ρ ^ 2) ^ (-a) := by
  have e : 1 + (t / ρ) ^ 2 = (ρ ^ 2)⁻¹ * (t ^ 2 + ρ ^ 2) := by
    field_simp; ring
  rw [e, mul_rpow (by positivity) (by positivity), inv_rpow (by positivity), rpow_neg
    (by positivity), inv_inv, ← rpow_natCast, ← rpow_mul hρ.le]
  norm_num

/-! ## The generalized Cauchy kernels on `S_ρ × ℝ` -/

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The constant `c_{n,k} = √π Γ(k + n/2)/Γ(k + (n+1)/2)`. -/
def generalizedLaurentConstant (n k : ℕ) : ℝ := √π * Gamma (k + n / 2) / Gamma (k + (n + 1) / 2)

/-- `c_{n,k} = ∫_ℝ (1 + s²)^{−a} ds`, `a = (n + 1)/2 + k`, for `n + 2k ≥ 1`. -/
theorem integral_eq_generalizedLaurentConstant {k : ℕ} (hnk : 1 ≤ n + 2 * k) :
    ∫ s : ℝ, (1 + s ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)) = generalizedLaurentConstant n k := by
  have h : (1 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
  rw [integral_one_add_sq_rpow_neg (by linarith), generalizedLaurentConstant,
    show ((n : ℝ) + 1) / 2 + k - 1 / 2 = k + n / 2 by ring,
    show ((n : ℝ) + 1) / 2 + k = k + (n + 1) / 2 by ring]

/-- The first part `f¹_ρ(t) = t ρᵏ (t² + ρ²)^{−a} Pₖ(ξ)` of `Eₖ(t, ρξ)`, `a = (n + 1)/2 + k`
[DSS92, II.5.4, Examples 5.4.3 (3), p. 278] (`Q¹_{k,ρ}`). -/
def generalizedCKFirstPart (k : ℕ) (P : CliffordPolynomial n) (ξ : EuclideanPoint n) (ρ t : ℝ) :
    EuclideanCliffordAlgebra n :=
  (t * ρ ^ k * (t ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) • cliffordPolynomialRealize n P ξ

/-- The second part `f²_ρ(t) = ρ^{k+1} (t² + ρ²)^{−a} Pₖ(ξ)` of `Eₖ(t, ρξ)`
[DSS92, II.5.4, Examples 5.4.3 (3), p. 278] (`Q²_{k,ρ}`). -/
def generalizedCKSecondPart (k : ℕ) (P : CliffordPolynomial n) (ξ : EuclideanPoint n) (ρ t : ℝ) :
    EuclideanCliffordAlgebra n :=
  (ρ ^ (k + 1) * (t ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) • cliffordPolynomialRealize n P ξ

/-- **The splitting `Eₖ = f¹ − ξ f²` on `S_ρ × ℝ`** [DSS92, II.5.4, Examples 5.4.3 (3), p. 278]:
for `Pₖ` homogeneous of degree `k` and `|ξ| = 1`, `Eₖ(t, ρξ) = f¹_ρ(t) − ξ f²_ρ(t)`. -/
theorem generalizedCauchyKernel_smul_unit {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {ξ : EuclideanPoint n}
    (hξ : euclideanNormSq ξ = 1) (ρ t : ℝ) :
    generalizedCauchyKernel k P (t, ρ • ξ) = generalizedCKFirstPart k P ξ ρ t - ιₙ ξ *
        generalizedCKSecondPart k P ξ ρ t := by
  have hs : euclideanNormSq (ρ • ξ) = ρ ^ 2 := by
    rw [← mul_one (ρ ^ 2), ← hξ]
    simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
  rw [generalizedCauchyKernel_apply, hs, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
      map_smul,
    generalizedCKFirstPart, generalizedCKSecondPart]
  simp only [smul_mul_assoc, mul_smul_comm]
  module

/-- `ρ⁻¹ ρ^{2a} = ρ^{k+n−1} ρ^{k+1}`, `2a = n + 1 + 2k`. -/
theorem inv_mul_rpow_eq_rpow_mul_pow {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ρ⁻¹ * ρ ^ (2 * (((n : ℝ) + 1) / 2 + k)) = ρ ^ ((k : ℝ) + n - 1) * ρ ^ (k + 1) := by
  rw [← rpow_neg_one, ← rpow_natCast, ← rpow_add hρ, ← rpow_add hρ]
  congr 1; push_cast; ring

/-- `ρ⁻² ρ^{2a} = ρ^{k+n−1} ρᵏ`, `2a = n + 1 + 2k`. -/
theorem inv_mul_inv_mul_rpow_eq_rpow_mul_pow {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ρ⁻¹ * ρ⁻¹ * ρ ^ (2 * (((n : ℝ) + 1) / 2 + k)) = ρ ^ ((k : ℝ) + n - 1) * ρ ^ k := by
  rw [← rpow_neg_one, ← rpow_natCast, ← rpow_add hρ, ← rpow_add hρ, ← rpow_add hρ]
  congr 1; ring

/-- Right multiplication by a constant keeps coordinate continuity. -/
theorem continuous_coord_mul_const {φ : ℝ → EuclideanCliffordAlgebra n}
    (hφ : Continuous fun t => 𝔈 (φ t)) (c : EuclideanCliffordAlgebra n) :
    Continuous fun t => 𝔈 (φ t * c) := by
  have e : (fun t => 𝔈 (φ t * c)) = fun t => cliffordMulCoord n (𝔈 (φ t)) (𝔈 c) := by
    funext t; simp [cliffordMulCoord_apply_coords]
  rw [e]
  exact (cliffordMulCoord n).continuous₂.comp₂ hφ continuous_const

/-- **The generalized Laurent coefficient of `Eₖ`** [DSS92, II.5.4, Theorem 5.4.2, p. 276;
Examples 5.4.3 (1), (3), pp. 277–279], `q = 1`: for `n + 2k ≥ 1`, `φ` continuous and `R > 0`,
`ρ^{k+n−1} ∫_{−R}^{R} φ(t) f²_ρ(t) dt → c_{n,k} φ(0) Pₖ(ξ)` as `ρ → 0+`, in coordinates. -/
theorem tendsto_integral_mul_generalizedCKSecondPart {k : ℕ} (hnk : 1 ≤ n + 2 * k)
    (P : CliffordPolynomial n) (ξ : EuclideanPoint n) {φ : ℝ → EuclideanCliffordAlgebra n}
    (hφ : Continuous fun t => 𝔈 (φ t)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ρ : ℝ => ρ ^ ((k : ℝ) + n - 1) •
        ∫ t in Ioo (-R) R, 𝔈 (φ t * generalizedCKSecondPart k P ξ ρ t)) (𝓝[>] 0)
      (𝓝 (𝔈 (generalizedLaurentConstant n k • (φ 0 * cliffordPolynomialRealize n P ξ)))) := by
  have h1 : (1 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
  have hK := integrable_one_add_sq_rpow_neg (a := ((n : ℝ) + 1) / 2 + k) (by linarith)
  have hlim := tendsto_integral_inv_mul_comp_div_smul hK
    (φ := fun t => 𝔈 (φ t * cliffordPolynomialRealize n P ξ))
    (continuous_coord_mul_const hφ _) hR
  rw [integral_eq_generalizedLaurentConstant hnk, ← map_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  simp only [generalizedCKSecondPart, mul_smul_comm, map_smul, smul_smul]
  congr 1
  rw [one_add_div_sq_rpow_neg hρ, ← mul_assoc, inv_mul_rpow_eq_rpow_mul_pow hρ, mul_assoc]

/-- **The first part has no Laurent coefficient** [DSS92, II.5.4, Examples 5.4.3 (3),
pp. 278–279], `q = 1`: for `n + 2k ≥ 2`, `φ` continuous and `R > 0`,
`ρ^{k+n−1} ∫_{−R}^{R} φ(t) f¹_ρ(t) dt → 0` as `ρ → 0+`, in coordinates. -/
theorem tendsto_integral_mul_generalizedCKFirstPart {k : ℕ} (hnk : 2 ≤ n + 2 * k)
    (P : CliffordPolynomial n) (ξ : EuclideanPoint n) {φ : ℝ → EuclideanCliffordAlgebra n}
    (hφ : Continuous fun t => 𝔈 (φ t)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ρ : ℝ => ρ ^ ((k : ℝ) + n - 1) •
        ∫ t in Ioo (-R) R, 𝔈 (φ t * generalizedCKFirstPart k P ξ ρ t)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : (2 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
  obtain ⟨hK, h0⟩ := integrable_mul_one_add_sq_rpow_neg (a := ((n : ℝ) + 1) / 2 + k)
    (by linarith)
  have hlim := tendsto_integral_inv_mul_comp_div_smul hK
    (φ := fun t => 𝔈 (φ t * cliffordPolynomialRealize n P ξ))
    (continuous_coord_mul_const hφ _) hR
  rw [h0, zero_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  simp only [generalizedCKFirstPart, mul_smul_comm, map_smul, smul_smul]
  congr 1
  rw [one_add_div_sq_rpow_neg hρ]
  have e := inv_mul_inv_mul_rpow_eq_rpow_mul_pow (n := n) hρ k
  calc ρ⁻¹ * (t / ρ * (ρ ^ (2 * (((n : ℝ) + 1) / 2 + k)) * (t ^ 2 + ρ ^ 2) ^
        (-(((n : ℝ) + 1) / 2 + k))))
      = t * (ρ⁻¹ * ρ⁻¹ * ρ ^ (2 * (((n : ℝ) + 1) / 2 + k))) *
          (t ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)) := by
        field_simp
    _ = _ := by rw [e]; ring

/-- **The Laurent coefficient of the generalized Cauchy kernel**
[DSS92, II.5.4, Examples 5.4.3 (1), (3), pp. 277–279; Theorem 5.4.2, p. 276], `q = 1`:
for `Pₖ` homogeneous of degree `k`, `|ξ| = 1`, `n + 2k ≥ 2`, `φ` continuous and `R > 0`,
`ρ^{k+n−1} ∫_{−R}^{R} φ(t) Eₖ(t, ρξ) dt → −c_{n,k} φ(0) ξ Pₖ(ξ)` as `ρ → 0+`, in coordinates:
only the part `−ξ f²` survives, with Laurent coefficient `c_{n,k} δ ⊗ Pₖ`. -/
theorem tendsto_integral_mul_generalizedCauchyKernel {k : ℕ} (hnk : 2 ≤ n + 2 * k)
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousCliffordSubmodule n k)
    {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1) {φ : ℝ → EuclideanCliffordAlgebra n}
    (hφ : Continuous fun t => 𝔈 (φ t)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ρ : ℝ => ρ ^ ((k : ℝ) + n - 1) •
        ∫ t in Ioo (-R) R, 𝔈 (φ t * generalizedCauchyKernel k P (t, ρ • ξ))) (𝓝[>] 0)
      (𝓝 (𝔈 (-(generalizedLaurentConstant n k •
        (φ 0 * (ιₙ ξ * cliffordPolynomialRealize n P ξ)))))) := by
  have h1 := tendsto_integral_mul_generalizedCKFirstPart hnk P ξ hφ hR
  have hφ' : Continuous fun t => 𝔈 (φ t * ιₙ ξ) := continuous_coord_mul_const hφ _
  have h2 := tendsto_integral_mul_generalizedCKSecondPart (k := k) (by omega) P ξ hφ' hR
  have h := h1.sub h2
  rw [zero_sub, ← map_neg, mul_assoc] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hc : Continuous fun t : ℝ => (t ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)) :=
    (by fun_prop : Continuous fun t : ℝ => t ^ 2 + ρ ^ 2).rpow_const fun t =>
      Or.inl (by positivity)
  have i1 : IntegrableOn (fun t => 𝔈 (φ t * generalizedCKFirstPart k P ξ ρ t)) (Ioo (-R) R) := by
    refine (Continuous.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    simp only [generalizedCKFirstPart, mul_smul_comm, map_smul]
    exact ((continuous_id.mul continuous_const).mul hc).smul (continuous_coord_mul_const hφ _)
  have i2 : IntegrableOn (fun t => 𝔈 (φ t * ιₙ ξ * generalizedCKSecondPart k P ξ ρ t))
      (Ioo (-R) R) := by
    refine (Continuous.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    simp only [generalizedCKSecondPart, mul_smul_comm, map_smul]
    exact (continuous_const.mul hc).smul (continuous_coord_mul_const hφ' _)
  rw [← smul_sub, ← integral_sub i1 i2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  simp only [generalizedCauchyKernel_smul_unit hP hξ, mul_sub, mul_assoc, map_sub]

end CliffordAnalysis
