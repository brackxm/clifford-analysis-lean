/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentCoefficient
public import CliffordAnalysis.FunctionTheory.CauchyKernelTerms

/-!
# The Cauchy transform of order `k`

[DSS92, II.5.4, Theorem 5.4.4, p. 279; Examples 5.4.3 (2), (3), pp. 277–279], for a
one-dimensional axis, read in the `(x₀, x)` model. For `K ⊂ ℝ^q` compact, an analytic functional
`F ∈ A'(K; C)` and `Pₖ ∈ M⁺(p, k; C)`, the source defines the Cauchy transform of order `k` as
the convolution `C_k(F) = F ⋆ Q_k` with `Q_k(x + y) = −(1/A_m) (x + y)/|x + y|^{2k+m} Pₖ(x)`,
states that it is monogenic in `ℝ^m ∖ K`, and, convolving Example (3), that its generalized
Laurent coefficient is `L_k(C_k(F)) = Γ(k + p/2) Γ(m/2)/(Γ(p/2) Γ(k + m/2)) F ⊗ Pₖ(ξ)`, so that
`C_k` describes the inverse of `L_k`; for `k = 0`, `P = 1` it is Example (2), `L_0(F̂) = F`.

Here `q = 1`, `p = n`, the kernel is the library's `Eₖ(x₀, x) = x̄ Pₖ(x)/|x|^{n+1+2k}`
(`GeneralizedPower/GeneralizedCauchyKernel.lean`) and `F` is a continuous real density on `K = [a, b]`:

* **The transform**: `C_k(F)(x₀, x) = ∫_a^b F(s) Eₖ(x₀ − s, x) ds` (`generalizedCauchyTransform`),
  in coordinates.
* **Monogenicity**: for `Pₖ` homogeneous monogenic of degree `k` and `a ≤ b`, `C_k(F)` is
  monogenic off the segment `[a, b] × {0}` (`smoothCKMonogenicOnNhd_generalizedCauchyTransform`), by
  the Cauchy type integrals of `GeneralizedPower/CauchyTypeIntegral.lean` and a translation.
* **Vanishing at infinity**: for `n + k ≥ 1`, `Eₖ → 0` at infinity
  (`tendsto_generalizedCauchyKernel_cocompact`, by homogeneity of degree `−(n + k)`), and so does
  `C_k(F)` (`tendsto_generalizedCauchyTransform_cocompact`): `C_k(F) ∈ M_{l,0}(ℝ^{n+1} ∖ K)`, the
  space of II.5.3 in which the source places it.
* **The Laurent coefficient**: for `|ξ| = 1`, `n + 2k ≥ 2`, `φ` continuous and
  `[a, b] ⊂ (−R, R)`, as `ρ → 0+`,
  `ρ^{k+n−1} ∫_{−R}^{R} φ(t) C_k(F)(t, ρξ) dt → −c_{n,k} ∫_a^b F(s) φ(s) ξ Pₖ(ξ) ds`
  (`tendsto_integral_mul_generalizedCauchyTransform`), with `c_{n,k} = √π Γ(k + n/2)/Γ(k + (n+1)/2)`
  (`generalizedLaurentConstant`, positive for `n + 2k ≥ 1`, `generalizedLaurentConstant_pos`): only
  the part `−ξ f²` of `C_k(F)(t, ρξ) = f¹_ρ(t) − ξ f²_ρ(t)` survives, and the Laurent coefficient is
  `c_{n,k} F ⊗ Pₖ`.
* **`C_k` is injective**: for `a < b` and `Pₖ(ξ) ≠ 0`, if `C_k(F)` and `C_k(G)` agree at the
  points `(t, ρξ)`, `|t| < R`, `0 < ρ < δ`, then `F = G` on `[a, b]`
  (`eqOn_of_generalizedCauchyTransform_eq`): testing against `φ = F − G` gives
  `c_{n,k} (∫_a^b (F − G)²) ξ Pₖ(ξ) = 0`.

## The argument

Fubini turns the pairing into `∫_a^b F(s) (∫_{−R}^{R} φ(t) Eₖ(t − s, ρξ) dt) ds`; with
`Eₖ(u, ρξ) = f¹_ρ(u) − ξ f²_ρ(u)` (`generalizedCauchyKernel_smul_unit`), `ρ^{k+n−1} f^i_ρ(u)` is
`ρ⁻¹ K_i(u/ρ) Pₖ(ξ)` for `K₁(v) = v (1 + v²)^{−a}`, `K₂(v) = (1 + v²)^{−a}`,
`a = (n + 1)/2 + k` (`rpow_mul_generalizedCKFirstCoeff`, `rpow_mul_generalizedCKSecondCoeff`,
`rpow_smul_coord_mul_generalizedCauchyKernel`). The inner integrals are approximate
identities about the interior point `s` (`tendsto_integral_Ioo_inv_mul_comp_sub_div_smul`),
bounded by `(∫ |K_i|) sup |φ|` uniformly in `s` and `ρ`
(`norm_integral_Ioo_inv_mul_comp_sub_div_smul_le`), and dominated convergence in `s` concludes,
with `∫ K₁ = 0` and `∫ K₂ = c_{n,k}` from `GeneralizedTaylor/LaurentCoefficient.lean`.

## Deviations from the source

The source's `F` is an analytic functional on a compact `K ⊂ ℝ^q`; here `q = 1`, `K = [a, b]` and
`F` is a continuous real density (a complex or Clifford-valued density on the left would break left
monogenicity; the source's `F` is scalar). The kernel is `Eₖ`, without the factor `−1/A_m`, so the
constant is `c_{n,k}`, which with `1/A_{n+1}` is the source's constant times `1/A_n` (as in
`GeneralizedTaylor/LaurentCoefficient.lean`). The test functions are continuous on `ℝ`,
Clifford-valued, the neighbourhood `U` of `K` is an interval `(−R, R)`, the limit is taken pointwise
in `ξ` before the integration over `S^{n−1}`, and the weak topology of the analytic functionals
`A'(U, M_r^+(p, k; C))` is not formalized. "`C_k` describes the inverse of `L_k`" is read as
injectivity of `F ↦ C_k(F)` through its Laurent coefficient. That `C_k(F)` is a generalized Laurent
function of order `k` in the sense of Definition 5.3.3 (the duality of Theorem 5.3.2 and the
splittings (5.2), (5.3)) is not formalized, nor is Theorem 5.4.5. The separate weak limits of the
two parts `C¹`, `C²`, the hypotheses of Theorem 5.4.2, are
`GeneralizedTaylor/CauchyTransformParts.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## An approximate identity about an interior point -/

section ApproximateIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The substitution `t = s + ρu` on `(c, d)`. -/
theorem integral_Ioo_inv_mul_comp_sub_div_smul {K : ℝ → ℝ} {φ : ℝ → E} {c d s ρ : ℝ}
    (hρ : 0 < ρ) :
    ∫ t in Ioo c d, (ρ⁻¹ * K ((t - s) / ρ)) • φ t =
      ∫ u, K u • (Ioo c d).indicator φ (s + ρ * u) := by
  rw [← integral_indicator measurableSet_Ioo]
  set g : ℝ → E := fun u => K u • (Ioo c d).indicator φ (s + ρ * u)
  have h := Measure.integral_comp_div g ρ
  have h' := integral_sub_right_eq_self (μ := volume) (fun x => g (x / ρ)) s
  rw [abs_of_pos hρ] at h
  have e : ∀ t, (Ioo c d).indicator (fun t => (ρ⁻¹ * K ((t - s) / ρ)) • φ t) t =
      ρ⁻¹ • g ((t - s) / ρ) := fun t => by
    simp only [g]
    rw [mul_div_cancel₀ _ hρ.ne', add_sub_cancel, Set.indicator_smul_apply, smul_smul]
  simp_rw [e]
  rw [integral_smul, h', h, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

/-- **The bound of the approximate identity**: for `ρ > 0` and `‖φ‖ ≤ M` on `[c, d]`,
`‖∫_c^d ρ⁻¹ K((t − s)/ρ) φ(t) dt‖ ≤ (∫ |K|) M`. -/
theorem norm_integral_Ioo_inv_mul_comp_sub_div_smul_le {K : ℝ → ℝ} (hK : Integrable K)
    {φ : ℝ → E} {c d s ρ M : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc c d, ‖φ t‖ ≤ M) :
    ‖∫ t in Ioo c d, (ρ⁻¹ * K ((t - s) / ρ)) • φ t‖ ≤ (∫ u, |K u|) * M := by
  rw [integral_Ioo_inv_mul_comp_sub_div_smul hρ, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hK.abs.mul_const M) (Eventually.of_forall fun u => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases h : s + ρ * u ∈ Ioo c d
  · rw [Set.indicator_of_mem h]; exact hM _ (Ioo_subset_Icc_self h)
  · rw [Set.indicator_of_notMem h, norm_zero]; exact hM0

/-- **An approximate identity about an interior point**: for `K` integrable on `ℝ`, `φ`
continuous and `c < s < d`, `∫_c^d ρ⁻¹ K((t − s)/ρ) φ(t) dt → (∫ K) φ(s)` as `ρ → 0+`. -/
theorem tendsto_integral_Ioo_inv_mul_comp_sub_div_smul [CompleteSpace E] {K : ℝ → ℝ}
    (hK : Integrable K) {φ : ℝ → E} (hφ : Continuous φ) {c d s : ℝ} (hs : s ∈ Ioo c d) :
    Tendsto (fun ρ => ∫ t in Ioo c d, (ρ⁻¹ * K ((t - s) / ρ)) • φ t) (𝓝[>] 0)
      (𝓝 ((∫ u, K u) • φ s)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hM' : ∀ ρ u, ‖(Ioo c d).indicator φ (s + ρ * u)‖ ≤ M := fun ρ u => by
    by_cases h : s + ρ * u ∈ Ioo c d
    · rw [Set.indicator_of_mem h]; exact hM _ (Ioo_subset_Icc_self h)
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact (norm_nonneg _).trans (hM s (Ioo_subset_Icc_self hs))
  have hlim : Tendsto (fun ρ => ∫ u, K u • (Ioo c d).indicator φ (s + ρ * u)) (𝓝[>] 0)
      (𝓝 (∫ u, K u • φ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |K u| * M) ?_ ?_
      (hK.abs.mul_const M) ?_
    · refine Eventually.of_forall fun ρ => hK.aestronglyMeasurable.smul ?_
      have : (fun u => (Ioo c d).indicator φ (s + ρ * u)) =
          ((fun u => s + ρ * u) ⁻¹' Ioo c d).indicator (fun u => φ (s + ρ * u)) := by
        ext u; simp [Set.indicator]
      rw [this]
      exact ((hφ.comp (by fun_prop)).aestronglyMeasurable).indicator
        (measurableSet_Ioo.preimage (by fun_prop))
    · refine Eventually.of_forall fun ρ => Eventually.of_forall fun u => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM' ρ u) (abs_nonneg _)
    · refine Eventually.of_forall fun u => ?_
      refine Tendsto.const_smul ?_ (K u)
      have h0 : Tendsto (fun ρ : ℝ => s + ρ * u) (𝓝[>] 0) (𝓝 s) :=
        ((by fun_prop : Continuous fun ρ : ℝ => s + ρ * u).tendsto' 0 s (by simp)).mono_left
          nhdsWithin_le_nhds
      have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
          (Ioo c d).indicator φ (s + ρ * u) = φ (s + ρ * u) :=
        (h0.eventually (Ioo_mem_nhds hs.1 hs.2)).mono
          fun ρ (h : s + ρ * u ∈ Ioo c d) => Set.indicator_of_mem h φ
      exact Tendsto.congr' (EventuallyEq.symm hev) ((hφ.tendsto s).comp h0)
  rw [integral_smul_const] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (integral_Ioo_inv_mul_comp_sub_div_smul hρ).symm

end ApproximateIdentity

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The transform and its monogenicity -/

/-- **The Cauchy transform of order `k`** [DSS92, II.5.4, Theorem 5.4.4, p. 279] of a density
`F` on `[a, b]`: `C_k(F)(x₀, x) = ∫_a^b F(s) Eₖ(x₀ − s, x) ds`, in coordinates. -/
def generalizedCauchyTransform (k : ℕ) (P : CliffordPolynomial n) (F : ℝ → ℝ) (a b : ℝ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ s in a..b, F s • ckCoordinates (generalizedCauchyKernel k P) (p.1 - s, p.2))

/-- **The Cauchy transform of order `k` is monogenic off its support**
[DSS92, II.5.4, Theorem 5.4.4, p. 279]: for `Pₖ` homogeneous monogenic of degree `k`, `F`
continuous on `[a, b]` and `a ≤ b`, `C_k(F)` is monogenic off the segment `[a, b] × {0}`. -/
theorem smoothCKMonogenicOnNhd_generalizedCauchyTransform {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) :
    SmoothCKMonogenicOnNhd (generalizedCauchyTransform k P F a b)
      ((fun s => (s, (0 : EuclideanPoint n))) '' Icc a b)ᶜ := by
  have hf : ContinuousOn (fun t => F (a + t)) (Icc 0 (b - a)) :=
    hF.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := smoothCKMonogenicOnNhd_cauchyTypeIntegral hP (sub_nonneg.2 hab) hf (-1)
  intro p hp
  have hp' : p - ((a, 0) : ℝ × EuclideanPoint n) ∈ (axisSegment n (-1) (b - a))ᶜ := by
    rintro ⟨t, ht, he⟩
    refine hp ⟨a + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h1 h2
    refine Prod.ext ?_ h2
    simp only
    linarith
  refine (h _ hp').comp_sub.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  simp only [generalizedCauchyTransform, Prod.fst_sub, Prod.snd_sub, sub_zero]
  congr 1
  have e := intervalIntegral.integral_comp_add_left (a := 0) (b := b - a)
    (fun s => F s • ckCoordinates (generalizedCauchyKernel k P) (q.1 - s, q.2)) a
  rw [add_zero, add_sub_cancel] at e
  rw [← e]
  congr 1
  funext t
  simp only [show q.1 - a + -1 * t = q.1 - (a + t) by ring]

/-- **The generalized Cauchy kernel vanishes at infinity**: for `Pₖ` homogeneous monogenic of
degree `k` and `n + k ≥ 1`, `Eₖ → 0` at infinity, in coordinates. -/
theorem tendsto_generalizedCauchyKernel_cocompact {k : ℕ} (hnk : 1 ≤ n + k)
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    Tendsto (ckCoordinates (generalizedCauchyKernel k P)) (cocompact _) (𝓝 0) := by
  have hhom := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have h1 : (1 : ℝ) ≤ n + k := by exact_mod_cast hnk
  refine tendsto_ckCoordinates_cocompact_of_homogeneous
    (fun p hp => (smoothCKMonogenicOnNhd_generalizedCauchyKernel hP p
        hp).1.continuousAt.continuousWithinAt)
    (s := (n : ℝ) + k) (by linarith) fun t ht p _ => generalizedCauchyKernel_smul hhom ht p

/-- **The Cauchy transform of order `k` vanishes at infinity** [DSS92, II.5.4, Theorem 5.4.4,
p. 279, with II.5.3.2, `M_{l,0}(ℝ^m ∖ K; C)`, p. 272]: for `Pₖ` homogeneous monogenic of degree
`k`, `n + k ≥ 1`, `F` continuous on `[a, b]` and `a ≤ b`, `C_k(F) → 0` at infinity, in
coordinates. -/
theorem tendsto_generalizedCauchyTransform_cocompact {k : ℕ} (hnk : 1 ≤ n + k)
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {F : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) :
    Tendsto (ckCoordinates (generalizedCauchyTransform k P F a b)) (cocompact _) (𝓝 0) := by
  have hE := tendsto_generalizedCauchyKernel_cocompact hnk hP
  have hFi : IntervalIntegrable (fun s => |F s|) volume a b :=
    (hF.abs).intervalIntegrable_of_Icc hab
  set B : ℝ := (∫ s in a..b, |F s|) + 1 with hB
  have hB0 : 0 < B := by
    linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun s _ => abs_nonneg (F s)]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hL := (Metric.tendsto_nhds.1 hE) (ε / B) (div_pos hε hB0)
  obtain ⟨L, hLc, hLs⟩ := mem_cocompact.1 hL
  set L' : Set (ℝ × EuclideanPoint n) :=
    (fun q : (ℝ × EuclideanPoint n) × ℝ => q.1 + ((q.2, 0) : ℝ × EuclideanPoint n)) ''
      (L ×ˢ Icc a b) with hL'
  have hL'c : IsCompact L' := (hLc.prod isCompact_Icc).image (by fun_prop)
  refine mem_cocompact.2 ⟨L', hL'c, fun p hp => ?_⟩
  have hoff : ∀ s ∈ Icc a b, ((p.1 - s, p.2) : ℝ × EuclideanPoint n) ∉ L := fun s hs hmem =>
    hp ⟨((p.1 - s, p.2), s), ⟨hmem, hs⟩, by simp only [Prod.mk_add_mk, add_zero, sub_add_cancel]⟩
  have hbd : ∀ s ∈ Icc a b,
      ‖F s • ckCoordinates (generalizedCauchyKernel k P) (p.1 - s, p.2)‖ ≤ |F s| * (ε / B) :=
          fun s hs => by
    have h := hLs (hoff s hs)
    simp only [Set.mem_ofPred_eq, dist_zero_right] at h
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
  have hnorm : ‖∫ s in a..b, F s • ckCoordinates (generalizedCauchyKernel k P) (p.1 - s, p.2)‖ ≤
      ∫ s in a..b, |F s| * (ε / B) :=
    intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun s hs => hbd s (Ioc_subset_Icc_self hs)) (hFi.mul_const _)
  rw [intervalIntegral.integral_mul_const] at hnorm
  simp only [Set.mem_ofPred_eq, dist_zero_right]
  rw [show ckCoordinates (generalizedCauchyTransform k P F a b) p =
      ∫ s in a..b, F s • ckCoordinates (generalizedCauchyKernel k P) (p.1 - s, p.2) by
    simp [ckCoordinates, generalizedCauchyTransform]]
  calc _ ≤ (∫ s in a..b, |F s|) * (ε / B) := hnorm
    _ < B * (ε / B) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hB0)
    _ = ε := by field_simp

/-! ## The generalized Laurent coefficient -/

/-- Continuous functions are integrable for products of restrictions to bounded sets. -/
theorem integrable_prod_restrict_of_continuous {V : Type*} [NormedAddCommGroup V]
    {g : ℝ × ℝ → V} (hg : Continuous g) {S T : Set ℝ} {a b c d : ℝ} (hS : S ⊆ Icc a b)
    (hT : T ⊆ Icc c d) : Integrable g ((volume.restrict S).prod (volume.restrict T)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono hS hT)

/-- The second coefficient: `ρ^{k+n−1} ρ^{k+1} (u² + ρ²)^{−a} = ρ⁻¹ (1 + (u/ρ)²)^{−a}`,
`a = (n + 1)/2 + k`, for `ρ > 0`. -/
theorem rpow_mul_generalizedCKSecondCoeff {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    ρ ^ ((k : ℝ) + n - 1) * (ρ ^ (k + 1) * (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
      = ρ⁻¹ * (1 + (u / ρ) ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)) := by
  rw [one_add_div_sq_rpow_neg hρ, ← mul_assoc ρ⁻¹, inv_mul_rpow_eq_rpow_mul_pow hρ k,
    mul_assoc]

/-- The first coefficient: `ρ^{k+n−1} u ρᵏ (u² + ρ²)^{−a} = ρ⁻¹ (u/ρ) (1 + (u/ρ)²)^{−a}`,
`a = (n + 1)/2 + k`, for `ρ > 0`. -/
theorem rpow_mul_generalizedCKFirstCoeff {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    ρ ^ ((k : ℝ) + n - 1) * (u * ρ ^ k * (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
      = ρ⁻¹ * (u / ρ * (1 + (u / ρ) ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) := by
  rw [one_add_div_sq_rpow_neg hρ]
  have e := inv_mul_inv_mul_rpow_eq_rpow_mul_pow (n := n) hρ k
  calc ρ ^ ((k : ℝ) + n - 1) * (u * ρ ^ k * (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))
      = u * (ρ⁻¹ * ρ⁻¹ * ρ ^ (2 * (((n : ℝ) + 1) / 2 + k))) *
          (u ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)) := by rw [e]; ring
    _ = _ := by field_simp

/-- **`Eₖ(u, ρξ)` against the two kernels**: for `Pₖ` homogeneous of degree `k`, `|ξ| = 1` and
`ρ > 0`, `ρ^{k+n−1} x Eₖ(u, ρξ) = ρ⁻¹ K₁(u/ρ) x Pₖ(ξ) − ρ⁻¹ K₂(u/ρ) x ξ Pₖ(ξ)`, in coordinates,
with `K₁(v) = v (1 + v²)^{−a}`, `K₂(v) = (1 + v²)^{−a}`, `a = (n + 1)/2 + k`. -/
theorem rpow_smul_coord_mul_generalizedCauchyKernel {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {ξ : EuclideanPoint n}
    (hξ : euclideanNormSq ξ = 1) {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanCliffordAlgebra n)
    (u : ℝ) :
    ρ ^ ((k : ℝ) + n - 1) • 𝔈 (x * generalizedCauchyKernel k P (u, ρ • ξ)) =
      (ρ⁻¹ * (u / ρ * (1 + (u / ρ) ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k)))) •
          𝔈 (x * cliffordPolynomialRealize n P ξ) -
        (ρ⁻¹ * (1 + (u / ρ) ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) •
          𝔈 (x * (ιₙ ξ * cliffordPolynomialRealize n P ξ)) := by
  rw [generalizedCauchyKernel_smul_unit hP hξ]
  simp only [generalizedCKFirstPart, generalizedCKSecondPart, mul_sub, mul_smul_comm, map_sub,
      map_smul, smul_sub,
    smul_smul]
  rw [rpow_mul_generalizedCKFirstCoeff hρ, rpow_mul_generalizedCKSecondCoeff hρ]

/-- **The generalized Laurent coefficient of the Cauchy transform of order `k`**
[DSS92, II.5.4, Theorem 5.4.4, p. 279; Examples 5.4.3 (2), (3), pp. 277–279], `q = 1`: for
`Pₖ` homogeneous monogenic of degree `k`, `|ξ| = 1`, `n + 2k ≥ 2`, `F` and `φ` continuous and
`[a, b] ⊂ (−R, R)`, as `ρ → 0+`,
`ρ^{k+n−1} ∫_{−R}^{R} φ(t) C_k(F)(t, ρξ) dt → −c_{n,k} ∫_a^b F(s) φ(s) ξ Pₖ(ξ) ds`,
in coordinates: the Laurent coefficient of `C_k(F)` is `c_{n,k} F ⊗ Pₖ`. -/
theorem tendsto_integral_mul_generalizedCauchyTransform {k : ℕ} (hnk : 2 ≤ n + 2 * k)
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1) {F : ℝ → ℝ} (hF : Continuous F)
    {φ : ℝ → EuclideanCliffordAlgebra n} (hφ : Continuous fun t => 𝔈 (φ t)) {a b R : ℝ}
    (hab : a ≤ b) (haR : -R < a) (hbR : b < R) :
    Tendsto (fun ρ : ℝ => ρ ^ ((k : ℝ) + n - 1) •
        ∫ t in Ioo (-R) R, 𝔈 (φ t * generalizedCauchyTransform k P F a b (t, ρ • ξ))) (𝓝[>] 0)
      (𝓝 (-generalizedLaurentConstant n k •
        ∫ s in a..b, F s • 𝔈 (φ s * (ιₙ ξ * cliffordPolynomialRealize n P ξ)))) := by
  have hhom := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have h1 : (2 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
  set α : ℝ := ((n : ℝ) + 1) / 2 + k with hα
  set K₁ : ℝ → ℝ := fun v => v * (1 + v ^ 2) ^ (-α) with hK₁
  set K₂ : ℝ → ℝ := fun v => (1 + v ^ 2) ^ (-α) with hK₂
  obtain ⟨iK₁, zK₁⟩ := integrable_mul_one_add_sq_rpow_neg (a := α) (by rw [hα]; linarith)
  have iK₂ := integrable_one_add_sq_rpow_neg (a := α) (by rw [hα]; linarith)
  have zK₂ : ∫ v, K₂ v = generalizedLaurentConstant n k :=
      integral_eq_generalizedLaurentConstant (by omega)
  have cK₂ : Continuous K₂ :=
    (by fun_prop : Continuous fun v : ℝ => 1 + v ^ 2).rpow_const fun v =>
      Or.inl (by positivity)
  have cK₁ : Continuous K₁ := continuous_id.mul cK₂
  set A : ℝ → EuclideanCliffordCoordinates n :=
    fun t => 𝔈 (φ t * cliffordPolynomialRealize n P ξ) with hA
  set B : ℝ → EuclideanCliffordCoordinates n :=
    fun t => 𝔈 (φ t * (ιₙ ξ * cliffordPolynomialRealize n P ξ)) with hB
  have cA : Continuous A := continuous_coord_mul_const hφ _
  have cB : Continuous B := continuous_coord_mul_const hφ _
  set G : ℝ → ℝ × ℝ → EuclideanCliffordCoordinates n := fun ρ q =>
    F q.1 • ((ρ⁻¹ * K₁ ((q.2 - q.1) / ρ)) • A q.2 - (ρ⁻¹ * K₂ ((q.2 - q.1) / ρ)) • B q.2)
    with hG
  have cG : ∀ ρ, Continuous (G ρ) := fun ρ => by
    have hq : Continuous fun q : ℝ × ℝ => (q.2 - q.1) / ρ := by fun_prop
    exact (hF.comp continuous_fst).smul
      (((continuous_const.mul (cK₁.comp hq)).smul (cA.comp continuous_snd)).sub
        ((continuous_const.mul (cK₂.comp hq)).smul (cB.comp continuous_snd)))
  have hsub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have hsubR : Ioo (-R) R ⊆ Icc (-R) R := Ioo_subset_Icc_self
  -- the kernel is continuous off the axis
  have hξ0 : ξ ≠ 0 := by
    rintro rfl; simp [euclideanNormSq] at hξ
  have cE : ∀ ρ : ℝ, 0 < ρ →
      Continuous fun s : ℝ => ckCoordinates (generalizedCauchyKernel k P) (s, ρ • ξ) := fun ρ hρ =>
    continuous_iff_continuousAt.2 fun s => by
      have hp : ((s, ρ • ξ) : ℝ × EuclideanPoint n) ≠ 0 := fun h =>
        smul_ne_zero hρ.ne' hξ0 (congrArg Prod.snd h)
      exact ContinuousAt.comp (f := fun s : ℝ => ((s, ρ • ξ) : ℝ × EuclideanPoint n))
        (smoothCKMonogenicOnNhd_generalizedCauchyKernel hP _ hp).1.continuousAt (by fun_prop)
  -- Step 1: the pairing is the double integral of `G`
  have hE : ∀ ρ : ℝ, 0 < ρ → ρ ^ ((k : ℝ) + n - 1) •
      ∫ t in Ioo (-R) R, 𝔈 (φ t * generalizedCauchyTransform k P F a b (t, ρ • ξ)) =
        ∫ s in Ioc a b, ∫ t in Ioo (-R) R, G ρ (s, t) := fun ρ hρ => by
    have hin : ∀ t, 𝔈 (φ t * generalizedCauchyTransform k P F a b (t, ρ • ξ)) =
        ∫ s in a..b, F s • 𝔈 (φ t * generalizedCauchyKernel k P (t - s, ρ • ξ)) := fun t => by
      have hc : Continuous fun s : ℝ =>
          F s • ckCoordinates (generalizedCauchyKernel k P) (t - s, ρ • ξ) :=
        hF.smul ((cE ρ hρ).comp (by fun_prop))
      rw [generalizedCauchyTransform, show ∀ X, 𝔈 (φ t * (𝔈).symm X) =
        cliffordMulCoord n (𝔈 (φ t)) X from fun X => by simp [cliffordMulCoord_apply_coords],
        ← (cliffordMulCoord n (𝔈 (φ t))).intervalIntegral_comp_comm
          (hc.intervalIntegrable _ _)]
      congr 1
      funext s
      simp [cliffordMulCoord_apply_coords, ckCoordinates]
    simp_rw [hin]
    rw [← integral_smul]
    have e : ∀ t, ρ ^ ((k : ℝ) + n - 1) •
        ∫ s in a..b, F s • 𝔈 (φ t * generalizedCauchyKernel k P (t - s, ρ • ξ)) =
        ∫ s in Ioc a b, G ρ (s, t) := fun t => by
      rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le hab]
      congr 1
      funext s
      rw [smul_comm, rpow_smul_coord_mul_generalizedCauchyKernel hhom hξ hρ]
    simp_rw [e]
    exact integral_integral_swap (f := fun t s => G ρ (s, t))
      (integrable_prod_restrict_of_continuous ((cG ρ).comp continuous_swap) hsubR hsub)
  -- Step 2: the inner integrals
  set J₁ : ℝ → ℝ → EuclideanCliffordCoordinates n :=
    fun ρ s => ∫ t in Ioo (-R) R, (ρ⁻¹ * K₁ ((t - s) / ρ)) • A t with hJ₁
  set J₂ : ℝ → ℝ → EuclideanCliffordCoordinates n :=
    fun ρ s => ∫ t in Ioo (-R) R, (ρ⁻¹ * K₂ ((t - s) / ρ)) • B t with hJ₂
  have hJ : ∀ ρ s, ∫ t in Ioo (-R) R, G ρ (s, t) = F s • (J₁ ρ s - J₂ ρ s) := fun ρ s => by
    have hq : Continuous fun t : ℝ => (t - s) / ρ := by fun_prop
    have i1 : IntegrableOn (fun t => (ρ⁻¹ * K₁ ((t - s) / ρ)) • A t) (Ioo (-R) R) :=
      ((continuous_const.mul (cK₁.comp hq)).smul cA).integrableOn_Icc.mono_set hsubR
    have i2 : IntegrableOn (fun t => (ρ⁻¹ * K₂ ((t - s) / ρ)) • B t) (Ioo (-R) R) :=
      ((continuous_const.mul (cK₂.comp hq)).smul cB).integrableOn_Icc.mono_set hsubR
    rw [hJ₁, hJ₂, ← integral_sub i1 i2, ← integral_smul]
  obtain ⟨MA, hMA⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    cA.continuousOn
  obtain ⟨MB, hMB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    cB.continuousOn
  have h0R : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA 0 h0R)
  have hMB0 : 0 ≤ MB := (norm_nonneg _).trans (hMB 0 h0R)
  set C : ℝ := (∫ v, |K₁ v|) * MA + (∫ v, |K₂ v|) * MB with hC
  -- Step 3: dominated convergence in `s`
  have hlim : Tendsto (fun ρ => ∫ s in Ioc a b, ∫ t in Ioo (-R) R, G ρ (s, t)) (𝓝[>] 0)
      (𝓝 (∫ s in Ioc a b, F s • (-generalizedLaurentConstant n k • B s))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => |F s| * C) ?_ ?_
      ((hF.abs.mul continuous_const).integrableOn_Icc.mono_set hsub) ?_
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact (integrable_prod_restrict_of_continuous (cG ρ) hsub hsubR).integral_prod_left
        |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      refine Eventually.of_forall fun s => ?_
      rw [hJ, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
        (abs_nonneg _)
      · exact norm_integral_Ioo_inv_mul_comp_sub_div_smul_le iK₁ hρ hMA0 hMA
      · exact norm_integral_Ioo_inv_mul_comp_sub_div_smul_le iK₂ hρ hMB0 hMB
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      have hs' : s ∈ Ioo (-R) R := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp_rw [hJ]
      have l1 := tendsto_integral_Ioo_inv_mul_comp_sub_div_smul iK₁ cA hs'
      have l2 := tendsto_integral_Ioo_inv_mul_comp_sub_div_smul iK₂ cB hs'
      have l := (l1.sub l2).const_smul (F s)
      rwa [zK₁, zK₂, zero_smul, zero_sub, ← neg_smul] at l
  rw [intervalIntegral.integral_of_le hab, ← integral_smul]
  simp_rw [smul_comm (-generalizedLaurentConstant n k)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  exact (hE ρ hρ).symm

/-- `c_{n,k} > 0` for `n + 2k ≥ 1`. -/
theorem generalizedLaurentConstant_pos {n k : ℕ} (hnk : 1 ≤ n + 2 * k) : 0 <
    generalizedLaurentConstant n k := by
  have h : (1 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
  have h1 : (0 : ℝ) < k + n / 2 := by linarith
  have h2 : (0 : ℝ) < k + (n + 1) / 2 := by linarith
  exact div_pos (mul_pos (Real.sqrt_pos.2 pi_pos) (Gamma_pos_of_pos h1)) (Gamma_pos_of_pos h2)

/-- **The Cauchy transform of order `k` determines the density**
[DSS92, II.5.4, Theorem 5.4.4, p. 279, "the Cauchy transform of order `k` describes the inverse
of the map `L_k`"], `q = 1`: for `Pₖ` homogeneous monogenic of degree `k` with `Pₖ(ξ) ≠ 0`,
`|ξ| = 1`, `n + 2k ≥ 2`, `F`, `G` continuous and `[a, b] ⊂ (−R, R)`, if `C_k(F)` and `C_k(G)`
agree at the points `(t, ρξ)`, `|t| < R`, `0 < ρ < δ`, then `F = G` on `[a, b]`. -/
theorem eqOn_of_generalizedCauchyTransform_eq {k : ℕ} (hnk : 2 ≤ n + 2 * k)
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1)
    (hPξ : cliffordPolynomialRealize n P ξ ≠ 0) {F G : ℝ → ℝ} (hF : Continuous F)
    (hG : Continuous G) {a b R δ : ℝ} (hab' : a < b) (haR : -R < a) (hbR : b < R)
    (hδ : 0 < δ)
    (heq : ∀ t ∈ Ioo (-R) R, ∀ ρ ∈ Ioo 0 δ,
      generalizedCauchyTransform k P F a b (t, ρ • ξ) =
          generalizedCauchyTransform k P G a b (t, ρ • ξ)) :
    EqOn F G (Icc a b) := by
  have hab := hab'.le
  set w : EuclideanCliffordAlgebra n := ιₙ ξ * cliffordPolynomialRealize n P ξ with hw
  have hw0 : 𝔈 w ≠ 0 := fun h0 => by
    have hw' : w = 0 := (𝔈).injective (by rw [h0, map_zero])
    apply hPξ
    have hsq : ιₙ ξ * ιₙ ξ = -1 := by
      rw [ι_mul_ι_self, hξ, neg_smul, one_smul]
    calc cliffordPolynomialRealize n P ξ = -(ιₙ ξ * w) := by
          rw [hw, ← mul_assoc, hsq]; simp
      _ = 0 := by rw [hw', mul_zero, neg_zero]
  set φ : ℝ → EuclideanCliffordAlgebra n :=
    fun t => algebraMap ℝ (EuclideanCliffordAlgebra n) (F t - G t) with hφdef
  have hφB : ∀ t, 𝔈 (φ t * w) = (F t - G t) • 𝔈 w := fun t => by
    rw [hφdef, ← Algebra.smul_def, map_smul]
  have hφ : Continuous fun t => 𝔈 (φ t) := by
    have e : (fun t => 𝔈 (φ t)) = fun t => (F t - G t) • 𝔈 1 := funext fun t => by
      show 𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra n) (F t - G t)) = _
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
    rw [e]
    exact (hF.sub hG).smul continuous_const
  have lF := tendsto_integral_mul_generalizedCauchyTransform hnk hP hξ hF hφ hab haR hbR
  have lG := tendsto_integral_mul_generalizedCauchyTransform hnk hP hξ hG hφ hab haR hbR
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ ((k : ℝ) + n - 1) •
      ∫ t in Ioo (-R) R, 𝔈 (φ t * generalizedCauchyTransform k P F a b (t, ρ • ξ)) =
        ρ ^ ((k : ℝ) + n - 1) •
          ∫ t in Ioo (-R) R, 𝔈 (φ t * generalizedCauchyTransform k P G a b (t, ρ • ξ)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [heq t ht ρ hρ]
  have hu := tendsto_nhds_unique (lF.congr' hev) lG
  rw [← hw] at hu
  simp only [hφB, smul_smul] at hu
  have hc := (generalizedLaurentConstant_pos (n := n) (k := k) (by omega)).ne'
  have hu' := smul_right_injective _ (neg_ne_zero.2 hc) hu
  have hcont : Continuous fun s => (F s * (F s - G s)) • 𝔈 w := by fun_prop
  have hcont' : Continuous fun s => (G s * (F s - G s)) • 𝔈 w := by fun_prop
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
    (hcont'.intervalIntegrable _ _)] at hu'
  simp_rw [← sub_smul] at hu'
  rw [intervalIntegral.integral_smul_const, smul_eq_zero_iff_left hw0] at hu'
  have hsq : ∀ s, F s * (F s - G s) - G s * (F s - G s) = (F s - G s) ^ 2 := fun s => by ring
  simp_rw [hsq] at hu'
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab
    (Eventually.of_forall fun s => sq_nonneg (F s - G s))
    (((hF.sub hG).pow 2).intervalIntegrable _ _)).1 hu'
  have hO := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
    Ioo_subset_Ioc_self hae) isOpen_Ioo ((hF.sub hG).pow 2).continuousOn
    continuousOn_const
  have hO' : EqOn F G (Ioo a b) := fun s hs => by
    simpa only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero] using hO hs
  refine hO'.of_subset_closure hF.continuousOn hG.continuousOn Ioo_subset_Icc_self ?_
  rw [closure_Ioo hab'.ne]

end CliffordAnalysis
