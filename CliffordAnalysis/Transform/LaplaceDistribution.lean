/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierDistributionMonogenic
public import CliffordAnalysis.Transform.LaplaceModules

/-!
# The generalized Laplace transform of a tempered distribution

[BDS82, 31.6–31.9, pp. 256–257]. For `T ∈ S*_(l)(ℝᵐ; A)` vanishing in `B̊(0, R)` the source
introduces the cut-off kernels `E_{2,ε}(t, x) = α_ε(t) E₂(t, x)`, `α_ε` smooth, `0` on
`B(0, R − ε)` and `1` off `B(0, R − ε/2)`, notes that for `x` fixed they belong to
`S_(l)(ℝᵐ; A)` (31.7), defines `LT(x) = ⟨T_t, E_{2,ε}(t, x)⟩` on `x₀ > 0` and
`LT(x) = ⟨T_t, E_{1,ε}(t, x)⟩` on `x₀ < 0` (31.8), independent of `ε`, and states the estimate
`|LT(x)| ≤ C_ε (1 + |x₀|^{−k}) (1 + |x|²)^r e^{(ε − R)|x₀|}` (31.9).
Here, on the upper half-space and, by the same estimates, on the lower one:

* `exists_norm_iteratedFDerivWithin_le_of_homogeneous` — derivatives of a function homogeneous
  of degree `a` off the origin, of order `i ≥ a`, are bounded on `|t| ≥ ρ`;
  `exists_norm_iteratedFDerivWithin_euclideanNorm_le_of_le`,
  `exists_norm_iteratedFDerivWithin_inv_euclideanNorm_le` for `|t|` and `|t|⁻¹`;
* `norm_iteratedFDerivWithin_smul_le_of_le` — a Leibniz bound within a set;
* `cliffordExpUpperCoeffCoord`, `cliffordExpUpperCoeffCoord_eq`,
  `contDiffOn_cliffordExpUpperCoeffCoord`,
  `exists_norm_iteratedFDerivWithin_cliffordExpUpperCoeffCoord_le`,
  `cliffordExpUpper_coord_eq` — `E₂ = e^{−|t| x₀} ∑_S H_S B_S` [BDS82, 15.4] in coordinates, with
  `B_S` homogeneous of degree `0`, so with bounded derivatives on `|t| ≥ ρ`;
* `exists_norm_iteratedFDerivWithin_exp_euclideanNorm_le`,
  `exists_one_add_pow_mul_exp_le_of_le` — the derivatives of `e^{−|t| x₀}` and the weight
  `(1 + |t|)^N e^{−|t| x₀} ≤ C (1 + ρ)^N (1 + x₀⁻¹)^N e^{−ρ x₀}` on `|t| ≥ ρ`;
* `exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpUpper_le` — **the weighted estimates
  of the cut-off kernel** [BDS82, 31.7, pp. 256–257]: for `α` smooth, `0` on `|t| ≤ ρ`, with bounded
  derivatives,
  `(1 + ‖t‖)^N ‖D_t^i (α E₂)(t, x)‖ ≤ C (1 + x₀)^N (1 + x₀⁻¹)^N (1 + ‖x‖)^{N n} e^{−ρ x₀}` on all
  of `ℝⁿ`, `i ≤ N`, `x₀ > 0`: `α E₂(·, x)` lies in `S`;
* `exists_norm_iteratedFDeriv_le_of_eq_one` — a cut-off equal to `1` on `|t| ≥ r` has bounded
  derivatives (so `exists_laplaceCutoff`, `Transform/LaplaceModules.lean`, qualifies);
* `cliffordLaplaceUpperDist` — **the generalized Laplace transform** `LT(x) = ⟨T_t, α E₂(t, x)⟩`
  [BDS82, 31.8, p. 257];
* `exists_norm_cliffordLaplaceUpperDist_le` — **Theorem 31.9** on `x₀ > 0` for `T` tempered of
  order `k`: `‖LT(x)‖ ≤ C (1 + x₀)^k (1 + x₀⁻¹)^k (1 + ‖x‖)^{k n} e^{−ρ x₀}`;
* `cliffordLaplaceUpperDist_congr` — **the independence of the cut-off** [BDS82, 31.8, p. 257]
  for `T` vanishing in `B(0, R)`;
* `exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff` — the estimate for any kernel
  `α e^{−|t| y} ∑_S H_S b_S`, `y > 0`, with `b_S` as `B_S`, from which both halves follow;
* `cliffordExpLowerCoeffCoord`, `cliffordExpLowerCoeffCoord_eq`,
  `contDiffOn_cliffordExpLowerCoeffCoord`,
  `exists_norm_iteratedFDerivWithin_cliffordExpLowerCoeffCoord_le`, `cliffordExpLower_coord_eq`,
  `exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpLower_le`, `cliffordLaplaceLowerDist`,
  `exists_norm_cliffordLaplaceLowerDist_le`, `cliffordLaplaceLowerDist_congr` — **the lower
  half-space**: `E₁ = e^{|t| x₀} ∑_S H_S (−A_S)`, the weighted estimates of `α E₁` on `x₀ < 0`
  with `|x₀|` for `x₀`, Theorem 31.9 there, and the independence of the cut-off;
* `exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_growth`,
  `exists_norm_iteratedFDerivWithin_smul_le_of_homogeneous_one`,
  `exists_norm_iteratedFDerivWithin_euclideanNorm_smul_le`, `hasDerivAt_cliffordExpUpper_fst`,
  `exists_weighted_norm_iteratedFDeriv_cutoff_fst_cliffordExpUpper_le` — towards the
  monogenicity of `LT`: the estimate for coefficients of linear growth (`g b`, `g` homogeneous of
  degree `1` with `|g(t)| ≤ |t|`, such as `|t|` or `tᵢ`), `∂₀ E₂ = −|t| E₂`, and the weighted
  estimates of `∂₀ (α E₂)`, with `(1 + x₀⁻¹)^{N + 1}`;
* `hasDerivAt_cliffordExpUpper_update`,
  `exists_weighted_norm_iteratedFDeriv_cutoff_update_cliffordExpUpper_le` — the same for the
  spatial derivatives: `∂ᵢ E₂ = e^{−|t| x₀} ∑_S H_S (±tᵢ) B_{S △ {i}}` and the weighted estimates
  of `α ∂ᵢ E₂`, so every first `x`-derivative of the kernel lies in `S` with these bounds.

## Deviations from the source

* `T ∈ S*_(l)(ℝᵐ; A)` is replaced by the estimate it is used through: `‖T w‖ ≤ C M` whenever
  `(1 + ‖t‖)^k ‖D^i w(t)‖ ≤ M` on `ℝⁿ` for `i ≤ k`, `w` smooth (a tempered distribution has such
  a finite order; the step from the topology of `S` is not formalized). "`T = 0` in `B̊(0, R)`" is
  `T w = 0` for smooth `w` vanishing on `|t| ≥ r` for some `r < R`. `T` acts on functions in
  Clifford coordinates; its linearity is used only as `T(w₁ − w₂) = T w₁ − T w₂`.
* The cut-off is any smooth `α` vanishing on `|t| ≤ ρ` with bounded derivatives; the source's
  `α_ε` is such an `α` with `ρ = R − ε` (`exists_laplaceCutoff`,
  `exists_norm_iteratedFDeriv_le_of_eq_one`).
* The bound of 31.9 carries the extra factor `(1 + x₀)^k`, which `e^{−ρ x₀}` absorbs at the cost
  of any `ε' > 0` in the exponent (take `ρ = R − ε/2` and `ε' = ε/2`); `(1 + x₀⁻¹)^k` is the
  source's `1 + |x₀|^{−k}` up to `2^k`, and `(1 + ‖x‖)^{k n}` its `(1 + |x|²)^r`, with the sup
  norms of `ℝⁿ`.
* The two halves are separate functions (`cliffordLaplaceUpperDist` on `x₀ > 0`,
  `cliffordLaplaceLowerDist` on `x₀ < 0`) rather than one `LT` defined by cases. The claim of 31.8
  that `LT` is left monogenic in `ℝ^{m+1}_±` is `Transform/LaplaceDistributionMonogenic.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Nat

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Homogeneous functions off the origin -/

/-- **Derivatives of homogeneous functions are bounded away from the origin**: for `f` smooth off
the origin with `f(c t) = cᵃ f(t)`, `c > 0`, and `a ≤ i`, the `i`-th derivative of `f` is bounded
on `|t| ≥ ρ`, `ρ > 0`; at `t = c u`, `|u| = ρ`, it is `c^{a − i}` times the one at `u`. -/
theorem exists_norm_iteratedFDerivWithin_le_of_homogeneous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanPoint n → F}
    (hf : ContDiffOn ℝ ∞ f {t | t ≠ 0}) {a : ℤ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ t, f (c • t) = c ^ a • f t) {i : ℕ} (hai : a ≤ i) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ B, 0 ≤ B ∧ ∀ t, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ i f {t | t ≠ 0} t‖ ≤ B := by
  set U : Set (EuclideanPoint n) := {t | t ≠ 0}
  have hU : UniqueDiffOn ℝ U := isOpen_ne.uniqueDiffOn
  have habs0 : euclideanNorm (0 : EuclideanPoint n) = 0 := by simp [euclideanNorm, euclideanNormSq]
  set S : Set (EuclideanPoint n) := {u | euclideanNorm u = ρ}
  have hS : IsCompact S := (isCompact_closedBall (0 : EuclideanPoint n) ρ).of_isClosed_subset
    (isClosed_eq continuous_euclideanNorm continuous_const) fun u hu => by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_euclideanNorm u).trans (le_of_eq hu)
  have hSU : S ⊆ U := fun u hu h0 => by
    have : euclideanNorm u = ρ := hu
    rw [h0, habs0] at this
    exact hρ.ne this
  obtain ⟨B0, hB0⟩ := hS.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hU).mono hSU)
  refine ⟨|B0|, abs_nonneg _, fun t ht => ?_⟩
  have ht0 : 0 < euclideanNorm t := hρ.trans_le ht
  have htU : t ∈ U := fun h0 => by rw [h0, habs0] at ht0; exact lt_irrefl _ ht0
  set c := euclideanNorm t / ρ
  have hc0 : 0 < c := div_pos ht0 hρ
  have hc1 : 1 ≤ c := (one_le_div hρ).2 ht
  set u := c⁻¹ • t
  have hu : u ∈ S := by
    change euclideanNorm (c⁻¹ • t) = ρ
    rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hc0)]
    simp only [c]
    field_simp
  set L : EuclideanPoint n →L[ℝ] EuclideanPoint n := c • ContinuousLinearMap.id ℝ _
  have hpre : L ⁻¹' U = U := by
    ext s
    simp [L, U, hc0.ne']
  have hLu : L u = t := by
    simp [L, u, smul_smul, inv_mul_cancel₀ hc0.ne']
  have key1 := L.iteratedFDerivWithin_comp_right hf hU (by rw [hpre]; exact hU)
    (show L u ∈ U from hLu ▸ htU) (i := i) (mod_cast le_top)
  have hcomp : f ∘ L = (c ^ a : ℝ) • f := by
    funext s
    simp [L, hhom c hc0 s]
  rw [hcomp, hpre, iteratedFDerivWithin_const_smul_apply
    ((hf (u) (hSU hu)).of_le (mod_cast le_top)) hU (hSU hu), hLu] at key1
  have hsmul : ((iteratedFDerivWithin ℝ i f U t).compContinuousLinearMap fun _ => L) =
      (c ^ i) • iteratedFDerivWithin ℝ i f U t := by
    ext v
    simp [L, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const]
  rw [hsmul] at key1
  have hnorm := congrArg norm key1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hc0 i),
    abs_of_pos (zpow_pos hc0 a)] at hnorm
  have hBu : ‖iteratedFDerivWithin ℝ i f U u‖ ≤ |B0| := (hB0 u hu).trans (le_abs_self _)
  have hca : c ^ a ≤ c ^ i := by
    have := zpow_le_zpow_right₀ hc1 hai
    simpa using this
  have hci : 0 < c ^ i := pow_pos hc0 i
  have : c ^ i * ‖iteratedFDerivWithin ℝ i f U t‖ ≤ c ^ i * |B0| := by
    rw [← hnorm]
    exact mul_le_mul hca hBu (norm_nonneg _) hci.le
  exact le_of_mul_le_mul_left this hci

/-- The derivatives of order `≥ 1` of `|t|` are bounded on `|t| ≥ ρ`. -/
theorem exists_norm_iteratedFDerivWithin_euclideanNorm_le_of_le {i : ℕ} (hi : 1 ≤ i) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ i (euclideanNorm (n := n)) {t | t ≠ 0} t‖ ≤ B :=
  exists_norm_iteratedFDerivWithin_le_of_homogeneous contDiffOn_euclideanNorm (a := 1)
    (fun c hc t => by rw [euclideanNorm_smul, abs_of_pos hc, zpow_one, smul_eq_mul])
    (by exact_mod_cast hi) hρ

@[deprecated (since := "2026-11-18")] alias exists_norm_iteratedFDerivWithin_euclideanAbs_le_of_le :=
  exists_norm_iteratedFDerivWithin_euclideanNorm_le_of_le

/-- The derivatives of `|t|⁻¹` are bounded on `|t| ≥ ρ`. -/
theorem exists_norm_iteratedFDerivWithin_inv_euclideanNorm_le (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ i (fun t => (euclideanNorm t)⁻¹) {t | t ≠ 0} t‖ ≤ B := by
  refine exists_norm_iteratedFDerivWithin_le_of_homogeneous
    (fun t ht => (contDiffAt_euclideanNorm ht).contDiffWithinAt.inv ?_) (a := -1)
    (fun c hc t => by
      show (euclideanNorm (c • t))⁻¹ = c ^ (-1 : ℤ) • (euclideanNorm t)⁻¹
      rw [smul_eq_mul]
      rw [euclideanNorm_smul, abs_of_pos hc, mul_inv, zpow_neg_one])
    (by omega) hρ
  have : 0 < euclideanNorm t := Real.sqrt_pos.2 (sum_sq_pos_of_ne_zero ht)
  exact this.ne'

@[deprecated (since := "2026-11-18")] alias exists_norm_iteratedFDerivWithin_inv_euclideanAbs_le :=
  exists_norm_iteratedFDerivWithin_inv_euclideanNorm_le

/-! ## A Leibniz bound within a set -/

section Leibniz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- If the derivatives of order `≤ N` within `s` of `f` and `g` at `x` are bounded by `A` and
`B`, then `‖D^N (f • g)(x)‖ ≤ 2^N A B`. -/
theorem norm_iteratedFDerivWithin_smul_le_of_le {s : Set E} (hs : UniqueDiffOn ℝ s) {f : E → ℝ}
    {g : E → F} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) {x : E} (hx : x ∈ s)
    (N : ℕ) {A B : ℝ} (hA : ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ A)
    (hB : ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i g s x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ N (fun y => f y • g y) s x‖ ≤ 2 ^ N * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (norm_iteratedFDerivWithin_smul_le hf hg hs hx (mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s x‖ *
        ‖iteratedFDerivWithin ℝ (N - i) g s x‖
      ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hA i hi'
        · exact hB (N - i) (Nat.sub_le N i)
    _ = 2 ^ N * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose N

end Leibniz

/-! ## The derivatives of `α E₂(·, x)` -/

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The coefficients `B_S(t) = ½ [e_S − |t|⁻¹ ∑ⱼ ± tⱼ eⱼ e_{S △ {j}}]` in coordinates. -/
def cliffordExpUpperCoeffCoord (S : Finset (Fin n)) (t : EuclideanPoint n) :
    EuclideanCliffordCoordinates n :=
  (1 / 2 : ℝ) • (𝔈 (euclideanCliffordMonomial n S) - (euclideanNorm t)⁻¹ • cliffordExpOddCLM S t)

theorem cliffordExpUpperCoeffCoord_eq (S : Finset (Fin n)) (t : EuclideanPoint n) :
    𝔈 (cliffordExpUpperCoeff t S) = cliffordExpUpperCoeffCoord S t := by
  rw [cliffordExpUpperCoeff, cliffordExpUpperCoeffCoord, map_smul, map_sub, map_smul,
    cliffordExpOddCLM_apply]
  rfl

theorem contDiffOn_cliffordExpUpperCoeffCoord (S : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (cliffordExpUpperCoeffCoord (n := n) S) {t | t ≠ 0} := by
  have hinv : ContDiffOn ℝ ∞ (fun t : EuclideanPoint n => (euclideanNorm t)⁻¹) {t | t ≠ 0} :=
    fun t ht => (contDiffAt_euclideanNorm ht).contDiffWithinAt.inv
      (Real.sqrt_pos.2 (sum_sq_pos_of_ne_zero ht)).ne'
  exact (contDiffOn_const.sub (hinv.smul (cliffordExpOddCLM S).contDiff.contDiffOn)).const_smul _

/-- **The derivatives of `B_S` are bounded on `|t| ≥ ρ`**: `B_S` is homogeneous of degree `0`. -/
theorem exists_norm_iteratedFDerivWithin_cliffordExpUpperCoeffCoord_le (S : Finset (Fin n))
    (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ i (cliffordExpUpperCoeffCoord S) {t | t ≠ 0} t‖ ≤ B := by
  refine exists_norm_iteratedFDerivWithin_le_of_homogeneous
    (contDiffOn_cliffordExpUpperCoeffCoord S) (a := 0) (fun c hc t => ?_) (by omega) hρ
  rw [zpow_zero, one_smul, cliffordExpUpperCoeffCoord, cliffordExpUpperCoeffCoord, map_smul,
    euclideanNorm_smul, abs_of_pos hc, smul_smul]
  congr 2
  by_cases ht : euclideanNorm t = 0
  · rw [ht]; simp
  · field_simp

/-- **`E₂` in coordinates**: `E₂(t, x) = e^{−|t| x₀} ∑_S H_S(t, x) B_S(t)`. -/
theorem cliffordExpUpper_coord_eq (t : EuclideanPoint n) (x₀ : ℝ) (x : EuclideanPoint n) :
    𝔈 (cliffordExpUpper t (x₀, x)) = Real.exp (-(euclideanNorm t * x₀)) •
      ∑ S, cliffordExpCoeff t x S • cliffordExpUpperCoeffCoord S t := by
  rw [cliffordExpUpper_eq_sum, map_smul, map_sum]
  simp only [map_smul, cliffordExpUpperCoeffCoord_eq]
  rfl

/-- **The derivatives of `e^{−|t| x₀}` on `|t| ≥ ρ`**: for `x₀ ≥ 0` and `j ≤ N`,
`‖D^j e^{−|t| x₀}‖ ≤ N! (1 + x₀)^N D^N e^{−|t| x₀}`, `D` independent of `t` and `x₀`; by
Faà di Bruno and the bounds on the derivatives of `|t|`. -/
theorem exists_norm_iteratedFDerivWithin_exp_euclideanNorm_le (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D, 1 ≤ D ∧ ∀ x₀ : ℝ, 0 ≤ x₀ → ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t → ∀ j ≤ N,
      ‖iteratedFDerivWithin ℝ j (fun t => Real.exp (-(euclideanNorm t * x₀))) {t | t ≠ 0} t‖ ≤
        N ! * ((1 + x₀) ^ N * Real.exp (-(euclideanNorm t * x₀))) * D ^ N := by
  have hB : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t → 1 ≤ j →
      ‖iteratedFDerivWithin ℝ j (euclideanNorm (n := n)) {t | t ≠ 0} t‖ ≤ B := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨0, le_rfl, fun t _ h => absurd h (by norm_num)⟩
    · obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDerivWithin_euclideanNorm_le_of_le (n := n) hj hρ
      exact ⟨B, hB0, fun t ht _ => hB t ht⟩
  choose B hB0 hB using hB
  set D := 1 + ∑ j ∈ Finset.range (N + 1), B j
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), B j := Finset.sum_nonneg fun j _ => hB0 j
  have hD1 : 1 ≤ D := by linarith
  refine ⟨D, hD1, fun x₀ hx₀ t ht j hj => ?_⟩
  set U : Set (EuclideanPoint n) := {t | t ≠ 0}
  have hU : UniqueDiffOn ℝ U := isOpen_ne.uniqueDiffOn
  have htU : t ∈ U := fun h0 => by
    have : euclideanNorm t = 0 := by rw [h0]; simp [euclideanNorm, euclideanNormSq]
    linarith
  have hg : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-x₀ * s) := by fun_prop
  have ha_eq : (fun t : EuclideanPoint n => Real.exp (-(euclideanNorm t * x₀))) =
      (fun s : ℝ => Real.exp (-x₀ * s)) ∘ euclideanNorm (n := n) := by
    funext t; simp only [Function.comp_apply]; ring_nf
  have hC : ∀ i, i ≤ j → ‖iteratedFDerivWithin ℝ i (fun s : ℝ => Real.exp (-x₀ * s)) univ
      (euclideanNorm t)‖ ≤ (1 + x₀) ^ N * Real.exp (-(euclideanNorm t * x₀)) := by
    intro i hi
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _), abs_neg, abs_of_nonneg hx₀]
    have he : Real.exp (-x₀ * euclideanNorm t) = Real.exp (-(euclideanNorm t * x₀)) := by ring_nf
    rw [he]
    gcongr
    calc x₀ ^ i ≤ (1 + x₀) ^ i := pow_le_pow_left₀ hx₀ (by linarith) i
      _ ≤ (1 + x₀) ^ N := pow_le_pow_right₀ (by linarith) (hi.trans hj)
  have hD' : ∀ i, 1 ≤ i → i ≤ j →
      ‖iteratedFDerivWithin ℝ i (euclideanNorm (n := n)) U t‖ ≤ D ^ i := fun i h1 h2 => by
    calc _ ≤ B i := hB i t ht h1
      _ ≤ ∑ j ∈ Finset.range (N + 1), B j :=
          Finset.single_le_sum (f := B) (fun j _ => hB0 j) (Finset.mem_range.2 (by omega))
      _ ≤ D := by linarith
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  have h := norm_iteratedFDerivWithin_comp_le hg.contDiffOn contDiffOn_euclideanNorm
    (n := j) (by exact_mod_cast le_top) uniqueDiffOn_univ hU (mapsTo_univ _ _) htU hC hD'
  rw [← ha_eq] at h
  refine h.trans ?_
  have hc0 : 0 ≤ (1 + x₀) ^ N * Real.exp (-(euclideanNorm t * x₀)) := by positivity
  refine mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hc0)
    (pow_le_pow_right₀ hD1 hj) (by positivity) (by positivity)

@[deprecated (since := "2026-11-18")] alias exists_norm_iteratedFDerivWithin_exp_euclideanAbs_le :=
  exists_norm_iteratedFDerivWithin_exp_euclideanNorm_le

/-- `(1 + |t|)^N e^{−|t| x₀} ≤ C (1 + ρ)^N (1 + x₀⁻¹)^N e^{−ρ x₀}` on `|t| ≥ ρ`, `x₀ > 0`. -/
theorem exists_one_add_pow_mul_exp_le_of_le (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {ρ s x₀ : ℝ}, 0 ≤ ρ → ρ ≤ s → 0 < x₀ →
      (1 + s) ^ N * Real.exp (-(s * x₀)) ≤
        C * (1 + ρ) ^ N * (1 + x₀⁻¹) ^ N * Real.exp (-(ρ * x₀)) := by
  obtain ⟨Cw, hCw⟩ := exists_one_add_pow_le_exp one_pos N
  refine ⟨|Cw|, abs_nonneg _, fun {ρ s x₀} hρ hs hx₀ => ?_⟩
  set u := s - ρ
  have hu : 0 ≤ u := by simp only [u]; linarith
  have h1 : 1 + s ≤ (1 + ρ) * (1 + x₀⁻¹) * (1 + x₀ * u) := by
    have hinv : x₀⁻¹ * x₀ = 1 := inv_mul_cancel₀ hx₀.ne'
    have hi0 : 0 ≤ x₀⁻¹ := (inv_pos.2 hx₀).le
    have hxu : 0 ≤ x₀ * u := mul_nonneg hx₀.le hu
    have : s = ρ + u := by simp only [u]; ring
    rw [this]
    nlinarith [mul_nonneg hρ hi0, mul_nonneg hρ hxu, mul_nonneg hi0 hxu, mul_nonneg hρ hu,
      mul_nonneg (mul_nonneg hρ hi0) hxu]
  have h2 : (1 + x₀ * u) ^ N ≤ |Cw| * Real.exp (x₀ * u) := by
    have := hCw (x₀ * u) (mul_nonneg hx₀.le hu)
    rw [one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have h3 : Real.exp (-(s * x₀)) = Real.exp (-(ρ * x₀)) * Real.exp (-(x₀ * u)) := by
    rw [← Real.exp_add]; congr 1; simp only [u]; ring
  calc (1 + s) ^ N * Real.exp (-(s * x₀))
      ≤ ((1 + ρ) * (1 + x₀⁻¹) * (1 + x₀ * u)) ^ N * Real.exp (-(s * x₀)) := by
        gcongr; linarith
    _ = (1 + ρ) ^ N * (1 + x₀⁻¹) ^ N * Real.exp (-(ρ * x₀)) *
          ((1 + x₀ * u) ^ N * Real.exp (-(x₀ * u))) := by rw [h3, mul_pow, mul_pow]; ring
    _ ≤ (1 + ρ) ^ N * (1 + x₀⁻¹) ^ N * Real.exp (-(ρ * x₀)) *
          (|Cw| * Real.exp (x₀ * u) * Real.exp (-(x₀ * u))) := by gcongr
    _ = |Cw| * (1 + ρ) ^ N * (1 + x₀⁻¹) ^ N * Real.exp (-(ρ * x₀)) := by
        rw [mul_assoc |Cw|, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring

/-- The common form of the weighted estimates: coefficients `b_S` with derivatives
`O((1 + |t|)^m)` on `|t| ≥ ρ`. -/
private theorem exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_pow (m : ℕ)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
    {b : Finset (Fin n) → EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) {t | t ≠ 0})
    (hbB : ∀ (S : Finset (Fin n)) (j : ℕ), ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n,
      ρ ≤ euclideanNorm t →
        ‖iteratedFDerivWithin ℝ j (b S) {t | t ≠ 0} t‖ ≤ B * (1 + euclideanNorm t) ^ m) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → ∀ x : EuclideanPoint n, ∀ i ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ i (fun t => α t • (Real.exp (-(euclideanNorm t * y)) •
        ∑ S, cliffordExpCoeff t x S • b S t)) t‖ ≤
        C * (1 + y) ^ N * (1 + y⁻¹) ^ (N + m) * (1 + ‖x‖) ^ (N * n) *
          Real.exp (-(ρ * y)) := by
  obtain ⟨D, hD1, hD⟩ := exists_norm_iteratedFDerivWithin_exp_euclideanNorm_le (n := n) N hρ
  choose Aα hAα using hαb
  set Aa : ℝ := ∑ j ∈ Finset.range (N + 1), |Aα j|
  choose Bb hBb0 hBb using hbB
  set Bt : ℝ := ∑ S, ∑ j ∈ Finset.range (N + 1), Bb S j
  set MH : ℝ := ∑ j ∈ Finset.range (N + 1),
    ∑ p ∈ (Finset.univ : Finset (Fin n)).sym j, ((p : Multiset (Fin n)).countPerms : ℝ)
  obtain ⟨Cw, hCw0, hCw⟩ := exists_one_add_pow_mul_exp_le_of_le (N + m)
  have hAa : 0 ≤ Aa := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBt : 0 ≤ Bt := Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun j _ => hBb0 S j
  have hMH : 0 ≤ MH := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  set K : ℝ := 2 ^ N * Aa * (2 ^ N * (N ! * D ^ N) *
    (Fintype.card (Finset (Fin n)) * (2 ^ N * MH * Bt)))
  have hK : 0 ≤ K := by positivity
  refine ⟨K * Cw * (1 + ρ) ^ (N + m), by positivity, fun y hy x i hi t => ?_⟩
  set U : Set (EuclideanPoint n) := {t | t ≠ 0}
  have hUo : IsOpen U := isOpen_ne
  have hU : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
  have hsup : ‖t‖ ≤ euclideanNorm t := norm_le_euclideanNorm t
  have hRHS : 0 ≤ K * Cw * (1 + ρ) ^ (N + m) * (1 + y) ^ N * (1 + y⁻¹) ^ (N + m) *
      (1 + ‖x‖) ^ (N * n) *
      Real.exp (-(ρ * y)) := by
    have : 0 ≤ y⁻¹ := (inv_pos.2 hy).le
    positivity
  by_cases ht : ρ ≤ euclideanNorm t
  · have htU : t ∈ U := fun h0 => by
      have : euclideanNorm t = 0 := by rw [h0]; simp [euclideanNorm, euclideanNormSq]
      linarith
    set e : EuclideanPoint n → ℝ := fun t => Real.exp (-(euclideanNorm t * y))
    have he : ContDiffOn ℝ ∞ e U := by
      have hg : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-y * s) := by fun_prop
      have ha_eq : e = (fun s : ℝ => Real.exp (-y * s)) ∘ euclideanNorm (n := n) := by
        funext t; simp only [e, Function.comp_apply]; ring_nf
      rw [ha_eq]
      exact hg.comp_contDiffOn contDiffOn_euclideanNorm
    have hHS : ∀ S, ContDiffOn ℝ ∞ (fun t => cliffordExpCoeff t x S) U := fun S =>
      (contDiff_cliffordExpCoeff x S).contDiffOn
    have hprodS : ∀ S, ContDiffOn ℝ ∞
        (fun t => cliffordExpCoeff t x S • b S t) U := fun S =>
      (hHS S).smul (hb S)
    have hsumS : ContDiffOn ℝ ∞
        (fun t => ∑ S, cliffordExpCoeff t x S • b S t) U :=
      ContDiffOn.sum fun S _ => hprodS S
    have hEs : ContDiffOn ℝ ∞
        (fun t => e t • ∑ S, cliffordExpCoeff t x S • b S t) U :=
      he.smul hsumS
    -- the bounds at `t`
    have hbH : ∀ S, ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j (fun t => cliffordExpCoeff t x S) U t‖ ≤
        MH * (1 + ‖x‖) ^ (N * n) := fun S j hj => by
      rw [iteratedFDerivWithin_of_isOpen j hUo htU]
      refine (norm_iteratedFDeriv_cliffordExpCoeff_le x S j t).trans ?_
      gcongr
      · exact Finset.single_le_sum (f := fun j => ∑ p ∈ (Finset.univ : Finset (Fin n)).sym j,
          ((p : Multiset (Fin n)).countPerms : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_range.2 (by omega))
      · linarith [norm_nonneg x]
    have hbB : ∀ S, ∀ j ≤ N,
        ‖iteratedFDerivWithin ℝ j (b S) U t‖ ≤ Bt * (1 + euclideanNorm t) ^ m := fun S j hj => by
      refine (hBb S j t ht).trans ?_
      gcongr
      calc Bb S j ≤ ∑ j ∈ Finset.range (N + 1), Bb S j :=
            Finset.single_le_sum (f := Bb S) (fun j _ => hBb0 S j) (Finset.mem_range.2 (by omega))
        _ ≤ Bt := Finset.single_le_sum (f := fun S => ∑ j ∈ Finset.range (N + 1), Bb S j)
            (fun S _ => Finset.sum_nonneg fun j _ => hBb0 S j) (Finset.mem_univ S)
    have hbP : ∀ S, ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j
        (fun t => cliffordExpCoeff t x S • b S t) U t‖ ≤
        2 ^ N * (MH * (1 + ‖x‖) ^ (N * n)) * (Bt * (1 + euclideanNorm t) ^ m) := fun S j hj => by
      refine (norm_iteratedFDerivWithin_smul_le_of_le hU (hHS S)
        (hb S) htU j (fun l hl => hbH S l (hl.trans hj))
        (fun l hl => hbB S l (hl.trans hj))).trans ?_
      gcongr
      · exact one_le_two
    have hbS : ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j
        (fun t => ∑ S, cliffordExpCoeff t x S • b S t) U t‖ ≤
        Fintype.card (Finset (Fin n)) *
          (2 ^ N * (MH * (1 + ‖x‖) ^ (N * n)) * (Bt * (1 + euclideanNorm t) ^ m)) :=
      fun j hj => by
        rw [iteratedFDerivWithin_fun_sum_apply hU htU fun S _ => ((hprodS S) t htU).of_le
          (mod_cast le_top)]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun S _ => hbP S j hj).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hbe : ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j e U t‖ ≤
        N ! * ((1 + y) ^ N * e t) * D ^ N := fun j hj => hD y hy.le t ht j hj
    have hbE : ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j
        (fun t => e t • ∑ S, cliffordExpCoeff t x S • b S t) U t‖ ≤
        2 ^ N * (N ! * ((1 + y) ^ N * e t) * D ^ N) *
          (Fintype.card (Finset (Fin n)) * (2 ^ N * (MH * (1 + ‖x‖) ^ (N * n)) *
              (Bt * (1 + euclideanNorm t) ^ m))) :=
      fun j hj => by
        refine (norm_iteratedFDerivWithin_smul_le_of_le hU he hsumS htU j
          (fun l hl => hbe l (hl.trans hj)) (fun l hl => hbS l (hl.trans hj))).trans ?_
        gcongr
        · exact one_le_two
    have hbα : ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j α U t‖ ≤ Aa := fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j hUo htU]
      refine (hAα j t).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun j => |Aα j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    rw [← iteratedFDerivWithin_of_isOpen i hUo htU]
    have hmain := norm_iteratedFDerivWithin_smul_le_of_le hU hα.contDiffOn hEs htU i
      (fun l hl => hbα l (hl.trans hi)) (fun l hl => hbE l (hl.trans hi))
    have hw := hCw hρ.le ht hy
    have hwt : (1 + ‖t‖) ^ N ≤ (1 + euclideanNorm t) ^ N := by gcongr
    have hfac : 2 ^ i * Aa * (2 ^ N * (N ! * ((1 + y) ^ N * e t) * D ^ N) *
        (Fintype.card (Finset (Fin n)) * (2 ^ N * (MH * (1 + ‖x‖) ^ (N * n)) *
            (Bt * (1 + euclideanNorm t) ^ m)))) ≤
        K * (1 + y) ^ N * (1 + ‖x‖) ^ (N * n) * (e t * (1 + euclideanNorm t) ^ m) := by
      have h2 : (2 : ℝ) ^ i ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hi
      calc _ ≤ 2 ^ N * Aa * (2 ^ N * (N ! * ((1 + y) ^ N * e t) * D ^ N) *
            (Fintype.card (Finset (Fin n)) * (2 ^ N * (MH * (1 + ‖x‖) ^ (N * n)) *
                (Bt * (1 + euclideanNorm t) ^ m)))) := by
            gcongr
        _ = K * (1 + y) ^ N * (1 + ‖x‖) ^ (N * n) * (e t * (1 + euclideanNorm t) ^ m) := by
            simp only [K]; ring
    calc (1 + ‖t‖) ^ N * ‖iteratedFDerivWithin ℝ i
          (fun t => α t • (e t • ∑ S, cliffordExpCoeff t x S • b S t))
          U t‖
        ≤ (1 + euclideanNorm t) ^ N *
            (K * (1 + y) ^ N * (1 + ‖x‖) ^ (N * n) * (e t * (1 + euclideanNorm t) ^ m)) := by
          gcongr
          exact hmain.trans hfac
      _ = K * (1 + y) ^ N * (1 + ‖x‖) ^ (N * n) *
            ((1 + euclideanNorm t) ^ (N + m) * Real.exp (-(euclideanNorm t * y))) := by
          simp only [e]; ring
      _ ≤ K * (1 + y) ^ N * (1 + ‖x‖) ^ (N * n) *
            (Cw * (1 + ρ) ^ (N + m) * (1 + y⁻¹) ^ (N + m) * Real.exp (-(ρ * y))) := by gcongr
      _ = K * Cw * (1 + ρ) ^ (N + m) * (1 + y) ^ N * (1 + y⁻¹) ^ (N + m) * (1 + ‖x‖) ^ (N * n) *
            Real.exp (-(ρ * y)) := by ring
  · -- near the origin the function vanishes
    replace ht := not_le.1 ht
    have hev : (fun t => α t • (Real.exp (-(euclideanNorm t * y)) •
        ∑ S, cliffordExpCoeff t x S • b S t)) =ᶠ[𝓝 t] fun _ => 0 := by
      have hopen : IsOpen {s : EuclideanPoint n | euclideanNorm s < ρ} :=
        isOpen_lt continuous_euclideanNorm continuous_const
      filter_upwards [hopen.mem_nhds ht] with s hs
      rw [hα0 s (le_of_lt hs), zero_smul]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero,
      mul_zero]
    exact hRHS

/-- **The weighted estimates for kernels `α e^{−|t| y} ∑_S H_S b_S`**: for `α` smooth, `0` on
`|t| ≤ ρ`, with bounded derivatives, and coefficients `b_S` smooth off the origin with derivatives
bounded on `|t| ≥ ρ`, `(1 + ‖t‖)^N ‖D_t^i (α e^{−|t| y} ∑_S H_S(t, x) b_S(t))‖ ≤
C (1 + y)^N (1 + y⁻¹)^N (1 + ‖x‖)^{N n} e^{−ρ y}` for `y > 0`; the common form of the estimates
for `E₂` and `E₁` [BDS82, 31.7, pp. 256–257]. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
    {b : Finset (Fin n) → EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) {t | t ≠ 0})
    (hbB : ∀ (S : Finset (Fin n)) (j : ℕ), ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n,
      ρ ≤ euclideanNorm t → ‖iteratedFDerivWithin ℝ j (b S) {t | t ≠ 0} t‖ ≤ B) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → ∀ x : EuclideanPoint n, ∀ i ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ i (fun t => α t • (Real.exp (-(euclideanNorm t * y)) •
        ∑ S, cliffordExpCoeff t x S • b S t)) t‖ ≤
        C * (1 + y) ^ N * (1 + y⁻¹) ^ N * (1 + ‖x‖) ^ (N * n) * Real.exp (-(ρ * y)) := by
  obtain ⟨C, hC0, hC⟩ := exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_pow 0 hα hρ hα0
    hαb hb (fun S j => (hbB S j).imp fun _ ⟨h0, h⟩ => ⟨h0, fun t ht => by simpa using h t ht⟩) N
  exact ⟨C, hC0, hC⟩

/-- **The weighted estimates of the cut-off kernel `α E₂`** [BDS82, 31.7, pp. 256–257]: for `α`
smooth, vanishing on `|t| ≤ ρ`, `ρ > 0`, with bounded derivatives, and every `N`, there is `C` with
`(1 + ‖t‖)^N ‖D_t^i (α E₂)(t, x)‖ ≤ C (1 + x₀)^N (1 + x₀⁻¹)^N (1 + ‖x‖)^{N n} e^{−ρ x₀}` for all
`t ∈ ℝⁿ`, `i ≤ N`, `x₀ > 0`, `x ∈ ℝⁿ`; in particular `α E₂(·, x)` is rapidly decreasing with all
its derivatives. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpUpper_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x₀ : ℝ, 0 < x₀ → ∀ x : EuclideanPoint n, ∀ i ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ i (fun t => α t • 𝔈 (cliffordExpUpper t (x₀, x))) t‖ ≤
        C * (1 + x₀) ^ N * (1 + x₀⁻¹) ^ N * (1 + ‖x‖) ^ (N * n) * Real.exp (-(ρ * x₀)) := by
  obtain ⟨C, hC0, hC⟩ := exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff hα hρ hα0 hαb
    (b := cliffordExpUpperCoeffCoord) (fun S => contDiffOn_cliffordExpUpperCoeffCoord S)
    (fun S j => exists_norm_iteratedFDerivWithin_cliffordExpUpperCoeffCoord_le S j hρ) N
  refine ⟨C, hC0, fun x₀ hx₀ x i hi t => ?_⟩
  simp only [cliffordExpUpper_coord_eq]
  exact hC x₀ hx₀ x i hi t

/-- **The cut-off functions have bounded derivatives**: a smooth `a` equal to `1` on `|t| ≥ r`
has every derivative bounded on `ℝⁿ`, `a − 1` having compact support. -/
theorem exists_norm_iteratedFDeriv_le_of_eq_one {a : EuclideanPoint n → ℝ}
    (ha : ContDiff ℝ ∞ a) {r : ℝ} (ha1 : ∀ t, r ≤ euclideanNorm t → a t = 1) (j : ℕ) :
    ∃ A, ∀ t, ‖iteratedFDeriv ℝ j a t‖ ≤ A := by
  set g : EuclideanPoint n → ℝ := fun t => a t - 1
  have hg : ContDiff ℝ ∞ g := ha.sub contDiff_const
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanPoint n) |r|)
      fun t ht => ?_
    rw [mem_closedBall_zero_iff, not_le] at ht
    have hsup : ‖t‖ ≤ euclideanNorm t := norm_le_euclideanNorm t
    simp only [g, ha1 t (((le_abs_self r).trans ht.le).trans hsup), sub_self]
  obtain ⟨C, hC⟩ := (hg.continuous_iteratedFDeriv (m := j) (mod_cast le_top)).norm
    |>.bounded_above_of_compact_support (hgc.iteratedFDeriv j).norm
  have hconst : ∀ t, iteratedFDeriv ℝ j (fun _ : EuclideanPoint n => (1 : ℝ)) t =
      iteratedFDeriv ℝ j (fun _ : EuclideanPoint n => (1 : ℝ)) 0 := fun t => by
    have h := congrFun (iteratedFDeriv_comp_add_right' (𝕜 := ℝ)
      (f := fun _ : EuclideanPoint n => (1 : ℝ)) j t) 0
    simpa using h.symm
  refine ⟨C + ‖iteratedFDeriv ℝ j (fun _ : EuclideanPoint n => (1 : ℝ)) 0‖, fun t => ?_⟩
  have hsplit : a = g + fun _ => (1 : ℝ) := by funext t; simp [g]
  rw [hsplit, iteratedFDeriv_add_apply (hg.contDiffAt.of_le (mod_cast le_top))
    contDiff_const.contDiffAt, ← hconst t]
  refine (norm_add_le _ _).trans ?_
  have := hC t
  rw [norm_norm] at this
  linarith

/-! ## The Laplace transform of a tempered distribution -/

/-- **The generalized Laplace transform of a distribution, upper half-space** [BDS82, 31.8,
p. 257]: `LT(x) = ⟨T_t, α(t) E₂(t, x)⟩`, `α` a cut-off vanishing near the origin, `T` acting on
functions `ℝⁿ → ℝ^{2ⁿ}` in Clifford coordinates. -/
def cliffordLaplaceUpperDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (α : EuclideanPoint n → ℝ) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (T fun t => α t • 𝔈 (cliffordExpUpper t p))

/-- **Theorem 31.9 for tempered distributions** [BDS82, 31.9, p. 257]: if `T` is tempered of order
`k`, `‖T w‖ ≤ C M` whenever `(1 + ‖t‖)^k ‖D^i w(t)‖ ≤ M` on `ℝⁿ` for `i ≤ k`, and the cut-off `α`
vanishes on `|t| ≤ ρ` (`ρ = R − ε` in the source) with bounded derivatives, then on `x₀ > 0`
`‖LT(x)‖ ≤ C' (1 + x₀)^k (1 + x₀⁻¹)^k (1 + ‖x‖)^{k n} e^{−ρ x₀}`. -/
theorem exists_norm_cliffordLaplaceUpperDist_le
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ}
    (hT : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w → ∀ M : ℝ,
      (∀ i ≤ k, ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ ≤ M) →
        ‖T w‖ ≤ C * M)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) :
    ∃ C', ∀ x₀ : ℝ, 0 < x₀ → ∀ x : EuclideanPoint n,
      ‖𝔈 (cliffordLaplaceUpperDist T α (x₀, x))‖ ≤
        C' * (1 + x₀) ^ k * (1 + x₀⁻¹) ^ k * (1 + ‖x‖) ^ (k * n) * Real.exp (-(ρ * x₀)) := by
  obtain ⟨C₀, -, hC₀⟩ :=
    exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpUpper_le hα hρ hα0 hαb k
  refine ⟨C * C₀, fun x₀ hx₀ x => ?_⟩
  rw [cliffordLaplaceUpperDist, LinearEquiv.apply_symm_apply]
  have hsm := contDiff_cutoff_smul_cliffordExpUpper hα hρ hα0 (x₀, x)
  have := hT _ hsm _ fun i hi t => hC₀ x₀ hx₀ x i hi t
  calc _ ≤ C * (C₀ * (1 + x₀) ^ k * (1 + x₀⁻¹) ^ k * (1 + ‖x‖) ^ (k * n) *
        Real.exp (-(ρ * x₀))) := this
    _ = _ := by ring

/-- **The definition of `LT` does not depend on the cut-off** [BDS82, 31.8, p. 257]: for `T`
subtractive on smooth functions and vanishing in `B(0, R)` (`T w = 0` when `w` vanishes on
`|t| ≥ r` for some `r < R`), two cut-offs vanishing near the origin and equal to `1` on `|t| ≥ r`,
`r < R`, give the same `LT`. -/
theorem cliffordLaplaceUpperDist_congr
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    (hsub : ∀ w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w₁ →
      ContDiff ℝ ∞ w₂ → T (w₁ - w₂) = T w₁ - T w₂)
    {R : ℝ} (hsupp : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w →
      ∀ r < R, (∀ t, r ≤ euclideanNorm t → w t = 0) → T w = 0)
    {α α' : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) (hα' : ContDiff ℝ ∞ α') {ρ : ℝ}
    (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hα'0 : ∀ t, euclideanNorm t ≤ ρ → α' t = 0) {r : ℝ} (hr : r < R)
    (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1) (hα'1 : ∀ t, r ≤ euclideanNorm t → α' t = 1) :
    cliffordLaplaceUpperDist T α = cliffordLaplaceUpperDist T α' := by
  funext p
  rw [cliffordLaplaceUpperDist, cliffordLaplaceUpperDist]
  congr 1
  have h1 := contDiff_cutoff_smul_cliffordExpUpper hα hρ hα0 p
  have h2 := contDiff_cutoff_smul_cliffordExpUpper hα' hρ hα'0 p
  have hz := hsupp ((fun t => α t • 𝔈 (cliffordExpUpper t p)) -
      fun t => α' t • 𝔈 (cliffordExpUpper t p)) (h1.sub h2) r hr fun t ht => by
    simp only [Pi.sub_apply, hα1 t ht, hα'1 t ht, sub_self]
  rw [hsub _ _ h1 h2] at hz
  exact sub_eq_zero.1 hz

/-! ## The lower half-space -/

/-- The coefficients `−A_S(t) = −½ [e_S + |t|⁻¹ ∑ⱼ ± tⱼ eⱼ e_{S △ {j}}]` in coordinates. -/
def cliffordExpLowerCoeffCoord (S : Finset (Fin n)) (t : EuclideanPoint n) :
    EuclideanCliffordCoordinates n :=
  -((1 / 2 : ℝ) •
    (𝔈 (euclideanCliffordMonomial n S) + (euclideanNorm t)⁻¹ • cliffordExpOddCLM S t))

theorem cliffordExpLowerCoeffCoord_eq (S : Finset (Fin n)) (t : EuclideanPoint n) :
    -𝔈 (cliffordExpLowerCoeff t S) = cliffordExpLowerCoeffCoord S t := by
  rw [cliffordExpLowerCoeff, cliffordExpLowerCoeffCoord, map_smul, map_add, map_smul,
    cliffordExpOddCLM_apply]
  rfl

theorem contDiffOn_cliffordExpLowerCoeffCoord (S : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (cliffordExpLowerCoeffCoord (n := n) S) {t | t ≠ 0} := by
  have hinv : ContDiffOn ℝ ∞ (fun t : EuclideanPoint n => (euclideanNorm t)⁻¹) {t | t ≠ 0} :=
    fun t ht => (contDiffAt_euclideanNorm ht).contDiffWithinAt.inv
      (Real.sqrt_pos.2 (sum_sq_pos_of_ne_zero ht)).ne'
  exact ((contDiffOn_const.add (hinv.smul (cliffordExpOddCLM S).contDiff.contDiffOn)).const_smul
    _).neg

/-- **The derivatives of `A_S` are bounded on `|t| ≥ ρ`**: `A_S` is homogeneous of degree `0`. -/
theorem exists_norm_iteratedFDerivWithin_cliffordExpLowerCoeffCoord_le (S : Finset (Fin n))
    (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ i (cliffordExpLowerCoeffCoord S) {t | t ≠ 0} t‖ ≤ B := by
  refine exists_norm_iteratedFDerivWithin_le_of_homogeneous
    (contDiffOn_cliffordExpLowerCoeffCoord S) (a := 0) (fun c hc t => ?_) (by omega) hρ
  rw [zpow_zero, one_smul, cliffordExpLowerCoeffCoord, cliffordExpLowerCoeffCoord, map_smul,
    euclideanNorm_smul, abs_of_pos hc, smul_smul]
  congr 3
  by_cases ht : euclideanNorm t = 0
  · rw [ht]; simp
  · field_simp

/-- **`E₁` in coordinates**: `E₁(t, x) = e^{|t| x₀} ∑_S H_S(t, x) (−A_S(t))`. -/
theorem cliffordExpLower_coord_eq (t : EuclideanPoint n) (x₀ : ℝ) (x : EuclideanPoint n) :
    𝔈 (cliffordExpLower t (x₀, x)) = Real.exp (-(euclideanNorm t * -x₀)) •
      ∑ S, cliffordExpCoeff t x S • cliffordExpLowerCoeffCoord S t := by
  have he : Real.exp (√(∑ i, t i ^ 2) * x₀) = Real.exp (-(euclideanNorm t * -x₀)) := by
    rw [mul_neg, neg_neg]; rfl
  rw [cliffordExpLower_eq_sum, map_neg, map_smul, map_sum, he, ← smul_neg,
    ← Finset.sum_neg_distrib]
  simp only [map_smul, ← smul_neg, cliffordExpLowerCoeffCoord_eq]

/-- **The weighted estimates of the cut-off kernel `α E₁`, lower half-space** [BDS82, 31.7,
pp. 256–257]: for `α` smooth, `0` on `|t| ≤ ρ`, `ρ > 0`, with bounded derivatives, and every `N`,
`(1 + ‖t‖)^N ‖D_t^i (α E₁)(t, x)‖ ≤ C (1 + |x₀|)^N (1 + |x₀|⁻¹)^N (1 + ‖x‖)^{N n} e^{−ρ |x₀|}`
for all `t ∈ ℝⁿ`, `i ≤ N`, `x₀ < 0`, `x ∈ ℝⁿ`. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpLower_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x₀ : ℝ, x₀ < 0 → ∀ x : EuclideanPoint n, ∀ i ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ i (fun t => α t • 𝔈 (cliffordExpLower t (x₀, x))) t‖ ≤
        C * (1 + |x₀|) ^ N * (1 + |x₀|⁻¹) ^ N * (1 + ‖x‖) ^ (N * n) *
          Real.exp (-(ρ * |x₀|)) := by
  obtain ⟨C, hC0, hC⟩ := exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff hα hρ hα0 hαb
    (b := cliffordExpLowerCoeffCoord) (fun S => contDiffOn_cliffordExpLowerCoeffCoord S)
    (fun S j => exists_norm_iteratedFDerivWithin_cliffordExpLowerCoeffCoord_le S j hρ) N
  refine ⟨C, hC0, fun x₀ hx₀ x i hi t => ?_⟩
  have hf : (fun t => α t • 𝔈 (cliffordExpLower t (x₀, x))) = fun t =>
      α t • (Real.exp (-(euclideanNorm t * |x₀|)) •
        ∑ S, cliffordExpCoeff t x S • cliffordExpLowerCoeffCoord S t) := by
    funext t
    rw [cliffordExpLower_coord_eq, abs_of_neg hx₀]
  rw [hf]
  exact hC |x₀| (abs_pos.2 hx₀.ne) x i hi t

/-- **The generalized Laplace transform of a distribution, lower half-space** [BDS82, 31.8,
p. 257]: `LT(x) = ⟨T_t, α(t) E₁(t, x)⟩`. -/
def cliffordLaplaceLowerDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (α : EuclideanPoint n → ℝ) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (T fun t => α t • 𝔈 (cliffordExpLower t p))

/-- **Theorem 31.9 for tempered distributions, lower half-space** [BDS82, 31.9, p. 257]: on
`x₀ < 0`, `‖LT(x)‖ ≤ C' (1 + |x₀|)^k (1 + |x₀|⁻¹)^k (1 + ‖x‖)^{k n} e^{−ρ |x₀|}`. -/
theorem exists_norm_cliffordLaplaceLowerDist_le
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ}
    (hT : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w → ∀ M : ℝ,
      (∀ i ≤ k, ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ ≤ M) →
        ‖T w‖ ≤ C * M)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) :
    ∃ C', ∀ x₀ : ℝ, x₀ < 0 → ∀ x : EuclideanPoint n,
      ‖𝔈 (cliffordLaplaceLowerDist T α (x₀, x))‖ ≤
        C' * (1 + |x₀|) ^ k * (1 + |x₀|⁻¹) ^ k * (1 + ‖x‖) ^ (k * n) *
          Real.exp (-(ρ * |x₀|)) := by
  obtain ⟨C₀, -, hC₀⟩ :=
    exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpLower_le hα hρ hα0 hαb k
  refine ⟨C * C₀, fun x₀ hx₀ x => ?_⟩
  rw [cliffordLaplaceLowerDist, LinearEquiv.apply_symm_apply]
  have hsm := contDiff_cutoff_smul_cliffordExpLower hα hρ hα0 (x₀, x)
  have := hT _ hsm _ fun i hi t => hC₀ x₀ hx₀ x i hi t
  calc _ ≤ C * (C₀ * (1 + |x₀|) ^ k * (1 + |x₀|⁻¹) ^ k * (1 + ‖x‖) ^ (k * n) *
        Real.exp (-(ρ * |x₀|))) := this
    _ = _ := by ring

/-- **The definition of `LT` does not depend on the cut-off, lower half-space** [BDS82, 31.8,
p. 257]. -/
theorem cliffordLaplaceLowerDist_congr
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    (hsub : ∀ w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w₁ →
      ContDiff ℝ ∞ w₂ → T (w₁ - w₂) = T w₁ - T w₂)
    {R : ℝ} (hsupp : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w →
      ∀ r < R, (∀ t, r ≤ euclideanNorm t → w t = 0) → T w = 0)
    {α α' : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) (hα' : ContDiff ℝ ∞ α') {ρ : ℝ}
    (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hα'0 : ∀ t, euclideanNorm t ≤ ρ → α' t = 0) {r : ℝ} (hr : r < R)
    (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1) (hα'1 : ∀ t, r ≤ euclideanNorm t → α' t = 1) :
    cliffordLaplaceLowerDist T α = cliffordLaplaceLowerDist T α' := by
  funext p
  rw [cliffordLaplaceLowerDist, cliffordLaplaceLowerDist]
  congr 1
  have h1 := contDiff_cutoff_smul_cliffordExpLower hα hρ hα0 p
  have h2 := contDiff_cutoff_smul_cliffordExpLower hα' hρ hα'0 p
  have hz := hsupp ((fun t => α t • 𝔈 (cliffordExpLower t p)) -
      fun t => α' t • 𝔈 (cliffordExpLower t p)) (h1.sub h2) r hr fun t ht => by
    simp only [Pi.sub_apply, hα1 t ht, hα'1 t ht, sub_self]
  rw [hsub _ _ h1 h2] at hz
  exact sub_eq_zero.1 hz

/-- **The weighted estimates for kernels with coefficients of linear growth**: as
`exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff`, for coefficients `b_S` whose derivatives
on `|t| ≥ ρ` are `O(1 + |t|)`, `(1 + ‖t‖)^N ‖D_t^i (α e^{−|t| y} ∑_S H_S(t, x) b_S(t))‖ ≤
C (1 + y)^N (1 + y⁻¹)^{N + 1} (1 + ‖x‖)^{N n} e^{−ρ y}` for `y > 0`. These are the kernels of
the first `x`-derivatives of `α E₂` and `α E₁`, towards the monogenicity of `LT`
[BDS82, 31.8, p. 257]. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_growth
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
    {b : Finset (Fin n) → EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) {t | t ≠ 0})
    (hbB : ∀ (S : Finset (Fin n)) (j : ℕ), ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n,
      ρ ≤ euclideanNorm t →
        ‖iteratedFDerivWithin ℝ j (b S) {t | t ≠ 0} t‖ ≤ B * (1 + euclideanNorm t)) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → ∀ x : EuclideanPoint n, ∀ i ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ i (fun t => α t • (Real.exp (-(euclideanNorm t * y)) •
        ∑ S, cliffordExpCoeff t x S • b S t)) t‖ ≤
        C * (1 + y) ^ N * (1 + y⁻¹) ^ (N + 1) * (1 + ‖x‖) ^ (N * n) *
          Real.exp (-(ρ * y)) := by
  obtain ⟨C, hC0, hC⟩ := exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_pow 1 hα hρ hα0
    hαb hb (fun S j => (hbB S j).imp fun _ ⟨h0, h⟩ => ⟨h0, fun t ht => by simpa using h t ht⟩) N
  exact ⟨C, hC0, hC⟩

/-- **`g b` has derivatives of linear growth** on `|t| ≥ ρ` for `g` homogeneous of degree `1`
with `|g(t)| ≤ |t|` (a coordinate `tᵢ`) and `b` with bounded derivatives. -/
theorem exists_norm_iteratedFDerivWithin_smul_le_of_homogeneous_one {g : EuclideanPoint n → ℝ}
    (hg : ContDiffOn ℝ ∞ g {t | t ≠ 0}) (hhom : ∀ c : ℝ, 0 < c → ∀ t, g (c • t) = c ^ (1 : ℤ) • g t)
    (hg0 : ∀ t, |g t| ≤ euclideanNorm t)
    {b : EuclideanPoint n → EuclideanCliffordCoordinates n} (hb : ContDiffOn ℝ ∞ b {t | t ≠ 0})
    {ρ : ℝ} (hρ : 0 < ρ)
    (hbB : ∀ j : ℕ, ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ j b {t | t ≠ 0} t‖ ≤ B) (N : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ N (fun t => g t • b t) {t | t ≠ 0} t‖ ≤
        B * (1 + euclideanNorm t) := by
  have hA : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t → 1 ≤ j →
      ‖iteratedFDerivWithin ℝ j g {t | t ≠ 0} t‖ ≤ B := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨0, le_rfl, fun t _ h => absurd h (by norm_num)⟩
    · obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDerivWithin_le_of_homogeneous hg hhom
        (i := j) (by exact_mod_cast hj) hρ
      exact ⟨B, hB0, fun t ht _ => hB t ht⟩
  choose A hA0 hA using hA
  choose B hB0 hB using hbB
  set As : ℝ := 1 + ∑ j ∈ Finset.range (N + 1), A j
  set Bs : ℝ := ∑ j ∈ Finset.range (N + 1), B j
  have hAs : 1 ≤ As := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (N + 1)) => hA0 j
    linarith
  have hBs : 0 ≤ Bs := Finset.sum_nonneg fun j _ => hB0 j
  refine ⟨2 ^ N * As * Bs, by positivity, fun t ht => ?_⟩
  set U : Set (EuclideanPoint n) := {t | t ≠ 0}
  have hU : UniqueDiffOn ℝ U := isOpen_ne.uniqueDiffOn
  have hρt : 0 < euclideanNorm t := hρ.trans_le ht
  have htU : t ∈ U := fun h0 => by
    have : euclideanNorm t = 0 := by rw [h0]; simp [euclideanNorm, euclideanNormSq]
    linarith
  have h1 : ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j g U t‖ ≤ As * (1 + euclideanNorm t) :=
    fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
        nlinarith [hg0 t]
      · calc _ ≤ A j := hA j t ht hj0
          _ ≤ ∑ j ∈ Finset.range (N + 1), A j :=
              Finset.single_le_sum (f := A) (fun j _ => hA0 j) (Finset.mem_range.2 (by omega))
          _ ≤ As * 1 := by simp only [As]; linarith
          _ ≤ As * (1 + euclideanNorm t) := by gcongr; linarith
  have h2 : ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j b U t‖ ≤ Bs := fun j hj =>
    (hB j t ht).trans (Finset.single_le_sum (f := B) (fun j _ => hB0 j)
      (Finset.mem_range.2 (by omega)))
  calc _ ≤ 2 ^ N * (As * (1 + euclideanNorm t)) * Bs :=
        norm_iteratedFDerivWithin_smul_le_of_le hU hg hb htU N h1 h2
    _ = 2 ^ N * As * Bs * (1 + euclideanNorm t) := by ring

/-- **`|t| b(t)` has derivatives of linear growth** on `|t| ≥ ρ` when `b` has bounded ones. -/
theorem exists_norm_iteratedFDerivWithin_euclideanNorm_smul_le
    {b : EuclideanPoint n → EuclideanCliffordCoordinates n} (hb : ContDiffOn ℝ ∞ b {t | t ≠ 0})
    {ρ : ℝ} (hρ : 0 < ρ)
    (hbB : ∀ j : ℕ, ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ j b {t | t ≠ 0} t‖ ≤ B) (N : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ N (fun t => euclideanNorm t • b t) {t | t ≠ 0} t‖ ≤
        B * (1 + euclideanNorm t) :=
  exists_norm_iteratedFDerivWithin_smul_le_of_homogeneous_one contDiffOn_euclideanNorm
    (fun c hc t => by rw [euclideanNorm_smul, abs_of_pos hc, zpow_one, smul_eq_mul])
    (fun t => (abs_of_nonneg (Real.sqrt_nonneg _)).le) hb hρ hbB N

@[deprecated (since := "2026-11-18")] alias exists_norm_iteratedFDerivWithin_euclideanAbs_smul_le :=
  exists_norm_iteratedFDerivWithin_euclideanNorm_smul_le

/-- **`∂₀ E₂ = −|t| E₂`** in coordinates. -/
theorem hasDerivAt_cliffordExpUpper_fst (t : EuclideanPoint n) (x₀ : ℝ) (x : EuclideanPoint n) :
    HasDerivAt (fun y => 𝔈 (cliffordExpUpper t (y, x)))
      (-(euclideanNorm t) • 𝔈 (cliffordExpUpper t (x₀, x))) x₀ := by
  simp only [cliffordExpUpper_coord_eq, smul_smul]
  have h := ((hasDerivAt_id x₀).const_mul (euclideanNorm t)).neg.exp
  refine (h.smul_const (∑ S, cliffordExpCoeff t x S • cliffordExpUpperCoeffCoord S t)).congr_deriv
    ?_
  congr 1
  simp only [id, mul_one, Pi.neg_apply]
  ring_nf

/-- **The weighted estimates of `∂₀ (α E₂) = −|t| α E₂`** [BDS82, 31.8, p. 257, towards the
monogenicity of `LT`]: for `α` as in
`exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpUpper_le`
and every `N`, `(1 + ‖t‖)^N ‖D_t^i (−|t| α E₂)(t, x)‖ ≤
C (1 + x₀)^N (1 + x₀⁻¹)^{N + 1} (1 + ‖x‖)^{N n} e^{−ρ x₀}` on `ℝⁿ`, `i ≤ N`, `x₀ > 0`. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoff_fst_cliffordExpUpper_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x₀ : ℝ, 0 < x₀ → ∀ x : EuclideanPoint n, ∀ i ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ i
        (fun t => α t • (-(euclideanNorm t) • 𝔈 (cliffordExpUpper t (x₀, x)))) t‖ ≤
        C * (1 + x₀) ^ N * (1 + x₀⁻¹) ^ (N + 1) * (1 + ‖x‖) ^ (N * n) *
          Real.exp (-(ρ * x₀)) := by
  have hb : ∀ S : Finset (Fin n), ContDiffOn ℝ ∞
      (fun t => euclideanNorm t • cliffordExpUpperCoeffCoord S t) {t | t ≠ 0} := fun S =>
    contDiffOn_euclideanNorm.smul (contDiffOn_cliffordExpUpperCoeffCoord S)
  obtain ⟨C, hC0, hC⟩ := exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_growth hα hρ
    hα0 hαb (b := fun S t => euclideanNorm t • cliffordExpUpperCoeffCoord S t) hb
    (fun S j => exists_norm_iteratedFDerivWithin_euclideanNorm_smul_le
      (contDiffOn_cliffordExpUpperCoeffCoord S) hρ
      (fun j => exists_norm_iteratedFDerivWithin_cliffordExpUpperCoeffCoord_le S j hρ) j) N
  refine ⟨C, hC0, fun x₀ hx₀ x i hi t => ?_⟩
  have hf : (fun t => α t • (-(euclideanNorm t) • 𝔈 (cliffordExpUpper t (x₀, x)))) =
      -fun t => α t • (Real.exp (-(euclideanNorm t * x₀)) •
        ∑ S, cliffordExpCoeff t x S • (euclideanNorm t • cliffordExpUpperCoeffCoord S t)) := by
    funext t
    rw [cliffordExpUpper_coord_eq, Pi.neg_apply]
    simp only [Finset.smul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    module
  rw [hf, iteratedFDeriv_neg_apply, norm_neg]
  exact hC x₀ hx₀ x i hi t

/-- **`∂ᵢ E₂`** in coordinates: `∂ᵢ E₂(t, x) = e^{−|t| x₀} ∑_S H_S(t, x) (±tᵢ) B_{S △ {i}}(t)`, the
sign `+` when `i ∈ S △ {i}`. -/
theorem hasDerivAt_cliffordExpUpper_update (t : EuclideanPoint n) (x₀ : ℝ)
    (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun s => 𝔈 (cliffordExpUpper t (x₀, Function.update x i s)))
      (Real.exp (-(euclideanNorm t * x₀)) • ∑ S, cliffordExpCoeff t x S •
        (((if i ∈ symmDiff S {i} then 1 else -1) * t i) •
          cliffordExpUpperCoeffCoord (symmDiff S {i}) t)) (x i) := by
  simp only [cliffordExpUpper_coord_eq]
  have h : HasDerivAt (fun s => ∑ S, cliffordExpCoeff t (Function.update x i s) S •
      cliffordExpUpperCoeffCoord S t)
      (∑ S, ((if i ∈ S then 1 else -1) * t i * cliffordExpCoeff t x (symmDiff S {i})) •
        cliffordExpUpperCoeffCoord S t) (x i) :=
    HasDerivAt.fun_sum fun S _ => (hasDerivAt_cliffordExpCoeff_update t x S i).smul_const _
  refine (h.const_smul (Real.exp (-(euclideanNorm t * x₀)))).congr_deriv ?_
  congr 1
  refine Fintype.sum_bijective (fun S => symmDiff S {i}) (symmDiff_left_involutive {i}).bijective
    _ _ fun S => ?_
  simp only [symmDiff_symmDiff_cancel_right, smul_smul]
  ring_nf

/-- **The weighted estimates of `∂ᵢ (α E₂)`** [BDS82, 31.8, p. 257, towards the monogenicity of
`LT`]: for `α` as in `exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpUpper_le`, every `i`
and `N`, the kernel `t ↦ α(t) ∂ᵢ E₂(t, x)` satisfies
`(1 + ‖t‖)^N ‖D_t^j (α ∂ᵢ E₂)(t, x)‖ ≤ C (1 + x₀)^N (1 + x₀⁻¹)^{N + 1} (1 + ‖x‖)^{N n} e^{−ρ x₀}`
on `ℝⁿ`, `j ≤ N`, `x₀ > 0`. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoff_update_cliffordExpUpper_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) (i : Fin n) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x₀ : ℝ, 0 < x₀ → ∀ x : EuclideanPoint n, ∀ j ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ j (fun t => α t •
        deriv (fun s => 𝔈 (cliffordExpUpper t (x₀, Function.update x i s))) (x i)) t‖ ≤
        C * (1 + x₀) ^ N * (1 + x₀⁻¹) ^ (N + 1) * (1 + ‖x‖) ^ (N * n) *
          Real.exp (-(ρ * x₀)) := by
  set σ : Finset (Fin n) → ℝ := fun S => if i ∈ symmDiff S {i} then 1 else -1
  have hgi : ContDiffOn ℝ ∞ (fun t : EuclideanPoint n => t i) {t | t ≠ 0} :=
    (contDiff_apply ℝ (fun _ => ℝ) i).contDiffOn
  have hb : ∀ S : Finset (Fin n), ContDiffOn ℝ ∞
      (fun t => (σ S * t i) • cliffordExpUpperCoeffCoord (symmDiff S {i}) t) {t | t ≠ 0} :=
    fun S => (contDiffOn_const.mul hgi).smul (contDiffOn_cliffordExpUpperCoeffCoord _)
  have hgrowth : ∀ (S : Finset (Fin n)) (j : ℕ), ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n,
      ρ ≤ euclideanNorm t → ‖iteratedFDerivWithin ℝ j
        (fun t => (σ S * t i) • cliffordExpUpperCoeffCoord (symmDiff S {i}) t) {t | t ≠ 0} t‖ ≤
        B * (1 + euclideanNorm t) := fun S j =>
    exists_norm_iteratedFDerivWithin_smul_le_of_homogeneous_one
      (contDiffOn_const.mul hgi)
      (fun c _ t => by simp only [Pi.smul_apply, smul_eq_mul, zpow_one]; ring)
      (fun t => by
        have hσ : |σ S| = 1 := by simp only [σ]; split_ifs <;> simp
        rw [abs_mul, hσ, one_mul]
        calc |t i| = ‖t i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖t‖ := norm_le_pi_norm t i
          _ ≤ euclideanNorm t := norm_le_euclideanNorm t)
      (contDiffOn_cliffordExpUpperCoeffCoord _) hρ
      (fun j => exists_norm_iteratedFDerivWithin_cliffordExpUpperCoeffCoord_le _ j hρ) j
  obtain ⟨C, hC0, hC⟩ := exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_growth hα hρ
    hα0 hαb (b := fun S t => (σ S * t i) • cliffordExpUpperCoeffCoord (symmDiff S {i}) t) hb
    hgrowth N
  refine ⟨C, hC0, fun x₀ hx₀ x j hj t => ?_⟩
  have hf : (fun t => α t •
      deriv (fun s => 𝔈 (cliffordExpUpper t (x₀, Function.update x i s))) (x i)) =
      fun t => α t • (Real.exp (-(euclideanNorm t * x₀)) •
        ∑ S, cliffordExpCoeff t x S •
          ((σ S * t i) • cliffordExpUpperCoeffCoord (symmDiff S {i}) t)) := by
    funext t
    rw [(hasDerivAt_cliffordExpUpper_update t x₀ x i).deriv]
  rw [hf]
  exact hC x₀ hx₀ x j hj t

end CliffordAnalysis
