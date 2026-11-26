/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.MultiPowerSeries
public import ClassicalAnalysis.Calculus.ElementaryAnalysis

/-!
# Convergent power series in finitely many variables and analytic functions

The two notions of a real-analytic function of `p ∈ σ → ℝ`, `σ` finite, agree.

* **A convergent power series is analytic.** Grouping the terms of `c = ∑_m c_m X^m` by degree,
  `P_d = ∑_{|m| = d} c_m M_m` with `M_m(h₁, …, h_d) = ∏ⱼ hⱼ(wⱼ)` for a word `w` of exponent `m`
  (`psMonomialML`) is a formal multilinear series of `psEval c` on the ball of convergence about
  `0` (`PSConv.hasFPowerSeriesOnBall`), so `psEval c` is analytic on that ball
  (`PSConv.analyticOnNhd`).
* **An analytic function is a convergent power series.** If `g`, valued in a Banach space `E`,
  has the power series `p` about `y`, expanding
  `p_k(h, …, h) = ∑_{l ∈ σᵏ} h_{l₁} ⋯ h_{l_k} p_k(e_{l₁}, …, e_{l_k})`
  (`coordSeries_apply_eq_sum`) and collecting the words `l` by their exponent gives coefficients
  `A_α = ∑_{α(l) = α} p_{|α|}(e_{l₁}, …)` with `g(x) = ∑_α (x − y)^α A_α` on a ball
  (`exists_hasSum_coordSeries_of_hasFPowerSeriesOnBall`); for `E = ℝ` this reads
  `g(z + y) = psEval c y` (`exists_psConv_of_analyticAt`). The double series over `(k, l)`
  converges absolutely for `‖y‖ < r'/(|σ| + 1)`, `r'` below the radius, and is regrouped
  (`hasSum_smul_tsum_fiber`).

The second direction is also the proof of
`CliffordAnalysis.exists_hasSum_multiPowerSeries_of_hasFPowerSeriesOnBall`
(`CliffordAnalysis/GeneralizedTaylor/MultiPowerSeriesOfAnalytic.lean`), its case `σ = Fin n`.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped NNReal ENNReal

namespace ClassicalAnalysis

variable {σ : Type*} [Fintype σ]

/-! ## Monomials as multilinear maps -/

/-- The exponents of a given degree form a finite type. -/
instance finite_degree_eq (d : ℕ) : Finite {m : σ →₀ ℕ // m.degree = d} :=
  (Finsupp.finite_of_degree_eq d).to_subtype

omit [Fintype σ] in
/-- A word in the variables with exponent `m`: each `i` repeated `mᵢ` times. -/
def monomialWord (m : σ →₀ ℕ) : List σ := (Finsupp.toMultiset m).toList

/-- The word of `m` has length `|m|`. -/
theorem length_monomialWord (m : σ →₀ ℕ) : (monomialWord m).length = m.degree := by
  rw [monomialWord, Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_eq_sum,
    Finsupp.sum_fintype _ _ fun _ => rfl]
  rfl

/-- Along the word of `m`, `∏ⱼ h(wⱼ) = ∏ᵢ hᵢ^{mᵢ}`. -/
theorem prod_map_monomialWord (m : σ →₀ ℕ) (h : σ → ℝ) :
    ((monomialWord m).map h).prod = ∏ i, h i ^ m i := by
  classical
  rw [← Multiset.prod_coe, ← Multiset.map_coe, monomialWord, Multiset.coe_toList,
    Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp only [Finsupp.count_toMultiset]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    rw [Finsupp.notMem_support_iff.1 hi, pow_zero]

/-- The monomial `h^m` as the symmetric multilinear map `(h₁, …, h_d) ↦ ∏ⱼ hⱼ(wⱼ)`, `w` the word
of `m`, `|m| = d`. -/
def psMonomialML {d : ℕ} (m : σ →₀ ℕ) (hm : m.degree = d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin d => σ → ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin d) ℝ).compContinuousLinearMap fun j =>
    ContinuousLinearMap.proj
      ((monomialWord m).get (Fin.cast (by rw [length_monomialWord, hm]) j))

/-- On the diagonal the monomial map is the monomial: `M_m(y, …, y) = y^m`. -/
theorem psMonomialML_apply_const {d : ℕ} (m : σ →₀ ℕ) (hm : m.degree = d) (y : σ → ℝ) :
    psMonomialML m hm (fun _ => y) = ∏ i, y i ^ m i := by
  have hd : d = (monomialWord m).length := by rw [length_monomialWord, hm]
  simp only [psMonomialML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.proj_apply, ContinuousMultilinearMap.mkPiAlgebra_apply]
  rw [Fin.prod_congr' (fun k => y ((monomialWord m).get k)) hd, ← prod_map_monomialWord,
    ← List.prod_ofFn]
  congr 1
  calc List.ofFn (fun k => y ((monomialWord m).get k)) = (List.ofFn (monomialWord m).get).map y :=
        by rw [List.map_ofFn]; rfl
    _ = (monomialWord m).map y := by rw [List.ofFn_get]

/-- `‖M_m‖ ≤ 1` in the sup norm. -/
theorem norm_psMonomialML_le {d : ℕ} (m : σ →₀ ℕ) (hm : m.degree = d) :
    ‖psMonomialML m hm‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  simp only [psMonomialML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.proj_apply, ContinuousMultilinearMap.mkPiAlgebra_apply, one_mul]
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (v j) _

/-! ## A convergent power series is analytic -/

/-- The formal multilinear series of `psEval c` at `0`: `P_d = ∑_{|m| = d} c_m M_m`. -/
def psFormalSeries (c : MvPowerSeries σ ℝ) : FormalMultilinearSeries ℝ (σ → ℝ) ℝ := fun d =>
  ∑' m : {m : σ →₀ ℕ // m.degree = d}, MvPowerSeries.coeff m.1 c • psMonomialML m.1 m.2

/-- `P_d(y, …, y) = ∑_{|m| = d} c_m y^m`. -/
theorem psFormalSeries_apply_const (c : MvPowerSeries σ ℝ) (d : ℕ) (y : σ → ℝ) :
    psFormalSeries c d (fun _ => y) =
      ∑' m : {m : σ →₀ ℕ // m.degree = d}, MvPowerSeries.coeff m.1 c * ∏ i, y i ^ m.1 i := by
  change ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => σ → ℝ) ℝ (fun _ => y)
      (∑' m : {m : σ →₀ ℕ // m.degree = d}, MvPowerSeries.coeff m.1 c • psMonomialML m.1 m.2) = _
  rw [Summable.of_finite.map_tsum _ (ContinuousLinearMap.continuous _)]
  simp only [ContinuousMultilinearMap.apply_apply, smul_apply,
    psMonomialML_apply_const, smul_eq_mul]

/-- `‖P_d‖ ≤ ∑_{|m| = d} |c_m|`. -/
theorem norm_psFormalSeries_le (c : MvPowerSeries σ ℝ) (d : ℕ) :
    ‖psFormalSeries c d‖ ≤ ∑' m : {m : σ →₀ ℕ // m.degree = d}, |MvPowerSeries.coeff m.1 c| := by
  refine (norm_tsum_le_tsum_norm Summable.of_finite).trans
    (Summable.tsum_le_tsum (fun m => ?_) Summable.of_finite Summable.of_finite)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_psMonomialML_le _ _)

/-- **A convergent power series is its own Taylor series**: `psFormalSeries c` is a power series of
`psEval c` on the ball of convergence about `0`. -/
theorem PSConv.hasFPowerSeriesOnBall {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r)
    (hr : 0 < r) :
    HasFPowerSeriesOnBall (psEval c) (psFormalSeries c) 0 (ENNReal.ofReal r) where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ => ?_
    have hρr : (ρ : ℝ) < r := by
      rw [← ENNReal.ofReal_coe_nnreal] at hρ
      exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hρ
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    have h := (hasSum_smul_tsum_fiber Finsupp.degree
      (fun m => |MvPowerSeries.coeff m c|) (fun d => (ρ : ℝ) ^ d)
      (fun _ => Summable.of_finite) (by
        refine (hc ρ ρ.coe_nonneg hρr).congr fun m => ?_
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ρ.coe_nonneg _), Real.norm_of_nonneg
          (abs_nonneg _), mul_comm])).2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) h
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ρ.coe_nonneg _), Real.norm_of_nonneg
      (tsum_nonneg fun _ => abs_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_psFormalSeries_le c d) (pow_nonneg ρ.coe_nonneg _)
  r_pos := ENNReal.ofReal_pos.2 hr
  hasSum := fun {y} hy => by
    have hyr : ‖y‖ < r := by
      rw [mem_eball_zero_iff, ← ofReal_norm] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hy
    have h := (hasSum_smul_tsum_fiber Finsupp.degree
      (fun m => MvPowerSeries.coeff m c * ∏ i, y i ^ m i) (fun _ => (1 : ℝ))
      (fun _ => Summable.of_finite) (by
        simpa only [one_smul, Real.norm_eq_abs] using hc.summable_abs hyr)).1
    simp only [one_smul] at h
    rw [zero_add, psEval_def]
    simpa only [psFormalSeries_apply_const] using h

/-- **A convergent power series is analytic** on its ball of convergence. -/
theorem PSConv.analyticOnNhd {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) :
    AnalyticOnNhd ℝ (psEval c) (Metric.ball 0 r) := fun y hy => by
  have hyr := mem_ball_zero_iff.1 hy
  have hr : 0 < r := (norm_nonneg y).trans_lt hyr
  refine (hc.hasFPowerSeriesOnBall hr).analyticAt_of_mem ?_
  rw [mem_eball_zero_iff, ← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hyr

/-! ## An analytic function is a convergent power series -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient `p_k(e_{l₁}, …, e_{l_k})` of a formal multilinear series on `σ → ℝ` at a word
`l` of coordinate directions. -/
def coordSeriesCoeff [DecidableEq σ] (p : FormalMultilinearSeries ℝ (σ → ℝ) E) :
    (Σ k, Fin k → σ) → E :=
  fun q => p q.1 fun j => Pi.single (q.2 j) 1

/-- **A multilinear term in coordinates**: `p_k(h, …, h) = ∑_l h_{l₁} ⋯ h_{l_k} p_k(e_{l₁}, …)`. -/
theorem coordSeries_apply_eq_sum [DecidableEq σ] (p : FormalMultilinearSeries ℝ (σ → ℝ) E)
    (k : ℕ) (h : σ → ℝ) :
    (p k fun _ => h) = ∑ l : Fin k → σ, (∏ j, h (l j)) • coordSeriesCoeff p ⟨k, l⟩ := by
  conv_lhs => rw [show (fun _ : Fin k => h) = fun _ => ∑ i, h i • Pi.single (M := fun _ => ℝ) i 1
    from funext fun _ => pi_eq_sum_univ' h]
  rw [(p k).map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(p k).map_smul_univ]
  rfl

/-- `‖p_k(e_{l₁}, …, e_{l_k})‖ ≤ ‖p_k‖` in the sup norm. -/
theorem norm_coordSeriesCoeff_le [DecidableEq σ] (p : FormalMultilinearSeries ℝ (σ → ℝ) E)
    (q : Σ k, Fin k → σ) : ‖coordSeriesCoeff p q‖ ≤ ‖p q.1‖ := by
  refine ((p q.1).le_opNorm _).trans (le_of_eq ?_)
  rw [Finset.prod_eq_one fun j _ => ?_, mul_one]
  rw [Pi.norm_single, norm_one]

omit [Fintype σ] in
/-- The exponent `α(l) = ∑ⱼ e_{lⱼ}` of a word `l`. -/
def psWordExponent (q : Σ k, Fin k → σ) : σ →₀ ℕ := ∑ j, Finsupp.single (q.2 j) 1

omit [Fintype σ] in
/-- The exponent of a word of length `k` has degree `k`. -/
theorem degree_psWordExponent (q : Σ k, Fin k → σ) : (psWordExponent q).degree = q.1 := by
  simp [psWordExponent, map_sum, Finsupp.degree_single]

/-- `h_{l₁} ⋯ h_{l_k} = ∏ᵢ hᵢ^{α(l)ᵢ}`. -/
theorem prod_eq_prod_psWordExponent (h : σ → ℝ) {k : ℕ} (l : Fin k → σ) :
    ∏ j, h (l j) = ∏ i, h i ^ (psWordExponent ⟨k, l⟩) i := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ l]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.prod_const]
  congr 1
  simp [psWordExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

/-- `|h_{l₁} ⋯ h_{l_k}| ≤ ‖h‖^k`. -/
theorem norm_prod_coord_le (h : σ → ℝ) {k : ℕ} (l : Fin k → σ) :
    ‖∏ j, h (l j)‖ ≤ ‖h‖ ^ k := by
  rw [norm_prod]
  calc ∏ j, ‖h (l j)‖ ≤ ∏ _j : Fin k, ‖h‖ := by
        gcongr with j
        exact norm_le_pi_norm h (l j)
    _ = ‖h‖ ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sum over all words of `‖p_k‖ ρ^k` converges when `|σ| ρ ≤ r` and `∑ₖ ‖p_k‖ rᵏ`
does. -/
theorem summable_norm_mul_pow_words (p : FormalMultilinearSeries ℝ (σ → ℝ) E)
    {r ρ : ℝ} (hρ : 0 ≤ ρ) (hnρ : Fintype.card σ * ρ ≤ r) (hs : Summable fun k => ‖p k‖ * r ^ k) :
    Summable fun q : (Σ k, Fin k → σ) => ‖p q.1‖ * ρ ^ q.1 := by
  refine (summable_sigma_of_nonneg fun q => by positivity).2 ⟨fun k => Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => by positivity) (fun k => ?_) hs
  have key : ∀ c : ℝ, ∑' _b : Fin k → σ, c = (Fintype.card σ ^ k : ℕ) * c := fun c => by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
  have h1 : (0 : ℝ) ≤ Fintype.card σ * ρ := by positivity
  calc ∑' _b : Fin k → σ, ‖p k‖ * ρ ^ k = (Fintype.card σ ^ k : ℕ) * (‖p k‖ * ρ ^ k) := key _
    _ = ‖p k‖ * (Fintype.card σ * ρ) ^ k := by push_cast; ring
    _ ≤ ‖p k‖ * r ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 hnρ k) (norm_nonneg _)

/-- **A convergent power series in finitely many variables is a multiple power series**: if `g`
has the power series `p` on a ball about `y`, then for some `R > 0` and coefficients
`A_α = ∑_{α(l) = α} p_{|α|}(e_{l₁}, …)`, `∑_α ‖A_α‖ ρ^{|α|}` converges for `ρ < R` and
`g(x) = ∑_α (x − y)^α A_α` for `‖x − y‖ < R` (sup norm). -/
theorem exists_hasSum_coordSeries_of_hasFPowerSeriesOnBall [CompleteSpace E]
    {g : (σ → ℝ) → E} {p : FormalMultilinearSeries ℝ (σ → ℝ) E}
    {y : σ → ℝ} {r : ENNReal} (hp : HasFPowerSeriesOnBall g p y r) :
    ∃ R > 0, ∃ A : (σ →₀ ℕ) → E,
      (∀ ρ, 0 ≤ ρ → ρ < R → Summable fun α => ‖A α‖ * ρ ^ α.degree) ∧
        ∀ x, ‖x - y‖ < R → HasSum (fun α => (∏ i, (x - y) i ^ α i) • A α) (g x) := by
  classical
  obtain ⟨r', hr'0, hr'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr'0' : (0 : ℝ) < r' := by exact_mod_cast ENNReal.coe_pos.1 hr'0
  have hs := p.summable_norm_mul_pow (hr'r.trans_le hp.r_le)
  set n := Fintype.card σ
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (r' : ℝ) / (n + 1) := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hnR : ∀ ρ, 0 ≤ ρ → ρ < R → n * ρ ≤ r' := fun ρ hρ hρR => by
    have : ρ * (n + 1) < r' := by rw [hRdef, lt_div_iff₀ (by positivity)] at hρR; exact hρR
    nlinarith
  obtain ⟨A, hAdef⟩ : ∃ A : (σ →₀ ℕ) → E,
      A = fun α => ∑' q : {q // psWordExponent q = α}, coordSeriesCoeff p q := ⟨_, rfl⟩
  -- the fibres converge absolutely
  have hfib : ∀ α, Summable fun q : {q // psWordExponent (σ := σ) q = α} =>
      ‖coordSeriesCoeff p q‖ := fun α => by
    have hu := (summable_norm_mul_pow_words p (half_pos hR).le (hnR _ (half_pos hR).le
      (half_lt_self hR)) hs).subtype (fun q => psWordExponent q = α)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (hu.mul_right ((R / 2) ^ α.degree)⁻¹)
    have hq : q.1.1 = α.degree := (q.2 ▸ degree_psWordExponent q.1).symm
    have hle := norm_coordSeriesCoeff_le p q
    simp only [Function.comp_apply]
    rw [hq] at hle ⊢
    rwa [mul_assoc, mul_inv_cancel₀ (pow_pos (half_pos hR) _).ne', mul_one]
  -- the main estimate, for `‖h‖ < R`
  have hmain : ∀ h : σ → ℝ, ‖h‖ < R →
      HasSum (fun α => (∏ i, h i ^ α i) • A α)
        (∑' q, (∏ i, h i ^ (psWordExponent q) i) • coordSeriesCoeff p q) ∧
      Summable fun α => ‖(∏ i, h i ^ α i) • A α‖ := fun h hh => by
    have hT : Summable fun q : (Σ k, Fin k → σ) =>
        ‖(∏ i, h i ^ (psWordExponent q) i) • coordSeriesCoeff p q‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
        (summable_norm_mul_pow_words p (norm_nonneg h) (hnR _ (norm_nonneg h) hh) hs)
      rw [← prod_eq_prod_psWordExponent, norm_smul, mul_comm]
      exact mul_le_mul (norm_coordSeriesCoeff_le p q) (norm_prod_coord_le h q.2)
        (norm_nonneg _) (norm_nonneg _)
    exact hAdef ▸ hasSum_smul_tsum_fiber psWordExponent (coordSeriesCoeff p)
      (fun α => ∏ i, h i ^ α i) hfib hT
  refine ⟨R, hR, A, fun ρ hρ hρR => ?_, fun x hx => ?_⟩
  · have hc : ‖(fun _ => ρ : σ → ℝ)‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ).2 fun _ => by
      rw [Real.norm_of_nonneg hρ]
    refine ((hmain _ (hc.trans_lt hρR)).2).congr fun α => ?_
    rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hρ _), mul_comm]
  · obtain ⟨h1, -⟩ := hmain (x - y) hx
    convert h1 using 1
    have hT : Summable fun q : (Σ k, Fin k → σ) =>
        (∏ j, (x - y) (q.2 j)) • coordSeriesCoeff p q := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
        (summable_norm_mul_pow_words p (norm_nonneg _) (hnR _ (norm_nonneg _) hx) hs))
      rw [norm_smul, mul_comm]
      exact mul_le_mul (norm_coordSeriesCoeff_le p q) (norm_prod_coord_le _ q.2)
        (norm_nonneg _) (norm_nonneg _)
    have hk := hT.hasSum.sigma fun k => hasSum_fintype (fun l : Fin k → σ =>
      (∏ j, (x - y) (l j)) • coordSeriesCoeff p ⟨k, l⟩)
    simp only [← coordSeries_apply_eq_sum] at hk
    have hball : x - y ∈ Metric.eball (0 : σ → ℝ) r := by
      have h2 : ‖x - y‖ < r' := lt_of_lt_of_le hx (by
        rw [hRdef]; exact div_le_self hr'0'.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
      refine mem_eball_zero_iff.2 (lt_of_le_of_lt ?_ hr'r)
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal h2.le
    have hv := hp.hasSum hball
    rw [add_sub_cancel] at hv
    rw [hv.unique hk]
    congr 1
    funext q
    rw [← prod_eq_prod_psWordExponent]

end Coordinates

/-- **An analytic function is a convergent power series**: if `g` is analytic at `z`, then for some
`R > 0` and some power series `c` converging on the ball of radius `R`,
`g(z + y) = psEval c y` for `‖y‖ < R`. -/
theorem exists_psConv_of_analyticAt {g : (σ → ℝ) → ℝ} {z : σ → ℝ} (hg : AnalyticAt ℝ g z) :
    ∃ R > 0, ∃ c : MvPowerSeries σ ℝ, PSConv c R ∧ ∀ y, ‖y‖ < R → psEval c y = g (z + y) := by
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨R, hR, A, hA, hsum⟩ := exists_hasSum_coordSeries_of_hasFPowerSeriesOnBall hp
  refine ⟨R, hR, A, fun ρ hρ hρR => (hA ρ hρ hρR).congr fun α => ?_, fun y hy => ?_⟩
  · rw [Real.norm_eq_abs]
    rfl
  · have h := hsum (z + y) (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at h
    refine (psEval_def (σ := σ) A y).trans (h.tsum_eq ▸ ?_)
    congr 1
    funext α
    rw [smul_eq_mul, mul_comm]
    rfl

end ClassicalAnalysis
