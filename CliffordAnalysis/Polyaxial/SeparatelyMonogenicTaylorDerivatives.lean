/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicTaylorCoefficients

/-!
# The coefficients of the separately monogenic Taylor series are the derivatives of `f`

**Theorem 3.3.2**, "Moreover", of [DSS92, II.3.3, p. 246]: the coefficients of the inner separately
spherical monogenic terms `P_{(k)} f(x) = ∑_{(l)} V_{(l)}(x) a_{(l)}` of the Taylor series of a
separately monogenic `f` in the products of the Fueter bases are the mixed derivatives `a_{(l)} =
(∏ⱼ ∂^{(l)_j}_{x_j}) f(0)` of `f` at the origin.
`Polyaxial/SeparatelyMonogenicTaylorCoefficients.lean` writes `P_{(k,l)} f` with the mixed
derivatives of `P_{(k,l)} f`; this file identifies them with those of `f`, for two blocks `ℝ^{a+1} ×
ℝ^{b+1}`, by differentiating the double series `f = ∑_{(k,l)} P_{(k,l)} f` termwise.

* `ContinuousMultilinearMap.opNorm_le_of_unitBall`, `IsDiagPoly.norm_iteratedFDeriv_le` — the
  polarization bound `‖D^k P(0)‖ ≤ 2^k ((k + 1)/ε)^k sup_{‖x‖≤ε} |P|` for `P` homogeneous of
  degree `k` (sup norm on `ℝᵐ`), from `IsDiagPoly.iteratedFDeriv_eq_sum_powerset`.
* `hasSum_iteratedFDeriv_of_hasSum_isDiagPoly` — **termwise differentiation**: if
  `g = ∑_{(j,i)} Q_{j,i}` on `‖x‖ < ε` with `Q_{j,i}` homogeneous of degree `j` and
  `|Q_{j,i}| ≤ C rʲ bᵢ` on `‖x‖ ≤ ε`, `∑ bᵢ < ∞`, then `g` has a power series at `0` with
  coefficients `(1/j!) ∑ᵢ D^j Q_{j,i}(0)` and `D^k g(0) = ∑ᵢ D^k Q_{k,i}(0)`;
  `iteratedFDeriv_eq_of_hasSum_isDiagPoly` is the case of one index.
* `isDiagPoly_sepTaylorTerm` — `P_{(k,l)} f` is homogeneous of degree `k` in `x₁` and `l` in `x₂`.
* `sepTaylorCoeff_sepTaylorTerm` — for `f` separately monogenic and continuous on
  `B(0, R₁) × B(0, R₂)`, `(∂^t_{x₂} ∂^s_{x₁} P_{(k,l)} f)(0) = (∂^t_{x₂} ∂^s_{x₁} f)(0)`,
  `|s| = k`, `|t| = l`: termwise in `x₁` at each small `x₂` (index `(k', l')`), then termwise in
  `x₂` for the series `∑_{l'} (∂^s_{x₁} P_{(k,l')} f)(0, x₂)`, each term homogeneous of degree `l'`
  in `x₂` by polarization (`isDiagPoly_blockTaylorCoeff_fst`) and bounded by the polarization bound.
* `sepTaylorTerm_eq_sum_blockFueterPolynomial_sepTaylorCoeff` — **"Moreover"**:
  `P_{(k,l)} f(x) = (1/(k! l!)) ∑_{s,t} V_s(x₁) V_t(x₂) (∂^t_{x₂} ∂^s_{x₁} f)(0)`.
* `hasSum_sum_blockFueterPolynomial_sepTaylorCoeff` — **Theorem 3.3.2 with its coefficients**:
  `f(x) = ∑_{(k,l)} (1/(k! l!)) ∑_{s,t} V_s(x₁) V_t(x₂) (∂^t_{x₂} ∂^s_{x₁} f)(0)` on the product.

## Deviations from the source

Two blocks, each of dimension at least `2`, as in `Polyaxial/SeparatelyMonogenicTaylor.lean`; sums
over words with weights `1/k!`, `1/l!` (`Harmonic/Polyaxial/BlockFueterExpansion.lean`). The source's `∏ⱼ
∂^{(l)_j}/∂x_j^{(l)_j} f(0)` is read as iterated: the `k`-th derivative in `x₁` of `x₁ ↦ f(x₁, x₂)`
at `x₁ = 0` for each `x₂` (`blockTaylorCoeff`), then the `l`-th derivative of the result in `x₂` at
`x₂ = 0` (`sepTaylorCoeff`); `f` being only `C¹` in each block, their existence is part of the
conclusion (the partial functions are analytic at `0`), not a hypothesis. The source infers the
coefficients from the real analyticity of `f` (Theorem 3.2.1, Siciak's theorem, not formalized);
here they come from the double series alone.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open scoped BigOperators NNReal ENNReal

namespace CliffordAnalysis

section Bounds

variable {m k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Euclidean norm against the sup norm: `|x| ≤ (m + 1) ‖x‖`. -/
theorem euclideanNorm_le_mul_norm (x : EuclideanPoint m) :
    euclideanNorm x ≤ ((m : ℝ) + 1) * ‖x‖ := by
  rw [euclideanNorm, Real.sqrt_le_left (by positivity)]
  calc euclideanNormSq x = ∑ i, x i ^ 2 := rfl
    _ ≤ ∑ _i : Fin m, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (m : ℝ) * ‖x‖ ^ 2 := by simp
    _ ≤ ((m : ℝ) + 1) ^ 2 * ‖x‖ ^ 2 := by
        gcongr
        nlinarith
    _ = (((m : ℝ) + 1) * ‖x‖) ^ 2 := by ring

/-- A continuous multilinear map bounded by `K` on the products of unit balls has norm at most
`K`. -/
theorem ContinuousMultilinearMap.opNorm_le_of_unitBall
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint m) W) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ v : Fin k → EuclideanPoint m, (∀ i, ‖v i‖ ≤ 1) → ‖T v‖ ≤ K) : ‖T‖ ≤ K := by
  refine T.opNorm_le_bound hK fun v => ?_
  by_cases h0 : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [T.map_coord_zero i hi, norm_zero]
    exact mul_nonneg hK (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · push Not at h0
    have hv : v = fun i => ‖v i‖ • (‖v i‖⁻¹ • v i) := funext fun i => by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h0 i)), one_smul]
    conv_lhs => rw [hv, T.map_smul_univ, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm]
    have hu : ∀ i, ‖‖v i‖⁻¹ • v i‖ ≤ 1 := fun i => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 i))]
    exact mul_le_mul_of_nonneg_right (hT _ hu) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- **The polarization bound**: if `P` is homogeneous of degree `k` and `|P| ≤ M` on the ball
`‖x‖ ≤ ε`, then `‖D^k P(0)‖ ≤ 2^k ((k + 1)/ε)^k M`. -/
theorem IsDiagPoly.norm_iteratedFDeriv_le {P : EuclideanPoint m → W} (h : IsDiagPoly k P)
    {ε M : ℝ} (hε : 0 < ε) (hM0 : 0 ≤ M) (hM : ∀ x, ‖x‖ ≤ ε → ‖P x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k P 0‖ ≤ 2 ^ k * (((k : ℝ) + 1) / ε) ^ k * M := by
  refine ContinuousMultilinearMap.opNorm_le_of_unitBall _ (by positivity) fun v hv => ?_
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hsc : iteratedFDeriv ℝ k P 0 (fun i => c • v i) = c ^ k • iteratedFDeriv ℝ k P 0 v := by
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  have hpol := h.iteratedFDeriv_eq_sum_powerset 0 (fun i => c • v i)
  have hb : ‖iteratedFDeriv ℝ k P 0 (fun i => c • v i)‖ ≤ 2 ^ k * M := by
    rw [hpol]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ S : Finset (Fin k), ‖((-1 : ℝ) ^ (k - S.card)) • P (∑ i ∈ S, c • v i)‖
        ≤ ∑ _S : Finset (Fin k), M := Finset.sum_le_sum fun S _ => by
          rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine hM _ ((norm_sum_le _ _).trans ?_)
          calc ∑ i ∈ S, ‖c • v i‖ ≤ ∑ _i ∈ S, c := Finset.sum_le_sum fun i _ => by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
                exact mul_le_of_le_one_right hc0.le (hv i)
            _ = S.card * c := by simp
            _ ≤ ((k : ℝ) + 1) * c := by
                gcongr
                exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin k)).trans
                  (Nat.le_succ k)
            _ = ε := by rw [hc]; field_simp
      _ = 2 ^ k * M := by simp [Fintype.card_finset]
  rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hc0 k)] at hb
  rw [div_pow, show (((k : ℝ) + 1) ^ k / ε ^ k) = (c ^ k)⁻¹ by rw [hc, div_pow, inv_div]]
  rw [mul_comm (2 ^ k) _, mul_assoc, inv_mul_eq_div, le_div_iff₀ (pow_pos hc0 k), mul_comm]
  exact hb

/-- The `k`-th derivative of a homogeneous polynomial of degree `k` on the diagonal:
`D^k P(x)(y, …, y) = k! P(y)`. -/
theorem IsDiagPoly.iteratedFDeriv_apply_const {P : EuclideanPoint m → W} (h : IsDiagPoly k P)
    (x y : EuclideanPoint m) :
    iteratedFDeriv ℝ k P x (fun _ => y) = (k.factorial : ℝ) • P y := by
  obtain ⟨N, rfl⟩ := h.eq
  rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℝ]

end Bounds

section PowerSeries

variable {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Termwise differentiation of a normally convergent series of homogeneous polynomials**: if
`g = ∑_{(j,i)} Q_{j,i}` on the ball `‖x‖ < ε`, with `Q_{j,i}` homogeneous of degree `j` and
`|Q_{j,i}(x)| ≤ C rʲ bᵢ` for `‖x‖ ≤ ε`, `∑ bᵢ < ∞`, then `g` is analytic at `0` and
`D^k g(0) = ∑ᵢ D^k Q_{k,i}(0)`. -/
theorem hasSum_iteratedFDeriv_of_hasSum_isDiagPoly {ι : Type*} {g : EuclideanPoint m → W}
    {Q : ℕ → ι → EuclideanPoint m → W} (hQ : ∀ j i, IsDiagPoly j (Q j i))
    {ε C r : ℝ} {b : ι → ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hC : 0 ≤ C) (hb0 : ∀ i, 0 ≤ b i)
    (hb : Summable b) (hbound : ∀ j i x, ‖x‖ ≤ ε → ‖Q j i x‖ ≤ C * r ^ j * b i)
    (hsum : ∀ x, ‖x‖ < ε → HasSum (fun p : ℕ × ι => Q p.1 p.2 x) (g x)) (k : ℕ) :
    HasSum (fun i => iteratedFDeriv ℝ k (Q k i) 0) (iteratedFDeriv ℝ k g 0) := by
  have hD : ∀ j i, ‖iteratedFDeriv ℝ j (Q j i) 0‖ ≤
      (2 ^ j * (((j : ℝ) + 1) / ε) ^ j * (C * r ^ j)) * b i := fun j i => by
    refine ((hQ j i).norm_iteratedFDeriv_le hε (by have := hb0 i; positivity)
      (hbound j i)).trans_eq ?_
    ring
  have hsD : ∀ j, Summable fun i => iteratedFDeriv ℝ j (Q j i) 0 := fun j =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hD j)
      (hb.mul_left _))
  obtain ⟨B, hB⟩ : ∃ B, B = ∑' i, b i := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ tsum_nonneg hb0
  let p : FormalMultilinearSeries ℝ (EuclideanPoint m) W := fun j =>
    ((j.factorial : ℝ))⁻¹ • ∑' i, iteratedFDeriv ℝ j (Q j i) 0
  -- the norms of the coefficients
  have hp : ∀ j, ‖p j‖ ≤ Real.exp 1 * C * B * (2 * Real.exp 1 * r / ε) ^ j := fun j => by
    have h1 : ‖∑' i, iteratedFDeriv ℝ j (Q j i) 0‖ ≤
        (2 ^ j * (((j : ℝ) + 1) / ε) ^ j * (C * r ^ j)) * B := by
      rw [hB, ← tsum_mul_left]
      exact tsum_of_norm_bounded ((hb.mul_left _).hasSum) (hD j)
    have h2 : ((j : ℝ) + 1) ^ j / j.factorial ≤ Real.exp 1 * Real.exp 1 ^ j := by
      have := Real.pow_div_factorial_le_exp (x := (j : ℝ) + 1) (by positivity) (j + 1)
      rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ] at this
      have e : Real.exp 1 * Real.exp 1 ^ j = Real.exp ((j : ℝ) + 1) := by
        rw [Real.exp_one_pow, ← Real.exp_add, add_comm]
      rw [e]
      calc ((j : ℝ) + 1) ^ j / j.factorial
          = ((j : ℝ) + 1) ^ j * ((j : ℝ) + 1) / (((j : ℝ) + 1) * j.factorial) := by
            field_simp
        _ ≤ _ := this
    calc ‖p j‖ ≤ ((j.factorial : ℝ))⁻¹ * ((2 ^ j * (((j : ℝ) + 1) / ε) ^ j * (C * r ^ j)) * B) := by
          show ‖((j.factorial : ℝ))⁻¹ • ∑' i, iteratedFDeriv ℝ j (Q j i) 0‖ ≤ _
          refine (norm_smul_le ((j.factorial : ℝ))⁻¹
            (∑' i, iteratedFDeriv ℝ j (Q j i) 0)).trans ?_
          rw [norm_inv, Real.norm_natCast]
          gcongr
      _ = (((j : ℝ) + 1) ^ j / j.factorial) * (C * B * (2 * r / ε) ^ j) := by
          simp only [div_pow, mul_pow]
          field_simp
      _ ≤ (Real.exp 1 * Real.exp 1 ^ j) * (C * B * (2 * r / ε) ^ j) := by gcongr
      _ = _ := by simp only [div_pow, mul_pow]; ring
  -- the radius
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ε / (2 * Real.exp 1 * (r + 1)) := ⟨_, rfl⟩
  have he : 1 < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρε : ρ < ε := by
    rw [hρ, div_lt_iff₀ (by positivity)]
    exact lt_mul_of_one_lt_right hε (by nlinarith)
  have hq : 2 * Real.exp 1 * r / ε * ρ ≤ 1 := by
    rw [hρ, show 2 * Real.exp 1 * r / ε * (ε / (2 * Real.exp 1 * (r + 1))) = r / (r + 1) by
      field_simp]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hpow : ∀ j, ‖p j‖ * ρ ^ j ≤ Real.exp 1 * C * B := fun j => by
    calc ‖p j‖ * ρ ^ j ≤ (Real.exp 1 * C * B * (2 * Real.exp 1 * r / ε) ^ j) * ρ ^ j :=
          mul_le_mul_of_nonneg_right (hp j) (by positivity)
      _ = Real.exp 1 * C * B * (2 * Real.exp 1 * r / ε * ρ) ^ j := by rw [mul_pow]; ring
      _ ≤ Real.exp 1 * C * B * 1 := by
          gcongr
          exact pow_le_one₀ (by positivity) hq
      _ = _ := mul_one _
  obtain ⟨ρn, hρn⟩ : ∃ ρn : ℝ≥0, (ρn : ℝ) = ρ := ⟨⟨ρ, hρ0.le⟩, rfl⟩
  have hps : HasFPowerSeriesOnBall g p 0 (ρn : ℝ≥0∞) :=
    { r_le := p.le_radius_of_bound _ (by rw [hρn]; exact hpow)
      r_pos := by
        rw [ENNReal.coe_pos, ← NNReal.coe_pos, hρn]
        exact hρ0
      hasSum := fun {y} hy => by
        have hy' : ‖y‖ < ρ := by
          rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, hρn] at hy
          exact hy
        rw [zero_add]
        refine (hsum y (hy'.trans hρε)).prod_fiberwise fun j => ?_
        have h1 := (hsD j).hasSum.mapL
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => EuclideanPoint m) W fun _ => y)
        simp only [ContinuousMultilinearMap.apply_apply,
          (hQ j _).iteratedFDeriv_apply_const] at h1
        have h2 := h1.const_smul ((j.factorial : ℝ))⁻¹
        simp only [smul_smul,
          inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).2 (Nat.factorial_ne_zero j)), one_smul] at h2
        exact h2 }
  have hk : iteratedFDeriv ℝ k g 0 = ∑' i, iteratedFDeriv ℝ k (Q k i) 0 := by
    ext v
    rw [hps.iteratedFDeriv_eq_sum_of_completeSpace]
    have hsym : ∀ σ : Equiv.Perm (Fin k), p k (fun i => v (σ i)) =
        ((k.factorial : ℝ))⁻¹ • (∑' i, iteratedFDeriv ℝ k (Q k i) 0) v := by
      intro σ
      show (((k.factorial : ℝ))⁻¹ • ∑' i, iteratedFDeriv ℝ k (Q k i) 0) (fun i => v (σ i)) = _
      rw [smul_apply]
      congr 1
      have h1 := (hsD k).hasSum.mapL
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanPoint m) W fun i => v (σ i))
      have h2 := (hsD k).hasSum.mapL
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanPoint m) W v)
      simp only [ContinuousMultilinearMap.apply_apply] at h1 h2
      have h3 : ∀ i, iteratedFDeriv ℝ k (Q k i) 0 (fun j => v (σ j)) =
          iteratedFDeriv ℝ k (Q k i) 0 v := fun i => (hQ k i).iteratedFDeriv_comp_perm 0 v σ
      simp only [h3] at h1
      exact h1.unique h2
    simp only [hsym]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).2 (Nat.factorial_ne_zero k)), one_smul]
  rw [hk]
  exact (hsD k).hasSum

/-- **Termwise differentiation**, one index: if `g = ∑ⱼ Qⱼ` on `‖x‖ < ε`, `Qⱼ` homogeneous of degree
`j` with `|Qⱼ(x)| ≤ C rʲ` for `‖x‖ ≤ ε`, then `D^k g(0) = D^k Q_k(0)`. -/
theorem iteratedFDeriv_eq_of_hasSum_isDiagPoly {g : EuclideanPoint m → W}
    {Q : ℕ → EuclideanPoint m → W} (hQ : ∀ j, IsDiagPoly j (Q j)) {ε C r : ℝ} (hε : 0 < ε)
    (hr0 : 0 ≤ r) (hC : 0 ≤ C) (hbound : ∀ j x, ‖x‖ ≤ ε → ‖Q j x‖ ≤ C * r ^ j)
    (hsum : ∀ x, ‖x‖ < ε → HasSum (fun j => Q j x) (g x)) (k : ℕ) :
    iteratedFDeriv ℝ k g 0 = iteratedFDeriv ℝ k (Q k) 0 := by
  have h := hasSum_iteratedFDeriv_of_hasSum_isDiagPoly (ι := Unit) (Q := fun j _ => Q j)
    (fun j _ => hQ j) hε hr0 hC (b := fun _ => 1) (fun _ => zero_le_one)
    (hasSum_fintype _).summable (fun j _ x hx => by simpa using hbound j x hx)
    (fun x hx => (Equiv.prodPUnit ℕ).hasSum_iff.2 (hsum x hx)) k
  exact (h.unique (hasSum_fintype _)).trans (by simp)

end PowerSeries

section TwoBlocks

variable {a b : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- `P_{(k,l)} f` is homogeneous of degree `k` in `x₁` and of degree `l` in `x₂`
(`exists_sepTaylorTerm_eq_diag_fst`, in `x₂` through `sepTaylorTerm_eq_swap`). -/
theorem isDiagPoly_sepTaylorTerm (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω)
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) (k l : ℕ) :
    (∀ x₂, IsDiagPoly k fun x₁ => sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂)) ∧
      ∀ x₁, IsDiagPoly l fun x₂ => sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂) := by
  have hc' : ContinuousOn (f ∘ Prod.swap) (euclideanClosedBall 0 R₂ ×ˢ euclideanClosedBall 0 R₁) :=
    hc.comp continuous_swap.continuousOn fun y hy => ⟨hy.2, hy.1⟩
  refine ⟨fun x₂ => ?_, fun x₁ => ?_⟩
  · obtain ⟨N, hN, -⟩ := exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₁ ρ₂ hR₁ hR₂ hc k l x₂
    exact ⟨N, hN⟩
  · obtain ⟨N, hN, -⟩ := exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₂ ρ₁ hR₂ hR₁ hc' l k x₁
    exact ⟨N, fun x₂ => by
      show sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂) = _
      rw [sepTaylorTerm_eq_swap ha hb ρ₁ ρ₂ hR₁ hR₂ hΩ hsub hf hc]
      exact hN x₂⟩

/-- The standard basis vectors have sup norm `1`. -/
theorem norm_standardBasisVector {m : ℕ} (i : Fin m) : ‖standardBasisVector i‖ = 1 := by
  classical
  rw [standardBasisVector, Pi.norm_single, norm_one]

/-- **The coefficients are the mixed derivatives of `f`** [DSS92, II.3.3, Theorem 3.3.2,
"Moreover", p. 246]: for `f` separately monogenic and continuous on `B(0, R₁) × B(0, R₂)`, the mixed
derivatives `(∂^t_{x₂} ∂^s_{x₁} ·)(0, 0)` of `f` exist in the sense of `sepTaylorCoeff` and equal
those of its bihomogeneous term `P_{(k,l)} f`, `k = |s|`, `l = |t|`: the series
`∑_{(k,l)} P_{(k,l)} f` is differentiated termwise, first in `x₁` for each small `x₂`, then in `x₂`
(`hasSum_iteratedFDeriv_of_hasSum_isDiagPoly`). -/
theorem sepTaylorCoeff_sepTaylorTerm (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    (hc : ContinuousOn f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂)) {k l : ℕ}
    (s : Fin k → Fin a) (t : Fin l → Fin b) :
    sepTaylorCoeff s t (sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f k l) = sepTaylorCoeff s t f := by
  have hΩ : IsOpen (euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂) :=
    (isOpen_euclideanBall 0 R₁).prod (isOpen_euclideanBall 0 R₂)
  have hs := euclideanClosedBall_prod_subset (a := a) (b := b) (half_lt_self hR₁)
    (half_lt_self hR₂)
  have hdiag := fun k l => isDiagPoly_sepTaylorTerm ha hb ρ₁ ρ₂ (half_pos hR₁) (half_pos hR₂) hΩ hs
    hf (hc.mono hs) k l
  obtain ⟨C, r₁, r₂, hC, hr₁0, -, hr₂0, hr₂1, hT⟩ := exists_norm_sepTaylorTerm_le ha hb ρ₁ ρ₂
    (hc.mono hs) (s₁ := R₁ / 4) (by positivity) (by linarith) (s₂ := R₂ / 4) (by positivity)
    (by linarith)
  have hsum := (hasSum_sepTaylorTerm_euclideanBall ha hb ρ₁ ρ₂ hR₁ hR₂ hf hc).2.1
  -- sup-norm radii inside the Euclidean balls of radii `Rⱼ/4`
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = R₁ / 4 / (((a + 1 : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = R₂ / 4 / (((b + 1 : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; positivity
  have hE₁ : ∀ x₁ : EuclideanPoint (a + 1), ‖x₁‖ ≤ ε₁ → euclideanNorm x₁ ≤ R₁ / 4 :=
    fun x₁ hx => (euclideanNorm_le_mul_norm x₁).trans <| by
      have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) + 1)
      refine this.trans_eq ?_
      rw [hε₁]
      field_simp
  have hE₂ : ∀ x₂ : EuclideanPoint (b + 1), ‖x₂‖ ≤ ε₂ → euclideanNorm x₂ ≤ R₂ / 4 :=
    fun x₂ hx => (euclideanNorm_le_mul_norm x₂).trans <| by
      have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) + 1)
      refine this.trans_eq ?_
      rw [hε₂]
      field_simp
  have hB : ∀ x₁ x₂, ‖x₁‖ ≤ ε₁ → ‖x₂‖ ≤ ε₂ →
      (x₁, x₂) ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
        euclideanBall (0 : EuclideanPoint (b + 1)) R₂ := fun x₁ x₂ h₁ h₂ => by
    have := hE₁ x₁ h₁
    have := hE₂ x₂ h₂
    constructor
    · show euclideanNorm (x₁ - 0) < R₁
      rw [sub_zero]; linarith
    · show euclideanNorm (x₂ - 0) < R₂
      rw [sub_zero]; linarith
  -- termwise in `x₁`
  have step1 : ∀ x₂ : EuclideanPoint (b + 1), ‖x₂‖ ≤ ε₂ →
      HasSum (fun j => blockTaylorCoeff s fun x₁ =>
        sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f k j (x₁, x₂))
        (blockTaylorCoeff s fun x₁ => f (x₁, x₂)) := by
    intro x₂ hx₂
    have h := hasSum_iteratedFDeriv_of_hasSum_isDiagPoly (g := fun x₁ => f (x₁, x₂))
      (Q := fun j i x₁ => sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f j i (x₁, x₂))
      (fun j i => (hdiag j i).1 x₂) hε₁0 hr₁0 hC (b := fun i => r₂ ^ i)
      (fun i => pow_nonneg hr₂0 i) (summable_geometric_of_lt_one hr₂0 hr₂1)
      (fun j i x₁ hx₁ => hT j i (x₁, x₂) (hE₁ x₁ hx₁) (hE₂ x₂ hx₂))
      (fun x₁ hx₁ => hsum (x₁, x₂) (hB x₁ x₂ hx₁.le hx₂)) k
    exact h.mapL (ContinuousMultilinearMap.apply ℝ _ W _)
  -- then in `x₂`
  have hG : ∀ j, IsDiagPoly j fun x₂ => blockTaylorCoeff s fun x₁ =>
      sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f k j (x₁, x₂) := fun j =>
    isDiagPoly_blockTaylorCoeff_fst s (hdiag k j).1 (hdiag k j).2
  have hGb : ∀ j x₂, ‖x₂‖ ≤ ε₂ → ‖blockTaylorCoeff s (fun x₁ =>
      sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f k j (x₁, x₂))‖ ≤
      (2 ^ k * (((k : ℝ) + 1) / ε₁) ^ k * (C * r₁ ^ k)) * r₂ ^ j := by
    intro j x₂ hx₂
    have hD := ((hdiag k j).1 x₂).norm_iteratedFDeriv_le hε₁0 (M := C * r₁ ^ k * r₂ ^ j)
      (by positivity) (fun x₁ hx₁ => hT k j (x₁, x₂) (hE₁ x₁ hx₁) (hE₂ x₂ hx₂))
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [norm_standardBasisVector, Finset.prod_const_one, mul_one]
    exact hD.trans_eq (by ring)
  have h := iteratedFDeriv_eq_of_hasSum_isDiagPoly
    (g := fun x₂ => blockTaylorCoeff s fun x₁ => f (x₁, x₂)) hG hε₂0 hr₂0 (by positivity) hGb
    (fun x₂ hx₂ => step1 x₂ hx₂.le) l
  simp only [sepTaylorCoeff, blockTaylorCoeff] at h ⊢
  rw [h]

/-- **Theorem 3.3.2, "Moreover"** [DSS92, II.3.3, p. 246], for two blocks: the term `P_{(k,l)} f`
of the Taylor series of `f` separately monogenic and continuous on `B(0, R₁) × B(0, R₂)` is
`P_{(k,l)} f(x) = (1/(k! l!)) ∑_{s ∈ {1,…,a}^k} ∑_{t ∈ {1,…,b}^l} V_s(x₁) V_t(x₂) a_{s,t}`, with
`a_{s,t} = (∂^t_{x₂} ∂^s_{x₁} f)(0, 0)`. -/
theorem sepTaylorTerm_eq_sum_blockFueterPolynomial_sepTaylorCoeff (ha : 2 ≤ a + 1)
    (hb : 2 ≤ b + 1) (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    (hc : ContinuousOn f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂)) (k l : ℕ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) :
    sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f k l x =
      ((k.factorial * l.factorial : ℕ) : ℝ)⁻¹ • ∑ s : Fin k → Fin a, ∑ t : Fin l → Fin b,
        ρ₁ (blockFueterPolynomial s x.1) (ρ₂ (blockFueterPolynomial t x.2)
          (sepTaylorCoeff s t f)) := by
  have hΩ : IsOpen (euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂) :=
    (isOpen_euclideanBall 0 R₁).prod (isOpen_euclideanBall 0 R₂)
  have hs := euclideanClosedBall_prod_subset (a := a) (b := b) (half_lt_self hR₁)
    (half_lt_self hR₂)
  rw [sepTaylorTerm_eq_sum_blockFueterPolynomial ha hb ρ₁ ρ₂ (half_pos hR₁) (half_pos hR₂) hΩ hs
    hf (hc.mono hs) k l x]
  simp only [sepTaylorCoeff_sepTaylorTerm ha hb ρ₁ ρ₂ hR₁ hR₂ hf hc]

/-- **The Taylor series of a separately monogenic function in the products of the Fueter bases,
with the mixed derivatives as coefficients** [DSS92, II.3.3, Theorem 3.3.2, p. 246], for
`ℝ^{a+1} × ℝ^{b+1}`, `a + 1, b + 1 ≥ 2`, and `f` separately monogenic and continuous on
`B(0, R₁) × B(0, R₂)`: on the product,
`f(x) = ∑_{(k,l)} (1/(k! l!)) ∑_{s,t} V_s(x₁) V_t(x₂) a_{s,t}`, `s ∈ {1,…,a}^k`,
`t ∈ {1,…,b}^l`, `a_{s,t} = (∂^t_{x₂} ∂^s_{x₁} f)(0)`. -/
theorem hasSum_sum_blockFueterPolynomial_sepTaylorCoeff (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    (hc : ContinuousOn f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    {x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)}
    (hx : x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂) :
    HasSum (fun p : ℕ × ℕ => ((p.1.factorial * p.2.factorial : ℕ) : ℝ)⁻¹ •
      ∑ s : Fin p.1 → Fin a, ∑ t : Fin p.2 → Fin b,
        ρ₁ (blockFueterPolynomial s x.1) (ρ₂ (blockFueterPolynomial t x.2)
          (sepTaylorCoeff s t f))) (f x) := by
  have h := hasSum_sum_blockFueterPolynomial_euclideanBall ha hb ρ₁ ρ₂ hR₁ hR₂ hf hc hx
  simpa only [sepTaylorCoeff_sepTaylorTerm ha hb ρ₁ ρ₂ hR₁ hR₂ hf hc] using h

end TwoBlocks

end CliffordAnalysis
