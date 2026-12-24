/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CliffordOrthogonalPolynomials
public import ClassicalAnalysis.SpecialFunctions.GeneralizedJacobiWeight
public import ClassicalAnalysis.SpecialFunctions.BinomialHypergeometric

/-!
# Clifford algebra-valued orthogonal polynomials in the open unit ball

[BDeSS04d]: the integral over the open unit ball `B(1)` of a `ℂ_m`-valued function
`G(r) P⁺ + G(−r) P⁻`, `r = |x|`, is a scalar integral over `[−1, 1]`,
`(A_m/2) ∫_{−1}^{1} G(r) |r|^{m−1} dr` (`complexCliffordIntegral_ball_cliffordHeaviside`), and
`∫_{B(1)} G(r) P⁺ = (A_m/2) ∫₀¹ G(r) r^{m−1} dr`, `∫_{B(1)} G(−r) P⁻ = (A_m/2)(−1)^{m−1}
∫_{−1}^0 G(r) r^{m−1} dr`. Hence the paper's two constructions on `B(1)` (Type 1 and Type 2, for
any `ℂ_m`-valued weight of the form `W(r) P⁺ + W(−r) P⁻`, in particular `W(ix)` for a power series
converging on `]−1, 1[`), and its three families:

* `generalizedCliffordJacobi` — `J_n^{(α,β)}(ix)`, orthogonal on `B(1)` for
  `(1 + ix)^α (1 − ix)^β`, `α, β > −1` (`integral_ball_generalizedCliffordJacobi`);
* `generalizedCliffordGegenbauer` — `G_n^{(α)}(ix)`, orthogonal for `(1 − |x|²)^α`, with their
  recurrence, Jacobi forms, explicit expressions, the first ones `G₂, …, G₅`
  (`generalizedCliffordGegenbauer_two`–`…_five`) and relation to Cnops' Clifford–Gegenbauer
  polynomials `C^α_{n,m}` (`gegenbauerRadial`);
* `atiaCliffordJacobi` — `J̃_n^{(α,α+1)}(ix)`, Atia's polynomials at `μ = 1 − m`, orthogonal for
  `(1 + ix)^α (1 − ix)^{α+1}`, the first ones `J̃₁, …, J̃₅` (`atiaCliffordJacobi_one`–`…_five`);
* `shiftedCliffordJacobi` — `Q_n^{(α)}(ix) = P_n^{(α,m−1)}(2ix − 1)`, orthogonal for
  `(1 − ix)^α P⁺` with the norm `(A_m/2) Γ(α + n + 1) Γ(m + n)/(n! Γ(α + n + m)(α + 2n + m))`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial MeasureTheory Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ℂₘ" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra m

/-! ### Integrals over the unit ball -/

private theorem ball_indicator_eq (G : ℝ → ℂ) (x : EuclideanPoint m) :
    {x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        (fun x => G (euclideanNorm x) • cliffordHeavisidePos x +
          G (-euclideanNorm x) • cliffordHeavisideNeg x) x =
      (Ioo (-1) 1).indicator G (euclideanNorm x) • cliffordHeavisidePos x +
        (Ioo (-1) 1).indicator G (-euclideanNorm x) • cliffordHeavisideNeg x := by
  have h0 := euclideanNorm_nonneg x
  by_cases h : euclideanNorm x < 1
  · rw [indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      indicator_of_mem (show euclideanNorm x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, h⟩),
      indicator_of_mem (show -euclideanNorm x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
  · rw [indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      indicator_of_notMem (show euclideanNorm x ∉ Ioo (-1 : ℝ) 1 from fun h' => h h'.2),
      indicator_of_notMem (show -euclideanNorm x ∉ Ioo (-1 : ℝ) 1 from fun h' => by
        have := h'.1; have := not_lt.1 h; linarith)]
    simp

/-- **The Type 1 reduction on `B(1)`**: for `0 < m` and `|r|^{m−1} G(r)` integrable on `[−1, 1]`,
`∫_{B(1)} (G(r) P⁺ + G(−r) P⁻) dV = (A_m/2) ∫_{−1}^{1} |r|^{m−1} G(r) dr`. -/
theorem complexCliffordIntegral_ball_cliffordHeaviside (hm : 0 < m) {G : ℝ → ℂ}
    (hG : IntervalIntegrable (fun r : ℝ => |r| ^ (m - 1) • G r) volume (-1) 1) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => G (euclideanNorm x) • cliffordHeavisidePos x +
          G (-euclideanNorm x) • cliffordHeavisideNeg x) =
      (((sphereMeasure m).real univ / 2) • ∫ r in (-1 : ℝ)..1, |r| ^ (m - 1) • G r) • (1 : ℂₘ) := by
  have hfun := funext (ball_indicator_eq (m := m) G)
  rw [hfun]
  have hI : IntegrableOn (fun r : ℝ => |r| ^ (m - 1) • G r) (Ioo (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hG
  have hint : Integrable fun r : ℝ => |r| ^ (m - 1) • (Ioo (-1) 1).indicator G r := by
    refine ((integrable_indicator_iff measurableSet_Ioo).2 hI).congr
      (Filter.Eventually.of_forall fun r => ?_)
    by_cases h : r ∈ Ioo (-1 : ℝ) 1 <;> simp [h]
  rw [complexCliffordIntegral_cliffordHeaviside hm hint]
  congr 2
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext r
  by_cases h : r ∈ Ioo (-1 : ℝ) 1 <;> simp [h]

/-- **The Type 2 reduction on `B(1)`**: `∫_{B(1)} G(r) P⁺ dV = (A_m/2) ∫₀¹ r^{m−1} G(r) dr`. -/
theorem complexCliffordIntegral_ball_smul_cliffordHeavisidePos (hm : 0 < m) (G : ℝ → ℂ) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => G (euclideanNorm x) • cliffordHeavisidePos x) =
      (((sphereMeasure m).real univ / 2) • ∫ r in (0 : ℝ)..1, r ^ (m - 1) • G r) • (1 : ℂₘ) := by
  have hfun : ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
      fun x => G (euclideanNorm x) • cliffordHeavisidePos x) =
        fun x => (Iio 1).indicator G (euclideanNorm x) • cliffordHeavisidePos x := by
    funext x
    by_cases h : euclideanNorm x < 1
    · rw [indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
        indicator_of_mem (show euclideanNorm x ∈ Iio (1 : ℝ) from h)]
    · rw [indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
        indicator_of_notMem (show euclideanNorm x ∉ Iio (1 : ℝ) from h), zero_smul]
  rw [hfun, complexCliffordIntegral_smul_cliffordHeavisidePos hm]
  congr 2
  have h : (fun r : ℝ => r ^ (m - 1) • (Iio 1).indicator G r) =
      (Iio 1).indicator fun r => r ^ (m - 1) • G r := by
    funext r
    by_cases h : r ∈ Iio (1 : ℝ) <;> simp [h]
  rw [h, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]


/-- With `P⁻`: `∫_{B(1)} G(−r) P⁻ dV = (A_m/2)(−1)^{m−1} ∫_{−1}^0 r^{m−1} G(r) dr`. -/
theorem complexCliffordIntegral_ball_smul_cliffordHeavisideNeg (hm : 0 < m) (G : ℝ → ℂ) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => G (-euclideanNorm x) • cliffordHeavisideNeg x) =
      (((sphereMeasure m).real univ / 2 * (-1) ^ (m - 1)) •
        ∫ r in (-1 : ℝ)..0, r ^ (m - 1) • G r) • (1 : ℂₘ) := by
  have hfun : ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
      fun x => G (-euclideanNorm x) • cliffordHeavisideNeg x) =
        fun x => (Ioi (-1)).indicator G (-euclideanNorm x) • cliffordHeavisideNeg x := by
    funext x
    by_cases h : euclideanNorm x < 1
    · rw [indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
        indicator_of_mem (show -euclideanNorm x ∈ Ioi (-1 : ℝ) from by simp [mem_Ioi]; linarith)]
    · rw [indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
        indicator_of_notMem (show -euclideanNorm x ∉ Ioi (-1 : ℝ) from by
          simp only [mem_Ioi, neg_lt_neg_iff]; exact h), zero_smul]
  rw [hfun, complexCliffordIntegral_smul_cliffordHeavisideNeg hm]
  congr 2
  have h : (fun r : ℝ => r ^ (m - 1) • (Ioi (-1)).indicator G r) =
      (Ioi (-1)).indicator fun r => r ^ (m - 1) • G r := by
    funext r
    by_cases h : r ∈ Ioi (-1 : ℝ) <;> simp [h]
  rw [h, setIntegral_indicator measurableSet_Ioi, Set.inter_comm, Ioi_inter_Iic,
    intervalIntegral.integral_of_le (by norm_num)]

/-- The integrand of Type 1: `p̄(ix) W(ix) q(ix) = G(r) P⁺ + G(−r) P⁻`, `G = p̄ W q`, for
`W(ix) = W(r) P⁺ + W(−r) P⁻`, `x ≠ 0`. -/
private theorem conj_aeval_mul_weight_mul_aeval (p q : ℂ[X]) (a b : ℂ) {x : EuclideanPoint m}
    (hx : x ≠ 0) :
    complexCliffordConj m (aeval (iVec x) p) * (a • cliffordHeavisidePos x +
        b • cliffordHeavisideNeg x) * aeval (iVec x) q =
      (starRingEnd ℂ (p.eval (euclideanNorm x : ℂ)) * a * q.eval (euclideanNorm x : ℂ)) •
          cliffordHeavisidePos x +
        (starRingEnd ℂ (p.eval (-(euclideanNorm x : ℂ))) * b * q.eval (-(euclideanNorm x : ℂ))) •
          cliffordHeavisideNeg x := by
  rw [complexCliffordConj_aeval_iVec, aeval_iVec, cliffordHeaviside_mul hx, cliffordHeaviside_mul hx]

private theorem heaviside_mul_cliffordHeavisidePos {x : EuclideanPoint m} (hx : x ≠ 0) (a b : ℂ) :
    (a • cliffordHeavisidePos x + b • cliffordHeavisideNeg x) * cliffordHeavisidePos x =
      a • cliffordHeavisidePos x := by
  have := cliffordHeaviside_mul hx a b 1 0
  simpa using this

private theorem heaviside_mul_cliffordHeavisideNeg {x : EuclideanPoint m} (hx : x ≠ 0) (a b : ℂ) :
    (a • cliffordHeavisidePos x + b • cliffordHeavisideNeg x) * cliffordHeavisideNeg x =
      b • cliffordHeavisideNeg x := by
  have := cliffordHeaviside_mul hx a b 0 1
  simpa using this

private theorem smul_cliffordHeavisidePos_mul {x : EuclideanPoint m} (hx : x ≠ 0) (a c d : ℂ) :
    (a • cliffordHeavisidePos x) * (c • cliffordHeavisidePos x + d • cliffordHeavisideNeg x) =
      (a * c) • cliffordHeavisidePos x := by
  have := cliffordHeaviside_mul hx a 0 c d
  simpa using this

private theorem smul_cliffordHeavisideNeg_mul {x : EuclideanPoint m} (hx : x ≠ 0) (b c d : ℂ) :
    (b • cliffordHeavisideNeg x) * (c • cliffordHeavisidePos x + d • cliffordHeavisideNeg x) =
      (b * d) • cliffordHeavisideNeg x := by
  have := cliffordHeaviside_mul hx 0 b c d
  simpa using this

/-- A weight of the form `W(r) P⁺ + W(−r) P⁻` on the punctured unit ball. -/
def IsBallWeight (Wc : EuclideanPoint m → ℂₘ) (W : ℝ → ℂ) : Prop :=
  ∀ x : EuclideanPoint m, x ≠ 0 → euclideanNorm x < 1 →
    Wc x = W (euclideanNorm x) • cliffordHeavisidePos x +
      W (-euclideanNorm x) • cliffordHeavisideNeg x

/-- **[BDeSS04d, §3.1], Type 1**: for `0 < m`, polynomials `p`, `q` with complex coefficients and a
weight `W(ix) = W(r) P⁺ + W(−r) P⁻` on `B(1)`, with `p̄(r) W(r) |r|^{m−1} q(r)` integrable on
`[−1, 1]`: `∫_{B(1)} p̄(ix) W(ix) q(ix) dV = (A_m/2) ∫_{−1}^{1} p̄(r) W(r) |r|^{m−1} q(r) dr`. -/
theorem complexCliffordIntegral_ball_conj_aeval_mul_mul_aeval (hm : 0 < m)
    {Wc : EuclideanPoint m → ℂₘ} {W : ℝ → ℂ} (hWc : IsBallWeight Wc W) (p q : ℂ[X])
    (hint : IntervalIntegrable (fun r : ℝ => starRingEnd ℂ (p.eval (r : ℂ)) * W r *
      ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) volume (-1) 1) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * Wc x * aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2) • ∫ r in (-1 : ℝ)..1,
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂₘ) := by
  set G : ℝ → ℂ := fun r => starRingEnd ℂ (p.eval (r : ℂ)) * W r * q.eval (r : ℂ)
  have hG : (fun r : ℝ => starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) *
      q.eval (r : ℂ)) = fun r => |r| ^ (m - 1) • G r := by
    funext r
    simp only [G, Complex.real_smul]
    ring
  rw [hG] at hint ⊢
  rw [← complexCliffordIntegral_ball_cliffordHeaviside hm hint]
  refine complexCliffordIntegral_congr_ae ((ae_ne_zero_euclideanPoint hm).mono fun x hx => ?_)
  by_cases h : euclideanNorm x < 1
  · rw [indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      hWc x hx h, conj_aeval_mul_weight_mul_aeval p q _ _ hx]
    simp only [G]
    push_cast
    rfl
  · rw [indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h)]

/-- **[BDeSS04d, §3.1]**: `p(ix)`, `q(ix)` are orthogonal on `B(1)` for `W(ix)` exactly when `p(r)`,
`q(r)` are orthogonal on `[−1, 1]` for `W(r)|r|^{m−1}`. -/
theorem complexCliffordIntegral_ball_eq_zero_iff (hm : 0 < m)
    {Wc : EuclideanPoint m → ℂₘ} {W : ℝ → ℂ} (hWc : IsBallWeight Wc W) (p q : ℂ[X])
    (hint : IntervalIntegrable (fun r : ℝ => starRingEnd ℂ (p.eval (r : ℂ)) * W r *
      ((|r| ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) volume (-1) 1) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * Wc x * aeval (iVec x) q) = 0 ↔
      ∫ r in (-1 : ℝ)..1, starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (m - 1) : ℝ) : ℂ) *
        q.eval (r : ℂ) = 0 := by
  rw [complexCliffordIntegral_ball_conj_aeval_mul_mul_aeval hm hWc p q hint,
    smul_one_eq_zero_iff_complexClifford, smul_eq_zero]
  have hA : ((sphereMeasure m).real univ / 2 : ℝ) ≠ 0 := by
    have := sphereMeasure_real_univ_pos (n := m) hm
    positivity
  simp [hA]

/-- **[BDeSS04d, §3.2], Type 2**: `∫_{B(1)} p̄(ix) W(ix) P⁺ q(ix) dV =
(A_m/2) ∫₀¹ p̄(r) W(r) r^{m−1} q(r) dr`. -/
theorem complexCliffordIntegral_ball_conj_aeval_mul_mul_cliffordHeavisidePos_mul_aeval
    (hm : 0 < m) {Wc : EuclideanPoint m → ℂₘ} {W : ℝ → ℂ} (hWc : IsBallWeight Wc W)
    (p q : ℂ[X]) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * Wc x * cliffordHeavisidePos x *
          aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2) • ∫ r in (0 : ℝ)..1,
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂₘ) := by
  have key := complexCliffordIntegral_ball_smul_cliffordHeavisidePos hm
    (fun r => starRingEnd ℂ (p.eval (r : ℂ)) * W r * q.eval (r : ℂ))
  rw [← show (∫ r in (0 : ℝ)..1, r ^ (m - 1) • (starRingEnd ℂ (p.eval (r : ℂ)) * W r *
      q.eval (r : ℂ))) = ∫ r in (0 : ℝ)..1, starRingEnd ℂ (p.eval (r : ℂ)) * W r *
        ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ) from by
      congr 1; funext r; simp only [Complex.real_smul]; push_cast; ring, ← key]
  refine complexCliffordIntegral_congr_ae ((ae_ne_zero_euclideanPoint hm).mono fun x hx => ?_)
  by_cases h : euclideanNorm x < 1
  · rw [indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      hWc x hx h, complexCliffordConj_aeval_iVec, cliffordHeaviside_mul hx,
      heaviside_mul_cliffordHeavisidePos hx, aeval_iVec, smul_cliffordHeavisidePos_mul hx]
  · rw [indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h)]

/-- **[BDeSS04d, §3.2]**, with `P⁻`: `∫_{B(1)} p̄(ix) W(ix) P⁻ q(ix) dV =
(A_m/2)(−1)^{m−1} ∫_{−1}^0 p̄(r) W(r) r^{m−1} q(r) dr`. -/
theorem complexCliffordIntegral_ball_conj_aeval_mul_mul_cliffordHeavisideNeg_mul_aeval
    (hm : 0 < m) {Wc : EuclideanPoint m → ℂₘ} {W : ℝ → ℂ} (hWc : IsBallWeight Wc W)
    (p q : ℂ[X]) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * Wc x * cliffordHeavisideNeg x *
          aeval (iVec x) q) =
      (((sphereMeasure m).real univ / 2 * (-1) ^ (m - 1)) • ∫ r in (-1 : ℝ)..0,
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂₘ) := by
  have key := complexCliffordIntegral_ball_smul_cliffordHeavisideNeg hm
    (fun r => starRingEnd ℂ (p.eval (r : ℂ)) * W r * q.eval (r : ℂ))
  rw [← show (∫ r in (-1 : ℝ)..0, r ^ (m - 1) • (starRingEnd ℂ (p.eval (r : ℂ)) * W r *
      q.eval (r : ℂ))) = ∫ r in (-1 : ℝ)..0, starRingEnd ℂ (p.eval (r : ℂ)) * W r *
        ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ) from by
      congr 1; funext r; simp only [Complex.real_smul]; push_cast; ring, ← key]
  refine complexCliffordIntegral_congr_ae ((ae_ne_zero_euclideanPoint hm).mono fun x hx => ?_)
  by_cases h : euclideanNorm x < 1
  · rw [indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      indicator_of_mem (show x ∈ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      hWc x hx h, complexCliffordConj_aeval_iVec, cliffordHeaviside_mul hx,
      heaviside_mul_cliffordHeavisideNeg hx, aeval_iVec, smul_cliffordHeavisideNeg_mul hx]
    push_cast
    simp only [mul_assoc]
  · rw [indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h),
      indicator_of_notMem (show x ∉ {x : EuclideanPoint m | euclideanNorm x < 1} from h)]

/-- `W(ix)` of a power series converging on `]−1, 1[` is a weight on `B(1)` (Proposition (iv)). -/
theorem isBallWeight_iVecSeries {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, |r| < 1 → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) :
    IsBallWeight (iVecSeries (n := m) b) W :=
  fun _ _ hx => iVecSeries_eq_of_lt hW hx

/-- The product of two weights is a weight. -/
private theorem IsBallWeight.mul {Wc Vc : EuclideanPoint m → ℂₘ} {W V : ℝ → ℂ} (hW : IsBallWeight Wc W)
    (hV : IsBallWeight Vc V) : IsBallWeight (fun x => Wc x * Vc x) (fun r => W r * V r) := by
  intro x hx h
  simp only
  rw [hW x hx h, hV x hx h, cliffordHeaviside_mul hx]


/-! ### The weights `(1 ± ix)^α` and `(1 − |x|²)^α` -/

/-- `(1 + ix)^α = ∑ⱼ C(α, j) (ix)ʲ`. -/
def onePlusIVecRPow (α : ℝ) (x : EuclideanPoint m) : ℂₘ :=
  iVecSeries (fun j => ((Ring.choose α j : ℝ) : ℂ)) x

/-- `(1 − ix)^α = ∑ⱼ C(α, j) (−1)ʲ (ix)ʲ`. -/
def oneSubIVecRPow (α : ℝ) (x : EuclideanPoint m) : ℂₘ :=
  iVecSeries (fun j => ((Ring.choose α j * (-1) ^ j : ℝ) : ℂ)) x

private theorem hasSum_one_add_rpow (α : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun j => ((Ring.choose α j : ℝ) : ℂ) * (r : ℂ) ^ j) (((1 + r) ^ α : ℝ) : ℂ) := by
  have h := hasSum_ringChoose_mul_pow (-α) hr
  rw [neg_neg] at h
  have h2 := Complex.hasSum_ofReal.2 h
  simpa using h2

private theorem hasSum_one_sub_rpow (α : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun j => ((Ring.choose α j * (-1) ^ j : ℝ) : ℂ) * (r : ℂ) ^ j)
      (((1 - r) ^ α : ℝ) : ℂ) := by
  have h := hasSum_ringChoose_mul_pow (-α) (z := -r) (by rwa [abs_neg])
  rw [neg_neg, ← sub_eq_add_neg] at h
  have h2 := Complex.hasSum_ofReal.2 h
  refine h2.congr_fun fun j => ?_
  push_cast
  rw [neg_pow]
  ring

/-- **Proposition (iv) for `(1 + ix)^α`**: on `B(1)`, `(1 + ix)^α = (1 + r)^α P⁺ + (1 − r)^α P⁻`. -/
theorem isBallWeight_onePlusIVecRPow (α : ℝ) :
    IsBallWeight (onePlusIVecRPow (m := m) α) fun r => (((1 + r) ^ α : ℝ) : ℂ) :=
  isBallWeight_iVecSeries fun _ hr => hasSum_one_add_rpow α hr

/-- **Proposition (iv) for `(1 − ix)^α`**: on `B(1)`, `(1 − ix)^α = (1 − r)^α P⁺ + (1 + r)^α P⁻`. -/
theorem isBallWeight_oneSubIVecRPow (α : ℝ) :
    IsBallWeight (oneSubIVecRPow (m := m) α) fun r => (((1 - r) ^ α : ℝ) : ℂ) :=
  isBallWeight_iVecSeries fun _ hr => hasSum_one_sub_rpow α hr

/-- The scalar weight `(1 − |x|²)^α` is the weight of `W(r) = (1 − r²)^α`. -/
theorem isBallWeight_one_sub_normSq_rpow (α : ℝ) :
    IsBallWeight (fun x : EuclideanPoint m => (((1 - euclideanNormSq x) ^ α : ℝ) : ℂ) • (1 : ℂₘ))
      fun r => (((1 - r ^ 2) ^ α : ℝ) : ℂ) := by
  intro x _ _
  simp only [neg_sq, sq_euclideanNorm]
  exact (smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg_self _ x).symm

/-! ### Real polynomials at `ix` -/

/-- An even real polynomial at `ix`: if `P(t) = f(t²)`, then `P(ix) = f(|x|²)`. -/
private theorem aeval_iVec_map_of_even {P : ℝ[X]} {f : ℝ → ℝ} (hP : ∀ t, P.eval t = f (t ^ 2))
    (x : EuclideanPoint m) :
    aeval (iVec x) (P.map (algebraMap ℝ ℂ)) = ((f (euclideanNormSq x) : ℝ) : ℂ) • (1 : ℂₘ) := by
  rw [aeval_iVec_map, hP, hP, neg_sq, sq_euclideanNorm]
  exact smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg_self _ x

/-- An odd real polynomial at `ix`: if `P(t) = t f(t²)`, then `P(ix) = f(|x|²) ix`. -/
private theorem aeval_iVec_map_of_odd {P : ℝ[X]} {f : ℝ → ℝ} (hP : ∀ t, P.eval t = t * f (t ^ 2))
    (x : EuclideanPoint m) :
    aeval (iVec x) (P.map (algebraMap ℝ ℂ)) = ((f (euclideanNormSq x) : ℝ) : ℂ) • iVec x := by
  rw [aeval_iVec_map, hP, hP, neg_sq, sq_euclideanNorm, iVec_eq_cliffordHeaviside, smul_sub,
    smul_smul, smul_smul]
  push_cast
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2 <;> ring

/-- `|r|^{m−1}`, cast. -/
private theorem real_poly_integrand (P Q : ℝ[X]) (w : ℝ → ℝ) (r : ℝ) :
    starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval (r : ℂ)) * ((w r : ℝ) : ℂ) *
        ((|r| ^ (m - 1) : ℝ) : ℂ) * (Q.map (algebraMap ℝ ℂ)).eval (r : ℂ) =
      ((w r * |r| ^ (m - 1) * P.eval r * Q.eval r : ℝ) : ℂ) := by
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_ofReal_complex, aeval_ofReal_complex,
    Complex.conj_ofReal]
  push_cast
  ring

/-- **Type 1 for real polynomials and a real weight**: `∫_{B(1)} P̄(ix) W(ix) Q(ix) = 0` when
`∫_{−1}^{1} W(r) |r|^{m−1} P(r) Q(r) dr = 0`, the integrand integrable. -/
private theorem complexCliffordIntegral_ball_real_eq_zero (hm : 0 < m) {Wc : EuclideanPoint m → ℂₘ}
    {w : ℝ → ℝ} (hWc : IsBallWeight Wc fun r => ((w r : ℝ) : ℂ)) (P Q : ℝ[X])
    (hint : IntervalIntegrable (fun r => w r * |r| ^ (m - 1) * P.eval r * Q.eval r) volume (-1) 1)
    (h0 : ∫ r in (-1 : ℝ)..1, w r * |r| ^ (m - 1) * P.eval r * Q.eval r = 0) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) (P.map (algebraMap ℝ ℂ))) * Wc x *
          aeval (iVec x) (Q.map (algebraMap ℝ ℂ))) = 0 := by
  have hint' : IntervalIntegrable (fun r : ℝ => starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval
      (r : ℂ)) * ((w r : ℝ) : ℂ) * ((|r| ^ (m - 1) : ℝ) : ℂ) *
        (Q.map (algebraMap ℝ ℂ)).eval (r : ℂ)) volume (-1) 1 := by
    simp only [real_poly_integrand]
    exact ⟨hint.1.ofReal, hint.2.ofReal⟩
  rw [complexCliffordIntegral_ball_eq_zero_iff hm hWc _ _ hint']
  simp only [real_poly_integrand]
  rw [intervalIntegral.integral_ofReal, h0, Complex.ofReal_zero]

/-! ### The generalized Clifford–Jacobi polynomials -/

/-- **The generalized Clifford–Jacobi polynomials** `J_n^{(α,β)}(ix)`: the Gram–Schmidt
polynomials of `(1 + r)^α (1 − r)^β |r|^{m−1}` on `[−1, 1]` at `ix`. -/
def generalizedCliffordJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m n : ℕ)
    (x : EuclideanPoint m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m :=
  aeval (iVec x) ((gjPolynomial hα hβ m n).map (algebraMap ℝ ℂ))

/-- **[BDeSS04d, §4]**: the generalized Clifford–Jacobi polynomials are orthogonal on `B(1)` for
`(1 + ix)^α (1 − ix)^β`, `α, β > −1`, `m ≥ 1`. -/
theorem integral_ball_generalizedCliffordJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hm : 0 < m) {n k : ℕ} (hnk : n ≠ k) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (generalizedCliffordJacobi hα hβ m n x) *
          (onePlusIVecRPow α x * oneSubIVecRPow β x) * generalizedCliffordJacobi hα hβ m k x) =
      0 := by
  have hW := (isBallWeight_onePlusIVecRPow (m := m) α).mul (isBallWeight_oneSubIVecRPow β)
  have hW' : IsBallWeight (fun x : EuclideanPoint m => onePlusIVecRPow α x * oneSubIVecRPow β x)
      fun r => (((1 + r) ^ α * (1 - r) ^ β : ℝ) : ℂ) := by
    intro x hx h; rw [hW x hx h]; push_cast; rfl
  have hint := intervalIntegrable_weightFn_mul_eval (intervalIntegrable_gjWeight hα hβ m)
    (gjPolynomial hα hβ m n * gjPolynomial hα hβ m k)
  have h0 := (isMonicOrthogonal_gjPolynomial hα hβ m).2.2 n k hnk
  rw [gjForm, weightForm_apply] at h0
  refine complexCliffordIntegral_ball_real_eq_zero hm hW' _ _ ?_ ?_
  · refine hint.congr fun r _ => ?_
    simp only [gjWeight, eval_mul]; ring
  · rw [← h0]
    congr 1

/-- **[BDeSS04d, §4]**: `J₀(ix) = 1`, `J₁(ix) = ix − N(1)/N(0)` and
`J₂(ix) = (ix)² − (N(3)N(0) − N(1)N(2))/(N(2)N(0) − N(1)²) ix − N(2)/N(0)
+ (N(3)N(0) − N(1)N(2))/(N(2)N(0) − N(1)²) N(1)/N(0)`. -/
theorem generalizedCliffordJacobi_first {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (x : EuclideanPoint m) :
    generalizedCliffordJacobi hα hβ m 0 x = 1 ∧
      generalizedCliffordJacobi hα hβ m 1 x =
        iVec x - (gjMoment α β m 1 / gjMoment α β m 0) • (1 : ℂₘ) ∧
      generalizedCliffordJacobi hα hβ m 2 x = iVec x ^ 2 -
        ((gjMoment α β m 3 * gjMoment α β m 0 - gjMoment α β m 1 * gjMoment α β m 2) /
          (gjMoment α β m 2 * gjMoment α β m 0 - gjMoment α β m 1 ^ 2)) • iVec x -
        (gjMoment α β m 2 / gjMoment α β m 0) • (1 : ℂₘ) +
        ((gjMoment α β m 3 * gjMoment α β m 0 - gjMoment α β m 1 * gjMoment α β m 2) /
          (gjMoment α β m 2 * gjMoment α β m 0 - gjMoment α β m 1 ^ 2) *
            (gjMoment α β m 1 / gjMoment α β m 0)) • (1 : ℂₘ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [generalizedCliffordJacobi, gjPolynomial_zero]; simp
  all_goals
    simp only [generalizedCliffordJacobi, gjPolynomial_one, gjPolynomial_two, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_one_smul, smul_smul]


/-! ### The generalized Clifford–Gegenbauer polynomials -/

/-- **The generalized Clifford–Gegenbauer polynomials** `G_n^{(α)}(ix)`: the generalized
Gegenbauer polynomials `S_n^{(α, m/2−1)}` at `ix`. -/
def generalizedCliffordGegenbauer (α : ℝ) (m n : ℕ) (x : EuclideanPoint m) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra m :=
  aeval (iVec x) ((generalizedGegenbauer α ((m : ℝ) / 2 - 1) n).map (algebraMap ℝ ℂ))

/-- **The recurrence coefficient** `κ̃_{n+1} = (n + 1 + δ̃ₙ)(n + 1 + 2α + δ̃ₙ)/
(4(n + α + m/2)(n + α + m/2 + 1))`, `δ̃ₙ = (m − 1)(1 + (−1)ⁿ)/2`. -/
theorem ggKappa_half_sub_one (α : ℝ) (m n : ℕ) :
    ggKappa α ((m : ℝ) / 2 - 1) n =
      ((n : ℝ) + 1 + ((m : ℝ) - 1) * (1 + (-1) ^ n) / 2) *
        ((n : ℝ) + 1 + 2 * α + ((m : ℝ) - 1) * (1 + (-1) ^ n) / 2) /
          (4 * ((n : ℝ) + α + m / 2) * ((n : ℝ) + α + m / 2 + 1)) := by
  rw [ggKappa, ggDelta]
  congr 1 <;> ring

/-- **[BDeSS04d, §6]**, the recurrence: `G₀ = 1`, `G₁ = ix`,
`G_{n+2}(ix) = ix G_{n+1}(ix) − κ̃_{n+1} G_n(ix)`. -/
theorem generalizedCliffordGegenbauer_recurrence (α : ℝ) (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m 0 x = 1 ∧ generalizedCliffordGegenbauer α m 1 x = iVec x ∧
      ∀ n : ℕ, generalizedCliffordGegenbauer α m (n + 2) x =
        iVec x * generalizedCliffordGegenbauer α m (n + 1) x -
          ggKappa α ((m : ℝ) / 2 - 1) n • generalizedCliffordGegenbauer α m n x := by
  refine ⟨by simp [generalizedCliffordGegenbauer, generalizedGegenbauer_zero],
    by simp [generalizedCliffordGegenbauer, generalizedGegenbauer_one], fun n => ?_⟩
  simp only [generalizedCliffordGegenbauer, generalizedGegenbauer_add_two, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, map_sub, map_mul, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_one_smul]

/-- **[BDeSS04d, §6]**: the generalized Clifford–Gegenbauer polynomials are the generalized
Clifford–Jacobi polynomials with `α = β`, `m ≥ 2`. -/
theorem generalizedCliffordGegenbauer_eq_generalizedCliffordJacobi {α : ℝ} (hα : -1 < α)
    (hm : 2 ≤ m) (n : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m n x = generalizedCliffordJacobi hα hα m n x := by
  rw [generalizedCliffordGegenbauer, generalizedCliffordJacobi,
    gjPolynomial_eq_generalizedGegenbauer hα hm]

/-- **[BDeSS04d, §6]**: the generalized Clifford–Gegenbauer polynomials are orthogonal on `B(1)`
for the scalar weight `(1 − |x|²)^α`, `α > −1`, `m ≥ 2`. -/
theorem integral_ball_generalizedCliffordGegenbauer {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m)
    {n k : ℕ} (hnk : n ≠ k) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (generalizedCliffordGegenbauer α m n x) *
          ((((1 - euclideanNormSq x) ^ α : ℝ) : ℂ) • (1 : ℂₘ)) *
            generalizedCliffordGegenbauer α m k x) = 0 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hγ : -1 < (m : ℝ) / 2 - 1 := by linarith
  have hc : α + ((m : ℝ) / 2 - 1) + 1 ≠ 0 := by linarith
  have hw : ∀ r : ℝ, ggWeight α ((m : ℝ) / 2 - 1) r = (1 - r ^ 2) ^ α * |r| ^ (m - 1) := by
    intro r
    rw [ggWeight, show 2 * ((m : ℝ) / 2 - 1) + 1 = ((m - 1 : ℕ) : ℝ) by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring, Real.rpow_natCast]
  have hint := intervalIntegrable_weightFn_mul_eval (intervalIntegrable_ggWeight hα hγ)
    (generalizedGegenbauer α ((m : ℝ) / 2 - 1) n * generalizedGegenbauer α ((m : ℝ) / 2 - 1) k)
  have h0 := (isMonicOrthogonal_generalizedGegenbauer hα hγ hc).2.2 n k hnk
  rw [ggForm, weightForm_apply] at h0
  refine complexCliffordIntegral_ball_real_eq_zero (by omega)
    (isBallWeight_one_sub_normSq_rpow α) _ _ ?_ ?_
  · refine hint.congr fun r _ => ?_
    simp only [hw, eval_mul]; ring
  · rw [← h0]
    congr 1; funext r
    rw [hw]

/-- **[BDeSS04d, §6]**, the Jacobi forms: `G_{2n}(ix) = n! Γ(n + α + m/2)/Γ(2n + α + m/2)
P_n^{(α,m/2−1)}(2|x|² − 1)`, `m ≥ 2`. -/
theorem generalizedCliffordGegenbauer_two_mul {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m (2 * n) x =
      ((n.factorial * Real.Gamma (n + α + m / 2) / Real.Gamma (2 * n + α + m / 2) *
        (jacobiP n α ((m : ℝ) / 2 - 1)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) • (1 : ℂₘ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine aeval_iVec_map_of_even (f := fun s => n.factorial * Real.Gamma (n + α + m / 2) /
    Real.Gamma (2 * n + α + m / 2) * (jacobiP n α ((m : ℝ) / 2 - 1)).eval (2 * s - 1))
    (fun t => ?_) x
  rw [generalizedGegenbauer_two_mul_Gamma hα (by linarith) (by linarith),
    show (n : ℝ) + α + ((m : ℝ) / 2 - 1) + 1 = n + α + m / 2 by ring,
    show 2 * (n : ℝ) + α + ((m : ℝ) / 2 - 1) + 1 = 2 * n + α + m / 2 by ring]

/-- **[BDeSS04d, §6]**, the Jacobi forms: `G_{2n+1}(ix) = n! Γ(n + α + m/2 + 1)/
Γ(2n + α + m/2 + 1) (ix) P_n^{(α,m/2)}(2|x|² − 1)`, `m ≥ 2`. -/
theorem generalizedCliffordGegenbauer_two_mul_add_one {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m (2 * n + 1) x =
      ((n.factorial * Real.Gamma (n + α + m / 2 + 1) / Real.Gamma (2 * n + α + m / 2 + 1) *
        (jacobiP n α ((m : ℝ) / 2)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) • iVec x := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine aeval_iVec_map_of_odd (f := fun s => n.factorial * Real.Gamma (n + α + m / 2 + 1) /
    Real.Gamma (2 * n + α + m / 2 + 1) * (jacobiP n α ((m : ℝ) / 2)).eval (2 * s - 1))
    (fun t => ?_) x
  rw [generalizedGegenbauer_two_mul_add_one_Gamma hα (by linarith) (by linarith),
    show (m : ℝ) / 2 - 1 + 1 = m / 2 by ring]
  rw [show (n : ℝ) + α + (m / 2 - 1) + 2 = n + α + m / 2 + 1 by ring,
    show 2 * (n : ℝ) + α + (m / 2 - 1) + 2 = 2 * n + α + m / 2 + 1 by ring]
  ring

/-- **[BDeSS04d, §6]**, the explicit expressions: `G_{2n}(ix) = n! Γ(n + α + m/2)/Γ(2n + α + m/2)
∑_{r ≤ n} C(n + α, r) C(n + m/2 − 1, n − r) |x|^{2r} (|x|² − 1)^{n−r}
= Γ(α + n + 1)/Γ(2n + α + m/2) ∑_{r ≤ n} C(n, r) Γ(α + n + r + m/2)/Γ(α + r + 1) (|x|² − 1)^r`. -/
theorem generalizedCliffordGegenbauer_two_mul_eq_sum {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m (2 * n) x =
        ((n.factorial * Real.Gamma (n + α + m / 2) / Real.Gamma (2 * n + α + m / 2) *
          ∑ r ∈ Finset.range (n + 1), Ring.choose ((n : ℝ) + α) r *
            Ring.choose ((n : ℝ) + m / 2 - 1) (n - r) * euclideanNormSq x ^ r *
              (euclideanNormSq x - 1) ^ (n - r) : ℝ) : ℂ) • (1 : ℂₘ) ∧
      generalizedCliffordGegenbauer α m (2 * n) x =
        ((Real.Gamma (α + n + 1) / Real.Gamma (2 * n + α + m / 2) *
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + n + r + m / 2) /
            Real.Gamma (α + r + 1)) * (euclideanNormSq x - 1) ^ r : ℝ) : ℂ) • (1 : ℂₘ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · refine aeval_iVec_map_of_even (f := fun s => n.factorial * Real.Gamma (n + α + m / 2) /
      Real.Gamma (2 * n + α + m / 2) * ∑ r ∈ Finset.range (n + 1), Ring.choose ((n : ℝ) + α) r *
        Ring.choose ((n : ℝ) + m / 2 - 1) (n - r) * s ^ r * (s - 1) ^ (n - r)) (fun t => ?_) x
    rw [generalizedGegenbauer_two_mul_eq_sum hα (by linarith) (by linarith),
      show (n : ℝ) + α + ((m : ℝ) / 2 - 1) + 1 = n + α + m / 2 by ring,
      show 2 * (n : ℝ) + α + ((m : ℝ) / 2 - 1) + 1 = 2 * n + α + m / 2 by ring,
      show (n : ℝ) + ((m : ℝ) / 2 - 1) = n + m / 2 - 1 by ring]
    simp only [pow_mul]
  · refine aeval_iVec_map_of_even (f := fun s => Real.Gamma (α + n + 1) /
      Real.Gamma (2 * n + α + m / 2) * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) *
        (Real.Gamma (α + n + r + m / 2) / Real.Gamma (α + r + 1)) * (s - 1) ^ r) (fun t => ?_) x
    rw [generalizedGegenbauer_two_mul_eq_sum_Gamma hα (by linarith) (by linarith),
      show 2 * (n : ℝ) + α + ((m : ℝ) / 2 - 1) + 1 = 2 * n + α + m / 2 by ring]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show α + ((m : ℝ) / 2 - 1) + n + r + 1 = α + n + r + m / 2 by ring]

/-- **[BDeSS04d, §6]**, the explicit expressions: `G_{2n+1}(ix) = n! Γ(n + α + m/2 + 1)/
Γ(2n + α + m/2 + 1) ∑_{r ≤ n} C(n + α, r) C(n + m/2, n − r) ix |x|^{2r} (|x|² − 1)^{n−r}
= Γ(α + n + 1)/Γ(2n + α + m/2 + 1) ∑_{r ≤ n} C(n, r) Γ(α + n + r + m/2 + 1)/Γ(α + r + 1)
(ix) (|x|² − 1)^r`. -/
theorem generalizedCliffordGegenbauer_two_mul_add_one_eq_sum {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m)
    (n : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m (2 * n + 1) x =
        ((n.factorial * Real.Gamma (n + α + m / 2 + 1) / Real.Gamma (2 * n + α + m / 2 + 1) *
          ∑ r ∈ Finset.range (n + 1), Ring.choose ((n : ℝ) + α) r *
            Ring.choose ((n : ℝ) + m / 2) (n - r) * euclideanNormSq x ^ r *
              (euclideanNormSq x - 1) ^ (n - r) : ℝ) : ℂ) • iVec x ∧
      generalizedCliffordGegenbauer α m (2 * n + 1) x =
        ((Real.Gamma (α + n + 1) / Real.Gamma (2 * n + α + m / 2 + 1) *
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + n + r + m / 2 + 1) /
            Real.Gamma (α + r + 1)) * (euclideanNormSq x - 1) ^ r : ℝ) : ℂ) • iVec x := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · refine aeval_iVec_map_of_odd (f := fun s => n.factorial * Real.Gamma (n + α + m / 2 + 1) /
      Real.Gamma (2 * n + α + m / 2 + 1) * ∑ r ∈ Finset.range (n + 1), Ring.choose ((n : ℝ) + α) r *
        Ring.choose ((n : ℝ) + m / 2) (n - r) * s ^ r * (s - 1) ^ (n - r)) (fun t => ?_) x
    rw [generalizedGegenbauer_two_mul_add_one_eq_sum hα (by linarith) (by linarith),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show (n : ℝ) + α + (m / 2 - 1) + 2 = n + α + m / 2 + 1 by ring,
      show 2 * (n : ℝ) + α + (m / 2 - 1) + 2 = 2 * n + α + m / 2 + 1 by ring,
      show (n : ℝ) + (m / 2 - 1) + 1 = n + m / 2 by ring, pow_succ t (2 * r), pow_mul]
    ring
  · refine aeval_iVec_map_of_odd (f := fun s => Real.Gamma (α + n + 1) /
      Real.Gamma (2 * n + α + m / 2 + 1) * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) *
        (Real.Gamma (α + n + r + m / 2 + 1) / Real.Gamma (α + r + 1)) * (s - 1) ^ r)
      (fun t => ?_) x
    rw [generalizedGegenbauer_two_mul_add_one_eq_sum_Gamma hα (by linarith) (by linarith),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show 2 * (n : ℝ) + α + (m / 2 - 1) + 2 = 2 * n + α + m / 2 + 1 by ring,
      show α + (m / 2 - 1) + 2 + n + r = α + n + r + m / 2 + 1 by ring]
    ring

private theorem generalizedCliffordGegenbauer_eq_aeval (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m n x =
      aeval (iVec x) (generalizedGegenbauer α ((m : ℝ) / 2 - 1) n) := by
  rw [generalizedCliffordGegenbauer, aeval_map_algebraMap]

/-- **[BDeSS04d, §6]**, `G_2^{(α)}(ix)`. -/
theorem generalizedCliffordGegenbauer_two {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m 2 x = iVec x ^ 2 - (m / (2 * α + m + 2)) • (1 : ℂₘ) := by
  rw [generalizedCliffordGegenbauer_eq_aeval, generalizedGegenbauer_half_sub_one_two hα hm]
  simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- **[BDeSS04d, §6]**, `G_3^{(α)}(ix)`. -/
theorem generalizedCliffordGegenbauer_three {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m 3 x = iVec x ^ 3 - ((m + 2) / (2 * α + m + 4)) • iVec x := by
  rw [generalizedCliffordGegenbauer_eq_aeval, generalizedGegenbauer_half_sub_one_three hα hm]
  simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

/-- **[BDeSS04d, §6]**, `G_4^{(α)}(ix)`. -/
theorem generalizedCliffordGegenbauer_four {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m 4 x = iVec x ^ 4 - ((m + 2) / (α + m / 2 + 3)) • iVec x ^ 2 +
        (((m - 2) * (m + 4) + 8) / ((2 * α + m + 6) * (2 * α + m + 4))) • (1 : ℂₘ) := by
  rw [generalizedCliffordGegenbauer_eq_aeval, generalizedGegenbauer_half_sub_one_four hα hm]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

/-- **[BDeSS04d, §6]**, `G_5^{(α)}(ix)`. -/
theorem generalizedCliffordGegenbauer_five {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m)
    (x : EuclideanPoint m) :
    generalizedCliffordGegenbauer α m 5 x = iVec x ^ 5 - ((m + 4) / (α + m / 2 + 4)) • iVec x ^ 3 +
        (((m - 2) * (m + 8) + 24) / ((2 * α + m + 8) * (2 * α + m + 6))) • iVec x := by
  rw [generalizedCliffordGegenbauer_eq_aeval, generalizedGegenbauer_half_sub_one_five hα hm]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

/-! ### The generalized Clifford–Jacobi polynomials with `β = α + 1` -/

/-- **The polynomials `J̃_n^{(α,α+1)}(ix)`**: Atia's polynomials at `μ = 1 − m`, at `ix`. -/
def atiaCliffordJacobi (α : ℝ) (m n : ℕ) (x : EuclideanPoint m) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra m :=
  aeval (iVec x) ((atiaPolynomial α (1 - m) n).map (algebraMap ℝ ℂ))

/-- **[BDeSS04d, §5]**, the recurrence: `J̃₀ = 1`, `J̃₁ = ix − β̃₀`,
`J̃_{n+2}(ix) = (ix − β̃_{n+1}) J̃_{n+1}(ix) − γ̃_{n+1} J̃_n(ix)`. -/
theorem atiaCliffordJacobi_recurrence (α : ℝ) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m 0 x = 1 ∧
      atiaCliffordJacobi α m 1 x = iVec x - atiaBeta α (1 - m) 0 • (1 : ℂₘ) ∧
      ∀ n : ℕ, atiaCliffordJacobi α m (n + 2) x =
        (iVec x - atiaBeta α (1 - m) (n + 1) • (1 : ℂₘ)) *
            atiaCliffordJacobi α m (n + 1) x -
          atiaGamma α (1 - m) n • atiaCliffordJacobi α m n x := by
  refine ⟨by simp [atiaCliffordJacobi, atiaPolynomial], ?_, fun n => ?_⟩
  · simp only [atiaCliffordJacobi, atiaPolynomial, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, smul_one_smul]
  · simp only [atiaCliffordJacobi, atiaPolynomial, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, map_sub, map_mul, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_one_smul]

/-- **[BDeSS04d, §5]**: `J̃_n^{(α,α+1)}(ix)` are the generalized Clifford–Jacobi polynomials with
`β = α + 1`, `m ≥ 2`. -/
theorem atiaCliffordJacobi_eq_generalizedCliffordJacobi {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m)
    (n : ℕ) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m n x =
      generalizedCliffordJacobi hα (show -1 < α + 1 by linarith) m n x := by
  rw [atiaCliffordJacobi, generalizedCliffordJacobi, gjPolynomial_eq_atiaPolynomial hα hm]

/-- **[BDeSS04d, §5]**: the `J̃_n^{(α,α+1)}(ix)` are orthogonal on `B(1)` for
`(1 + ix)^α (1 − ix)^{α+1}`, `α > −1`, `m ≥ 2`. -/
theorem integral_ball_atiaCliffordJacobi {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) {n k : ℕ}
    (hnk : n ≠ k) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (atiaCliffordJacobi α m n x) *
          (onePlusIVecRPow α x * oneSubIVecRPow (α + 1) x) * atiaCliffordJacobi α m k x) = 0 := by
  simp only [atiaCliffordJacobi_eq_generalizedCliffordJacobi hα hm]
  exact integral_ball_generalizedCliffordJacobi hα _ (by omega) hnk


private theorem atiaCliffordJacobi_eq_aeval (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m n x = aeval (iVec x) (atiaPolynomial α (1 - m) n) := by
  rw [atiaCliffordJacobi, aeval_map_algebraMap]

/-- **[BDeSS04d, §5]**, `J̃_1^{(α,α+1)}(ix)`. -/
theorem atiaCliffordJacobi_one (α : ℝ) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m 1 x = iVec x + (m / (2 + m + 2 * α)) • (1 : ℂₘ) := by
  rw [atiaCliffordJacobi_eq_aeval, atiaPolynomial_one_sub_one α m]
  simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- **[BDeSS04d, §5]**, `J̃_2^{(α,α+1)}(ix)`. -/
theorem atiaCliffordJacobi_two {α : ℝ} (hα : -1 < α) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m 2 x = iVec x ^ 2 + (2 / (2 * α + 4 + m)) • iVec x -
        (m / (2 * α + 4 + m)) • (1 : ℂₘ) := by
  rw [atiaCliffordJacobi_eq_aeval, atiaPolynomial_one_sub_two hα m]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

/-- **[BDeSS04d, §5]**, `J̃_3^{(α,α+1)}(ix)`. -/
theorem atiaCliffordJacobi_three {α : ℝ} (hα : -1 < α) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m 3 x = iVec x ^ 3 + ((2 + m) / (2 * α + 6 + m)) • iVec x ^ 2 -
        ((2 + m) / (2 * α + 6 + m)) • iVec x -
        ((2 + m) * m / ((2 * α + 4 + m) * (2 * α + 6 + m))) • (1 : ℂₘ) := by
  rw [atiaCliffordJacobi_eq_aeval, atiaPolynomial_one_sub_three hα m]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

/-- **[BDeSS04d, §5]**, `J̃_4^{(α,α+1)}(ix)`. -/
theorem atiaCliffordJacobi_four {α : ℝ} (hα : -1 < α) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m 4 x = iVec x ^ 4 + (4 / (2 * α + 8 + m)) • iVec x ^ 3 -
        (2 * (2 + m) / (2 * α + 8 + m)) • iVec x ^ 2 -
        (4 * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) • iVec x +
        (m * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) • (1 : ℂₘ) := by
  rw [atiaCliffordJacobi_eq_aeval, atiaPolynomial_one_sub_four hα m]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

/-- **[BDeSS04d, §5]**, `J̃_5^{(α,α+1)}(ix)`. -/
theorem atiaCliffordJacobi_five {α : ℝ} (hα : -1 < α) (x : EuclideanPoint m) :
    atiaCliffordJacobi α m 5 x = iVec x ^ 5 + ((4 + m) / (2 * α + 10 + m)) • iVec x ^ 4 -
        (2 * (4 + m) / (2 * α + 10 + m)) • iVec x ^ 3 -
        (2 * (2 + m) * (4 + m) / ((2 * α + 8 + m) * (2 * α + 10 + m))) • iVec x ^ 2 +
        ((2 + m) * (4 + m) / ((2 * α + 8 + m) * (2 * α + 10 + m))) • iVec x +
        (m * (4 + m) * (2 +
        m) / ((2 * α + 6 + m) * (2 * α + 8 + m) * (2 * α + 10 + m))) • (1 : ℂₘ) := by
  rw [atiaCliffordJacobi_eq_aeval, atiaPolynomial_one_sub_five hα m]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

/-! ### The shifted Clifford–Jacobi polynomials -/

/-- **The shifted Clifford–Jacobi polynomials** `Q_n^{(α)}(ix) = P_n^{(α,m−1)}(2(ix) − 1)`. -/
def shiftedCliffordJacobi (α : ℝ) (m n : ℕ) (x : EuclideanPoint m) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra m :=
  aeval (iVec x) ((shiftedJacobi α m n).map (algebraMap ℝ ℂ))

/-- **[BDeSS04d, §7]**: `∫_{B(1)} Q_n(ix) (1 − ix)^α P⁺ Q_{n'}(ix) dV =
(A_m/2) Γ(α + n + 1) Γ(m + n)/(n! Γ(α + n + m)(α + 2n + m)) δ_{n,n'}`, `α > −1`, `m ≥ 1`. -/
theorem integral_ball_shiftedCliffordJacobi {α : ℝ} (hα : -1 < α) (hm : 0 < m) (n n' : ℕ) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => shiftedCliffordJacobi α m n x * oneSubIVecRPow α x * cliffordHeavisidePos x *
          shiftedCliffordJacobi α m n' x) =
      (((sphereMeasure m).real univ / 2 *
        if n = n' then Real.Gamma (α + n + 1) * Real.Gamma (m + n) /
          (n.factorial * Real.Gamma (α + n + m) * (α + 2 * n + m)) else 0 : ℝ) : ℂ) • (1 : ℂₘ) := by
  have h := complexCliffordIntegral_ball_conj_aeval_mul_mul_cliffordHeavisidePos_mul_aeval hm
    (isBallWeight_oneSubIVecRPow (m := m) α) ((shiftedJacobi α m n).map (algebraMap ℝ ℂ))
    ((shiftedJacobi α m n').map (algebraMap ℝ ℂ))
  simp only [complexCliffordConj_aeval_iVec_map] at h
  simp only [shiftedCliffordJacobi]
  rw [h]
  congr 1
  have hI : (∫ r in (0 : ℝ)..1, starRingEnd ℂ (((shiftedJacobi α m n).map (algebraMap ℝ ℂ)).eval
      (r : ℂ)) * (((1 - r) ^ α : ℝ) : ℂ) * ((r ^ (m - 1) : ℝ) : ℂ) *
        ((shiftedJacobi α m n').map (algebraMap ℝ ℂ)).eval (r : ℂ)) =
      ((∫ r in (0 : ℝ)..1, (jacobiP n α ((m : ℝ) - 1)).eval (2 * r - 1) *
        (jacobiP n' α ((m : ℝ) - 1)).eval (2 * r - 1) * ((1 - r) ^ α * r ^ (m - 1)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1; funext r
    rw [eval_map_algebraMap, eval_map_algebraMap, aeval_ofReal_complex, aeval_ofReal_complex,
      Complex.conj_ofReal, shiftedJacobi_eval, shiftedJacobi_eval]
    push_cast; ring
  rw [hI, integral_shiftedJacobi_mul hα hm, Complex.real_smul]
  push_cast
  ring

/-- **[BDeSS04d, §7]**, the explicit expression: `Q_n(ix) = ∑_{k ≤ n} C(n + α, k) C(n + m − 1, n − k)
(ix)^k (ix − 1)^{n−k}`. -/
theorem shiftedCliffordJacobi_eq_sum (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    shiftedCliffordJacobi α m n x = ∑ k ∈ Finset.range (n + 1), (Ring.choose ((n : ℝ) + α) k *
      Ring.choose ((n : ℝ) + m - 1) (n - k)) • (iVec x ^ k * (iVec x - 1) ^ (n - k)) := by
  have hP : shiftedJacobi α m n = ∑ k ∈ Finset.range (n + 1), C (Ring.choose ((n : ℝ) + α) k *
      Ring.choose ((n : ℝ) + m - 1) (n - k)) * (X ^ k * (X - 1) ^ (n - k)) :=
    Polynomial.funext fun y => by
      rw [shiftedJacobi_eval_eq_sum]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
      refine Finset.sum_congr rfl fun k _ => by ring
  rw [shiftedCliffordJacobi, hP]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, map_sum, map_mul, map_pow, map_sub,
    aeval_X, aeval_C, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_one_smul, smul_smul]

/-- **[BDeSS04d, §7]**, the explicit expression: `Q_n(ix) = Γ(α + n + 1)/(n! Γ(α + m + n))
∑_{k ≤ n} C(n, k) Γ(α + m + n + k)/Γ(α + k + 1) (ix − 1)^k`, `α > −1`, `m ≥ 1`. -/
theorem shiftedCliffordJacobi_eq_sum_Gamma {α : ℝ} (hα : -1 < α) (hm : 1 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    shiftedCliffordJacobi α m n x = (Real.Gamma (α + n + 1) /
      (n.factorial * Real.Gamma (α + m + n))) • ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (Real.Gamma (α + m + n + k) / Real.Gamma (α + k + 1))) •
          (iVec x - 1) ^ k := by
  have hP : shiftedJacobi α m n = C (Real.Gamma (α + n + 1) /
      (n.factorial * Real.Gamma (α + m + n))) * ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : ℝ) * (Real.Gamma (α + m + n + k) / Real.Gamma (α + k + 1))) *
          (X - 1) ^ k :=
    Polynomial.funext fun y => by
      rw [shiftedJacobi_eval_eq_sum_Gamma hα hm]
      simp only [eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  rw [shiftedCliffordJacobi, hP]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, map_sum, map_mul, map_pow, map_sub,
    aeval_X, aeval_C, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_one_smul, Finset.smul_sum, smul_smul]

/-- **[BDeSS04d, §7]**, the three-term recurrence, `n ≥ 2`, `α > −1`, `m ≥ 1`:
`2n(α + m + n − 1)(α + m + 2n − 3) Q_n(ix) = ((α + m + 2n − 3)₃ (2ix − 1) + (α² − (m − 1)²)
(α + m + 2n − 2)) Q_{n−1}(ix) − 2(α + n − 1)(m + n − 2)(α + m + 2n − 1) Q_{n−2}(ix)`. -/
theorem shiftedCliffordJacobi_recurrence {α : ℝ} (hα : -1 < α) (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanPoint m) :
    (2 * n * (α + m + n - 1) * (α + m + 2 * n - 3)) • shiftedCliffordJacobi α m n x =
      ((ascPochhammer ℝ 3).eval (α + m + 2 * n - 3) • ((2 : ℝ) • iVec x - 1) +
          ((α ^ 2 - ((m : ℝ) - 1) ^ 2) * (α + m + 2 * n - 2)) • (1 : ℂₘ)) *
          shiftedCliffordJacobi α m (n - 1) x -
        (2 * (α + n - 1) * (m + n - 2) * (α + m + 2 * n - 1)) •
          shiftedCliffordJacobi α m (n - 2) x := by
  have hP : C (2 * n * (α + m + n - 1) * (α + m + 2 * n - 3)) * shiftedJacobi α m n =
      (C ((ascPochhammer ℝ 3).eval (α + m + 2 * n - 3)) * (C 2 * X - 1) +
          C ((α ^ 2 - ((m : ℝ) - 1) ^ 2) * (α + m + 2 * n - 2))) * shiftedJacobi α m (n - 1) -
        C (2 * (α + n - 1) * (m + n - 2) * (α + m + 2 * n - 1)) * shiftedJacobi α m (n - 2) :=
    Polynomial.funext fun y => by
      have := shiftedJacobi_recurrence hα hm hn y
      simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one]
      linear_combination this
  have h := congrArg (fun P => aeval (iVec x) (P.map (algebraMap ℝ ℂ))) hP
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_one, map_sub, map_add, map_mul,
    aeval_X, aeval_C, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_one_smul] at h
  simp only [shiftedCliffordJacobi]
  simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_sub] at h ⊢
  linear_combination (norm := module) h

/-- **[BDeSS04d, §7]**: `Q₀ = 1`, `Q₁(ix) = (α + m + 1) ix − m`,
`Q₂(ix) = (α + m + 3)(α + m + 2)/2 (ix)² − (m + 1)(m + α + 2) ix + m(m + 1)/2`. -/
theorem shiftedCliffordJacobi_first (α : ℝ) (x : EuclideanPoint m) :
    shiftedCliffordJacobi α m 0 x = 1 ∧
      shiftedCliffordJacobi α m 1 x = (α + m + 1) • iVec x - (m : ℝ) • (1 : ℂₘ) ∧
      shiftedCliffordJacobi α m 2 x = ((α + m + 3) * (α + m + 2) / 2) • iVec x ^ 2 -
        ((m + 1) * (m + α + 2)) • iVec x + ((m : ℝ) * (m + 1) / 2) • (1 : ℂₘ) := by
  have h0 : shiftedJacobi α m 0 = 1 := Polynomial.funext fun y => by
    rw [(shiftedJacobi_first α m y).1]; simp
  have h1 : shiftedJacobi α m 1 = C (α + m + 1) * X - C (m : ℝ) := Polynomial.funext fun y => by
    rw [(shiftedJacobi_first α m y).2.1]; simp
  have h2 : shiftedJacobi α m 2 = C ((α + m + 3) * (α + m + 2) / 2) * X ^ 2 -
      C ((m + 1) * (m + α + 2)) * X + C ((m : ℝ) * (m + 1) / 2) := Polynomial.funext fun y => by
    rw [(shiftedJacobi_first α m y).2.2]; simp
  refine ⟨?_, ?_, ?_⟩
  · simp [shiftedCliffordJacobi, h0]
  all_goals
    simp only [shiftedCliffordJacobi, h1, h2, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, map_sub,
      map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_one_smul, add_mul]
    module

/-! ### Cnops' Clifford–Gegenbauer polynomials -/

/-- The vector variable `x = −i (ix)` of `ℂ_m`. -/
def vecC (x : EuclideanPoint m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m := (-Complex.I) • iVec x

private theorem vecC_mul_self (x : EuclideanPoint m) :
    vecC x * vecC x = ((-euclideanNormSq x : ℝ) : ℂ) • (1 : ℂₘ) := by
  rw [vecC, smul_mul_smul_comm, iVec_mul_self, smul_smul]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Cnops' Generalized Gegenbauer polynomials** `C^α_{n,m}(x)` in `ℂ_m`: [DSS92]'s
`C^α_{n,m,0}` (`gegenbauerRadial`) at the vector variable `x`. -/
def cnopsGegenbauer (α : ℝ) (m n : ℕ) (x : EuclideanPoint m) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra m :=
  aeval (vecC x) ((gegenbauerRadial α m n).map (algebraMap ℝ ℂ))

private theorem aeval_vecC_comp_sq (Q : ℝ[X]) (x : EuclideanPoint m) :
    aeval (vecC x) ((Q.comp (X ^ 2)).map (algebraMap ℝ ℂ)) =
      ((Q.eval (-euclideanNormSq x) : ℝ) : ℂ) • (1 : ℂₘ) := by
  rw [Polynomial.aeval_map_algebraMap, aeval_comp, map_pow, aeval_X, pow_two, vecC_mul_self,
    ofReal_smul_one_complexClifford, aeval_algebraMap_apply_eq_algebraMap_eval,
    ← ofReal_smul_one_complexClifford]

/-- **[BDeSS04d, §6, (GegCnops)]**: `C^α_{2n,m}(x) = 2^{2n} (α + n + 1)_n n!
P_n^{(m/2−1,α)}(1 + 2x²) = (−1)ⁿ 2^{2n} (α + n + 1)_n n! P_n^{(α,m/2−1)}(2|x|² − 1)`. -/
theorem cnopsGegenbauer_two_mul (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cnopsGegenbauer α m (2 * n) x = ((2 ^ (2 * n) * (ascPochhammer ℝ n).eval (α + n + 1) *
        n.factorial * (jacobiP n ((m : ℝ) / 2 - 1) α).eval (1 + 2 * -euclideanNormSq x) : ℝ) : ℂ) •
        (1 : ℂₘ) ∧
      cnopsGegenbauer α m (2 * n) x = (((-1) ^ n * 2 ^ (2 * n) * (ascPochhammer ℝ n).eval (α + n + 1) *
        n.factorial * (jacobiP n α ((m : ℝ) / 2 - 1)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) •
        (1 : ℂₘ) := by
  have h : cnopsGegenbauer α m (2 * n) x = ((2 ^ (2 * n) * (ascPochhammer ℝ n).eval (α + n + 1) *
      n.factorial * (jacobiP n ((m : ℝ) / 2 - 1) α).eval (1 + 2 * -euclideanNormSq x) : ℝ) : ℂ) •
        (1 : ℂₘ) := by
    rw [cnopsGegenbauer, gegenbauerRadial_two_mul_eq_comp, aeval_vecC_comp_sq, ← sum_gegenbauerEvenCoeff_eq_jacobiP]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine ⟨h, h.trans ?_⟩
  rw [show 1 + 2 * -euclideanNormSq x = -(2 * euclideanNormSq x - 1) by ring, jacobiP_eval_neg]
  congr 2
  ring


/-- **[BDeSS04d, §6, (GegCnops)]**: `C^α_{2n+1,m}(x) = −2^{2n+1} (α + n + 1)_{n+1} n! x
P_n^{(m/2,α)}(1 + 2x²) = (−1)^{n+1} 2^{2n+1} (α + n + 1)_{n+1} n! x P_n^{(α,m/2)}(2|x|² − 1)`. -/
theorem cnopsGegenbauer_two_mul_add_one (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cnopsGegenbauer α m (2 * n + 1) x = ((-(2 ^ (2 * n + 1) * (ascPochhammer ℝ (n + 1)).eval
        (α + n + 1) * n.factorial * (jacobiP n ((m : ℝ) / 2) α).eval
          (1 + 2 * -euclideanNormSq x)) : ℝ) : ℂ) • vecC x ∧
      cnopsGegenbauer α m (2 * n + 1) x = (((-1) ^ (n + 1) * 2 ^ (2 * n + 1) *
        (ascPochhammer ℝ (n + 1)).eval (α + n + 1) * n.factorial *
          (jacobiP n α ((m : ℝ) / 2)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) • vecC x := by
  have h : cnopsGegenbauer α m (2 * n + 1) x = ((-(2 ^ (2 * n + 1) * (ascPochhammer ℝ (n + 1)).eval
      (α + n + 1) * n.factorial * (jacobiP n ((m : ℝ) / 2) α).eval
        (1 + 2 * -euclideanNormSq x)) : ℝ) : ℂ) • vecC x := by
    rw [cnopsGegenbauer, gegenbauerRadial_two_mul_add_one_eq_comp, Polynomial.map_mul, map_mul,
      Polynomial.map_X, aeval_X, aeval_vecC_comp_sq, ← sum_gegenbauerOddCoeff_eq_jacobiP,
      mul_smul_comm, mul_one]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine ⟨h, h.trans ?_⟩
  rw [show 1 + 2 * -euclideanNormSq x = -(2 * euclideanNormSq x - 1) by ring, jacobiP_eval_neg]
  congr 2
  ring

/-- **[BDeSS04d, §6]**, the relation with Cnops' polynomials, `m ≥ 2`:
`C^α_{2n,m}(x) = (−1)ⁿ 2^{2n} (α + n + 1)_n (α + n + m/2)_n G_{2n}^{(α)}(ix)`. -/
theorem cnopsGegenbauer_two_mul_eq {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    cnopsGegenbauer α m (2 * n) x = (((-1) ^ n * 2 ^ (2 * n) * (ascPochhammer ℝ n).eval (α + n + 1) *
      (ascPochhammer ℝ n).eval (α + n + m / 2) : ℝ) : ℂ) •
        generalizedCliffordGegenbauer α m (2 * n) x := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hG : generalizedCliffordGegenbauer α m (2 * n) x =
      ((n.factorial / (ascPochhammer ℝ n).eval (α + n + m / 2) *
        (jacobiP n α ((m : ℝ) / 2 - 1)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) • (1 : ℂₘ) := by
    refine aeval_iVec_map_of_even (f := fun s => n.factorial / (ascPochhammer ℝ n).eval
      (α + n + m / 2) * (jacobiP n α ((m : ℝ) / 2 - 1)).eval (2 * s - 1)) (fun t => ?_) x
    rw [generalizedGegenbauer_two_mul hα (by linarith) (by linarith),
      show (n : ℝ) + α + ((m : ℝ) / 2 - 1) + 1 = α + n + m / 2 by ring]
  rw [(cnopsGegenbauer_two_mul α n x).2, hG, smul_smul]
  have hP : 0 < (ascPochhammer ℝ n).eval (α + n + m / 2) :=
    ascPochhammer_pos n _ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  rw [← Complex.ofReal_mul]
  congr 2
  set P := (ascPochhammer ℝ n).eval (α + n + m / 2)
  have hP0 := hP.ne'
  field_simp

/-- **[BDeSS04d, §6]**, the relation with Cnops' polynomials, `m ≥ 2`:
`C^α_{2n+1,m}(x) = (−1)ⁿ i 2^{2n+1} (α + n + 1)_{n+1} (α + n + m/2 + 1)_n G_{2n+1}^{(α)}(ix)`. -/
theorem cnopsGegenbauer_two_mul_add_one_eq {α : ℝ} (hα : -1 < α) (hm : 2 ≤ m) (n : ℕ)
    (x : EuclideanPoint m) :
    cnopsGegenbauer α m (2 * n + 1) x = ((-1) ^ n * Complex.I * (2 ^ (2 * n + 1) *
      (ascPochhammer ℝ (n + 1)).eval (α + n + 1) * (ascPochhammer ℝ n).eval (α + n + m / 2 + 1) :
        ℝ)) • generalizedCliffordGegenbauer α m (2 * n + 1) x := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hG : generalizedCliffordGegenbauer α m (2 * n + 1) x =
      ((n.factorial / (ascPochhammer ℝ n).eval (α + n + m / 2 + 1) *
        (jacobiP n α ((m : ℝ) / 2)).eval (2 * euclideanNormSq x - 1) : ℝ) : ℂ) • iVec x := by
    refine aeval_iVec_map_of_odd (f := fun s => n.factorial / (ascPochhammer ℝ n).eval
      (α + n + m / 2 + 1) * (jacobiP n α ((m : ℝ) / 2)).eval (2 * s - 1)) (fun t => ?_) x
    rw [generalizedGegenbauer_two_mul_add_one hα (by linarith) (by linarith),
      show (n : ℝ) + α + ((m : ℝ) / 2 - 1) + 2 = α + n + m / 2 + 1 by ring,
      show (m : ℝ) / 2 - 1 + 1 = m / 2 by ring]
    ring
  rw [(cnopsGegenbauer_two_mul_add_one α n x).2, hG, smul_smul, vecC, smul_smul]
  have hP : 0 < (ascPochhammer ℝ n).eval (α + n + m / 2 + 1) :=
    ascPochhammer_pos n _ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  congr 1
  set P := (ascPochhammer ℝ n).eval (α + n + m / 2 + 1)
  set Q := (ascPochhammer ℝ (n + 1)).eval (α + n + 1)
  set J := (jacobiP n α ((m : ℝ) / 2)).eval (2 * euclideanNormSq x - 1)
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  push_cast
  field_simp
  rw [pow_succ]
  ring


/-- **[BDeSS04d, §3.1]**, `m` odd: `p(ix)`, `q(ix)` are orthogonal on `B(1)` for `W(ix)` exactly
when `p(r)`, `q(r)` are orthogonal on `[−1, 1]` for `W(r) r^{m−1}`, as `|r|^{m−1} = r^{m−1}`. -/
theorem complexCliffordIntegral_ball_eq_zero_iff_of_odd (hm : Odd m)
    {Wc : EuclideanPoint m → ℂₘ} {W : ℝ → ℂ} (hWc : IsBallWeight Wc W) (p q : ℂ[X])
    (hint : IntervalIntegrable (fun r : ℝ => starRingEnd ℂ (p.eval (r : ℂ)) * W r *
      ((r ^ (m - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) volume (-1) 1) :
    complexCliffordIntegral ({x : EuclideanPoint m | euclideanNorm x < 1}.indicator
        fun x => complexCliffordConj m (aeval (iVec x) p) * Wc x * aeval (iVec x) q) = 0 ↔
      ∫ r in (-1 : ℝ)..1, starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (m - 1) : ℝ) : ℂ) *
        q.eval (r : ℂ) = 0 := by
  have he : Even (m - 1) := by obtain ⟨k, hk⟩ := hm; exact ⟨k, by omega⟩
  have habs : ∀ r : ℝ, |r| ^ (m - 1) = r ^ (m - 1) := fun r => he.pow_abs r
  have key := complexCliffordIntegral_ball_eq_zero_iff hm.pos hWc p q
    (by simpa only [habs] using hint)
  simpa only [habs] using key

end CliffordAnalysis
