/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.CKContraction
public import ClassicalAnalysis.PDE.MixedPartial
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The Cauchy–Kowalevski theorem

The nonlinear system of order `k` in normal form
`∂_t^k h = F(x, t, (∂_t^i ∂_x^α h)_{i<k, i+|α|≤k})`, `h : ℝⁿ × ℝ → ℝᴺ`, with Cauchy data
`∂_t^j h(x, 0) = f_j(x)`, `j < k`, the `f_j` analytic at `0` and `F` analytic at the base jet
`(0, 0, (∂_x^α f_i(0))_{(i, α)})`, has an analytic solution on an open preconnected
neighbourhood of the origin, and it is unique there among the analytic solutions with these
data (`cauchyKowalevski`); the solution germ is unique among all solutions analytic at `0`
(`cauchyKowalevski_germ_unique`).

The proof uses no majorant series. In the coordinates `ckXTCoord` all functions are convergent
power series (`exists_ckSeriesFun_of_analyticAt`, `exists_ckDataFun_of_analyticAt`,
`exists_jetSeries_of_analyticAt`). The unknown is `w = ∂_t^k h`: with the data series
`D = ∑_{j<k} t^j/j! b_j` the solution is `h = D + ∫_t^k w`, and the system becomes the fixed point
equation `w = Ψ(w)` of `ClassicalAnalysis/PDE/CKContraction.lean` in the weighted `ℓ¹` algebra
`X_{s,ρ}` (`ckWeighted`). The loss of derivatives `∂_x^α` with `i + |α| ≤ k`, `i < k`, is absorbed
by the time integral `∫_t^k`: `‖∂_t^i ∂_x^α ∫_t^k w‖ ≤ ρ^{k−i}/s^{|α|} ‖w‖`, so `Ψ` is a
contraction for `s ≤ s₀`, `ρ ≤ δ s`. Its fixed point evaluates to a solution on the ball of radius
`min(s, ρ)/2` (`CKSeriesData.psEval_psi`, `CKSeriesData.exists_solution`). Conversely the Taylor
series `c` of every analytic solution has the slices `b_j` at `t = 0`, hence `c = D + ∫_t^k ∂_t^k c`
by Taylor's formula in time, and `∂_t^k c` is a fixed point of `Ψ` in the same ball for all small
`(s, ρ)` (`CKSeriesData.exists_fixedPoint_of_solution`); uniqueness of the fixed point gives
uniqueness of the germ, and the identity theorem uniqueness on the preconnected domain.

The index set matters: with the printed index set `{i + |α| ≤ k}`, which contains `(i, α) = (k, 0)`,
the statement is false — for `F = J_{(k,0)} + 1` the equation reads `∂_t^k h = ∂_t^k h + 1`
(`not_cauchyKowalevski_printed`).

* `CKSeriesData.psEval_psi` — the key evaluation: `Ψ(w)` evaluates to `F` at the jet of
  `D + ∫_t^k w`.
* `CKSeriesData.exists_solution` — the fixed point gives a solution.
* `CKSeriesData.exists_fixedPoint_of_solution` — every analytic solution is a fixed point.
* `CKSeriesData.eventuallyEq_of_solutions` — uniqueness of the germ in series form.
* `exists_ckSeriesData` — the series data of an analytic problem.
* `cauchyKowalevski_germ_unique` — **uniqueness of the analytic germ**.
* `cauchyKowalevski` — **the Cauchy–Kowalevski theorem** for systems.
* `cauchyKowalevski_scalar` — the scalar equation.
* `printed_index_mem`, `not_exists_solution_printed_obstruction`, `not_cauchyKowalevski_printed` —
  the printed index set makes the statement false.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open Filter Topology

variable {n : ℕ}

/-! ## Coordinates -/

/-- `|xⱼ| ≤ s/2` for `‖q‖ < min(s, ρ)/2`. -/
theorem abs_some_le_of_norm_lt {s ρ : ℝ} {q : Option (Fin n) → ℝ} (hq : ‖q‖ < min s ρ / 2)
    (j : Fin n) : |q (some j)| ≤ s / 2 :=
  ((norm_le_pi_norm q _).trans hq.le).trans (by linarith [min_le_left s ρ])

/-- `|t| ≤ ρ/2` for `‖q‖ < min(s, ρ)/2`. -/
theorem abs_none_le_of_norm_lt {s ρ : ℝ} {q : Option (Fin n) → ℝ} (hq : ‖q‖ < min s ρ / 2) :
    |q none| ≤ ρ / 2 :=
  ((norm_le_pi_norm q _).trans hq.le).trans (by linarith [min_le_right s ρ])

/-- The space coordinates of `(x, t)` are bounded by its coordinates. -/
theorem norm_ckSpaceCoord_le (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖ckSpaceCoord n x‖ ≤ ‖ckXTCoord n (x, t)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    simpa using norm_le_pi_norm (ckXTCoord n (x, t)) (some j)

/-- The coordinates of `(x, 0)` are bounded by the space coordinates of `x`. -/
theorem norm_ckXTCoord_zero_le (y : Fin n → ℝ) :
    ‖ckXTCoord n ((ckSpaceCoord n).symm y, 0)‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun o => by
    cases o with
    | none => simp
    | some j => simpa using norm_le_pi_norm y j

/-- The space coordinates of `ckXTCoord n (x, t)` are those of `x`. -/
theorem ckXTCoord_some_eq (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (fun j => ckXTCoord n (x, t) (some j)) = ckSpaceCoord n x := rfl

namespace CKSeriesData

variable {N k : ℕ} {J : Type*} [Fintype J] (P : CKSeriesData n N k J)

/-- The jet arguments evaluate to the jet of `D + ∫_t^k w` minus the base jet. -/
theorem ckEvalHom_args_inr {s ρ : ℝ} [Fact (0 < s)] [Fact (0 < ρ)] (hs : s < P.RD)
    (hρ : ρ < P.RD) (w : Fin N → ckWeighted n s ρ) (q : Option (Fin n) → ℝ)
    (hpx : ∀ j, |q (some j)| ≤ s / 2) (hpt : |q none| ≤ ρ / 2) (hq : ‖q‖ < min s ρ / 2)
    (ι : J) (l : Fin N) :
    ckEvalHom q hpx hpt (P.args w (Sum.inr (ι, l))) =
      psEval (psPdList (ckList (P.idx ι).1 (P.idx ι).2) (P.D l + psIntT^[k] (w l))) q -
        P.z ι l := by
  have hs0 : 0 < s := Fact.out
  have hρ0 : 0 < ρ := Fact.out
  have hR : min s ρ / 2 ≤ P.RD := by linarith [min_le_left s ρ]
  have hD := ((P.D_conv l).psPdList (ckList (P.idx ι).1 (P.idx ι).2)).mono hR
  have hop := ckWeighted_psConv (ckOp_mem (P.idx_le ι) hs0 hρ0 (w l).2) hs0 hρ0
  rw [ckEvalHom_apply, P.coe_args_inr hs0 hρ0 hs hρ, jetSeries, psPdList_add, ← ckOp_apply,
    psEval_add (hD.sub (psConv_C _ _)) hop hq, psEval_add hD hop hq,
    psEval_sub hD (psConv_C _ _) hq, psEval_C]
  ring

/-- **The key evaluation**: at a point `q` of the ball of radius `min(s, ρ)/2`, `Ψ(w)_l(q)` is the
right-hand side `F_l` at the point `q` and the jet of `D + ∫_t^k w` at `q`, when `F` is given by
the series `a` near the base jet. -/
theorem psEval_psi {F : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ) → (Fin N → ℝ)}
    (hFa : ∀ y, ‖y‖ < P.RF → ∀ l,
      F ((0, 0, P.z) + (ckJetCoord n N J).symm y) l = psEval (P.a l) y)
    {s ρ : ℝ} [Fact (0 < s)] [Fact (0 < ρ)] (hs : s < P.RD) (hρ : ρ < P.RD)
    (w : Fin N → ckWeighted n s ρ) (hw : ∀ κ, ‖P.args w κ‖ ≤ P.RF / 2)
    {q : Option (Fin n) → ℝ} (hq : ‖q‖ < min s ρ / 2) (l : Fin N) :
    psEval (P.psi w l : MvPowerSeries (Option (Fin n)) ℝ) q =
      F (((ckXTCoord n).symm q).1, ((ckXTCoord n).symm q).2, fun ι l' =>
        psEval (psPdList (ckList (P.idx ι).1 (P.idx ι).2) (P.D l' + psIntT^[k] (w l'))) q) l := by
  have hpx : ∀ j, |q (some j)| ≤ s / 2 := abs_some_le_of_norm_lt hq
  have hpt : |q none| ≤ ρ / 2 := abs_none_le_of_norm_lt hq
  have hyn : ‖fun κ => ckEvalHom q hpx hpt (P.args w κ)‖ < P.RF :=
    (pi_norm_lt_iff P.RF_pos).2 fun κ => by
      rw [Real.norm_eq_abs]
      exact (abs_ckEvalHom_le q hpx hpt _).trans_lt ((hw κ).trans_lt (by linarith [P.RF_pos]))
  rw [← ckEvalHom_apply q hpx hpt, P.eval_psi w hw q hpx hpt l, ← hFa _ hyn l]
  congr 1
  rw [ckJetCoord_symm_apply, ckXTCoord_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [P.ckEvalHom_args_inl]
  · simp [P.ckEvalHom_args_inl]
  · funext ι l'
    simp only [Prod.snd_add, Pi.add_apply]
    rw [P.ckEvalHom_args_inr hs hρ w q hpx hpt hq]
    ring

end CKSeriesData

/-! ## Series of solutions -/

/-- The data series depends only on the data `b j`, `j < k`. -/
theorem ckDataSeries_congr {k : ℕ} {b b' : ℕ → MvPowerSeries (Fin n) ℝ}
    (h : ∀ j < k, b j = b' j) : ckDataSeries k b = ckDataSeries k b' :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

/-- The mixed partials of a function that is a family of convergent series near a point. -/
theorem mixedPartial_eq_psEval {N : ℕ} {g : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)}
    {c : Fin N → MvPowerSeries (Option (Fin n)) ℝ} {R : ℝ} (hc : ∀ l, PSConv (c l) R)
    (hg : ∀ p, ‖ckXTCoord n p‖ < R → g p = ckSeriesFun c p) {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : ‖ckXTCoord n p‖ < R) (i : ℕ) (α : Fin n → ℕ) (l : Fin N) :
    mixedPartial i α g p l = psEval (psPdList (ckList i α) (c l)) (ckXTCoord n p) := by
  have hO : IsOpen (ckXTCoord n ⁻¹' Metric.ball 0 R) :=
    Metric.isOpen_ball.preimage (ckXTCoord n).continuous
  rw [mixedPartial_congr hO (fun p hp => hg p (mem_ball_zero_iff.1 hp))
    (mem_ball_zero_iff.2 hp : ckXTCoord n p ∈ Metric.ball 0 R), mixedPartial_ckSeriesFun hc hp]

/-- A property near `0` in `ℝⁿ × ℝ` holds near `0` in coordinates. -/
theorem eventually_ckXTCoord_symm {Q : EuclideanSpace ℝ (Fin n) × ℝ → Prop}
    (h : ∀ᶠ p in 𝓝 0, Q p) : ∀ᶠ q in 𝓝 (0 : Option (Fin n) → ℝ), Q ((ckXTCoord n).symm q) :=
  ((ckXTCoord n).symm.continuous.tendsto' 0 0 (map_zero _)).eventually h

/-- A property near `0` in `ℝⁿ` holds near `0` in coordinates. -/
theorem eventually_ckSpaceCoord_symm {Q : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ᶠ x in 𝓝 0, Q x) : ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), Q ((ckSpaceCoord n).symm y) :=
  ((ckSpaceCoord n).symm.continuous.tendsto' 0 0 (map_zero _)).eventually h

/-- **The slices of a solution**: if `g = ckSeriesFun c` near `0` has the Cauchy data `f`, given
near `0` by the series `b`, then `∂_t^j c|_{t=0} = b_j` for `j < k`. -/
theorem psSliceT0_eq_of_data {N k : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    {b : ℕ → Fin N → MvPowerSeries (Fin n) ℝ} {Rb : ℝ} (hRb : 0 < Rb)
    (hb : ∀ j < k, ∀ l, PSConv (b j l) Rb)
    (hfb : ∀ j < k, ∀ x, ‖ckSpaceCoord n x‖ < Rb → f j x = ckDataFun (b j) x)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)}
    {c : Fin N → MvPowerSeries (Option (Fin n)) ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ l, PSConv (c l) R) (hgc : ∀ p, ‖ckXTCoord n p‖ < R → g p = ckSeriesFun c p)
    (hgD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 g (x, 0) = f j x) :
    ∀ j < k, ∀ l, psSliceT0 ((MvPowerSeries.pderiv none)^[j] (c l)) = b j l := by
  intro j hj l
  have hR' : 0 < min R Rb := lt_min hR hRb
  have h1 : PSConv (psSliceT0 ((MvPowerSeries.pderiv none)^[j] (c l))) (min R Rb) := by
    have := (hc l).psPdList (List.replicate j none)
    rw [psPdList_replicate] at this
    exact this.psSliceT0.mono (min_le_left _ _)
  refine h1.eq_of_eventually ((hb j hj l).mono (min_le_right _ _)) hR' ?_
  filter_upwards [eventually_ckSpaceCoord_symm hgD, Metric.ball_mem_nhds 0 hR'] with y hy hyb
  rw [mem_ball_zero_iff] at hyb
  have hp : ‖ckXTCoord n ((ckSpaceCoord n).symm y, 0)‖ < R :=
    (norm_ckXTCoord_zero_le y).trans_lt (hyb.trans_le (min_le_left _ _))
  have hx : ‖ckSpaceCoord n ((ckSpaceCoord n).symm y)‖ < Rb := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hyb.trans_le (min_le_right _ _)
  have e1 := congrFun (hy j hj) l
  rw [mixedPartial_eq_psEval hc hgc hp, hfb j hj _ hx, ckList_zero_right, psPdList_replicate,
    psEval_of_time_zero _ (by simp), ckXTCoord_some_eq, ckDataFun,
    ContinuousLinearEquiv.apply_symm_apply] at e1
  exact e1

namespace CKSeriesData

variable {N k : ℕ} {J : Type*} [Fintype J] (P : CKSeriesData n N k J)

/-- **Taylor's formula of a solution**: if the slices of `c` are the data `b`, then
`c = D + ∫_t^k ∂_t^k c`. -/
theorem eq_D_add_of_slice {b : ℕ → Fin N → MvPowerSeries (Fin n) ℝ}
    (hD : ∀ l, P.D l = ckDataSeries k fun j => b j l)
    {c : Fin N → MvPowerSeries (Option (Fin n)) ℝ}
    (hsl : ∀ j < k, ∀ l, psSliceT0 ((MvPowerSeries.pderiv none)^[j] (c l)) = b j l) (l : Fin N) :
    c l = P.D l + psIntT^[k] ((MvPowerSeries.pderiv none)^[k] (c l)) := by
  rw [hD, ckDataSeries_congr (b' := fun j => psSliceT0 ((MvPowerSeries.pderiv none)^[j] (c l)))
    fun j hj => (hsl j hj l).symm]
  exact psTaylorT (c l) k

/-- The jet at `0` of `D + ∫_t^k w` is the base jet. -/
theorem mixedPartial_zero_eq_z {g : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)}
    {c : Fin N → MvPowerSeries (Option (Fin n)) ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ l, PSConv (c l) R) (hgc : ∀ p, ‖ckXTCoord n p‖ < R → g p = ckSeriesFun c p)
    (hT : ∀ l, c l = P.D l + psIntT^[k] ((MvPowerSeries.pderiv none)^[k] (c l))) :
    (fun ι => mixedPartial (P.idx ι).1 (P.idx ι).2 g 0) = P.z := by
  have h0 : ‖ckXTCoord n (0 : EuclideanSpace ℝ (Fin n) × ℝ)‖ < R := by simpa using hR
  funext ι l
  rw [mixedPartial_eq_psEval hc hgc h0, map_zero, psEval_zero_point, hT l, psPdList_add, map_add,
    ← ckOp_apply, coeff_zero_ckOp (P.idx_lt ι), add_zero]
  rfl

/-- **The constant term of a solution**: `(∂_t^k c)_0 = (a_l)_0`, from the equation at `0`. -/
theorem coeff_zero_of_solution {F : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ) → (Fin N → ℝ)}
    (hFa : ∀ y, ‖y‖ < P.RF → ∀ l,
      F ((0, 0, P.z) + (ckJetCoord n N J).symm y) l = psEval (P.a l) y)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)}
    (hgP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 g p =
      F (p.1, p.2, fun ι => mixedPartial (P.idx ι).1 (P.idx ι).2 g p))
    {c : Fin N → MvPowerSeries (Option (Fin n)) ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ l, PSConv (c l) R) (hgc : ∀ p, ‖ckXTCoord n p‖ < R → g p = ckSeriesFun c p)
    (hT : ∀ l, c l = P.D l + psIntT^[k] ((MvPowerSeries.pderiv none)^[k] (c l))) (l : Fin N) :
    MvPowerSeries.coeff 0 ((MvPowerSeries.pderiv none)^[k] (c l)) =
      MvPowerSeries.coeff 0 (P.a l) := by
  have h0 : ‖ckXTCoord n (0 : EuclideanSpace ℝ (Fin n) × ℝ)‖ < R := by simpa using hR
  have hP0 := congrFun hgP.self_of_nhds l
  rw [P.mixedPartial_zero_eq_z hR hc hgc hT, mixedPartial_eq_psEval hc hgc h0, map_zero,
    psEval_zero_point, ckList_zero_right, psPdList_replicate] at hP0
  have hF0 := hFa 0 (by simpa using P.RF_pos) l
  rw [map_zero, add_zero, psEval_zero_point] at hF0
  rw [hP0, ← hF0]
  rfl

end CKSeriesData

/-! ## Solutions are fixed points -/

namespace CKSeriesData

variable {N k : ℕ} {J : Type*} [Fintype J] (P : CKSeriesData n N k J)

/-- **Every analytic solution is a fixed point**: an analytic solution `g` near `0` of the system
with the data `f` is `g = ckSeriesFun c` near `0`, and for all small `s` and `ρ ≤ δ s` there is a
fixed point `w` of `Ψ` in the ball of radius `r` with `c = D + ∫_t^k w`. -/
theorem exists_fixedPoint_of_solution
    {F : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ) → (Fin N → ℝ)}
    (hFa : ∀ y, ‖y‖ < P.RF → ∀ l,
      F ((0, 0, P.z) + (ckJetCoord n N J).symm y) l = psEval (P.a l) y)
    {b : ℕ → Fin N → MvPowerSeries (Fin n) ℝ} (hD : ∀ l, P.D l = ckDataSeries k fun j => b j l)
    (hb : ∀ j < k, ∀ l, PSConv (b j l) P.RD) {f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    (hfb : ∀ j < k, ∀ x, ‖ckSpaceCoord n x‖ < P.RD → f j x = ckDataFun (b j) x)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)} (hg : AnalyticAt ℝ g 0)
    (hgP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 g p =
      F (p.1, p.2, fun ι => mixedPartial (P.idx ι).1 (P.idx ι).2 g p))
    (hgD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 g (x, 0) = f j x) :
    ∃ R > 0, ∃ c : Fin N → MvPowerSeries (Option (Fin n)) ℝ, (∀ l, PSConv (c l) R) ∧
      (∀ p, ‖ckXTCoord n p‖ < R → g p = ckSeriesFun c p) ∧ ∃ sg > 0,
        ∀ (s ρ : ℝ) [Fact (0 < s)] [Fact (0 < ρ)], s ≤ P.sZero → s ≤ sg → ρ ≤ P.delta * s →
          ∃ w : Fin N → ckWeighted n s ρ, ‖w‖ ≤ P.radius ∧ P.psi w = w ∧
            ∀ l, c l = P.D l + psIntT^[k] (w l) := by
  obtain ⟨R, hR, c, hc, hgc⟩ := exists_ckSeriesFun_of_analyticAt hg
  have hT := P.eq_D_add_of_slice hD (psSliceT0_eq_of_data P.RD_pos hb hfb hR hc hgc hgD)
  have h0 := P.coeff_zero_of_solution hFa hgP hR hc hgc hT
  have hwc : ∀ l, PSConv ((MvPowerSeries.pderiv none)^[k] (c l)) R := fun l => by
    have := (hc l).psPdList (List.replicate k none)
    rwa [psPdList_replicate] at this
  obtain ⟨T, hTeq⟩ : ∃ T : Fin N → ℝ, ∀ l, T l = ∑' m : Option (Fin n) →₀ ℕ,
      |MvPowerSeries.coeff m ((MvPowerSeries.pderiv none)^[k] (c l))| * (R / 2) ^ m.degree :=
    ⟨_, fun _ => rfl⟩
  have hT0 : ∀ l, 0 ≤ T l := fun l => by
    rw [hTeq]
    exact tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)
  have hS : 0 ≤ ∑ l, T l := Finset.sum_nonneg fun l _ => hT0 l
  refine ⟨R, hR, c, hc, hgc, R / 2 / (∑ l, T l + 1), div_pos (by linarith) (by linarith),
    fun s ρ _ _ hs hsg hρ => ?_⟩
  have hs0 : 0 < s := Fact.out
  have hρ0 : 0 < ρ := Fact.out
  have hρs : ρ ≤ s := P.le_of_le_delta_mul hρ
  have hsR : s ≤ R / 2 := hsg.trans (div_le_self (by linarith) (by linarith))
  have hmem : ∀ l, (MvPowerSeries.pderiv none)^[k] (c l) ∈ ckWeighted n s ρ := fun l =>
    (hwc l).mem_ckWeighted (by rw [abs_of_pos hs0]; linarith) (by rw [abs_of_pos hρ0]; linarith)
  let w : Fin N → ckWeighted n s ρ := fun l => ⟨_, hmem l⟩
  have hwn : ‖w‖ ≤ P.radius := by
    refine (pi_norm_le_iff_of_nonneg P.radius_pos.le).2 fun l => ?_
    refine (norm_le_of_psConv (hwc l) hρs hsR (by linarith) (hmem l)).trans ?_
    rw [← hTeq l, h0 l]
    have h1 := P.abs_coeff_zero_add_one_le l
    have h2 : T l ≤ ∑ l, T l := Finset.single_le_sum (fun l _ => hT0 l) (Finset.mem_univ l)
    have h3 : s * (∑ l, T l + 1) ≤ R / 2 := (le_div_iff₀ (by linarith)).1 hsg
    have h4 : s / (R / 2) * T l ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]
      nlinarith [hT0 l]
    linarith
  refine ⟨w, hwn, ?_, fun l => hT l⟩
  funext l
  apply Subtype.ext
  have hrad : 0 < min s ρ / 2 := by positivity
  refine (ckWeighted_psConv (P.psi w l).2 hs0 hρ0).eq_of_eventually
    (ckWeighted_psConv (hmem l) hs0 hρ0) hrad ?_
  filter_upwards [eventually_ckXTCoord_symm hgP, Metric.ball_mem_nhds 0 (lt_min hrad hR)] with
    q hq hqb
  rw [mem_ball_zero_iff] at hqb
  have hq1 : ‖q‖ < min s ρ / 2 := hqb.trans_le (min_le_left _ _)
  have hcq : ‖ckXTCoord n ((ckXTCoord n).symm q)‖ < R := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hqb.trans_le (min_le_right _ _)
  have hRD : s < P.RD := hs.trans_lt P.sZero_lt_RD
  rw [P.psEval_psi hFa hRD (hρs.trans_lt hRD) w (P.norm_args_le hs hρ hwn) hq1 l]
  have hjet : (fun ι l' => psEval (psPdList (ckList (P.idx ι).1 (P.idx ι).2)
      (P.D l' + psIntT^[k] (w l' : MvPowerSeries (Option (Fin n)) ℝ))) q) =
      fun ι => mixedPartial (P.idx ι).1 (P.idx ι).2 g ((ckXTCoord n).symm q) := by
    funext ι l'
    rw [mixedPartial_eq_psEval hc hgc hcq, ContinuousLinearEquiv.apply_symm_apply, hT l']
  rw [hjet, ← hq, mixedPartial_eq_psEval hc hgc hcq, ContinuousLinearEquiv.apply_symm_apply,
    ckList_zero_right, psPdList_replicate]

/-- **Uniqueness of the germ**: two analytic solutions near `0` with the same data agree near `0`.
-/
theorem eventuallyEq_of_solutions
    {F : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ) → (Fin N → ℝ)}
    (hFa : ∀ y, ‖y‖ < P.RF → ∀ l,
      F ((0, 0, P.z) + (ckJetCoord n N J).symm y) l = psEval (P.a l) y)
    {b : ℕ → Fin N → MvPowerSeries (Fin n) ℝ} (hD : ∀ l, P.D l = ckDataSeries k fun j => b j l)
    (hb : ∀ j < k, ∀ l, PSConv (b j l) P.RD) {f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    (hfb : ∀ j < k, ∀ x, ‖ckSpaceCoord n x‖ < P.RD → f j x = ckDataFun (b j) x)
    {g h : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)} (hg : AnalyticAt ℝ g 0)
    (hh : AnalyticAt ℝ h 0)
    (hgP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 g p =
      F (p.1, p.2, fun ι => mixedPartial (P.idx ι).1 (P.idx ι).2 g p))
    (hhP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 h p =
      F (p.1, p.2, fun ι => mixedPartial (P.idx ι).1 (P.idx ι).2 h p))
    (hgD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 g (x, 0) = f j x)
    (hhD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) : g =ᶠ[𝓝 0] h := by
  obtain ⟨Rg, hRg, cg, -, hgc, sg, hsg, Hg⟩ :=
    P.exists_fixedPoint_of_solution hFa hD hb hfb hg hgP hgD
  obtain ⟨Rh, hRh, ch, -, hhc, sh, hsh, Hh⟩ :=
    P.exists_fixedPoint_of_solution hFa hD hb hfb hh hhP hhD
  have hs : 0 < min P.sZero (min sg sh) := lt_min P.sZero_pos (lt_min hsg hsh)
  have : Fact (0 < min P.sZero (min sg sh)) := ⟨hs⟩
  have : Fact (0 < P.delta * min P.sZero (min sg sh)) := ⟨mul_pos P.delta_pos hs⟩
  obtain ⟨wg, hwgn, hwgf, hwgc⟩ := Hg _ (P.delta * min P.sZero (min sg sh)) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) le_rfl
  obtain ⟨wh, hwhn, hwhf, hwhc⟩ := Hh _ (P.delta * min P.sZero (min sg sh)) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_right _ _)) le_rfl
  have hw : wg = wh := by
    have h2 := P.dist_psi_le (min_le_left _ _) le_rfl hwgn hwhn
    rw [hwgf, hwhf] at h2
    exact dist_le_zero.1 (by linarith [dist_nonneg (x := wg) (y := wh)])
  have hc : cg = ch := funext fun l => by rw [hwgc l, hwhc l, hw]
  have hO : ckXTCoord n ⁻¹' Metric.ball 0 (min Rg Rh) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ) :=
    (Metric.isOpen_ball.preimage (ckXTCoord n).continuous).mem_nhds (by simpa using lt_min hRg hRh)
  filter_upwards [hO] with p hp
  rw [Set.mem_preimage, mem_ball_zero_iff] at hp
  rw [hgc p (hp.trans_le (min_le_left _ _)), hhc p (hp.trans_le (min_le_right _ _)), hc]

/-- **Existence of a solution**: the fixed point `w` of `Ψ` for `s = s₀`, `ρ = δ s₀` gives the
series `c = D + ∫_t^k w`, convergent on the ball of radius `R = min(s, ρ)/2`, of a solution there.
-/
theorem exists_solution {F : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ) → (Fin N → ℝ)}
    (hFa : ∀ y, ‖y‖ < P.RF → ∀ l,
      F ((0, 0, P.z) + (ckJetCoord n N J).symm y) l = psEval (P.a l) y)
    {b : ℕ → Fin N → MvPowerSeries (Fin n) ℝ} (hD : ∀ l, P.D l = ckDataSeries k fun j => b j l)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    (hfb : ∀ j < k, ∀ x, ‖ckSpaceCoord n x‖ < P.RD → f j x = ckDataFun (b j) x) :
    ∃ R > 0, ∃ c : Fin N → MvPowerSeries (Option (Fin n)) ℝ, (∀ l, PSConv (c l) R) ∧
      (∀ p, ‖ckXTCoord n p‖ < R → mixedPartial k 0 (ckSeriesFun c) p =
        F (p.1, p.2, fun ι => mixedPartial (P.idx ι).1 (P.idx ι).2 (ckSeriesFun c) p)) ∧
      ∀ x, ‖ckXTCoord n (x, 0)‖ < R → ∀ j < k, mixedPartial j 0 (ckSeriesFun c) (x, 0) = f j x := by
  have hs0 := P.sZero_pos
  have hρ0 : 0 < P.delta * P.sZero := mul_pos P.delta_pos hs0
  have : Fact (0 < P.sZero) := ⟨hs0⟩
  have : Fact (0 < P.delta * P.sZero) := ⟨hρ0⟩
  have hρs : P.delta * P.sZero ≤ P.sZero := P.le_of_le_delta_mul le_rfl
  have hmap : Set.MapsTo P.psi
      (Metric.closedBall (0 : Fin N → ckWeighted n P.sZero (P.delta * P.sZero)) P.radius)
      (Metric.closedBall 0 P.radius) := fun w hw =>
    mem_closedBall_zero_iff.2 (P.norm_psi_le le_rfl le_rfl (mem_closedBall_zero_iff.1 hw))
  have hcon : ∀ w ∈ Metric.closedBall (0 : Fin N → ckWeighted n P.sZero (P.delta * P.sZero))
      P.radius, ∀ w' ∈ Metric.closedBall 0 P.radius, dist (P.psi w) (P.psi w') ≤ 2⁻¹ * dist w w' :=
    fun w hw w' hw' =>
      P.dist_psi_le le_rfl le_rfl (mem_closedBall_zero_iff.1 hw) (mem_closedBall_zero_iff.1 hw')
  obtain ⟨w, hw, hfix, -⟩ := ContractingWith.exists_fixedPoint' (K := 2⁻¹)
    Metric.isClosed_closedBall.isComplete hmap ⟨by norm_num, LipschitzWith.of_dist_le_mul
      fun u v => by simpa [Subtype.dist_eq] using hcon _ u.2 _ v.2⟩
    (Metric.mem_closedBall_self P.radius_pos.le) (edist_ne_top _ _)
  have hwn : ‖w‖ ≤ P.radius := mem_closedBall_zero_iff.1 hw
  have hop : ∀ l, psIntT^[k] (w l : MvPowerSeries (Option (Fin n)) ℝ) ∈
      ckWeighted n P.sZero (P.delta * P.sZero) := fun l => by
    have := ckOp_mem (k := k) (i := 0) (α := 0) (by simp) hs0 hρ0 (w l).2
    rwa [ckOp_apply, ckList_zero_right] at this
  have hRD : P.sZero < P.RD := P.sZero_lt_RD
  have hR : 0 < min P.sZero (P.delta * P.sZero) / 2 := by positivity
  have hRle : min P.sZero (P.delta * P.sZero) / 2 ≤ P.RD := by
    linarith [min_le_left P.sZero (P.delta * P.sZero)]
  let c : Fin N → MvPowerSeries (Option (Fin n)) ℝ := fun l => P.D l + psIntT^[k] (w l)
  have hc : ∀ l, PSConv (c l) (min P.sZero (P.delta * P.sZero) / 2) := fun l =>
    ((P.D_conv l).mono hRle).add (ckWeighted_psConv (hop l) hs0 hρ0)
  refine ⟨_, hR, c, hc, fun p hp => ?_, fun x hx j hj => ?_⟩
  · funext l
    have hk : (MvPowerSeries.pderiv none)^[k] (c l) =
        (P.psi w l : MvPowerSeries (Option (Fin n)) ℝ) := by
      rw [hfix]
      change (MvPowerSeries.pderiv none)^[k] (P.D l + psIntT^[k] (w l)) = _
      rw [hD l, pderivT_data]
    have hjet : (fun ι => mixedPartial (P.idx ι).1 (P.idx ι).2 (ckSeriesFun c) p) =
        fun ι l' => psEval (psPdList (ckList (P.idx ι).1 (P.idx ι).2)
          (P.D l' + psIntT^[k] (w l' : MvPowerSeries (Option (Fin n)) ℝ))) (ckXTCoord n p) :=
      funext fun ι => mixedPartial_ckSeriesFun hc hp _ _
    rw [mixedPartial_eq_psEval hc (fun _ _ => rfl) hp, ckList_zero_right, psPdList_replicate, hk,
      P.psEval_psi hFa hRD (hρs.trans_lt hRD) w (P.norm_args_le le_rfl le_rfl hwn) hp l,
      ContinuousLinearEquiv.symm_apply_apply, hjet]
  · funext l
    have hxRD : ‖ckSpaceCoord n x‖ < P.RD :=
      (norm_ckSpaceCoord_le x 0).trans_lt (hx.trans_le hRle)
    rw [mixedPartial_eq_psEval hc (fun _ _ => rfl) hx, ckList_zero_right, psPdList_replicate,
      psEval_of_time_zero _ (by simp), ckXTCoord_some_eq]
    change psEval (psSliceT0 ((MvPowerSeries.pderiv none)^[j] (P.D l + psIntT^[k] (w l))))
      (ckSpaceCoord n x) = f j x l
    rw [hD l, psSliceT0_data hj, hfb j hj x hxRD]
    rfl

end CKSeriesData

/-! ## The Cauchy–Kowalevski theorem -/

/-- Analytic Cauchy data `f j`, `j < k`, near `0` are given by convergent series `b j` with a common
radius. -/
theorem exists_ckDataFun_family {N k : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    (hf : ∀ j < k, AnalyticAt ℝ (f j) 0) :
    ∃ R > 0, ∃ b : ℕ → Fin N → MvPowerSeries (Fin n) ℝ, (∀ j < k, ∀ l, PSConv (b j l) R) ∧
      ∀ j < k, ∀ x, ‖ckSpaceCoord n x‖ < R → f j x = ckDataFun (b j) x := by
  have h : ∀ j : Fin k, ∃ R > 0, ∃ b : Fin N → MvPowerSeries (Fin n) ℝ, (∀ l, PSConv (b l) R) ∧
      ∀ x, ‖ckSpaceCoord n x‖ < R → f j x = ckDataFun b x := fun j =>
    exists_ckDataFun_of_analyticAt (hf j j.2)
  choose R hR b hb he using h
  obtain ⟨R₀, hR₀, hle⟩ : ∃ R₀ > 0, ∀ j, R₀ ≤ R j := by
    rcases isEmpty_or_nonempty (Fin k) with hι | hι
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min R
      exact ⟨R j₀, hR j₀, hj₀⟩
  refine ⟨R₀, hR₀, fun j => if hj : j < k then b ⟨j, hj⟩ else 0, fun j hj l => ?_,
    fun j hj x hx => ?_⟩
  · simp only [hj, ↓reduceDIte]
    exact (hb _ l).mono (hle _)
  · simp only [hj, ↓reduceDIte]
    exact he ⟨j, hj⟩ x (hx.trans_le (hle _))

/-- **The series data of a Cauchy–Kowalevski system**: analytic data and an analytic nonlinearity
at the base jet give series data `P` with jet indices `ckJetIndex n k`, data series
`D = ∑_{j<k} t^j/j! b_j` of data series `b` of `f`, base jet `z = (∂_x^α f_i(0))`, and `F` given
by the series `a` near the base jet. -/
theorem exists_ckSeriesData {N k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → Fin N → ℝ) → (Fin N → ℝ)}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0)) :
    ∃ (P : CKSeriesData n N k (ckJetIndex n k)) (b : ℕ → Fin N → MvPowerSeries (Fin n) ℝ),
      (∀ ι, P.idx ι = ι.1) ∧ (∀ l, P.D l = ckDataSeries k fun j => b j l) ∧
      (∀ j < k, ∀ l, PSConv (b j l) P.RD) ∧
      (∀ j < k, ∀ x, ‖ckSpaceCoord n x‖ < P.RD → f j x = ckDataFun (b j) x) ∧
      ∀ y, ‖y‖ < P.RF → ∀ l,
        F ((0, 0, P.z) + (ckJetCoord n N (ckJetIndex n k)).symm y) l = psEval (P.a l) y := by
  obtain ⟨Rf, hRf, b, hb, hfb⟩ := exists_ckDataFun_family hf
  obtain ⟨RF, hRF, a, ha, hFe⟩ := exists_jetSeries_of_analyticAt hF
  let P : CKSeriesData n N k (ckJetIndex n k) :=
    { idx := fun ι => ι.1
      idx_lt := fun ι => (mem_ckJetIndex.1 ι.2).1
      idx_le := fun ι => (mem_ckJetIndex.1 ι.2).2
      a := a
      RF := RF
      RF_pos := hRF
      a_conv := ha
      D := fun l => ckDataSeries k fun j => b j l
      RD := Rf
      RD_pos := hRf
      D_conv := fun l => PSConv.ckDataSeries fun j hj => hb j hj l }
  have hz : P.z = fun ι => dataPartial ι.1.2 (f ι.1.1) 0 := by
    funext ι l
    have hi := (mem_ckJetIndex.1 ι.2).1
    have hx0 : ‖ckSpaceCoord n 0‖ < Rf := by simpa using hRf
    have hO : IsOpen (ckSpaceCoord n ⁻¹' Metric.ball 0 Rf) :=
      Metric.isOpen_ball.preimage (ckSpaceCoord n).continuous
    change MvPowerSeries.coeff 0 (psPdList (ckList ι.1.1 ι.1.2)
      (ckDataSeries k fun j => b j l)) = _
    rw [coeff_zero_data hi, ← psEval_zero_point, dataPartial_congr hO
      (fun x hx => hfb ι.1.1 hi x (mem_ball_zero_iff.1 hx))
      (mem_ball_zero_iff.2 hx0 : ckSpaceCoord n 0 ∈ Metric.ball 0 Rf),
      dataPartial_ckDataFun (hb ι.1.1 hi) hx0, map_zero]
  refine ⟨P, b, fun _ => rfl, fun _ => rfl, hb, hfb, fun y hy l => ?_⟩
  rw [hz]
  exact hFe y hy l

/-- **Uniqueness of the germ in the Cauchy–Kowalevski theorem**: two solutions analytic at `0`
of the system `∂_t^k h = F(x, t, (∂_t^i ∂_x^α h)_{i<k, i+|α|≤k})` near `0` with the same analytic
Cauchy data `∂_t^j h(x, 0) = f_j(x)`, `j < k`, near `0` agree near `0`. -/
theorem cauchyKowalevski_germ_unique {N k : ℕ} (_hk : 0 < k)
    (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → Fin N → ℝ) → (Fin N → ℝ))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0))
    {g h : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)} (hg : AnalyticAt ℝ g 0)
    (hh : AnalyticAt ℝ h 0)
    (hgP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 g p =
      F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 g p))
    (hhP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 h p =
      F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p))
    (hgD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 g (x, 0) = f j x)
    (hhD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) : g =ᶠ[𝓝 0] h := by
  obtain ⟨P, b, hidx, hD, hb, hfb, hFa⟩ := exists_ckSeriesData hf hF
  exact P.eventuallyEq_of_solutions hFa hD hb hfb hg hh (by simpa only [hidx] using hgP)
    (by simpa only [hidx] using hhP) hgD hhD

/-- **The Cauchy–Kowalevski theorem.** The system of order `k ≥ 1` in normal form
`∂_t^k h = F(x, t, (∂_t^i ∂_x^α h)_{i<k, i+|α|≤k})`, `h : ℝⁿ × ℝ → ℝᴺ`, with Cauchy data
`∂_t^j h(x, 0) = f_j(x)`, `j < k`, the `f_j` analytic at `0` and `F` analytic at the base jet
`(0, 0, (∂_x^α f_i(0)))`, has a solution analytic on an open preconnected neighbourhood `U` of
the origin, and every analytic solution on `U` with these data is this one. -/
theorem cauchyKowalevski {N k : ℕ} (hk : 0 < k)
    (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → Fin N → ℝ) → (Fin N → ℝ))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0)) :
    ∃ U, IsOpen U ∧ IsPreconnected U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ h : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ), AnalyticOnNhd ℝ h U ∧
        (∀ p ∈ U, mixedPartial k 0 h p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p)) ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) ∧
        ∀ g, AnalyticOnNhd ℝ g U →
          (∀ p ∈ U, mixedPartial k 0 g p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 g p)) →
          (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 g (x, 0) = f j x) →
            Set.EqOn g h U := by
  obtain ⟨P, b, hidx, hD, -, hfb, hFa⟩ := exists_ckSeriesData hf hF
  obtain ⟨R, hR, c, hc, hPDE, hdata⟩ := P.exists_solution hFa hD hfb
  have hUo : IsOpen (ckXTCoord n ⁻¹' Metric.ball 0 R) :=
    Metric.isOpen_ball.preimage (ckXTCoord n).continuous
  have hU0 : ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ ckXTCoord n ⁻¹' Metric.ball 0 R := by
    rw [Set.mem_preimage, mem_ball_zero_iff, Prod.mk_zero_zero, map_zero, norm_zero]
    exact hR
  have hUc : IsPreconnected (ckXTCoord n ⁻¹' Metric.ball 0 R) :=
    ((convex_ball 0 R).linear_preimage (ckXTCoord n).toLinearEquiv.toLinearMap).isPreconnected
  have hPh : ∀ p ∈ ckXTCoord n ⁻¹' Metric.ball 0 R, mixedPartial k 0 (ckSeriesFun c) p =
      F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 (ckSeriesFun c) p) := fun p hp => by
    simpa only [hidx] using hPDE p (mem_ball_zero_iff.1 hp)
  have hDh : ∀ x, (x, (0 : ℝ)) ∈ ckXTCoord n ⁻¹' Metric.ball 0 R → ∀ j < k,
      mixedPartial j 0 (ckSeriesFun c) (x, 0) = f j x := fun x hx =>
    hdata x (mem_ball_zero_iff.1 hx)
  have hev : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ), p ∈ ckXTCoord n ⁻¹' Metric.ball 0 R :=
    hUo.mem_nhds hU0
  have hevx : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      (x, (0 : ℝ)) ∈ ckXTCoord n ⁻¹' Metric.ball 0 R :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hUo.mem_nhds hU0)
  refine ⟨_, hUo, hUc, hU0, ckSeriesFun c, analyticOnNhd_ckSeriesFun hc, hPh, hDh,
    fun g hg hgP hgD => ?_⟩
  refine hg.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_ckSeriesFun hc) hUc hU0 ?_
  refine cauchyKowalevski_germ_unique hk F f hf hF (hg _ hU0)
    (analyticOnNhd_ckSeriesFun hc _ hU0) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with p hp using hgP p hp
  · filter_upwards [hev] with p hp using hPh p hp
  · filter_upwards [hevx] with x hx using hgD x hx
  · filter_upwards [hevx] with x hx using hDh x hx

/-! ## Scalar equations -/

/-- **The Cauchy–Kowalevski theorem for a scalar equation.** The equation of order `k ≥ 1` in
normal form `∂_t^k h = F(x, t, (∂_t^i ∂_x^α h)_{i<k, i+|α|≤k})`, `h : ℝⁿ × ℝ → ℝ`, with analytic
Cauchy data `∂_t^j h(x, 0) = f_j(x)`, `j < k`, and `F` analytic at the base jet, has a solution
analytic on an open preconnected neighbourhood `U` of the origin, unique among the analytic
solutions on `U` with these data. -/
theorem cauchyKowalevski_scalar {k : ℕ} (hk : 0 < k)
    (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → ℝ) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0)) :
    ∃ U, IsOpen U ∧ IsPreconnected U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, AnalyticOnNhd ℝ h U ∧
        (∀ p ∈ U, mixedPartial k 0 h p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p)) ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) ∧
        ∀ g, AnalyticOnNhd ℝ g U →
          (∀ p ∈ U, mixedPartial k 0 g p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 g p)) →
          (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 g (x, 0) = f j x) →
            Set.EqOn g h U := by
  let L : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let M : (EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → Fin 1 → ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → ℝ)) :=
    (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap
      (ContinuousLinearMap.pi fun ι => (L : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj ι)))
  have hM : ∀ y, M y = (y.1, y.2.1, fun ι => L (y.2.2 ι)) := fun _ => rfl
  let F₁ : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun y => L.symm (F (M y))
  let f₁ : ℕ → EuclideanSpace ℝ (Fin n) → (Fin 1 → ℝ) := fun j x => L.symm (f j x)
  have hmp : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] (e : V ≃L[ℝ] W) (i : ℕ) (α : Fin n → ℕ)
      (u : EuclideanSpace ℝ (Fin n) × ℝ → V) (p : EuclideanSpace ℝ (Fin n) × ℝ),
      mixedPartial i α (fun q => e (u q)) p = e (mixedPartial i α u p) := fun e i α u p =>
    congrFun (mixedPartial_comp_cle e i α u) p
  have hf₁ : ∀ j < k, AnalyticAt ℝ (f₁ j) 0 := fun j hj =>
    (L.symm.analyticAt _).comp (hf j hj)
  have hF₁ : AnalyticAt ℝ F₁ (0, 0, fun ι => dataPartial ι.1.2 (f₁ ι.1.1) 0) := by
    refine (L.symm.analyticAt _).comp ((hF.comp_of_eq (M.analyticAt _) ?_))
    rw [hM]
    refine Prod.ext rfl (Prod.ext rfl (funext fun ι => ?_))
    change L (dataPartial ι.1.2 (L.symm ∘ f ι.1.1) 0) = _
    rw [dataPartial_comp_cle, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨U, hUo, hUc, hU0, h₁, hh₁, hP₁, hD₁, hu₁⟩ := cauchyKowalevski hk F₁ f₁ hf₁ hF₁
  refine ⟨U, hUo, hUc, hU0, fun p => L (h₁ p), fun p hp => (L.analyticAt _).comp (hh₁ p hp),
    fun p hp => ?_, fun x hx j hj => ?_, fun g hg hgP hgD => ?_⟩
  · rw [hmp, hP₁ p hp]
    change L (L.symm (F (M _))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, hM]
    simp only [hmp]
  · rw [hmp, hD₁ x hx j hj]
    exact L.apply_symm_apply _
  · have hg₁ := hu₁ (fun p => L.symm (g p)) (fun p hp => (L.symm.analyticAt _).comp (hg p hp))
      (fun p hp => by
        rw [hmp, hgP p hp]
        change _ = L.symm (F (M _))
        rw [hM]
        simp only [hmp, ContinuousLinearEquiv.apply_symm_apply])
      (fun x hx j hj => by rw [hmp, hgD x hx j hj])
    intro p hp
    change g p = L (h₁ p)
    rw [← hg₁ hp, ContinuousLinearEquiv.apply_symm_apply]

/-! ## The printed index set -/

/-- The index `(k, 0)` of `∂_t^k` belongs to the printed index set `{i + |α| ≤ k}`. -/
theorem printed_index_mem (n k : ℕ) :
    ((k, 0) : ℕ × (Fin n → ℕ)) ∈ ckJetIndexPrinted n k :=
  mem_ckJetIndexPrinted.2 (by simp)

/-- The nonlinearity `F(x, t, J) = J_{(k, 0)} + 1` on the printed jets. -/
def ckPrintedCounterF (n k : ℕ) :
    EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndexPrinted n k → ℝ) → ℝ :=
  fun y => y.2.2 ⟨(k, 0), printed_index_mem n k⟩ + 1

/-- `F(x, t, J) = J_{(k, 0)} + 1` is analytic. -/
theorem analyticAt_ckPrintedCounterF (n k : ℕ)
    (y : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndexPrinted n k → ℝ)) :
    AnalyticAt ℝ (ckPrintedCounterF n k) y :=
  ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ckJetIndexPrinted n k => ℝ)
    ⟨(k, 0), printed_index_mem n k⟩).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _))).analyticAt y).add
    analyticAt_const :)

/-- **The obstruction of the printed index set**: with the printed jets, the equation
`∂_t^k h = F(x, t, (∂_t^i ∂_x^α h)_{i+|α|≤k})` for `F = J_{(k, 0)} + 1` reads
`∂_t^k h = ∂_t^k h + 1` and has no solution at any point. -/
theorem not_exists_solution_printed_obstruction (n k : ℕ)
    (h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    mixedPartial k 0 h p ≠
      ckPrintedCounterF n k (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p) := by
  intro hc
  simp only [ckPrintedCounterF] at hc
  linarith

/-- **The printed statement is false**: with the printed index set `{i + |α| ≤ k}`, which contains
`(k, 0)`, the Cauchy–Kowalevski theorem fails (for `n = k = 1`, `F = J_{(1, 0)} + 1`, `f = 0`). -/
theorem not_cauchyKowalevski_printed : ¬ ∀ (n k : ℕ), 0 < k →
    ∀ (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndexPrinted n k → ℝ) → ℝ)
      (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j < k, AnalyticAt ℝ (f j) 0) →
      AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0) →
      ∃ U, IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
        ∃ h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, AnalyticOnNhd ℝ h U ∧
          (∀ p ∈ U, mixedPartial k 0 h p =
            F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p)) ∧
          (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) := by
  intro H
  obtain ⟨U, -, hU0, h, -, hP, -⟩ := H 1 1 one_pos (ckPrintedCounterF 1 1) (fun _ _ => 0)
    (fun _ _ => analyticAt_const) (analyticAt_ckPrintedCounterF 1 1 _)
  exact not_exists_solution_printed_obstruction 1 1 h _ (hP _ hU0)

end ClassicalAnalysis
