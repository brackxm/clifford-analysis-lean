/-
Copyright (c) 2023 Geoffrey Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Irving, Michael Brackx
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `x ↦ max b (log x)`, and norms as countable suprema of functionals

Vendored from Geoffrey Irving's `ray` (<https://github.com/girving/ray>, commit `53f1708`,
Apache 2.0): `Ray/Hartogs/MaxLog.lean`, `Ray/Hartogs/Duals.lean` and the definition of `maxLog`
in `Ray/Misc/Defs.lean`.  The proofs are `ray`'s, moved into the namespace `ClassicalAnalysis`.

* `maxLog b x = max b (log x)`, written as `log (max (exp b) x)` so that it is finite at `x = 0`:
  for `f` analytic, `maxLog b ‖f‖` is subharmonic and finite, where `log ‖f‖` would be `−∞` at the
  zeros of `f`.  It is monotone, continuous and Lipschitz (`monotone_maxLog`, `continuous_maxLog`,
  `LipschitzWith.maxLog`).
* `duals n : E →L[ℂ] ℂ`, for a separable complex normed space `E`, are norming functionals of a
  dense sequence, so that `maxLog b ‖x‖ = ⨆ n, maxLog b ‖duals n x‖`
  (`maxLog_norm_eq_duals_iSup`); the partial suprema
  of `maxLog b ‖duals k x‖` increase to `maxLog b ‖x‖` (`duals_lim_tendsto_maxLog_norm`).
-/

@[expose] public section

noncomputable section

open Classical
open Filter (atTop)
open Set
open scoped Real NNReal ENNReal Topology

namespace ClassicalAnalysis

/-- `ray`'s `maxLog b x = max b (log x)`, written so that it is finite at `x = 0`. -/
def maxLog (b x : ℝ) : ℝ :=
  (max b.exp x).log

section MaxLog

variable {F : Type} [NormedAddCommGroup F]


theorem max_exp_pos {b x : ℝ} : 0 < max b.exp x := by
  bound

@[simp, bound] lemma le_maxLog (b x : ℝ) : b ≤ maxLog b x := by
  rw [maxLog, Real.le_log_iff_exp_le max_exp_pos]; bound

theorem maxLog_eq_b {b x : ℝ} (h : x ≤ b.exp) : maxLog b x = b := by
  simp [maxLog, max_eq_left h]

theorem maxLog_eq_log {b x : ℝ} (h : b.exp ≤ x) : maxLog b x = x.log := by
  simp [maxLog, max_eq_right h]

/-- `maxLog` is increasing -/
theorem monotone_maxLog (b : ℝ) : Monotone fun x ↦ maxLog b x := by
  simp_rw [maxLog]; intro x y xy
  simp only; rw [Real.log_le_log_iff max_exp_pos max_exp_pos]
  apply max_le_max (le_refl _) xy

/-- `maxLog` is continuous -/
theorem continuous_maxLog (b : ℝ) : Continuous fun x ↦ maxLog b x := by
  simp_rw [maxLog]; rw [continuous_iff_continuousAt]; intro x
  refine (ContinuousAt.log ?_ max_exp_pos.ne').comp ?_
  · apply Continuous.continuousAt; apply Continuous.max; exact continuous_const; exact continuous_id
  · exact continuousAt_id

/-- `max b (log ‖f z‖)` is continuous for continuous `f` -/
theorem ContinuousOn.maxLog_norm {f : ℂ → F} {s : Set ℂ} (fc : ContinuousOn f s) (b : ℝ) :
    ContinuousOn (fun z ↦ maxLog b ‖f z‖) s :=
  (continuous_maxLog b).comp_continuousOn fc.norm

/-- `log` is Lipschitz away from 0 -/
theorem LipschitzOnWith.log (b : ℝ) : LipschitzOnWith (-b).exp.toNNReal Real.log (Ici b.exp) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have half : ∀ x y : ℝ, b.exp ≤ y → y ≤ x → |x.log - y.log| ≤ (-b).exp * |x - y| := by
    intro x y yb xy
    have yp : y > 0 := lt_of_lt_of_le (Real.exp_pos _) yb
    have xp : x > 0 := lt_of_lt_of_le yp xy
    have yi : y⁻¹ ≤ (-b).exp := by rw [Real.exp_neg]; bound
    rw [abs_of_nonneg (sub_nonneg.mpr xy)]
    rw [abs_of_nonneg (sub_nonneg.mpr ((Real.log_le_log_iff yp xp).mpr xy))]
    rw [← Real.log_div xp.ne' yp.ne']
    rw [Real.log_le_iff_le_exp (div_pos xp yp)]
    trans (y⁻¹ * (x - y)).exp; swap; bound
    have e : y⁻¹ * (x - y) = x / y - 1 := by field_simp [yp.ne']
    rw [e]
    have e1 := Real.add_one_le_exp (x / y - 1)
    simp at e1; exact e1
  intro x xs y ys
  simp at xs ys ⊢
  rw [max_eq_left (Real.exp_pos _).le]
  simp_rw [Real.dist_eq]
  by_cases xy : x ≥ y; · exact half x y ys xy
  simp at xy
  rw [← neg_sub y x, abs_neg]
  rw [← neg_sub y.log x.log, abs_neg]
  exact half y x xs xy.le

/-- `maxLog` is Lipschitz -/
theorem LipschitzWith.maxLog (b : ℝ) : LipschitzWith (-b).exp.toNNReal (maxLog b) := by
  rw [← lipschitzOnWith_univ]
  have h := (LipschitzOnWith.log b).comp ((LipschitzWith.id.const_max b.exp).lipschitzOnWith
    (s := univ)) (by simp only [id_eq, Set.mapsTo_univ_iff, Set.mem_Ici, le_max_iff, le_refl,
      true_or, forall_const])
  have e : Real.log ∘ max (Real.exp b) = ClassicalAnalysis.maxLog b := by funext x; simp [ClassicalAnalysis.maxLog]
  simpa only [e, mul_one, id_eq, ge_iff_le, lipschitzOnWith_univ] using h

end MaxLog

section Duals

variable {G : Type} [NormedAddCommGroup G]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A nonconstructive function which extracts a dual vector `f` exhibiting `f x = ‖x‖` -/
def dualVector (x : E) : E →L[ℂ] ℂ :=
  choose (exists_dual_vector'' ℂ x)

@[bound] lemma dualVector_norm (x : F) : ‖dualVector x‖ ≤ 1 :=
  (choose_spec (exists_dual_vector'' ℂ x)).1

@[bound] lemma dualVector_nnnorm (x : F) : ‖dualVector x‖₊ ≤ 1 :=
  dualVector_norm _

@[simp]
theorem dualVector_apply (x : F) : dualVector x x = ‖x‖ :=
  (choose_spec (exists_dual_vector'' ℂ x)).2

theorem dualVector_le (x y : F) : ‖dualVector x y‖ ≤ ‖y‖ := by
  calc ‖dualVector x y‖
    _ ≤ ‖dualVector x‖ * ‖y‖ := (dualVector x).le_opNorm y
    _ ≤ 1 * ‖y‖ := by bound
    _ = ‖y‖ := by simp only [one_mul]

/-- Dual vectors of a dense subset of `E` -/
def duals : ℕ → E →L[ℂ] ℂ := fun n ↦ dualVector (TopologicalSpace.denseSeq E n)

/-- Lipschitz 0 functions are constant -/
theorem LipschitzWith.is_const {g : ℝ → ℝ} (g0 : LipschitzWith 0 g) : ∀ x y, g x = g y := by
  intro x y; simpa only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] using g0 x y

/-- `g ‖duals n x‖` is bounded above w.r.t. `n` for any monotone `g` -/
theorem duals_bddAbove {g : ℝ → ℝ} (gm : Monotone g) (x : E) :
    BddAbove (range fun n ↦ g ‖duals n x‖) := by
  rw [bddAbove_def]; use g ‖x‖
  simp only [Set.mem_range, forall_exists_index]
  intro _ _ h; rw [←h]; apply gm; apply dualVector_le

/-- One-sided Lipschitz bounds on the reals -/
theorem LipschitzWith.le {f : G → ℝ} {k : ℝ≥0} (fk : LipschitzWith k f) (x y : G) :
    f x ≤ f y + k * dist x y := by
  calc f x
    _ = f y + (f x - f y) := by ring_nf
    _ ≤ f y + |f x - f y| := by bound
    _ = f y + dist (f x) (f y) := by rw [Real.dist_eq]
    _ ≤ f y + k * dist x y := by linarith [fk.dist_le_mul x y]

/-- Norms are suprs over `duals` (version with an arbitrary monotone + Lipschitz function) -/
theorem norm_eq_duals_supr' {g : ℝ → ℝ} {k : NNReal} (gm : Monotone g) (gk : LipschitzWith k g)
    (x : E) : g ‖x‖ = ⨆ n, g ‖duals n x‖ := by
  by_cases k0 : k = 0; · rw [k0] at gk; have g0 := LipschitzWith.is_const gk 0; simp only [← g0 _, ciSup_const]
  have kp : 0 < (k : ℝ) := by simp only [NNReal.coe_pos]; exact Ne.bot_lt k0
  apply le_antisymm
  · apply le_of_forall_pos_le_add; intro e ep
    rcases Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E)
      x (e / 2 / k) (by bound) with ⟨n, nx⟩
    generalize hy : TopologicalSpace.denseSeq E n = y; rw [hy] at nx
    have hn : duals n = dualVector y := by rw [← hy, duals]
    have h := le_ciSup (duals_bddAbove gm x) n
    generalize hs : ⨆ n, g ‖duals n x‖ = s
    simp_rw [hs, hn] at h; clear hs hn hy
    have gk' : LipschitzWith k fun x ↦ g ‖dualVector y x‖ := by
      have k11 : (k : ℝ≥0) = k * 1 * 1 := by norm_num
      rw [k11]
      apply (gk.comp lipschitzWith_one_norm).comp
      exact (dualVector y).lipschitzWith.weaken (dualVector_nnnorm y)
    calc g ‖x‖
      _ ≤ g ‖y‖ + k * 1 * dist x y := LipschitzWith.le (gk.comp (lipschitzWith_one_norm (E := E))) x y
      _ ≤ g ‖y‖ + k * 1 * (e / 2 / k) := by bound
      _ = g ‖y‖ + k / k * e / 2 := by ring
      _ ≤ g ‖y‖ + 1 * e / 2 := by bound
      _ = g ‖y‖ + e / 2 := by simp only [one_mul]
      _ = g ‖dualVector y y‖ + e / 2 := by
        simp only [dualVector_apply, Complex.norm_real, norm_norm]
      _ ≤ g ‖dualVector y x‖ + k * dist y x + e / 2 := by bound [LipschitzWith.le gk' y x]
      _ ≤ s + k * dist y x + e / 2 := by linarith
      _ = s + k * dist x y + e / 2 := by rw [dist_comm]
      _ ≤ s + k * (e / 2 / k) + e / 2 := by bound
      _ = s + k / k * e / 2 + e / 2 := by ring_nf
      _ ≤ s + 1 * e / 2 + e / 2 := by bound
      _ = s + e := by ring_nf
  · apply ciSup_le; intro n; apply gm; apply dualVector_le

/-- Norms are suprs over `duals` (`maxLog` version) -/
theorem maxLog_norm_eq_duals_iSup (b : ℝ) (x : E) : maxLog b ‖x‖ = ⨆ n, maxLog b ‖duals n x‖ :=
  norm_eq_duals_supr' (monotone_maxLog b) (LipschitzWith.maxLog b) x

/-- Rewrite a `ℕ` supr into a monotonic limit -/
theorem Csupr.has_lim (s : ℕ → ℝ) (ba : BddAbove (range s)) :
    Filter.Tendsto (fun n ↦ partialSups s n) atTop (𝓝 (⨆ n, s n)) := by
  rw [Metric.tendsto_atTop]; intro e ep
  generalize hb : (⨆ n, s n) - e = b
  have bs : b < ⨆ n, s n := by rw [← hb]; exact sub_lt_self _ (by linarith)
  rcases exists_lt_of_lt_ciSup bs with ⟨N, sN⟩
  use N; intro n nN; rw [Real.dist_eq]; rw [abs_lt]; constructor
  · simp only [neg_lt_sub_iff_lt_add]; simp only [←hb] at sN
    calc iSup s
      _ = iSup s - e + e := by ring
      _ < s N + e := by linarith
      _ ≤ partialSups s n + e := by linarith [le_partialSups_of_le s nN]
      _ = e + partialSups s n := by ring
  · have rs : partialSups s n ≤ iSup s := partialSups_le _ _ _ fun a _ ↦ le_ciSup ba a
    calc partialSups s n - iSup s
      _ ≤ iSup s - iSup s := by linarith
      _ = 0 := by ring
      _ < e := ep

/-- Partial sups of `maxLog b ‖duals k x‖` converge to `maxLog b ‖x‖` -/
theorem duals_lim_tendsto_maxLog_norm (b : ℝ) (x : E) :
    Filter.Tendsto (partialSups fun k ↦ maxLog b ‖duals k x‖) atTop (𝓝 (maxLog b ‖x‖)) := by
  rw [maxLog_norm_eq_duals_iSup]; exact Csupr.has_lim _ (duals_bddAbove (monotone_maxLog _) _)