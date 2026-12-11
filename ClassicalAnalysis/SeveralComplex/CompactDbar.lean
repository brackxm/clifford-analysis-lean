/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.CauchyTransform
public import Mathlib.Analysis.Complex.Liouville

/-!
# The `∂̄`-problem for compactly supported `(0, 1)`-forms on `ℂⁿ`, `n ≥ 2`

Stage S2a of the `∂̄`-problem (plan item 82): the classical Hartogs phenomenon for the `∂̄`-problem
(Hörmander, *An Introduction to Complex Analysis in Several Variables*, Theorem 2.3.1). A `(0, 1)`-form `f = ∑ fⱼ dz̄ⱼ` on `ℂⁿ` is the family `f : Fin n → ℂⁿ → ℂ`
of its coefficients, `∂̄`-closed when `∂̄ₖfⱼ = ∂̄ⱼfₖ`.

* `differentiableAt_complex_of_wirtingerDbar_eq_zero` — a real-differentiable `f : ℂ → ℂ` with
  `∂̄f(z) = 0` is complex differentiable at `z` (the Cauchy–Riemann equation).
* `wirtingerDbar_comp_line` — `∂̄` of the restriction of `u` to the line `x ↦ z + x eⱼ` is `∂̄ⱼu`.
* `partialDbar_coordCauchyTransform_of_closed` — for a `∂̄`-closed form of class `C¹` with
  compact support, `u = Tⱼfⱼ` solves `∂̄ₖu = fₖ` for every `k`.
* `coordCauchyTransform_eq_zero_of_closed` — if every `fₖ` vanishes off the closed polydisc
  `‖z‖ ≤ R`, so does `u` when `n ≥ 2`: off the polydisc in a variable other than `j` directly, and in
  the variable `j` because then `u` is entire and compactly supported in another variable,
  hence `0` by Liouville's theorem.
* `exists_dbar_eq_of_hasCompactSupport` — **the `∂̄`-problem with compact support**: for `n ≥ 2`, a `∂̄`-closed
  `(0, 1)`-form of class `C^k`, `k ≥ 1`, with compact support is `∂̄u` with `u` of class `C^k`
  with compact support. The Hartogs phenomenon: for `n = 1` the solution `T f` need not have
  compact support.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Complex Bornology
open scoped ContDiff

namespace ClassicalAnalysis.SeveralComplex

/-- **The Cauchy–Riemann equation**: a real-differentiable `f : ℂ → ℂ` with `∂̄f(z) = 0` is complex
differentiable at `z`. -/
theorem differentiableAt_complex_of_wirtingerDbar_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (h : wirtingerDbar f z = 0) : DifferentiableAt ℂ f z := by
  set L := fderiv ℝ f z
  have hLI : L I = I * L 1 := by
    have h' : L 1 + I * L I = 0 := by
      have := h; rw [wirtingerDbar] at this
      simpa using this
    linear_combination (-I) * h' + (L I) * I_sq
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := (ContinuousLinearMap.smulRight
    (1 : ℂ →L[ℂ] ℂ) (L 1))) hf.hasFDerivAt ?_).differentiableAt
  ext w
  have hw : L w = (w.re : ℝ) • L 1 + (w.im : ℝ) • L I := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply Complex.ext <;> simp
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]
  change w * L 1 = L w
  rw [hw, hLI, Complex.real_smul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im w]
  ring

variable {n : ℕ}

/-- `∂̄` of the restriction of `u` to the line `x ↦ z + x eⱼ` is `∂̄ⱼu`. -/
theorem wirtingerDbar_comp_line {u : (Fin n → ℂ) → ℂ} (j : Fin n) (z : Fin n → ℂ) (c : ℂ)
    (hu : DifferentiableAt ℝ u (z + c • Pi.single j (1 : ℂ))) :
    wirtingerDbar (fun x => u (z + x • Pi.single j (1 : ℂ))) c =
      partialDbar u j (z + c • Pi.single j (1 : ℂ)) := by
  have hℓ : HasFDerivAt (fun x : ℂ => z + x • Pi.single j (1 : ℂ))
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (Pi.single j (1 : ℂ))) c :=
    ((hasFDerivAt_id (𝕜 := ℝ) c).smul_const (Pi.single j (1 : ℂ) : Fin n → ℂ)).const_add z
  have h2 := (hu.hasFDerivAt.comp c hℓ).fderiv
  rw [wirtingerDbar, partialDbar, show (fun x => u (z + x • Pi.single j (1 : ℂ))) =
    u ∘ fun x : ℂ => z + x • Pi.single j (1 : ℂ) from rfl, h2]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, smul_single_one]

/-- **A `∂̄`-closed `(0, 1)`-form with compact support is `∂̄(Tⱼfⱼ)`**: `∂̄ₖTⱼfⱼ = Tⱼ∂̄ⱼfₖ = fₖ`. -/
theorem partialDbar_coordCauchyTransform_of_closed {f : Fin n → (Fin n → ℂ) → ℂ}
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (hc : ∀ j, HasCompactSupport (f j))
    (hclosed : ∀ j k z, partialDbar (f j) k z = partialDbar (f k) j z) (j k : Fin n)
    (z : Fin n → ℂ) : partialDbar (coordCauchyTransform j (f j)) k z = f k z := by
  rw [partialDbar_coordCauchyTransform j k (hf j) (hc j),
    show partialDbar (f j) k = partialDbar (f k) j from funext (hclosed j k),
    coordCauchyTransform_partialDbar_self j (hf k) (hc k)]

/-- Off the polydisc in a variable `i ≠ j`, `Tⱼg` vanishes when `g` does. -/
theorem coordCauchyTransform_eq_zero_of_coord {g : (Fin n → ℂ) → ℂ} {R : ℝ}
    (hR : ∀ y, R < ‖y‖ → g y = 0) {j i : Fin n} (hij : i ≠ j) {z : Fin n → ℂ}
    (hz : R < ‖z i‖) : coordCauchyTransform j g z = 0 := by
  rw [coordCauchyTransform]
  refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  have : R < ‖z - w • Pi.single j (1 : ℂ)‖ := by
    refine hz.trans_le ?_
    have := norm_le_pi_norm (z - w • Pi.single j (1 : ℂ)) i
    simpa [Pi.single_apply, hij] using this
  simp [hR _ this]

/-- **The solution vanishes off the polydisc** `‖z‖ ≤ R` that carries the form, `n ≥ 2`. -/
theorem coordCauchyTransform_eq_zero_of_closed (hn : 2 ≤ n) {f : Fin n → (Fin n → ℂ) → ℂ}
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (hc : ∀ j, HasCompactSupport (f j))
    (hclosed : ∀ j k z, partialDbar (f j) k z = partialDbar (f k) j z) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ k y, R < ‖y‖ → f k y = 0) (j : Fin n) {z : Fin n → ℂ} (hz : R < ‖z‖) :
    coordCauchyTransform j (f j) z = 0 := by
  set u := coordCauchyTransform j (f j)
  obtain ⟨i, hi⟩ : ∃ i, R < ‖z i‖ := by
    by_contra! h
    exact hz.not_ge ((pi_norm_le_iff_of_nonneg hR0).2 h)
  by_cases hij : i ≠ j
  · exact coordCauchyTransform_eq_zero_of_coord (hR j) hij hi
  rw [ne_eq, not_not] at hij
  subst hij
  obtain ⟨i', hi'⟩ : ∃ i', i' ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
  set z' := Function.update z i' 0
  set h : ℂ → ℂ := fun x => u (z' + x • Pi.single i' (1 : ℂ))
  have hline : ∀ x : ℂ, (z' + x • Pi.single i' (1 : ℂ) : Fin n → ℂ) i = z i := fun x => by
    simp [z', hi'.symm]
  have hline' : ∀ x : ℂ, (z' + x • Pi.single i' (1 : ℂ) : Fin n → ℂ) i' = x := fun x => by
    simp [z']
  have hu : ContDiff ℝ 1 u := contDiff_coordCauchyTransform i (hf i) (hc i)
  have hh : Differentiable ℂ h := fun x => by
    have hd : DifferentiableAt ℝ u (z' + x • Pi.single i' (1 : ℂ)) := hu.differentiable one_ne_zero _
    have hℓd : DifferentiableAt ℝ (fun x : ℂ => z' + x • Pi.single i' (1 : ℂ)) x := by fun_prop
    have hhd : DifferentiableAt ℝ h x := DifferentiableAt.comp (g := u) x hd hℓd
    refine differentiableAt_complex_of_wirtingerDbar_eq_zero hhd ?_
    rw [wirtingerDbar_comp_line i' z' x hd,
      partialDbar_coordCauchyTransform_of_closed hf hc hclosed i i']
    refine hR i' _ (hi.trans_le ?_)
    rw [← hline x]
    exact norm_le_pi_norm _ i
  have hzero : ∀ x : ℂ, R < ‖x‖ → h x = 0 := fun x hx =>
    coordCauchyTransform_eq_zero_of_coord (hR i) hi' (by rwa [hline'])
  have hb : IsBounded (range h) := by
    refine ((isCompact_closedBall (0 : ℂ) R).image hh.continuous).isBounded.insert 0 |>.subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : ‖x‖ ≤ R
    · exact Or.inr ⟨x, by simpa using hx, rfl⟩
    · exact Or.inl (hzero x (not_le.1 hx))
  have hz' : z' + z i' • Pi.single i' (1 : ℂ) = z := by
    ext k; by_cases hk : k = i' <;> simp [z', hk]
  have hR1 : R < ‖((R + 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have := hh.apply_eq_apply_of_bounded hb (z i') ((R + 1 : ℝ) : ℂ)
  rw [hzero _ hR1] at this
  simpa [h, hz'] using this

/-- **The `∂̄`-problem with compact support** (the Hartogs phenomenon): for `n ≥ 2`, a `∂̄`-closed `(0, 1)`-form `f = ∑ fⱼ dz̄ⱼ` on `ℂⁿ` of
class `C^k`, `k ≥ 1`, with compact support is `∂̄u` for a `u` of class `C^k` with compact support,
namely `u = Tⱼfⱼ` for any `j`. -/
theorem exists_dbar_eq_of_hasCompactSupport (hn : 2 ≤ n) {k : ℕ∞} (hk : 1 ≤ k)
    {f : Fin n → (Fin n → ℂ) → ℂ} (hf : ∀ j, ContDiff ℝ k (f j))
    (hc : ∀ j, HasCompactSupport (f j))
    (hclosed : ∀ j l z, partialDbar (f j) l z = partialDbar (f l) j z) (j : Fin n) :
    ContDiff ℝ k (coordCauchyTransform j (f j)) ∧
      HasCompactSupport (coordCauchyTransform j (f j)) ∧
      ∀ l z, partialDbar (coordCauchyTransform j (f j)) l z = f l z := by
  have hf1 : ∀ j, ContDiff ℝ 1 (f j) := fun j => (hf j).of_le (by exact_mod_cast hk)
  choose R hR using fun l => (hc l).isCompact.isBounded.subset_closedBall (0 : Fin n → ℂ)
  set R' := ∑ l, |R l|
  have hR0 : 0 ≤ R' := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hR' : ∀ l y, R' < ‖y‖ → f l y = 0 := fun l y hy => by
    by_contra h
    have := hR l (subset_tsupport _ h)
    rw [mem_closedBall, dist_zero_right] at this
    have hl : R l ≤ R' := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |R l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l))
    linarith
  refine ⟨contDiff_coordCauchyTransform j (hf j) (hc j), ?_,
    partialDbar_coordCauchyTransform_of_closed hf1 hc hclosed j⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin n → ℂ) R') fun z hz => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  exact coordCauchyTransform_eq_zero_of_closed hn hf1 hc hclosed hR0 hR' j hz

end ClassicalAnalysis.SeveralComplex
