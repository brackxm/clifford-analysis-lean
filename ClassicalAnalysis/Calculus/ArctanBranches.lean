/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Two branches of the complex arctangent

The principal branch `arctanBranch z = (1/2i)(log(1 + iz) − log(1 − iz))`, holomorphic and
intrinsic (`arctan z̄ = conj (arctan z)`) on `ℂ ∖ ±i[1, ∞)` (`arctanDomain`), and the branch
`arctanBranch' z = π/2 − arctan(1/z)`, holomorphic and intrinsic on `ℂ ∖ i[−1, 1]`
(`arctanDomain'`); both have derivative `1/(1 + z²)`. The two domains are connected and cover
`ℂ ∖ {i, −i}`, and on each of the half planes `Re z > 0`, `Re z < 0` the branches differ by a
constant, the two constants being different (`arctanBranch_one_ne_zero`): `1/(1 + z²)` has the
real period `π` about `i`, so no primitive of it on `ℂ ∖ {±i}` is real on `ℝ`. This is the
counterexample of `CliffordAnalysis/GeneralizedPower/FueterSceInverseGlobal.lean`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Set

namespace ClassicalAnalysis

/-- `ℂ ∖ ±i[1, ∞)`, where the principal branch `arctanBranch` is holomorphic. -/
def arctanDomain : Set ℂ := {z | ¬(z.re = 0 ∧ 1 ≤ |z.im|)}
/-- `ℂ ∖ i[−1, 1]`, where the branch `arctanBranch'` is holomorphic. -/
def arctanDomain' : Set ℂ := {z | ¬(z.re = 0 ∧ |z.im| ≤ 1)}

/-- The principal branch `arctan z = (1/2i)(log(1 + iz) − log(1 − iz))`. -/
def arctanBranch (z : ℂ) : ℂ := -I / 2 * (log (1 + I * z) - log (1 - I * z))
/-- The branch `π/2 − arctan(1/z)` of the arctangent, holomorphic off the segment `[−i, i]`;
it is `arctan` on the right half plane and `arctan + π` on the left one. -/
def arctanBranch' (z : ℂ) : ℂ := ((Real.pi / 2 : ℝ) : ℂ) - arctanBranch z⁻¹

/-- On `ℂ ∖ ±i[1, ∞)`, `1 ± iz` lie in the slit plane. -/
theorem slitPlane_of_mem_arctanDomain {z : ℂ} (hz : z ∈ arctanDomain) :
    1 + I * z ∈ slitPlane ∧ 1 - I * z ∈ slitPlane := by
  simp only [arctanDomain, mem_ofPred_eq, not_and, not_le] at hz
  rw [mem_slitPlane_iff, mem_slitPlane_iff]
  simp only [add_re, one_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, add_im, one_im,
    mul_im, zero_add, sub_re, sub_im]
  by_cases h : z.re = 0
  · have := abs_lt.1 (hz h)
    constructor <;> left <;> linarith [this.1, this.2]
  · constructor <;> right <;> simpa using h

/-- `1 + z² = (1 + iz)(1 − iz)`. -/
theorem one_add_sq_eq (z : ℂ) : 1 + z ^ 2 = (1 + I * z) * (1 - I * z) := by
  ring_nf; rw [I_sq]; ring

/-- `arctan′ = 1/(1 + z²)` on `ℂ ∖ ±i[1, ∞)`. -/
theorem hasDerivAt_arctanBranch {z : ℂ} (hz : z ∈ arctanDomain) :
    HasDerivAt arctanBranch (1 / (1 + z ^ 2)) z := by
  obtain ⟨h1, h2⟩ := slitPlane_of_mem_arctanDomain hz
  have d1 : HasDerivAt (fun w => 1 + I * w) I z := by
    simpa using ((hasDerivAt_id z).const_mul I).const_add 1
  have d2 : HasDerivAt (fun w => 1 - I * w) (-I) z := by
    simpa using ((hasDerivAt_id z).const_mul I).const_sub 1
  have h := ((d1.clog h1).sub (d2.clog h2)).const_mul (-I / 2)
  have n1 : 1 + I * z ≠ 0 := slitPlane_ne_zero h1
  have n2 : 1 - I * z ≠ 0 := slitPlane_ne_zero h2
  show HasDerivAt (fun w => -I / 2 * (log (1 + I * w) - log (1 - I * w))) _ z
  convert h using 1
  rw [one_add_sq_eq]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The principal branch is intrinsic: `arctan z̄ = conj (arctan z)`. -/
theorem arctanBranch_conj {z : ℂ} (hz : z ∈ arctanDomain) :
    arctanBranch (conj z) = conj (arctanBranch z) := by
  obtain ⟨h1, h2⟩ := slitPlane_of_mem_arctanDomain hz
  have e1 : 1 + I * conj z = conj (1 - I * z) := by simp [map_sub, map_mul]
  have e2 : 1 - I * conj z = conj (1 + I * z) := by simp [map_add, map_mul]; ring
  rw [arctanBranch, arctanBranch, e1, e2, log_conj _ (slitPlane_arg_ne_pi h2),
    log_conj _ (slitPlane_arg_ne_pi h1), map_mul, map_sub, map_div₀, map_neg, conj_I, map_ofNat]
  ring

/-- `z ∈ ℂ ∖ i[−1, 1]` is nonzero with `1/z ∈ ℂ ∖ ±i[1, ∞)`. -/
theorem inv_mem_arctanDomain {z : ℂ} (hz : z ∈ arctanDomain') :
    z ≠ 0 ∧ z⁻¹ ∈ arctanDomain := by
  simp only [arctanDomain', arctanDomain, mem_ofPred_eq, not_and, not_le] at hz ⊢
  have hz0 : z ≠ 0 := fun h => by
    have := hz (by simp [h]); simp [h] at this; linarith
  refine ⟨hz0, fun h => ?_⟩
  have hn : normSq z ≠ 0 := by simpa using hz0
  rw [inv_re, div_eq_zero_iff] at h
  have hre : z.re = 0 := h.resolve_right hn
  have him := hz hre
  have hpos : 0 < z.im * z.im := by nlinarith [abs_mul_abs_self z.im, abs_nonneg z.im]
  rw [inv_im, normSq_apply, hre, zero_mul, zero_add, abs_div, abs_neg, abs_of_pos hpos,
    div_lt_one hpos]
  nlinarith [abs_mul_abs_self z.im, abs_nonneg z.im]

/-- `(π/2 − arctan(1/z))′ = 1/(1 + z²)` on `ℂ ∖ i[−1, 1]`. -/
theorem hasDerivAt_arctanBranch' {z : ℂ} (hz : z ∈ arctanDomain') :
    HasDerivAt arctanBranch' (1 / (1 + z ^ 2)) z := by
  obtain ⟨hz0, hzi⟩ := inv_mem_arctanDomain hz
  have h := ((hasDerivAt_arctanBranch hzi).comp z (hasDerivAt_inv hz0)).const_sub
    ((Real.pi / 2 : ℝ) : ℂ)
  have h' : HasDerivAt arctanBranch' (-(1 / (1 + z⁻¹ ^ 2) * -(z ^ 2)⁻¹)) z := h
  convert h' using 1
  have hi : 1 + z⁻¹ ^ 2 ≠ 0 := by
    obtain ⟨h1, h2⟩ := slitPlane_of_mem_arctanDomain hzi
    rw [one_add_sq_eq]; exact mul_ne_zero (slitPlane_ne_zero h1) (slitPlane_ne_zero h2)
  have hs : 1 + z ^ 2 ≠ 0 := by
    have e : 1 + z ^ 2 = z ^ 2 * (1 + z⁻¹ ^ 2) := by field_simp; ring
    rw [e]; exact mul_ne_zero (pow_ne_zero _ hz0) hi
  rw [mul_neg, neg_neg, one_div, one_div, ← mul_inv]
  congr 1
  field_simp
  ring

/-- The branch `π/2 − arctan(1/z)` is intrinsic. -/
theorem arctanBranch'_conj {z : ℂ} (hz : z ∈ arctanDomain') :
    arctanBranch' (conj z) = conj (arctanBranch' z) := by
  obtain ⟨-, hzi⟩ := inv_mem_arctanDomain hz
  simp only [arctanBranch', map_inv₀, ← arctanBranch_conj hzi, map_sub]
  simp [Complex.conj_ofReal, map_ofNat]

/-- The principal branch is holomorphic on `ℂ ∖ ±i[1, ∞)`. -/
theorem differentiableOn_arctanBranch : DifferentiableOn ℂ arctanBranch arctanDomain :=
  fun _ hz => (hasDerivAt_arctanBranch hz).differentiableAt.differentiableWithinAt

/-- The branch `π/2 − arctan(1/z)` is holomorphic on `ℂ ∖ i[−1, 1]`. -/
theorem differentiableOn_arctanBranch' : DifferentiableOn ℂ arctanBranch' arctanDomain' :=
  fun _ hz => (hasDerivAt_arctanBranch' hz).differentiableAt.differentiableWithinAt

/-- `ℂ ∖ ±i[1, ∞)` is open. -/
theorem isOpen_arctanDomain : IsOpen arctanDomain :=
  ((isClosed_eq continuous_re continuous_const).inter
    (isClosed_le continuous_const (continuous_abs.comp continuous_im))).isOpen_compl

/-- `ℂ ∖ i[−1, 1]` is open. -/
theorem isOpen_arctanDomain' : IsOpen arctanDomain' :=
  ((isClosed_eq continuous_re continuous_const).inter
    (isClosed_le (continuous_abs.comp continuous_im) continuous_const)).isOpen_compl

/-- `ℂ ∖ ±i[1, ∞)` is symmetric under conjugation. -/
theorem conj_mem_arctanDomain {z : ℂ} (hz : z ∈ arctanDomain) : conj z ∈ arctanDomain := by
  simpa [arctanDomain] using hz

/-- `ℂ ∖ i[−1, 1]` is symmetric under conjugation. -/
theorem conj_mem_arctanDomain' {z : ℂ} (hz : z ∈ arctanDomain') : conj z ∈ arctanDomain' := by
  simpa [arctanDomain'] using hz

/-- Off the imaginary axis both branches are holomorphic. -/
theorem mem_arctanDomain_of_re_ne {z : ℂ} (h : z.re ≠ 0) : z ∈ arctanDomain ∧ z ∈ arctanDomain' :=
  ⟨fun h' => h h'.1, fun h' => h h'.1⟩

/-- `ℂ ∖ ±i[1, ∞)` is connected: two half planes and a strip. -/
theorem isPreconnected_arctanDomain : IsPreconnected arctanDomain := by
  have e : arctanDomain = ({z : ℂ | 0 < z.re} ∪ ({z : ℂ | z.im < 1} ∩ {z : ℂ | -1 < z.im})) ∪
      {z : ℂ | z.re < 0} := by
    ext z
    simp only [arctanDomain, mem_ofPred_eq, mem_union, mem_inter_iff, not_and, not_le]
    constructor
    · intro h
      rcases lt_trichotomy z.re 0 with h0 | h0 | h0
      · exact Or.inr h0
      · exact Or.inl (Or.inr (abs_lt.1 (h h0)).symm)
      · exact Or.inl (Or.inl h0)
    · rintro ((h | ⟨h1, h2⟩) | h) h0
      · linarith
      · exact abs_lt.2 ⟨h2, h1⟩
      · linarith
  rw [e]
  refine IsPreconnected.union (-1 : ℂ) (Or.inr ⟨by simp, by simp⟩) (by simp)
    (IsPreconnected.union (1 : ℂ) (by simp) ⟨by simp, by simp⟩
      (convex_halfSpace_re_gt 0).isPreconnected
      ((convex_halfSpace_im_lt 1).inter (convex_halfSpace_im_gt (-1))).isPreconnected)
    (convex_halfSpace_re_lt 0).isPreconnected

/-- `ℂ ∖ i[−1, 1]` is connected: four half planes. -/
theorem isPreconnected_arctanDomain' : IsPreconnected arctanDomain' := by
  have e : arctanDomain' = (({z : ℂ | 0 < z.re} ∪ {z : ℂ | 1 < z.im}) ∪ {z : ℂ | z.im < -1}) ∪
      {z : ℂ | z.re < 0} := by
    ext z
    simp only [arctanDomain', mem_ofPred_eq, mem_union, not_and, not_le]
    constructor
    · intro h
      rcases lt_trichotomy z.re 0 with h0 | h0 | h0
      · exact Or.inr h0
      · rcases lt_abs.1 (h h0) with h1 | h1
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr (by linarith))
      · exact Or.inl (Or.inl (Or.inl h0))
    · rintro (((h | h) | h) | h) h0
      · linarith
      · exact lt_abs.2 (Or.inl h)
      · exact lt_abs.2 (Or.inr (by linarith))
      · linarith
  rw [e]
  refine IsPreconnected.union ((-1 : ℂ) + 2 * I) (Or.inl (Or.inr (by simp))) (by simp)
    (IsPreconnected.union ((1 : ℂ) - 2 * I) (Or.inl (by simp)) (by simp)
      (IsPreconnected.union ((1 : ℂ) + 2 * I) (by simp) (by simp)
        (convex_halfSpace_re_gt 0).isPreconnected (convex_halfSpace_im_gt 1).isPreconnected)
      (convex_halfSpace_im_lt (-1)).isPreconnected)
    (convex_halfSpace_re_lt 0).isPreconnected

/-- The two domains cover `ℂ ∖ {i, −i}`. -/
theorem arctanDomain_union : arctanDomain ∪ arctanDomain' = {z : ℂ | z ≠ I ∧ z ≠ -I} := by
  ext z
  simp only [arctanDomain, arctanDomain', mem_union, mem_ofPred_eq, ne_eq, Complex.ext_iff,
    I_re, I_im, neg_re, neg_im, neg_zero]
  constructor
  · rintro (h | h) <;> refine ⟨fun ⟨h1, h2⟩ => h ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => h ⟨h1, ?_⟩⟩ <;>
      simp [h2]
  · rintro ⟨h1, h2⟩
    by_contra hc
    push Not at hc
    obtain ⟨⟨hr, ha⟩, -, hb⟩ := hc
    have : |z.im| = 1 := le_antisymm hb ha
    rcases abs_eq (zero_le_one) |>.1 this with h | h
    · exact h1 ⟨hr, h⟩
    · exact h2 ⟨hr, by linarith⟩

/-- The two branches differ by a constant on every convex open set where both are holomorphic. -/
theorem arctanBranch_sub_const {s : Set ℂ} (hs : IsOpen s) (hsc : Convex ℝ s)
    (hsub : s ⊆ arctanDomain ∩ arctanDomain') {z₀ z : ℂ} (hz₀ : z₀ ∈ s) (hz : z ∈ s) :
    arctanBranch z - arctanBranch' z = arctanBranch z₀ - arctanBranch' z₀ := by
  refine hs.is_const_of_deriv_eq_zero hsc.isPreconnected
    (fun w hw => ((hasDerivAt_arctanBranch (hsub hw).1).differentiableAt.sub
      (hasDerivAt_arctanBranch' (hsub hw).2).differentiableAt).differentiableWithinAt)
    (fun w hw => ?_) hz hz₀
  rw [((hasDerivAt_arctanBranch (hsub hw).1).sub (hasDerivAt_arctanBranch' (hsub hw).2)).deriv]
  simp

/-- `arctan(−1) = −arctan 1`. -/
theorem arctanBranch_neg_one : arctanBranch (-1) = -arctanBranch 1 := by
  simp only [arctanBranch]; ring_nf

/-- `arctan 1 ≠ 0` (it is `arg(1 + i)`). -/
theorem arctanBranch_one_ne_zero : arctanBranch 1 ≠ 0 := by
  have h1 : (1 : ℂ) + I ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simp
  have e : (1 : ℂ) - I * 1 = conj (1 + I * 1) := by simp [sub_eq_add_neg]
  have hv : arctanBranch 1 = (arg (1 + I) : ℂ) := by
    rw [arctanBranch, e, log_conj _ (by simpa using slitPlane_arg_ne_pi h1), sub_conj, log_im]
    simp only [mul_one]
    ring_nf
    push_cast; ring_nf; rw [I_sq]; ring
  rw [hv, ofReal_ne_zero, Ne, arg_eq_zero_iff]
  simp

end ClassicalAnalysis
