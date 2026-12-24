/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PlanarVekua

/-!
# Laurent polynomials on the open quadrant and explicit planar derivatives

A `QuadrantLaurent` is a list of integer triples `(c, i, j)`, read as the finite sum
`∑ c t₁^i t₂^j` with `i, j ∈ ℤ` (`QuadrantLaurent.eval`), a smooth function on the plane off the
axes, `quadrant = {t : t₁ ≠ 0, t₂ ≠ 0}`. The operators of
`Calculus/InverseCoordinateDerivative.lean` and `Calculus/PlanarVekua.lean` act on such sums by
list operations: on `quadrant`,

* `coordDeriv j` is `QuadrantLaurent.diff j` (`QuadrantLaurent.coordDeriv_eqOn`),
* `invCoordDeriv j = t_j⁻¹ ∂_j` is `QuadrantLaurent.invDiff j` (`invCoordDeriv_eqOn`),
* `derivInvCoord j = ∂_j t_j⁻¹` is `QuadrantLaurent.diffInv j` (`derivInvCoord_eqOn`),
* `planarLaplacian` is `QuadrantLaurent.laplacian` (`planarLaplacian_eqOn`),

and so are their iterates (`invCoordDeriv_iterate_eqOn`, …), for every function agreeing with the
sum on `quadrant` (the operators are local, `coordDeriv_congr`). The lists are computable and
kept with like terms collected (`QuadrantLaurent.normalize`, `eval_normalize`), so an iterated
derivative of an explicit sum is evaluated by computing a list (`eval_eq_of_normalize_eq`, e.g.
with `decide +kernel`).

For the real and imaginary parts of `z (t₁ − i t₂)ⁿ`, a pair of lists `(R, J)` stands for
`R + iJ`; multiplication by `t₁ − i t₂` is `QuadrantLaurent.mulConj`, and
`QuadrantLaurent.re_mul_conj_pow`, `QuadrantLaurent.im_mul_conj_pow` read off
`Re`, `Im` of `z · conj(t₁ + i t₂)ⁿ` (`planeToC`) from `mulConj^[n] (R, J)`.
-/

@[expose] public section

noncomputable section

open Set Complex

namespace ClassicalAnalysis

/-- A Laurent polynomial in `(t₁, t₂)`: the list of its monomials `(c, i, j) ↦ c t₁^i t₂^j`. -/
abbrev QuadrantLaurent := List (ℤ × ℤ × ℤ)

namespace QuadrantLaurent

/-- The plane off the coordinate axes. -/
def quadrant : Set (Fin 2 → ℝ) := {t | t 0 ≠ 0 ∧ t 1 ≠ 0}

private theorem isOpen_quadrant : IsOpen quadrant :=
  (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
    (isOpen_ne_fun (continuous_apply 1) continuous_const)

/-- The monomial `c t₁^i t₂^j` of `m = (c, i, j)`. -/
def mono (m : ℤ × ℤ × ℤ) (t : Fin 2 → ℝ) : ℝ := (m.1 : ℝ) * t 0 ^ m.2.1 * t 1 ^ m.2.2

/-- The sum of the monomials of `L`. -/
def eval (L : QuadrantLaurent) (t : Fin 2 → ℝ) : ℝ := (L.map fun m => mono m t).sum

variable {t : Fin 2 → ℝ}

@[simp]
theorem eval_nil : eval [] t = 0 := rfl

@[simp]
theorem eval_cons (m : ℤ × ℤ × ℤ) (L : QuadrantLaurent) :
    eval (m :: L) t = mono m t + eval L t := by
  simp [eval]

@[simp]
theorem eval_append (L L' : QuadrantLaurent) : eval (L ++ L') t = eval L t + eval L' t := by
  simp [eval]

/-! ### Collecting like terms -/

/-- Adds the monomial `m` to `L`, merging it with a monomial of the same exponents. -/
def addMono (m : ℤ × ℤ × ℤ) : QuadrantLaurent → QuadrantLaurent
  | [] => if m.1 = 0 then [] else [m]
  | n :: L =>
    if n.2 = m.2 then (if n.1 + m.1 = 0 then L else (n.1 + m.1, n.2) :: L)
    else n :: addMono m L

/-- `L` with like terms collected and zero terms dropped. -/
def normalize : QuadrantLaurent → QuadrantLaurent
  | [] => []
  | m :: L => addMono m (normalize L)

private theorem eval_addMono (m : ℤ × ℤ × ℤ) (L : QuadrantLaurent) :
    eval (addMono m L) t = mono m t + eval L t := by
  induction L with
  | nil => by_cases hm : m.1 = 0 <;> simp [addMono, hm, mono]
  | cons n L ih =>
    obtain ⟨a, e⟩ := n
    obtain ⟨b, e'⟩ := m
    by_cases hn : e = e'
    · subst hn
      have h : mono (a + b, e) t = mono (a, e) t + mono (b, e) t := by
        simp only [mono]; push_cast; ring
      by_cases hs : a + b = 0
      · have h' : mono (a, e) t + mono (b, e) t = 0 := by rw [← h, hs]; simp [mono]
        simp only [addMono, hs, ↓reduceIte, eval_cons]; linarith
      · simp only [addMono, hs, ↓reduceIte, eval_cons, h]; ring
    · simp only [addMono, hn, ↓reduceIte, eval_cons, ih]; ring

@[simp]
theorem eval_normalize (L : QuadrantLaurent) : eval (normalize L) t = eval L t := by
  induction L with
  | nil => rfl
  | cons m L ih => simp [normalize, eval_addMono, ih]

/-- Evaluation through a computed normal form. -/
theorem eval_eq_of_normalize_eq {L R : QuadrantLaurent} (h : normalize L = R) :
    eval L t = eval R t := by
  rw [← eval_normalize L, h]

/-- `∂ⱼ` of a monomial. -/
def diffMono (j : Fin 2) (m : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if j = 0 then (m.1 * m.2.1, m.2.1 - 1, m.2.2) else (m.1 * m.2.2, m.2.1, m.2.2 - 1)

/-- `∂ⱼ` on Laurent polynomials. -/
def diff (j : Fin 2) (L : QuadrantLaurent) : QuadrantLaurent :=
  normalize (L.map (diffMono j))

/-- Division by `tⱼ`. -/
def divCoord (j : Fin 2) (L : QuadrantLaurent) : QuadrantLaurent :=
  L.map fun m => if j = 0 then (m.1, m.2.1 - 1, m.2.2) else (m.1, m.2.1, m.2.2 - 1)

/-- `tⱼ⁻¹ ∂ⱼ` on Laurent polynomials. -/
def invDiff (j : Fin 2) (L : QuadrantLaurent) : QuadrantLaurent := divCoord j (diff j L)

/-- `∂ⱼ tⱼ⁻¹` on Laurent polynomials. -/
def diffInv (j : Fin 2) (L : QuadrantLaurent) : QuadrantLaurent := diff j (divCoord j L)

/-- `∂²₁ + ∂²₂` on Laurent polynomials. -/
def laplacian (L : QuadrantLaurent) : QuadrantLaurent :=
  normalize (diff 0 (diff 0 L) ++ diff 1 (diff 1 L))

private theorem eval_diff_cons (j : Fin 2) (m : ℤ × ℤ × ℤ) (L : QuadrantLaurent) :
    eval (diff j (m :: L)) t = mono (diffMono j m) t + eval (diff j L) t := by
  simp [diff]

private theorem hasFDerivAt_mono (m : ℤ × ℤ × ℤ) (ht : t ∈ quadrant) :
    ∃ f' : (Fin 2 → ℝ) →L[ℝ] ℝ, HasFDerivAt (mono m) f' t ∧
      ∀ j, f' (Pi.single j 1) = mono (diffMono j m) t := by
  have ha := ((hasDerivAt_zpow m.2.1 (t 0) (Or.inl ht.1)).comp_hasFDerivAt t
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt).const_mul
    (m.1 : ℝ)
  have hb := (hasDerivAt_zpow m.2.2 (t 1) (Or.inl ht.2)).comp_hasFDerivAt t
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  refine ⟨_, ha.mul hb, fun j => ?_⟩
  fin_cases j <;> simp [diffMono, mono] <;> ring

private theorem hasFDerivAt_eval (L : QuadrantLaurent) (ht : t ∈ quadrant) :
    ∃ f' : (Fin 2 → ℝ) →L[ℝ] ℝ, HasFDerivAt (eval L) f' t ∧
      ∀ j, f' (Pi.single j 1) = eval (diff j L) t := by
  induction L with
  | nil => exact ⟨0, hasFDerivAt_const (0 : ℝ) t, fun j => by simp [diff, normalize]⟩
  | cons m L ih =>
    obtain ⟨f', hf, hv⟩ := ih
    obtain ⟨g', hg, hw⟩ := hasFDerivAt_mono m ht
    have he : eval (m :: L) = fun s => mono m s + eval L s := funext fun s => eval_cons m L
    refine ⟨_, by rw [he]; exact hg.add hf, fun j => ?_⟩
    rw [eval_diff_cons, ← hv, ← hw]
    rfl

private theorem coordDeriv_eval (j : Fin 2) (L : QuadrantLaurent) (ht : t ∈ quadrant) :
    coordDeriv j (eval L) t = eval (diff j L) t := by
  obtain ⟨f', hf, hv⟩ := hasFDerivAt_eval L ht
  simp [coordDeriv, hf.fderiv, hv]

private theorem eval_divCoord (j : Fin 2) (L : QuadrantLaurent) (ht : t ∈ quadrant) :
    eval (divCoord j L) t = (t j)⁻¹ * eval L t := by
  induction L with
  | nil => simp [divCoord]
  | cons m L ih =>
    simp only [divCoord, List.map_cons, eval_cons] at ih ⊢
    rw [ih, mul_add]
    congr 1
    fin_cases j
    · simp [mono, zpow_sub_one₀ ht.1]; ring
    · simp [mono, zpow_sub_one₀ ht.2]; ring

variable {f : (Fin 2 → ℝ) → ℝ} {L : QuadrantLaurent}

private theorem coordDeriv_eqOn (j : Fin 2) (h : EqOn f (eval L) quadrant) :
    EqOn (coordDeriv j f) (eval (diff j L)) quadrant := fun _ ht =>
  (coordDeriv_congr isOpen_quadrant j h ht).trans (coordDeriv_eval j L ht)

private theorem invCoordDeriv_eqOn (j : Fin 2) (h : EqOn f (eval L) quadrant) :
    EqOn (invCoordDeriv j f) (eval (invDiff j L)) quadrant := fun _ ht => by
  simp only [invCoordDeriv, invDiff, eval_divCoord j _ ht, coordDeriv_eqOn j h ht]

private theorem derivInvCoord_eqOn (j : Fin 2) (h : EqOn f (eval L) quadrant) :
    EqOn (derivInvCoord j f) (eval (diffInv j L)) quadrant :=
  coordDeriv_eqOn j fun _ ht => by
    simp only [eval_divCoord j _ ht, h ht, div_eq_inv_mul]

private theorem planarLaplacian_eqOn (h : EqOn f (eval L) quadrant) :
    EqOn (planarLaplacian f) (eval (laplacian L)) quadrant := fun _ ht => by
  simp only [planarLaplacian, laplacian, eval_normalize, eval_append,
    coordDeriv_eqOn 0 (coordDeriv_eqOn 0 h) ht, coordDeriv_eqOn 1 (coordDeriv_eqOn 1 h) ht]

/-- An operator mirrored on Laurent polynomials is mirrored by its iterates. -/
theorem iterate_eqOn {op : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ}
    {opL : QuadrantLaurent → QuadrantLaurent}
    (hop : ∀ {f L}, EqOn f (eval L) quadrant → EqOn (op f) (eval (opL L)) quadrant) (n : ℕ)
    (h : EqOn f (eval L) quadrant) : EqOn (op^[n] f) (eval (opL^[n] L)) quadrant := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hop ih

theorem invCoordDeriv_iterate_eqOn (j : Fin 2) (n : ℕ) (h : EqOn f (eval L) quadrant) :
    EqOn ((invCoordDeriv j)^[n] f) (eval ((invDiff j)^[n] L)) quadrant :=
  iterate_eqOn (invCoordDeriv_eqOn j) n h

theorem derivInvCoord_iterate_eqOn (j : Fin 2) (n : ℕ) (h : EqOn f (eval L) quadrant) :
    EqOn ((derivInvCoord j)^[n] f) (eval ((diffInv j)^[n] L)) quadrant :=
  iterate_eqOn (derivInvCoord_eqOn j) n h

theorem planarLaplacian_iterate_eqOn (n : ℕ) (h : EqOn f (eval L) quadrant) :
    EqOn (planarLaplacian^[n] f) (eval (laplacian^[n] L)) quadrant :=
  iterate_eqOn planarLaplacian_eqOn n h

/-! ### Complex Laurent polynomials and powers of `t₁ − i t₂` -/

/-- Multiplication by `t₁`. -/
def mulFst (L : QuadrantLaurent) : QuadrantLaurent := L.map fun m => (m.1, m.2.1 + 1, m.2.2)

/-- Multiplication by `t₂`. -/
def mulSnd (L : QuadrantLaurent) : QuadrantLaurent := L.map fun m => (m.1, m.2.1, m.2.2 + 1)

/-- Negation. -/
def neg (L : QuadrantLaurent) : QuadrantLaurent := L.map fun m => (-m.1, m.2)

/-- `(R + iJ)(t₁ − i t₂) = (t₁R + t₂J) + i(t₁J − t₂R)`. -/
def mulConj (P : QuadrantLaurent × QuadrantLaurent) : QuadrantLaurent × QuadrantLaurent :=
  (normalize (mulFst P.1 ++ mulSnd P.2), normalize (mulFst P.2 ++ neg (mulSnd P.1)))

private theorem eval_mulFst (L : QuadrantLaurent) (ht : t ∈ quadrant) :
    eval (mulFst L) t = t 0 * eval L t := by
  induction L with
  | nil => simp [mulFst]
  | cons m L ih =>
    simp only [mulFst, List.map_cons, eval_cons] at ih ⊢
    rw [ih]; simp [mono, zpow_add_one₀ ht.1]; ring

private theorem eval_mulSnd (L : QuadrantLaurent) (ht : t ∈ quadrant) :
    eval (mulSnd L) t = t 1 * eval L t := by
  induction L with
  | nil => simp [mulSnd]
  | cons m L ih =>
    simp only [mulSnd, List.map_cons, eval_cons] at ih ⊢
    rw [ih]; simp [mono, zpow_add_one₀ ht.2]; ring

theorem eval_neg (L : QuadrantLaurent) : eval (neg L) t = -eval L t := by
  induction L with
  | nil => simp [neg]
  | cons m L ih =>
    simp only [neg, List.map_cons, eval_cons] at ih ⊢
    rw [ih]; simp [mono]; ring

private theorem mul_conj_pow_eval (z : ℂ) (P : QuadrantLaurent × QuadrantLaurent)
    (ht : t ∈ quadrant) (hre : z.re = eval P.1 t) (him : z.im = eval P.2 t) (n : ℕ) :
    (z * starRingEnd ℂ (planeToC t) ^ n).re = eval (mulConj^[n] P).1 t ∧
      (z * starRingEnd ℂ (planeToC t) ^ n).im = eval (mulConj^[n] P).2 t := by
  induction n with
  | zero => simpa using ⟨hre, him⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    simp only [mulConj, eval_normalize, eval_append, eval_mulFst _ ht, eval_mulSnd _ ht, eval_neg,
      ← ih.1, ← ih.2, mul_re, mul_im, planeToC, map_add, map_mul, conj_ofReal, conj_I, add_re,
      add_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
    constructor <;> ring

/-- `Re (z · conj(t₁ + i t₂)ⁿ)` from `Re z`, `Im z` as Laurent polynomials. -/
theorem re_mul_conj_pow (z : ℂ) (P : QuadrantLaurent × QuadrantLaurent) (ht : t ∈ quadrant)
    (hre : z.re = eval P.1 t) (him : z.im = eval P.2 t) (n : ℕ) :
    (z * starRingEnd ℂ (planeToC t) ^ n).re = eval (mulConj^[n] P).1 t :=
  (mul_conj_pow_eval z P ht hre him n).1

/-- `Im (z · conj(t₁ + i t₂)ⁿ)` from `Re z`, `Im z` as Laurent polynomials. -/
theorem im_mul_conj_pow (z : ℂ) (P : QuadrantLaurent × QuadrantLaurent) (ht : t ∈ quadrant)
    (hre : z.re = eval P.1 t) (him : z.im = eval P.2 t) (n : ℕ) :
    (z * starRingEnd ℂ (planeToC t) ^ n).im = eval (mulConj^[n] P).2 t :=
  (mul_conj_pow_eval z P ht hre him n).2

end QuadrantLaurent

end ClassicalAnalysis
