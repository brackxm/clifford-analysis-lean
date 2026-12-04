/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Reflections of a quadratic module and products of reflections

For a quadratic form `Q` on a vector space `M` over a field `K` with `2` invertible, the
reflection in the hyperplane orthogonal to a vector `v` is `s_v(w) = w − (polar Q v w / Q v) v`
[DSS92, I.1.10.1, p. 70]. This file proves:

* `quadReflection_apply`, `quadReflection_self`, `quadReflection_of_polar_eq_zero`: the formula,
  `s_v(v) = −v` for `Q v ≠ 0`, and `s_v` fixes the vectors orthogonal to `v`;
* `quadReflection_isometry`, `quadReflection_quadReflection`: `s_v` preserves `Q` and is an
  involution;
* `quadReflectionProd`, `quadReflectionProd_reverse_mul`: the product of the reflections in a list
  of non-null vectors, inverted by the product along the reversed list;
* `exists_quadReflection_witt`: **Witt's reduction step**: if `Q x = Q y ≠ 0` then `y` is carried
  to `x` either by `s_{y − x}` (when `Q(y − x) ≠ 0`) or by `s_x s_{x + y}` (when `Q(x + y) ≠ 0`),
  one of the two holding since `Q(y − x) + Q(x + y) = 4 Q x`;
* `exists_quadReflectionProd_eq`: **every isometry is a product of reflections** (the
  Cartan–Dieudonné theorem with the bound `2n`): if `M` has a basis `b` indexed by `Fin n` of
  pairwise orthogonal non-null vectors, every linear `f` with `Q ∘ f = Q` is a product of at most
  `2n` reflections in non-null vectors [DSS92, I.1.10.1, p. 70];
* `reflection_orthogonal_singleton_apply`, `prod_reflections_filter`, `det_prod_reflections`: in a
  real inner product space, mathlib's reflection in `v^⊥` is `y − 2⟨v, y⟩/|v|² v`, zero vectors
  contribute identities to a product of such reflections, and a product of reflections in nonzero
  vectors has determinant `(−1)` to their number.

Source pin: [DSS92, I.1.10.1, p. 70].

## Deviations from the source

* The source invokes the Cartan–Dieudonné theorem without proof, as "a finite number of
  reflections". The proof here reduces the basis vectors one at a time by Witt's step, each step
  costing at most two reflections, and gives the bound `2n`; the sharp bound `n` is proved in
  `Algebra/CartanDieudonneSharp.lean`.
* Nondegeneracy enters through the hypothesis of an orthogonal basis of non-null vectors (true
  for `ℝ^{p,q}`), not as a separate hypothesis on `Q`.

See the reference key in `references.md`.
-/

@[expose] public section

open QuadraticMap

namespace ClassicalAnalysis

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **The reflection in the hyperplane orthogonal to `v`**: `w ↦ w − (polar Q v w / Q v) v`
[DSS92, I.1.10.1, p. 70]. -/
def quadReflection (Q : QuadraticForm K M) (v : M) : M →ₗ[K] M where
  toFun w := w - ((Q v)⁻¹ * polar Q v w) • v
  map_add' w w' := by
    rw [polar_add_right, mul_add, add_smul]
    abel
  map_smul' a w := by
    rw [polar_smul_right, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul,
      mul_left_comm]

variable {Q : QuadraticForm K M}

theorem quadReflection_apply (v w : M) :
    quadReflection Q v w = w - ((Q v)⁻¹ * polar Q v w) • v := rfl

theorem quadReflection_of_polar_eq_zero {v w : M} (h : polar Q v w = 0) :
    quadReflection Q v w = w := by
  rw [quadReflection_apply, h, mul_zero, zero_smul, sub_zero]

theorem quadReflection_self {v : M} (hv : Q v ≠ 0) : quadReflection Q v v = -v := by
  rw [quadReflection_apply, polar_self, nsmul_eq_mul, Nat.cast_ofNat, mul_left_comm,
    inv_mul_cancel₀ hv, mul_one, two_smul]
  abel

/-- `Q(w + c v) = Q w + c polar Q v w + c² Q v`. -/
theorem quadraticForm_add_smul (v w : M) (c : K) :
    Q (w + c • v) = Q w + c * polar Q v w + c * c * Q v := by
  have : Q (w + c • v) = Q w + Q (c • v) + polar Q w (c • v) := by
    rw [polar]; ring
  rw [this, QuadraticMap.map_smul, polar_smul_right, polar_comm, smul_eq_mul, smul_eq_mul]
  ring

/-- **Reflections are isometries**. -/
theorem quadReflection_isometry {v : M} (hv : Q v ≠ 0) (w : M) :
    Q (quadReflection Q v w) = Q w := by
  rw [quadReflection_apply, sub_eq_add_neg, ← neg_smul, quadraticForm_add_smul]
  field_simp
  ring

/-- **Reflections are involutions**. -/
theorem quadReflection_quadReflection {v : M} (hv : Q v ≠ 0) (w : M) :
    quadReflection Q v (quadReflection Q v w) = w := by
  have h2 : polar Q v v = 2 * Q v := by rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  rw [quadReflection_apply, quadReflection_apply, polar_sub_right, polar_smul_right, h2,
    smul_eq_mul, sub_sub, ← add_smul]
  have : (Q v)⁻¹ * polar Q v w + (Q v)⁻¹ * (polar Q v w - (Q v)⁻¹ * polar Q v w * (2 * Q v))
      = 0 := by
    field_simp
    ring
  rw [this, zero_smul, sub_zero]

/-- The product `s_{v₁} ⋯ s_{v_k}` of the reflections in a list of vectors. -/
def quadReflectionProd (Q : QuadraticForm K M) (l : List M) : Module.End K M :=
  (l.map (quadReflection Q)).prod

theorem quadReflectionProd_nil : quadReflectionProd Q [] = 1 := rfl

theorem quadReflectionProd_cons (v : M) (l : List M) :
    quadReflectionProd Q (v :: l) = quadReflection Q v * quadReflectionProd Q l := by
  simp [quadReflectionProd]

theorem quadReflectionProd_isometry {l : List M} (hl : ∀ v ∈ l, Q v ≠ 0) (w : M) :
    Q (quadReflectionProd Q l w) = Q w := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [quadReflectionProd_cons, mul_apply_eq_comp,
      quadReflection_isometry (hl v (by simp)), ih fun u hu => hl u (by simp [hu])]

/-- The product along the reversed list inverts the product of reflections. -/
theorem quadReflectionProd_reverse_mul {l : List M} (hl : ∀ v ∈ l, Q v ≠ 0) :
    quadReflectionProd Q l.reverse * quadReflectionProd Q l = 1 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hs : quadReflection Q v * quadReflection Q v = 1 :=
      LinearMap.ext fun w => quadReflection_quadReflection (hl v (by simp)) w
    rw [List.reverse_cons, quadReflectionProd, List.map_append, List.prod_append,
      ← quadReflectionProd, quadReflectionProd_cons]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, ← mul_assoc (quadReflection Q v), hs, one_mul,
      ih fun u hu => hl u (by simp [hu])]

/-- **Witt's reduction step**: if `Q x = Q y ≠ 0` then `y` is carried to `x` by one reflection
`s_{y − x}` or by two reflections `s_x s_{x + y}`. -/
theorem exists_quadReflection_witt [Invertible (2 : K)] {x y : M} (hx : Q x ≠ 0) (hxy : Q y = Q x) :
    (Q (y - x) ≠ 0 ∧ quadReflection Q (y - x) y = x) ∨
      (Q (x + y) ≠ 0 ∧ quadReflection Q x (quadReflection Q (x + y) y) = x) := by
  have hpol_sub : Q (y - x) = 2 * Q x - polar Q x y := by
    have := quadraticForm_add_smul (Q := Q) x y (-1)
    rw [neg_one_smul, ← sub_eq_add_neg] at this
    rw [this, polar_comm, hxy]
    ring
  have hpol_add : Q (x + y) = 2 * Q x + polar Q x y := by
    have := quadraticForm_add_smul (Q := Q) x y 1
    rw [one_smul, add_comm y] at this
    rw [this, polar_comm, hxy]
    ring
  have h2y : polar Q y y = 2 * Q x := by rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat, hxy]
  by_cases hs : Q (y - x) ≠ 0
  · left
    refine ⟨hs, ?_⟩
    have : polar Q (y - x) y = Q (y - x) := by
      rw [polar_sub_left, h2y, hpol_sub]
    rw [quadReflection_apply, this, inv_mul_cancel₀ hs, one_smul]
    abel
  · right
    push Not at hs
    have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
    have ha : Q (x + y) ≠ 0 := fun ha => hx <| by
      rw [hpol_sub] at hs
      rw [hpol_add] at ha
      have : (2 : K) * (2 * Q x) = 0 := by linear_combination hs + ha
      simpa [h2] using this
    refine ⟨ha, ?_⟩
    have : polar Q (x + y) y = Q (x + y) := by
      rw [polar_add_left, h2y, hpol_add]
      ring
    rw [quadReflection_apply (x + y), this, inv_mul_cancel₀ ha, one_smul,
      show y - (x + y) = -x by abel, map_neg, quadReflection_self hx, neg_neg]

/-- A linear map preserving `Q` preserves `polar Q`. -/
theorem polar_map_of_isometry {f : M →ₗ[K] M} (hf : ∀ v, Q (f v) = Q v) (v w : M) :
    polar Q (f v) (f w) = polar Q v w := by
  rw [polar, polar, ← map_add, hf, hf, hf]

/-- **Every isometry is a product of reflections in non-null vectors** (the Cartan–Dieudonné
theorem, with the bound `2n`) [DSS92, I.1.10.1, p. 70]: if `b` is a basis of `M` of
pairwise orthogonal vectors with `Q (b i) ≠ 0`, every linear `f` with `Q ∘ f = Q` is
`s_{v₁} ⋯ s_{v_k}` with `k ≤ 2n` and every `Q vᵢ ≠ 0`. -/
theorem exists_quadReflectionProd_eq [Invertible (2 : K)] {n : ℕ} (b : Module.Basis (Fin n) K M)
    (hb : ∀ i j, i ≠ j → polar Q (b i) (b j) = 0) (hbQ : ∀ i, Q (b i) ≠ 0)
    {f : M →ₗ[K] M} (hf : ∀ v, Q (f v) = Q v) :
    ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ l.length ≤ 2 * n ∧ f = quadReflectionProd Q l := by
  have key : ∀ k, k ≤ n → ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ l.length ≤ 2 * k ∧
      ∀ i : Fin n, i.val < k → (quadReflectionProd Q l * f) (b i) = b i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨[], by simp, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨l, hl, hlen, hfix⟩ := ih (Nat.le_of_succ_le hk)
      set g := quadReflectionProd Q l * f with hg
      have hgQ : ∀ v, Q (g v) = Q v := fun v => by
        rw [hg, mul_apply_eq_comp, quadReflectionProd_isometry hl, hf]
      set i₀ : Fin n := ⟨k, hk⟩
      set x := b i₀
      set y := g x
      have hx : Q x ≠ 0 := hbQ i₀
      have hyx : Q y = Q x := hgQ x
      -- the vectors `x`, `y` are orthogonal to the basis vectors already fixed
      have hxo : ∀ i : Fin n, i.val < k → polar Q x (b i) = 0 := fun i hi =>
        hb i₀ i (fun h => by rw [← h] at hi; exact lt_irrefl _ hi)
      have hyo : ∀ i : Fin n, i.val < k → polar Q y (b i) = 0 := fun i hi => by
        rw [← hfix i hi]
        exact (polar_map_of_isometry hgQ x (b i)).trans (hxo i hi)
      have hlt : ∀ i : Fin n, i.val < k + 1 → i.val < k ∨ i = i₀ := fun i hi =>
        (Nat.lt_succ_iff_lt_or_eq.1 hi).imp_right Fin.ext
      rcases exists_quadReflection_witt hx hyx with ⟨hs, hsy⟩ | ⟨ha, hay⟩
      · refine ⟨(y - x) :: l, List.forall_mem_cons.2 ⟨hs, hl⟩,
          by simp only [List.length_cons]; omega, fun i hi => ?_⟩
        rw [quadReflectionProd_cons, mul_assoc, mul_apply_eq_comp, ← hg]
        rcases hlt i hi with hi | rfl
        · rw [hfix i hi]
          exact quadReflection_of_polar_eq_zero (by rw [polar_sub_left, hyo i hi, hxo i hi,
            sub_zero])
        · exact hsy
      · refine ⟨x :: (x + y) :: l, List.forall_mem_cons.2 ⟨hx, List.forall_mem_cons.2 ⟨ha, hl⟩⟩,
          by simp only [List.length_cons]; omega, fun i hi => ?_⟩
        rw [quadReflectionProd_cons, quadReflectionProd_cons, mul_assoc, mul_assoc,
          mul_apply_eq_comp, mul_apply_eq_comp, ← hg]
        rcases hlt i hi with hi | rfl
        · have h1 : quadReflection Q (x + y) (b i) = b i := quadReflection_of_polar_eq_zero
            (by rw [polar_add_left, hyo i hi, hxo i hi, add_zero])
          rw [hfix i hi, h1, quadReflection_of_polar_eq_zero (hxo i hi)]
        · exact hay
  obtain ⟨l, hl, hlen, hfix⟩ := key n le_rfl
  have hid : quadReflectionProd Q l * f = 1 := b.ext fun i => hfix i i.2
  refine ⟨l.reverse, fun v hv => hl v (List.mem_reverse.1 hv), by simpa using hlen, ?_⟩
  calc f = (quadReflectionProd Q l.reverse * quadReflectionProd Q l) * f := by
        rw [quadReflectionProd_reverse_mul hl, one_mul]
    _ = quadReflectionProd Q l.reverse := by rw [mul_assoc, hid, mul_one]

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The reflection in `v^⊥`: `y − 2⟨v, y⟩/|v|² v`, in any real inner product space. -/
theorem reflection_orthogonal_singleton_apply (v y : F) :
    Submodule.reflection (ℝ ∙ v)ᗮ y = y - (2 * inner ℝ v y / ‖v‖ ^ 2) • v := by
  rw [Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_singleton_apply]
  simp only [LinearIsometryEquiv.coe_neg, RCLike.ofReal_real_eq_id, id, neg_sub]
  rw [two_smul, two_mul, add_div, add_smul]

/-- Zero vectors contribute identities. -/
theorem prod_reflections_filter [DecidableEq F] (l : List F) :
    (l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod =
      ((l.filter fun v => v ≠ 0).map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases hv : v = 0
    · have h1 : Submodule.reflection (ℝ ∙ v)ᗮ = 1 := by
        subst hv
        exact LinearIsometryEquiv.ext fun y => by rw [reflection_orthogonal_singleton_apply]; simp
      rw [List.map_cons, List.prod_cons, h1, one_mul, List.filter_cons_of_neg (by simpa using hv), ih]
    · simp [hv, ih]

variable [FiniteDimensional ℝ F]

/-- **The determinant of a product of reflections** in hyperplanes is `(−1)` to their number. -/
theorem det_prod_reflections (l : List F) (h0 : ∀ v ∈ l, v ≠ 0) :
    LinearMap.det ((l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod.toLinearEquiv :
      F →ₗ[ℝ] F) = (-1) ^ l.length := by
  induction l with
  | nil => exact LinearMap.det_id
  | cons v l ih =>
    have hv := h0 v (by simp)
    have hdet : LinearMap.det ((Submodule.reflection (ℝ ∙ v)ᗮ).toLinearEquiv : F →ₗ[ℝ] F) = -1 := by
      have := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ v)ᗮ
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at this
      exact this
    have hcomp : ((Submodule.reflection (ℝ ∙ v)ᗮ *
        (l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod).toLinearEquiv : F →ₗ[ℝ] F) =
        ((Submodule.reflection (ℝ ∙ v)ᗮ).toLinearEquiv : F →ₗ[ℝ] F) ∘ₗ
          ((l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod.toLinearEquiv : F →ₗ[ℝ] F) := rfl
    rw [List.map_cons, List.prod_cons, hcomp, LinearMap.det_comp, hdet,
      ih fun w hw => h0 w (by simp [hw]), List.length_cons, pow_succ]
    ring

end InnerProduct

end ClassicalAnalysis
