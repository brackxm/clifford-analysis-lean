/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.InnerOuter
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The outer product of a `p`-vector and a `q`-vector

[BDS82, 1.5, p. 4] in `Cl_{0,n}`. The outer product of a `1`-vector `u` and a `p`-vector `v⁽ᵖ⁾` is
the `(p + 1)`-vector `½(u v⁽ᵖ⁾ + (−1)ᵖ v⁽ᵖ⁾ u)`, and more generally the outer product of a
`p`-vector and a `q`-vector is a `(p + q)`-vector; the outer product is associative,
`v⁽ᵖ⁾ ∧ w⁽q⁾ = (−1)^{pq} w⁽q⁾ ∧ v⁽ᵖ⁾`, and the outer product of a number of `1`-vectors is zero if
and only if those `1`-vectors are linearly dependent.

Here the outer product is the bilinear map `cliffordOuter` with `e_A ∧ e_B = e_A e_B` for disjoint
`A`, `B` and `0` otherwise (`cliffordOuter_monomial`). On `p`- and `q`-vectors it is the
`(p + q)`-vector part of the Clifford product (`cliffordOuter_mem_euclideanGrade`,
`repr_cliffordOuter`); with a vector on the left it is `u ∧ a = ½(u a + â u)` of
`CliffordAnalysis.Euclidean.InnerOuter` (`cliffordOuter_ι`), so on a `p`-vector it is the formula
of [BDS82, 1.5, p. 4] (`cliffordOuter_ι_of_mem`), and on two vectors it is `½(vw − wv)` of
[BDS82, 1.4, p. 4] (`cliffordOuter_ι_ι`). It is associative (`cliffordOuter_assoc`), graded
commutative (`cliffordOuter_comm_of_mem`), with unit `1` (`cliffordOuter_one_left`,
`cliffordOuter_one_right`).

The outer product `v₁ ∧ ⋯ ∧ v_p` of a list of vectors is `vectorWedge`, a `p`-vector
(`vectorWedge_mem_euclideanGrade`); the source's recursive description
`(v₁ ∧ ⋯ ∧ v_p) ∧ (w₁ ∧ ⋯ ∧ w_q) = (v₁ ∧ ⋯ ∧ v_{p−1}) ∧ (v_p ∧ w₁ ∧ ⋯ ∧ w_q)` is
`vectorWedge_append_singleton`. The last claim of [BDS82, 1.5, p. 4] is `vectorWedge_eq_zero_iff`:
linear dependence kills the product because it factors through the exterior algebra
(`vectorWedgeAlternating`, `u ↦ u ∧ ·` squaring to zero), and an independent family survives
because the inner product with a vector `u` orthogonal to `v₂, …, v_p` but not to `v₁` strips off
`v₁` (`vectorInner_cliffordOuter_ι`, the Leibniz rule
`u · (v ∧ a) = ½ polar(u, v) a − v ∧ (u · a)`).

Erratum: the printed formula for the outer product of a `1`-vector and a `p`-vector reads
`u ∧ v⁽ᵖ⁾ = ½(u ∧ v⁽ᵖ⁾ + (−1)ᵖ v⁽ᵖ⁾ u)`, with `u ∧ v⁽ᵖ⁾` again on the right; it must be the
Clifford product `u v⁽ᵖ⁾`, as in the `2`-vector case printed just above it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped symmDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The outer product on monomials -/

/-- `e_A ∧ e_B`: the product `e_A e_B` when `A ∩ B = ∅`, and `0` otherwise. -/
def monomialOuter (s t : Finset (Fin n)) : EuclideanCliffordAlgebra n :=
  if Disjoint s t then euclideanCliffordMonomial n s * euclideanCliffordMonomial n t else 0

/-- **The outer product** of two Clifford numbers [BDS82, 1.5, p. 4], the bilinear extension of
`e_A ∧ e_B = e_A e_B` for `A ∩ B = ∅` and `e_A ∧ e_B = 0` otherwise. -/
def cliffordOuter :
    EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (euclideanCliffordBasis n).constr ℝ fun s =>
    (euclideanCliffordBasis n).constr ℝ fun t => monomialOuter s t

/-- `e_A ∧ e_B = e_A e_B` if `A ∩ B = ∅`, and `0` otherwise. -/
theorem cliffordOuter_monomial (s t : Finset (Fin n)) :
    cliffordOuter (euclideanCliffordMonomial n s) (euclideanCliffordMonomial n t) =
      monomialOuter s t := by
  simp only [cliffordOuter, ← euclideanCliffordBasis_eq_monomial, Module.Basis.constr_basis]

/-- For disjoint `A`, `B`: `e_A e_B = (−1)^{#A #B} e_B e_A`. -/
theorem euclideanCliffordMonomial_mul_comm_of_disjoint {s t : Finset (Fin n)}
    (h : Disjoint s t) :
    euclideanCliffordMonomial n s * euclideanCliffordMonomial n t =
      ((-1 : ℝ) ^ (s.card * t.card)) •
        (euclideanCliffordMonomial n t * euclideanCliffordMonomial n s) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
      have has : a ∉ s := fun h => lt_irrefl a (ha a h)
      rw [Finset.disjoint_insert_left] at h
      have hgen := involute_monomial_mul_gen_of_notMem (n := n) h.1
      rw [involute_euclideanCliffordMonomial, smul_mul_assoc] at hgen
      rw [euclideanCliffordMonomial_insert_of_lt ha has, mul_assoc, ih h.2, mul_smul_comm,
        ← mul_assoc, ← hgen, Finset.card_insert_of_notMem has, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_add]
      congr 2
      ring

/-- `(e_A e_B) ∧ e_C`. -/
theorem cliffordOuter_monomial_mul_left (s t u : Finset (Fin n)) :
    cliffordOuter (euclideanCliffordMonomial n s * euclideanCliffordMonomial n t)
        (euclideanCliffordMonomial n u) =
      if Disjoint (s ∆ t) u then
        euclideanCliffordMonomial n s * euclideanCliffordMonomial n t *
          euclideanCliffordMonomial n u else 0 := by
  rw [euclideanCliffordMonomial_mul s t, map_smul, LinearMap.smul_apply, cliffordOuter_monomial,
    monomialOuter]
  split_ifs <;> simp

/-- `e_A ∧ (e_B e_C)`. -/
theorem cliffordOuter_monomial_mul_right (s t u : Finset (Fin n)) :
    cliffordOuter (euclideanCliffordMonomial n s)
        (euclideanCliffordMonomial n t * euclideanCliffordMonomial n u) =
      if Disjoint s (t ∆ u) then
        euclideanCliffordMonomial n s *
          (euclideanCliffordMonomial n t * euclideanCliffordMonomial n u) else 0 := by
  rw [euclideanCliffordMonomial_mul t u, map_smul, cliffordOuter_monomial, monomialOuter]
  split_ifs <;> simp

/-! ## Associativity, unit and graded commutativity -/

/-- Two linear maps on `Cl_{0,n}` agreeing on the monomials `e_A` are equal. -/
theorem linearMap_ext_euclideanCliffordMonomial
    {L₁ L₂ : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n}
    (h : ∀ s, L₁ (euclideanCliffordMonomial n s) = L₂ (euclideanCliffordMonomial n s)) :
    L₁ = L₂ :=
  (euclideanCliffordBasis n).ext fun s => by
    rw [euclideanCliffordBasis_eq_monomial]
    exact h s

/-- **The outer product is associative** [BDS82, 1.5, p. 4]. -/
theorem cliffordOuter_assoc (x y z : EuclideanCliffordAlgebra n) :
    cliffordOuter (cliffordOuter x y) z = cliffordOuter x (cliffordOuter y z) := by
  have key : ∀ s t u : Finset (Fin n),
      cliffordOuter (cliffordOuter (euclideanCliffordMonomial n s)
          (euclideanCliffordMonomial n t)) (euclideanCliffordMonomial n u) =
        cliffordOuter (euclideanCliffordMonomial n s)
          (cliffordOuter (euclideanCliffordMonomial n t) (euclideanCliffordMonomial n u)) := by
    intro s t u
    rw [cliffordOuter_monomial, cliffordOuter_monomial, monomialOuter, monomialOuter]
    by_cases hst : Disjoint s t <;> by_cases htu : Disjoint t u
    · simp only [hst, htu, ite_true, cliffordOuter_monomial_mul_left,
        cliffordOuter_monomial_mul_right, hst.symmDiff_eq_sup, htu.symmDiff_eq_sup,
        disjoint_sup_left, disjoint_sup_right, and_true, true_and, mul_assoc]
    · simp only [hst, htu, ite_true, ite_false, map_zero, cliffordOuter_monomial_mul_left,
        hst.symmDiff_eq_sup, disjoint_sup_left, and_false]
    · simp only [hst, htu, ite_true, ite_false, map_zero, LinearMap.zero_apply,
        cliffordOuter_monomial_mul_right, htu.symmDiff_eq_sup, disjoint_sup_right, false_and]
    · simp only [hst, htu, ite_false, map_zero, LinearMap.zero_apply]
  have h := linearMap_ext_euclideanCliffordMonomial
    (L₁ := (cliffordOuter.flip z).comp (cliffordOuter.flip y))
    (L₂ := cliffordOuter.flip (cliffordOuter y z)) fun s => by
      have h2 := linearMap_ext_euclideanCliffordMonomial (L₁ := (cliffordOuter.flip z).comp
          (cliffordOuter (euclideanCliffordMonomial n s)))
        (L₂ := (cliffordOuter (euclideanCliffordMonomial n s)).comp (cliffordOuter.flip z))
        fun t => by
          have h3 := linearMap_ext_euclideanCliffordMonomial (L₁ := cliffordOuter (cliffordOuter
              (euclideanCliffordMonomial n s) (euclideanCliffordMonomial n t)))
            (L₂ := (cliffordOuter (euclideanCliffordMonomial n s)).comp
              (cliffordOuter (euclideanCliffordMonomial n t))) fun u => key s t u
          exact LinearMap.congr_fun h3 z
      exact LinearMap.congr_fun h2 y
  exact LinearMap.congr_fun h x

/-- **`1 ∧ y = y`**. -/
theorem cliffordOuter_one_left (y : EuclideanCliffordAlgebra n) : cliffordOuter 1 y = y := by
  have h := linearMap_ext_euclideanCliffordMonomial (L₁ := cliffordOuter 1)
      (L₂ := LinearMap.id) fun t => by
    rw [← euclideanCliffordMonomial_empty (n := n), cliffordOuter_monomial, monomialOuter]
    simp
  exact LinearMap.congr_fun h y

/-- **`x ∧ 1 = x`**. -/
theorem cliffordOuter_one_right (x : EuclideanCliffordAlgebra n) : cliffordOuter x 1 = x := by
  have h := linearMap_ext_euclideanCliffordMonomial (L₁ := cliffordOuter.flip 1)
      (L₂ := LinearMap.id) fun s => by
    rw [LinearMap.flip_apply, ← euclideanCliffordMonomial_empty (n := n), cliffordOuter_monomial,
      monomialOuter]
    simp
  exact LinearMap.congr_fun h x

/-- Induction over the spanning monomials of `C^p`. -/
theorem euclideanGrade_induction {p : ℕ} {P : EuclideanCliffordAlgebra n → Prop}
    {x : EuclideanCliffordAlgebra n} (hx : x ∈ euclideanGrade n p)
    (mono : ∀ s : Finset (Fin n), s.card = p → P (euclideanCliffordMonomial n s))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : ℝ) x, P x → P (c • x)) :
    P x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      rw [euclideanCliffordBasis_eq_monomial]
      exact mono s hs
  | zero => exact zero
  | add y z _ _ hy hz => exact add y z hy hz
  | smul c y _ hy => exact smul c y hy

/-- **Graded commutativity** [BDS82, 1.5, p. 4]: `v⁽ᵖ⁾ ∧ w⁽q⁾ = (−1)^{pq} w⁽q⁾ ∧ v⁽ᵖ⁾`. -/
theorem cliffordOuter_comm_of_mem {p q : ℕ} {x y : EuclideanCliffordAlgebra n}
    (hx : x ∈ euclideanGrade n p) (hy : y ∈ euclideanGrade n q) :
    cliffordOuter x y = ((-1 : ℝ) ^ (p * q)) • cliffordOuter y x := by
  refine euclideanGrade_induction (P := fun x =>
      cliffordOuter x y = ((-1 : ℝ) ^ (p * q)) • cliffordOuter y x) hx (fun s hs => ?_)
    (by simp) (fun x z hx hz => ?_) (fun c x hx => ?_)
  · refine euclideanGrade_induction (P := fun y => cliffordOuter (euclideanCliffordMonomial n s) y =
        ((-1 : ℝ) ^ (p * q)) • cliffordOuter y (euclideanCliffordMonomial n s)) hy
      (fun t ht => ?_) (by simp) (fun y z hy hz => ?_) (fun c y hy => ?_)
    · rw [cliffordOuter_monomial, cliffordOuter_monomial, monomialOuter, monomialOuter]
      by_cases hst : Disjoint s t
      · simp only [hst, hst.symm, ↓reduceIte]
        rw [euclideanCliffordMonomial_mul_comm_of_disjoint hst, hs, ht]
      · have hts : ¬Disjoint t s := fun h => hst h.symm
        simp only [hst, hts, ↓reduceIte, smul_zero]
    · rw [map_add, map_add, LinearMap.add_apply, hy, hz, smul_add]
    · rw [map_smul, map_smul, LinearMap.smul_apply, hy, smul_comm]
  · rw [map_add, map_add, LinearMap.add_apply, hx, hz, smul_add]
  · rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_comm]

/-! ## The outer product is the top-grade part of the Clifford product -/

/-- **`v⁽ᵖ⁾ ∧ w⁽q⁾` is a `(p + q)`-vector** [BDS82, 1.5, p. 4]. -/
theorem cliffordOuter_mem_euclideanGrade {p q : ℕ} {x y : EuclideanCliffordAlgebra n}
    (hx : x ∈ euclideanGrade n p) (hy : y ∈ euclideanGrade n q) :
    cliffordOuter x y ∈ euclideanGrade n (p + q) := by
  refine euclideanGrade_induction (P := fun x => cliffordOuter x y ∈ euclideanGrade n (p + q)) hx
    (fun s hs => ?_) (by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _)
    (fun x z hx hz => ?_) (fun c x hx => ?_)
  · refine euclideanGrade_induction (P := fun y =>
        cliffordOuter (euclideanCliffordMonomial n s) y ∈ euclideanGrade n (p + q)) hy
      (fun t ht => ?_) (by rw [map_zero]; exact Submodule.zero_mem _) (fun y z hy hz => ?_)
      (fun c y hy => ?_)
    · rw [cliffordOuter_monomial, monomialOuter]
      split_ifs with hst
      · rw [euclideanCliffordMonomial_mul]
        refine Submodule.smul_mem _ _ ?_
        have hc := card_symmDiff_add_two_mul_card_inter s t
        rw [Finset.disjoint_iff_inter_eq_empty.mp hst, Finset.card_empty, hs, ht] at hc
        have := euclideanCliffordMonomial_mem_euclideanGrade (n := n) (s ∆ t)
        rwa [show (s ∆ t).card = p + q by omega] at this
      · exact Submodule.zero_mem _
    · rw [map_add]; exact Submodule.add_mem _ hy hz
    · rw [map_smul]; exact Submodule.smul_mem _ _ hy
  · rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hz
  · rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ hx

/-- On `p`- and `q`-vectors, `x ∧ y` and `x y` have the same coefficients of grade `p + q`. -/
theorem repr_cliffordOuter_of_card {p q : ℕ} {x y : EuclideanCliffordAlgebra n}
    (hx : x ∈ euclideanGrade n p) (hy : y ∈ euclideanGrade n q) {u : Finset (Fin n)}
    (hu : u.card = p + q) :
    (euclideanCliffordBasis n).repr (cliffordOuter x y) u =
      (euclideanCliffordBasis n).repr (x * y) u := by
  refine euclideanGrade_induction (P := fun x => (euclideanCliffordBasis n).repr
      (cliffordOuter x y) u = (euclideanCliffordBasis n).repr (x * y) u) hx
    (fun s hs => ?_) (by simp) (fun x z hx hz => ?_) (fun c x hx => ?_)
  · refine euclideanGrade_induction (P := fun y => (euclideanCliffordBasis n).repr
        (cliffordOuter (euclideanCliffordMonomial n s) y) u =
        (euclideanCliffordBasis n).repr (euclideanCliffordMonomial n s * y) u) hy
      (fun t ht => ?_) (by simp) (fun y z hy hz => ?_) (fun c y hy => ?_)
    · rw [cliffordOuter_monomial, monomialOuter]
      split_ifs with hst
      · rfl
      · have hne : s ∆ t ≠ u := fun he => by
          have hc := card_symmDiff_add_two_mul_card_inter s t
          have hpos : 0 < (s ∩ t).card := Finset.card_pos.mpr
            (Finset.not_disjoint_iff_nonempty_inter.mp hst)
          rw [he, hu, hs, ht] at hc
          omega
        rw [euclideanCliffordMonomial_mul, map_smul, ← euclideanCliffordBasis_eq_monomial,
          Module.Basis.repr_self]
        simp [hne]
    · rw [map_add, map_add, Finsupp.add_apply, hy, mul_add, map_add, Finsupp.add_apply, hz]
    · rw [map_smul, map_smul, Finsupp.smul_apply, hy, mul_smul_comm, map_smul,
        Finsupp.smul_apply]
  · rw [map_add, LinearMap.add_apply, map_add, Finsupp.add_apply, hx, hz, add_mul, map_add,
      Finsupp.add_apply]
  · rw [map_smul, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, hx, smul_mul_assoc,
      map_smul, Finsupp.smul_apply]

/-- **`v⁽ᵖ⁾ ∧ w⁽q⁾` is the `(p + q)`-vector part of `v⁽ᵖ⁾ w⁽q⁾`** [BDS82, 1.5, p. 4]: its
coefficient of `e_A` is that of the Clifford product when `#A = p + q`, and `0` otherwise. -/
theorem repr_cliffordOuter {p q : ℕ} {x y : EuclideanCliffordAlgebra n}
    (hx : x ∈ euclideanGrade n p) (hy : y ∈ euclideanGrade n q) (u : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr (cliffordOuter x y) u =
      if u.card = p + q then (euclideanCliffordBasis n).repr (x * y) u else 0 := by
  split_ifs with hu
  · exact repr_cliffordOuter_of_card hx hy hu
  · by_contra h
    exact hu ((mem_euclideanGrade_iff _).mp (cliffordOuter_mem_euclideanGrade hx hy) u h)

/-! ## A vector on the left -/

/-- **`u ∧ a = ½(u a + â u)`**: with a vector on the left the outer product is `vectorOuter`. -/
theorem cliffordOuter_ι (u : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    cliffordOuter (ιₙ u) a = vectorOuter u a := by
  have hadd : ∀ x y, vectorOuter u (x + y) = vectorOuter u x + vectorOuter u y := fun x y => by
    simp only [vectorOuter, map_add, mul_add, add_mul]
    module
  have hsmul : ∀ (c : ℝ) x, vectorOuter u (c • x) = c • vectorOuter u x := fun c x => by
    simp only [vectorOuter, map_smul, mul_smul_comm, smul_mul_assoc]
    module
  have hv : u = ∑ i, u i • standardBasisVector i := by
    funext k
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  have ha : a ∈ Submodule.span ℝ (Set.range (euclideanCliffordBasis n)) := by
    rw [(euclideanCliffordBasis n).span_eq]
    trivial
  induction ha using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      rw [euclideanCliffordBasis_eq_monomial, vectorOuter_eq_sum]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← euclideanCliffordMonomial_singleton, cliffordOuter_monomial, monomialOuter,
        vectorOuter_gen_monomial]
      simp only [Finset.disjoint_singleton_left, euclideanCliffordMonomial_singleton]
      split_ifs <;> simp
  | zero =>
      rw [map_zero]
      simp [vectorOuter]
  | add x y _ _ hx hy => rw [map_add, hx, hy, hadd]
  | smul c x _ hx => rw [map_smul, hx, hsmul]

/-- **The outer product of a `1`-vector and a `p`-vector** [BDS82, 1.5, p. 4]:
`u ∧ v⁽ᵖ⁾ = ½(u v⁽ᵖ⁾ + (−1)ᵖ v⁽ᵖ⁾ u)`, the source's `u ∧ v⁽ᵖ⁾` on the right corrected to the
Clifford product `u v⁽ᵖ⁾`; for `p = 2` it is the definition `u ∧ (v ∧ w) = ½(u(v ∧ w) + (v ∧ w)u)`
of the outer product of a `1`-vector and a `2`-vector. -/
theorem cliffordOuter_ι_of_mem (u : Fin n → ℝ) {p : ℕ} {a : EuclideanCliffordAlgebra n}
    (ha : a ∈ euclideanGrade n p) :
    cliffordOuter (ιₙ u) a = (2⁻¹ : ℝ) • (ιₙ u * a + ((-1 : ℝ) ^ p) • (a * ιₙ u)) := by
  rw [cliffordOuter_ι, vectorOuter, involute_eq_neg_one_pow_smul ha, smul_mul_assoc]

/-- **The outer product of two vectors** [BDS82, 1.4, p. 4]: `v ∧ w = ½(vw − wv)`. -/
theorem cliffordOuter_ι_ι (v w : Fin n → ℝ) :
    cliffordOuter (ιₙ v) (ιₙ w) = (2⁻¹ : ℝ) • (ιₙ v * ιₙ w - ιₙ w * ιₙ v) := by
  rw [cliffordOuter_ι_of_mem v (range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ w),
    pow_one, neg_one_smul, ← sub_eq_add_neg]

/-- **The printed formula of [BDS82, 1.5, p. 4] fails**: `u ∧ v⁽ᵖ⁾ = ½(u ∧ v⁽ᵖ⁾ + (−1)ᵖ v⁽ᵖ⁾ u)`,
with `u ∧ v⁽ᵖ⁾` again on the right, fails for `p = 1` and `u = v⁽¹⁾ = e₁`: the left side is
`e₁ ∧ e₁ = 0`, the right `−½ e₁² = ½`. -/
theorem exists_cliffordOuter_ι_ne_printed (hn : 0 < n) :
    ∃ (u : Fin n → ℝ) (p : ℕ) (a : EuclideanCliffordAlgebra n), a ∈ euclideanGrade n p ∧
      cliffordOuter (ιₙ u) a ≠
        (2⁻¹ : ℝ) • (cliffordOuter (ιₙ u) a + ((-1 : ℝ) ^ p) • (a * ιₙ u)) := by
  set e := standardBasisVector (⟨0, hn⟩ : Fin n)
  refine ⟨e, 1, ιₙ e, range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ e, ?_⟩
  have hsq : ιₙ e * ιₙ e = -1 := (standardCliffordFrame n).gen_sq _
  rw [cliffordOuter_ι_ι, sub_self, smul_zero, zero_add, pow_one, hsq, neg_one_smul, neg_neg]
  exact (smul_ne_zero (by norm_num) one_ne_zero).symm

/-- **The Leibniz rule** `u · (v ∧ a) + v ∧ (u · a) = ½ polar(u, v) a`: the inner product with `u`
is an antiderivation of the outer product. -/
theorem vectorInner_cliffordOuter_ι (u v : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    vectorInner u (cliffordOuter (ιₙ v) a) + cliffordOuter (ιₙ v) (vectorInner u a) =
      (2⁻¹ * QuadraticMap.polar (euclideanQuadraticForm n) u v) • a := by
  have hpol := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) u v
  rw [Algebra.algebraMap_eq_smul_one] at hpol
  have key : ∀ b : EuclideanCliffordAlgebra n,
      (ιₙ u * ιₙ v + ιₙ v * ιₙ u) * b + b * (ιₙ u * ιₙ v + ιₙ v * ιₙ u) =
        (2 * QuadraticMap.polar (euclideanQuadraticForm n) u v) • b := fun b => by
    rw [hpol, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← two_smul ℝ, smul_smul]
  rw [show (2⁻¹ * QuadraticMap.polar (euclideanQuadraticForm n) u v) • a =
      (4⁻¹ : ℝ) • ((2 * QuadraticMap.polar (euclideanQuadraticForm n) u v) • a) by
    rw [smul_smul]; congr 1; ring, ← key a, cliffordOuter_ι, cliffordOuter_ι]
  simp only [vectorInner, vectorOuter, map_smul, map_add, map_sub, map_mul, involute_involute,
    involute_ι]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
    mul_neg, ← mul_assoc, smul_add, smul_sub, smul_neg]
  module

/-! ## The outer product of vectors -/

/-- **The outer product `v₁ ∧ ⋯ ∧ v_p` of a list of vectors** [BDS82, 1.5, p. 4], the empty
product being `1`. -/
def vectorWedge : List (Fin n → ℝ) → EuclideanCliffordAlgebra n
  | [] => 1
  | v :: l => cliffordOuter (ιₙ v) (vectorWedge l)

@[simp]
theorem vectorWedge_nil : vectorWedge ([] : List (Fin n → ℝ)) = 1 := rfl

@[simp]
theorem vectorWedge_cons (v : Fin n → ℝ) (l : List (Fin n → ℝ)) :
    vectorWedge (v :: l) = cliffordOuter (ιₙ v) (vectorWedge l) := rfl

/-- **The outer product of `p` vectors is a `p`-vector** [BDS82, 1.5, p. 4]. -/
theorem vectorWedge_mem_euclideanGrade (l : List (Fin n → ℝ)) :
    vectorWedge l ∈ euclideanGrade n l.length := by
  induction l with
  | nil =>
      have := euclideanCliffordMonomial_mem_euclideanGrade (n := n) ∅
      simpa using this
  | cons v l ih =>
      rw [vectorWedge_cons, cliffordOuter_ι, List.length_cons]
      exact vectorOuter_mem_euclideanGrade v ih

/-- `(v₁ ∧ ⋯ ∧ v_p) ∧ (w₁ ∧ ⋯ ∧ w_q) = v₁ ∧ ⋯ ∧ v_p ∧ w₁ ∧ ⋯ ∧ w_q`. -/
theorem vectorWedge_append (l₁ l₂ : List (Fin n → ℝ)) :
    vectorWedge (l₁ ++ l₂) = cliffordOuter (vectorWedge l₁) (vectorWedge l₂) := by
  induction l₁ with
  | nil => rw [List.nil_append, vectorWedge_nil, cliffordOuter_one_left]
  | cons v l ih =>
      rw [List.cons_append, vectorWedge_cons, ih, vectorWedge_cons, cliffordOuter_assoc]

/-- **The recursive description of the outer product** [BDS82, 1.5, p. 4]:
`(v₁ ∧ ⋯ ∧ v_p) ∧ (w₁ ∧ ⋯ ∧ w_q) = (v₁ ∧ ⋯ ∧ v_{p−1}) ∧ (v_p ∧ w₁ ∧ ⋯ ∧ w_q)`. -/
theorem vectorWedge_append_singleton (l₁ l₂ : List (Fin n → ℝ)) (v : Fin n → ℝ) :
    cliffordOuter (vectorWedge (l₁ ++ [v])) (vectorWedge l₂) =
      cliffordOuter (vectorWedge l₁) (vectorWedge (v :: l₂)) := by
  rw [← vectorWedge_append, ← vectorWedge_append, List.append_assoc, List.singleton_append]

/-- `u ↦ u ∧ ·` squares to zero, so it lifts to the exterior algebra. -/
def vectorOuterEnd :
    ExteriorAlgebra ℝ (Fin n → ℝ) →ₐ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra n) :=
  ExteriorAlgebra.lift ℝ ⟨cliffordOuter ∘ₗ ιₙ, fun u => LinearMap.ext fun a => by
    rw [Module.End.mul_apply, LinearMap.comp_apply, cliffordOuter_ι, cliffordOuter_ι,
      vectorOuter_vectorOuter, LinearMap.zero_apply]⟩

theorem vectorOuterEnd_prod_apply_one (l : List (Fin n → ℝ)) :
    vectorOuterEnd (l.map (ExteriorAlgebra.ι ℝ)).prod 1 = vectorWedge l := by
  induction l with
  | nil => simp
  | cons v l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, vectorOuterEnd,
        ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply, vectorWedge_cons]

/-- `(v₁, …, v_k) ↦ v₁ ∧ ⋯ ∧ v_k` as an alternating map, through the exterior algebra. -/
def vectorWedgeAlternating (k : ℕ) :
    (Fin n → ℝ) [⋀^Fin k]→ₗ[ℝ] EuclideanCliffordAlgebra n :=
  ((LinearMap.applyₗ (1 : EuclideanCliffordAlgebra n)).comp vectorOuterEnd.toLinearMap)
    |>.compAlternatingMap (ExteriorAlgebra.ιMulti ℝ k)

theorem vectorWedgeAlternating_apply {k : ℕ} (v : Fin k → Fin n → ℝ) :
    vectorWedgeAlternating k v = vectorWedge (List.ofFn v) := by
  rw [vectorWedgeAlternating, LinearMap.compAlternatingMap_apply, ExteriorAlgebra.ιMulti_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
    ← vectorOuterEnd_prod_apply_one, List.map_ofFn]
  rfl

/-- `u · (v₁ ∧ ⋯ ∧ v_p) = 0` when `u` is orthogonal to every `vᵢ`. -/
theorem vectorInner_vectorWedge_of_orthogonal (u : Fin n → ℝ) (l : List (Fin n → ℝ))
    (h : ∀ v ∈ l, QuadraticMap.polar (euclideanQuadraticForm n) u v = 0) :
    vectorInner u (vectorWedge l) = 0 := by
  induction l with
  | nil => simp [vectorInner]
  | cons v l ih =>
      have hl := ih fun w hw => h w (List.mem_cons_of_mem v hw)
      have hL := vectorInner_cliffordOuter_ι u v (vectorWedge l)
      rw [hl, map_zero, add_zero, h v List.mem_cons_self, mul_zero, zero_smul] at hL
      rw [vectorWedge_cons, hL]

/-- **The outer product of vectors vanishes iff they are linearly dependent**
[BDS82, 1.5, p. 4]: `v₁ ∧ ⋯ ∧ v_k = 0 ↔ v₁, …, v_k` are linearly dependent. -/
theorem vectorWedge_eq_zero_iff {k : ℕ} (v : Fin k → Fin n → ℝ) :
    vectorWedge (List.ofFn v) = 0 ↔ ¬LinearIndependent ℝ v := by
  constructor
  · intro h0 hli
    induction k with
    | zero => exact euclideanCliffordMonomial_ne_zero (n := n) ∅ (by simp at h0)
    | succ k ih =>
        rw [linearIndependent_finSucc] at hli
        obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hli.2 inferInstance
        set u : Fin n → ℝ := fun i => -2⁻¹ * f fun j => if i = j then 1 else 0 with hu
        have hpol : ∀ w, QuadraticMap.polar (euclideanQuadraticForm n) u w = f w := fun w => by
          rw [polar_euclideanQuadraticForm_eq_sum, LinearMap.pi_apply_eq_sum_univ f w,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hu, smul_eq_mul]; ring
        have horth : ∀ w ∈ List.ofFn (Fin.tail v),
            QuadraticMap.polar (euclideanQuadraticForm n) u w = 0 := fun w hw => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
          have hm : f (Fin.tail v i) ∈
              Submodule.map f (Submodule.span ℝ (Set.range (Fin.tail v))) :=
            Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
          rw [hf, Submodule.mem_bot] at hm
          rw [hpol, hm]
        have hL := vectorInner_cliffordOuter_ι u (v 0) (vectorWedge (List.ofFn (Fin.tail v)))
        rw [vectorInner_vectorWedge_of_orthogonal u _ horth, map_zero, add_zero, hpol] at hL
        have h0' : cliffordOuter (ιₙ (v 0)) (vectorWedge (List.ofFn (Fin.tail v))) = 0 := by
          rw [List.ofFn_succ, vectorWedge_cons] at h0
          exact h0
        have hz : vectorInner u (0 : EuclideanCliffordAlgebra n) = 0 := by simp [vectorInner]
        rw [h0', hz, eq_comm, smul_eq_zero] at hL
        rcases hL with hc | hw
        · exact hf0 (by simpa using hc)
        · exact ih (Fin.tail v) hw hli.1
  · intro h
    rw [← vectorWedgeAlternating_apply]
    exact (vectorWedgeAlternating k).map_linearDependent v h

end CliffordAnalysis
