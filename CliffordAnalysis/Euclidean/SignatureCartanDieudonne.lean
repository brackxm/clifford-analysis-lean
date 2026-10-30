/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CartanDieudonneSharp
public import CliffordAnalysis.Euclidean.SignatureSpin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cartan–Dieudonné for `ℝ^{p,q}` and `Pin(p, q)` as products of unit vectors

For `ℝ^{p,q}` [DSS92, I.1.10.1–I.1.10.2, pp. 70–73]:

* `sigPolarBilin_nondegenerate`, `finrank_sigVectors`: the form of `ℝ^{p,q}` is nondegenerate, of
  dimension `p + q`;
* `exists_quadReflectionProd_sigQuadraticForm_eq_le`: **Cartan–Dieudonné for `ℝ^{p,q}`**: every
  element of `O(p, q)` is a product of at most `p + q` reflections in non-null vectors;
* `quadReflection_smul`, `exists_unit_smul`: a reflection depends only on the line of its vector,
  and every non-null vector is a multiple of one with `Q(u) = ±1`;
* `exists_unit_quadReflectionProd_sigQuadraticForm_eq`: every element of `O(p, q)` is a product of
  at most `p + q` reflections in vectors with `Q(u) = ±1`;
* `exists_mem_pinSigned_eq_prod`: products of vectors with `Q(u) = ±1` lie in `Pin` and act by the
  product of the reflections;
* `exists_eq_prod_of_mem_pinSigned_sigQuadraticForm`: **every element of `Pin(p, q)` is `±u₁ ⋯ u_k`
  with `k ≤ p + q` and `Q(uᵢ) = ±1`**.

Source pin: [DSS92, I.1.10.1–I.1.10.2, pp. 70–73].

## Deviations from the source

* The source invokes the Cartan–Dieudonné theorem without a bound; the bound `p + q` is proved
  here (`Algebra/CartanDieudonneSharp.lean`).
* The source describes `Pin(n)` as products of unit vectors for `ℝ^{0,n}` [DSS92, I.1.10.3,
  p. 73]; here the description is for every `ℝ^{p,q}`, with the sign `±` and the bound `p + q`.

See the reference key in `references.md`.
-/

@[expose] public section

open CliffordAlgebra QuadraticMap Module

namespace CliffordAnalysis

variable {p q : ℕ}

/-- The form of `ℝ^{p,q}` is nondegenerate. -/
theorem sigPolarBilin_nondegenerate : (polarBilin (sigQuadraticForm p q)).Nondegenerate := by
  refine (LinearMap.BilinForm.iIsOrtho.nondegenerate_iff_not_isOrtho_basis_self _
    (sigVecBasis p q) fun i j hij => ?_).2 fun i => ?_
  · change polarBilin (sigQuadraticForm p q) (sigVecBasis p q i) (sigVecBasis p q j) = 0
    rw [polarBilin_apply_apply]
    exact polar_sigQuadraticForm_sigVecBasis hij
  · rw [polarBilin_apply_apply, polar_self, nsmul_eq_mul, Nat.cast_ofNat]
    exact mul_ne_zero two_ne_zero (sigQuadraticForm_sigVecBasis_ne_zero i)

theorem finrank_sigVectors : finrank ℝ ((Fin p → ℝ) × (Fin q → ℝ)) = p + q := by
  rw [finrank_eq_card_basis (sigVecBasis p q), Fintype.card_fin]

/-- **Cartan–Dieudonné for `ℝ^{p,q}`** [DSS92, I.1.10.1, p. 70]: every linear map preserving the
form is a product of at most `p + q` reflections in non-null vectors. -/
theorem exists_quadReflectionProd_sigQuadraticForm_eq_le
    {f : Module.End ℝ ((Fin p → ℝ) × (Fin q → ℝ))}
    (hf : ∀ v, sigQuadraticForm p q (f v) = sigQuadraticForm p q v) :
    ∃ l : List ((Fin p → ℝ) × (Fin q → ℝ)), (∀ v ∈ l, sigQuadraticForm p q v ≠ 0) ∧
      l.length ≤ p + q ∧ f = quadReflectionProd (sigQuadraticForm p q) l := by
  rw [← finrank_sigVectors]
  exact exists_quadReflectionProd_eq_of_nondegenerate sigPolarBilin_nondegenerate hf

section General

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}

/-- A reflection depends only on the line of its vector. -/
theorem quadReflection_smul {c : ℝ} (hc : c ≠ 0) (v : M) :
    quadReflection Q (c • v) = quadReflection Q v := by
  by_cases hv : Q v = 0
  · refine LinearMap.ext fun w => ?_
    simp [quadReflection_apply, QuadraticMap.map_smul, hv]
  refine LinearMap.ext fun w => ?_
  rw [quadReflection_apply, quadReflection_apply, QuadraticMap.map_smul, polar_smul_left,
    smul_eq_mul, smul_eq_mul, smul_smul]
  congr 2
  field_simp

/-- Every non-null vector is a nonzero multiple of a vector with `Q(u) = ±1`. -/
theorem exists_unit_smul {v : M} (hv : Q v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (Q (c • v) = 1 ∨ Q (c • v) = -1) := by
  have hpos : 0 < |Q v| := abs_pos.2 hv
  set c := (Real.sqrt |Q v|)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
  have hcc : c * c = |Q v|⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  refine ⟨c, hc, ?_⟩
  rw [QuadraticMap.map_smul, smul_eq_mul, hcc]
  rcases le_or_gt 0 (Q v) with h | h
  · left
    rw [abs_of_nonneg h, inv_mul_cancel₀ hv]
  · right
    rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hv]

/-- Every product of reflections in non-null vectors is a product of as many reflections in
vectors with `Q(u) = ±1`. -/
theorem exists_unit_quadReflectionProd_eq {l : List M} (hl : ∀ v ∈ l, Q v ≠ 0) :
    ∃ l' : List M, (∀ u ∈ l', Q u = 1 ∨ Q u = -1) ∧ l'.length = l.length ∧
      quadReflectionProd Q l' = quadReflectionProd Q l := by
  induction l with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons v l ih =>
    obtain ⟨l', hl', hlen, hprod⟩ := ih fun u hu => hl u (by simp [hu])
    obtain ⟨c, hc, hcv⟩ := exists_unit_smul (hl v (by simp))
    refine ⟨(c • v) :: l', ?_, by simp [hlen], ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hcv
      · exact hl' u hu
    · rw [quadReflectionProd_cons, quadReflectionProd_cons, hprod, quadReflection_smul hc]

/-- **Products of vectors with `Q(u) = ±1` lie in `Pin`** and act by the product of the
reflections [DSS92, I.1.10.2, p. 72]. -/
theorem exists_mem_pinSigned_eq_prod {l : List M} (hl : ∀ u ∈ l, Q u = 1 ∨ Q u = -1) :
    ∃ x : lipschitzGroup Q, (x : (CliffordAlgebra Q)ˣ) ∈ pinSigned Q ∧
      twistedActionHom x = quadReflectionProd Q l ∧
        ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  induction l with
  | nil => exact ⟨1, one_mem _, map_one _, by simp⟩
  | cons v l ih =>
    obtain ⟨x, hxP, hx, hx'⟩ := ih fun u hu => hl u (by simp [hu])
    have hv1 := hl v (by simp)
    have hv : Q v ≠ 0 := by rcases hv1 with h | h <;> rw [h] <;> norm_num
    set u := (isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.2 hv)).unit
    have hu : u ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨v, rfl⟩
    refine ⟨⟨u, hu⟩ * x, ?_, ?_, ?_⟩
    · rw [Subgroup.coe_mul]
      exact mul_mem (mem_pinSigned_of_ι rfl hv1) hxP
    · rw [map_mul, hx, twistedActionHom_eq_quadReflection (x := ⟨u, hu⟩) rfl hv,
        quadReflectionProd_cons]
    · rw [Subgroup.coe_mul, Units.val_mul, hx', List.map_cons, List.prod_cons]
      rfl

end General

/-- Every element of `O(p, q)` is a product of at most `p + q` reflections in vectors with
`Q(u) = ±1` [DSS92, I.1.10.1, p. 70]. -/
theorem exists_unit_quadReflectionProd_sigQuadraticForm_eq
    {f : Module.End ℝ ((Fin p → ℝ) × (Fin q → ℝ))}
    (hf : ∀ v, sigQuadraticForm p q (f v) = sigQuadraticForm p q v) :
    ∃ l : List ((Fin p → ℝ) × (Fin q → ℝ)),
      (∀ u ∈ l, sigQuadraticForm p q u = 1 ∨ sigQuadraticForm p q u = -1) ∧
        l.length ≤ p + q ∧ f = quadReflectionProd (sigQuadraticForm p q) l := by
  obtain ⟨l, hl, hlen, rfl⟩ := exists_quadReflectionProd_sigQuadraticForm_eq_le hf
  obtain ⟨l', hl', hlen', hprod⟩ := exists_unit_quadReflectionProd_eq hl
  exact ⟨l', hl', hlen' ▸ hlen, hprod.symm⟩

/-- **Every element of `Pin(p, q)` is `±u₁ ⋯ u_k` with `k ≤ p + q` and `Q(uᵢ) = ±1`**
[DSS92, I.1.10.2–I.1.10.3, pp. 72–73]. -/
theorem exists_eq_prod_of_mem_pinSigned_sigQuadraticForm {x : lipschitzGroup (sigQuadraticForm p q)}
    (hx : (x : (SigCliffordAlgebra p q)ˣ) ∈ pinSigned (sigQuadraticForm p q)) :
    ∃ l : List ((Fin p → ℝ) × (Fin q → ℝ)),
      (∀ u ∈ l, sigQuadraticForm p q u = 1 ∨ sigQuadraticForm p q u = -1) ∧
        l.length ≤ p + q ∧
          ((((x : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) =
              (l.map (ι (sigQuadraticForm p q))).prod ∨
            (((x : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) =
              -(l.map (ι (sigQuadraticForm p q))).prod) := by
  obtain ⟨l, hl, hlen, hf⟩ := exists_unit_quadReflectionProd_sigQuadraticForm_eq
    (f := twistedActionHom x) fun v => twistedAction_isometry x v
  obtain ⟨y, hyP, hy, hy'⟩ := exists_mem_pinSigned_eq_prod hl
  refine ⟨l, hl, hlen, ?_⟩
  have hxy : twistedActionHom y = twistedActionHom x := by
    rw [hy]
    exact hf.symm
  rw [← hy']
  exact (twistedActionHom_eq_iff_of_mem_pinSigned_sigQuadraticForm hyP hx).1 hxy

end CliffordAnalysis
