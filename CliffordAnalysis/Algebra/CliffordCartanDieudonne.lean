/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CliffordLipschitz
public import ClassicalAnalysis.Algebra.QuadraticReflection
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The twisted adjoint action of the Lipschitz group is onto the isometries

For a quadratic form `Q` on a vector space `M` over a field `K` with `2` invertible
[DSS92, I.1.10.1, pp. 70–71]:

* `twistedActionHom_eq_quadReflection`: a non-null vector `v`, as an element of the Lipschitz
  group, acts by the reflection `s_v` (`quadReflection Q v`);
* `exists_twistedActionHom_eq_quadReflectionProd`: the product `v₁ ⋯ v_k` of non-null vectors lies
  in the Lipschitz group and acts by `s_{v₁} ⋯ s_{v_k}`;
* `exists_twistedActionHom_eq_of_isometry`: **the twisted adjoint action is onto the isometries**:
  if `M` has a basis of pairwise orthogonal non-null vectors, every linear `f` with `Q ∘ f = Q` is
  `ρ(v₁ ⋯ v_k)` for a product of at most `2n` non-null vectors (by the Cartan–Dieudonné theorem
  `exists_quadReflectionProd_eq`);
* `quadReflection_eq_transvection`, `det_quadReflection`, `det_quadReflectionProd`: **a reflection
  has determinant `−1`**, so a product of `k` reflections has determinant `(−1)^k`;
* `det_twistedActionHom_of_eq_prod`: if `x = v₁ ⋯ v_k` then `det ρ(x) = (−1)^k` and
  `x̂ = (−1)^k x`.

Source pin: [DSS92, I.1.10.1, pp. 70–71].

## Deviations from the source

* The source works over `ℝ^{p,q}`; the statements here hold for any quadratic form over a field
  with `2` invertible, nondegeneracy entering as an orthogonal basis of non-null vectors.
* The number of vectors is bounded by `2n` here; the sharp bound `n`, for nondegenerate real
  forms, is `exists_twistedActionHom_eq_of_nondegenerate` (`Algebra/CartanDieudonneSharp.lean`).
* The determinant of a reflection is computed through mathlib's `LinearMap.transvection.det`
  (`s_v = x ↦ x + f(x) v` with `f(v) = −2`).

See the reference key in `references.md`.
-/

@[expose] public section

open CliffordAlgebra QuadraticMap

namespace CliffordAnalysis

open ClassicalAnalysis

variable {K M : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M}

/-- **A non-null vector acts by the reflection in its orthogonal hyperplane**
[DSS92, I.1.10.1, p. 70]. -/
theorem twistedActionHom_eq_quadReflection {x : lipschitzGroup Q} {v : M}
    (hx : ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q v) (hv : Q v ≠ 0) :
    twistedActionHom x = quadReflection Q v := by
  let := invertibleOfNonzero hv
  refine LinearMap.ext fun w => ?_
  change twistedAction x w = _
  rw [twistedAction_of_ι hx w, invOf_eq_inv, quadReflection_apply]

/-- **A product of non-null vectors lies in the Lipschitz group and acts by the product of the
reflections** [DSS92, I.1.10.1, p. 70]. -/
theorem exists_twistedActionHom_eq_quadReflectionProd {l : List M} (hl : ∀ v ∈ l, Q v ≠ 0) :
    ∃ x : lipschitzGroup Q, twistedActionHom x = quadReflectionProd Q l ∧
      ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  induction l with
  | nil => exact ⟨1, map_one _, by simp⟩
  | cons v l ih =>
    obtain ⟨x, hx, hx'⟩ := ih fun u hu => hl u (by simp [hu])
    have hv := hl v (by simp)
    set u := (isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.2 hv)).unit
    have hu : u ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨v, rfl⟩
    refine ⟨⟨u, hu⟩ * x, ?_, ?_⟩
    · rw [map_mul, hx, twistedActionHom_eq_quadReflection (x := ⟨u, hu⟩) rfl hv,
        quadReflectionProd_cons]
    · rw [Subgroup.coe_mul, Units.val_mul, hx', List.map_cons, List.prod_cons]
      rfl

/-- **The twisted adjoint action of the Lipschitz group is onto the isometries of `Q`**
[DSS92, I.1.10.1, pp. 70–71]: given a basis of pairwise orthogonal non-null vectors,
every linear `f` with `Q ∘ f = Q` is `ρ(x)` for `x = v₁ ⋯ v_k`, `k ≤ 2n`, `Q vᵢ ≠ 0`. -/
theorem exists_twistedActionHom_eq_of_isometry {n : ℕ} (b : Module.Basis (Fin n) K M)
    (hb : ∀ i j, i ≠ j → polar Q (b i) (b j) = 0) (hbQ : ∀ i, Q (b i) ≠ 0)
    {f : M →ₗ[K] M} (hf : ∀ v, Q (f v) = Q v) :
    ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ l.length ≤ 2 * n ∧ f = quadReflectionProd Q l ∧
      ∃ x : lipschitzGroup Q, twistedActionHom x = f ∧
        ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  obtain ⟨l, hl, hlen, rfl⟩ := exists_quadReflectionProd_eq b hb hbQ hf
  exact ⟨l, hl, hlen, rfl, exists_twistedActionHom_eq_quadReflectionProd hl⟩

omit [Invertible (2 : K)] in
/-- The reflection `s_v` is the "transvection" `w ↦ w + f(w) v` with `f = −polar Q v / Q v`. -/
theorem quadReflection_eq_transvection (v : M) :
    quadReflection Q v = LinearMap.transvection (-((Q v)⁻¹ • polarBilin Q v)) v := by
  refine LinearMap.ext fun w => ?_
  rw [quadReflection_apply, LinearMap.transvection.apply, LinearMap.neg_apply,
    LinearMap.smul_apply, polarBilin_apply_apply, smul_eq_mul, neg_smul, sub_eq_add_neg]

omit [Invertible (2 : K)] in
/-- **A reflection has determinant `−1`**. -/
theorem det_quadReflection [FiniteDimensional K M] {v : M} (hv : Q v ≠ 0) :
    LinearMap.det (quadReflection Q v) = -1 := by
  rw [quadReflection_eq_transvection, LinearMap.transvection.det, LinearMap.neg_apply,
    LinearMap.smul_apply, polarBilin_apply_apply, polar_self, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hv]
  ring

omit [Invertible (2 : K)] in
/-- A product of `k` reflections in non-null vectors has determinant `(−1)^k`. -/
theorem det_quadReflectionProd [FiniteDimensional K M] {l : List M} (hl : ∀ v ∈ l, Q v ≠ 0) :
    LinearMap.det (quadReflectionProd Q l) = (-1) ^ l.length := by
  induction l with
  | nil => simp [quadReflectionProd_nil]
  | cons v l ih =>
    rw [quadReflectionProd_cons, map_mul, det_quadReflection (hl v (by simp)),
      ih fun u hu => hl u (by simp [hu]), List.length_cons, pow_succ]
    ring

/-- **The parity of a product of vectors is the sign of its determinant**: if `x = v₁ ⋯ v_k`
with `Q vᵢ ≠ 0` then `det ρ(x) = (−1)^k` and `x̂ = (−1)^k x`. -/
theorem det_twistedActionHom_of_eq_prod [FiniteDimensional K M] {x : lipschitzGroup Q}
    {l : List M} (hl : ∀ v ∈ l, Q v ≠ 0)
    (hx : ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod) :
    LinearMap.det (twistedActionHom x) = (-1) ^ l.length ∧
      involute (((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
        (-1 : K) ^ l.length • ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  refine ⟨?_, by rw [hx, involute_prod_map_ι]⟩
  obtain ⟨y, hy, hy'⟩ := exists_twistedActionHom_eq_quadReflectionProd hl
  have hxy : twistedActionHom x = twistedActionHom y := by
    refine LinearMap.ext fun w => cliffordι_injective Q ?_
    change ι Q (twistedAction x w) = ι Q (twistedAction y w)
    rw [ι_twistedAction, ι_twistedAction]
    have hinv : ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        ((y⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
      rw [show (x : (CliffordAlgebra Q)ˣ) = y from Units.ext (hx.trans hy'.symm)]
    rw [hinv, hx, hy']
  rw [hxy, hy, det_quadReflectionProd hl]

end CliffordAnalysis
