/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureClifford
public import CliffordAnalysis.Euclidean.ComplexClifford
public import CliffordAnalysis.Euclidean.SignatureSplit
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer


/-!
# The complex Clifford algebras `ℂ_{p,q}`

[DSS92, I.3.2–I.3.4, pp. 84–87]: the complexification `ℂ_{p,q} = ℂ ⊗ ℝ_{p,q}` of the real Clifford
algebra of `ℝ^{p,q}` depends only on `n = p + q`, and carries the chirality operator `θ`, `θ² = 1`.
Here, with `ℝ_{p,q}` the `SigCliffordAlgebra p q` of `Euclidean/SignatureClifford.lean`:

* `complexSigEquiv` — **`ℂ_{p,q} ≅ ℂ ⊗ Cl_{0,p+q}`**, through `(x, y) ↦ i ⊗ (x, 0) + 1 ⊗ (0, y)`
  and its inverse `z = (x, y) ↦ −i ⊗ (x, 0) + 1 ⊗ (0, y)`, the vectors squaring to the right
  scalars (`complexSigVector_mul_self`, `complexEucVector_mul_self`);
* `complexSigEquivOfAddEq` — **`ℂ_{p,q} ≅ ℂ_{p',q'}` for `p + q = p' + q'`**;
* `complexSigMatrixEquiv`, `complexSigMatrixOddEquiv` — with I.3.5 (`Euclidean/ComplexClifford.lean`),
  `ℂ_{p,q} ≅ ℂ(2^m)` for `p + q = 2m` and `ℂ(2^m) × ℂ(2^m)` for `p + q = 2m + 1`, every signature;
* `complexSigChirality`, `complexSigChirality_mul_self` — **the chirality operator**
  `θ = i^ν e_N`, `ν = n(n − 1)/2 + q`, with `θ² = 1` from `e_N² = (−1)^ν`
  (`sigPseudoscalar_mul_self`), anticommuting with the vectors for even `n`
  (`tmul_ι_mul_complexSigChirality`);
* `mem_center_complex_tensor_iff`, `center_complexSig_eq_bot_of_even`,
  `mem_center_complexSig_iff_of_odd` — **the centre** [DSS92, I.3.4, p. 87]: `Z(ℂ ⊗ A) = ℂ ⊗ Z(A)`,
  so `Z(ℂ_{p,q}) = ℂ` for `n` even and `ℂ ⊕ ℂ e_N` for `n` odd;
* `complexSigIdempotentPlus`, `complexSigIdempotentMinus` — `(1 ± θ)/2`, idempotents with sum `1`
  and product `0`, central for `n` odd, and for `n` even commuting with `ℂ ⊗ ℝ⁺_{p,q}`
  (`commute_complexSigChirality_tmul`), as `e_N` commutes with the even subalgebra;
* `complexSigBar` — **the bar-map** `c ⊗ a ↦ c̄ ⊗ ā` [DSS92, I.3.3.1, p. 86], an antilinear
  anti-involution of `ℂ_{p,q}` (`complexSigBar_mul`, `complexSigBar_complexSigBar`,
  `complexSigBar_smul`), `−c̄ ⊗ v` on the vectors.

The source obtains `ℂ_{p,q} ≅ ℂ_{p',q'}` from the isometry of the complexified orthogonal
spaces, each having an orthonormal basis with `B(eᵢ, eⱼ) = −δᵢⱼ` (I.3.2.1); here that isometry is
the explicit `eᵢ ↦ i eᵢ` on the first `p` generators, built on the generators by the universal
property, and the source's exponent of `θ` is fixed as `ν = n(n − 1)/2 + q`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct Complex

namespace CliffordAnalysis

/-! ### The centre of a complexification -/

section Centre

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- **The centre of `ℂ ⊗ A` is `ℂ ⊗ Z(A)`**. -/
theorem mem_center_complex_tensor_iff (x : ℂ ⊗[ℝ] A) :
    x ∈ Subalgebra.center ℂ (ℂ ⊗[ℝ] A) ↔
      x ∈ (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) (Subalgebra.center ℝ A).val).range := by
  rw [← Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct]
  constructor
  · intro hx
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    exact (Subalgebra.mem_center_iff.1 hx _)
  · intro hx
    rw [Subalgebra.mem_center_iff]
    intro w
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
    | tmul c a =>
      rw [show c ⊗ₜ[ℝ] a = (c ⊗ₜ[ℝ] (1 : A)) * ((1 : ℂ) ⊗ₜ[ℝ] a) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], mul_assoc]
      have h1 : ((1 : ℂ) ⊗ₜ[ℝ] a) * x = x * ((1 : ℂ) ⊗ₜ[ℝ] a) :=
        (Subalgebra.mem_centralizer_iff _).1 hx _ ⟨a, rfl⟩
      rw [h1, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [show c ⊗ₜ[ℝ] (1 : A) = algebraMap ℂ (ℂ ⊗[ℝ] A) c by
        simp [Algebra.TensorProduct.algebraMap_apply]]
      exact Algebra.commutes c x

end Centre

variable (p q : ℕ)

local notation "𝔼" => finAppendLinearEquiv p q

/-- `ℂ ⊗ ℝ_{p,q}`, the complexified Clifford algebra `ℂ_{p,q}`. -/
abbrev ComplexSig := ℂ ⊗[ℝ] SigCliffordAlgebra p q

/-- `ℂ ⊗ Cl_{0,n}`. -/
abbrev ComplexEuc (n : ℕ) := ℂ ⊗[ℝ] EuclideanCliffordAlgebra n

theorem euclideanQuadraticForm_append (x : Fin p → ℝ) (y : Fin q → ℝ) :
    euclideanQuadraticForm (p + q) (𝔼 (x, y)) = -∑ i, x i * x i - ∑ j, y j * y j := by
  rw [euclideanQuadraticForm_eq_neg_sum_mul]
  change -∑ k, Fin.append x y k * Fin.append x y k = _
  rw [sum_mul_self_append]; ring

theorem polar_euclideanQuadraticForm_append (x : Fin p → ℝ) (y : Fin q → ℝ) :
    QuadraticMap.polar (euclideanQuadraticForm (p + q)) (𝔼 (x, 0)) (𝔼 (0, y)) = 0 := by
  rw [QuadraticMap.polar, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
    euclideanQuadraticForm_append, euclideanQuadraticForm_append, euclideanQuadraticForm_append]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero, zero_sub]
  ring

/-- The vectors of `ℝ^{p,q}` in `ℂ ⊗ Cl_{0,p+q}`: `(x, y) ↦ i ⊗ (x, 0) + 1 ⊗ (0, y)`. -/
def complexSigVector : ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] ComplexEuc (p + q) :=
  ((TensorProduct.mk ℝ ℂ _ I).comp ((ι (euclideanQuadraticForm (p + q))).comp
      ((𝔼).toLinearMap.comp (LinearMap.inl ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _)))) +
    ((TensorProduct.mk ℝ ℂ _ 1).comp ((ι (euclideanQuadraticForm (p + q))).comp
      ((𝔼).toLinearMap.comp (LinearMap.inr ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _))))

theorem complexSigVector_apply (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    complexSigVector p q v = I ⊗ₜ ι _ (𝔼 (v.1, 0)) + 1 ⊗ₜ ι _ (𝔼 (0, v.2)) := rfl

theorem complexSigVector_mul_self (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    complexSigVector p q v * complexSigVector p q v =
      algebraMap ℝ _ (sigQuadraticForm p q v) := by
  obtain ⟨x, y⟩ := v
  rw [complexSigVector_apply]
  have hxy := ι_mul_ι_add_swap (Q := euclideanQuadraticForm (p + q)) (𝔼 (x, 0)) (𝔼 (0, y))
  rw [polar_euclideanQuadraticForm_append, map_zero] at hxy
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ι_sq_scalar,
    euclideanQuadraticForm_append, mul_one, one_mul, I_mul_I]
  rw [add_assoc, ← add_assoc (I ⊗ₜ _), ← TensorProduct.tmul_add, add_comm (ι _ (𝔼 (0, y)) * _),
    hxy, TensorProduct.tmul_zero, zero_add, sigQuadraticForm_apply]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def,
    TensorProduct.neg_tmul]
  module

theorem polar_sigQuadraticForm_inl_inr (x : Fin p → ℝ) (y : Fin q → ℝ) :
    QuadraticMap.polar (sigQuadraticForm p q) (x, 0) (0, y) = 0 := by
  rw [QuadraticMap.polar, Prod.mk_add_mk, add_zero, zero_add, sigQuadraticForm_apply,
    sigQuadraticForm_apply, sigQuadraticForm_apply]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub]
  ring

/-- The vectors of `ℝ^{0,p+q}` in `ℂ ⊗ ℝ_{p,q}`: `z = (x, y) ↦ −i ⊗ (x, 0) + 1 ⊗ (0, y)`. -/
def complexEucVector : (Fin (p + q) → ℝ) →ₗ[ℝ] ComplexSig p q :=
  ((TensorProduct.mk ℝ ℂ _ (-I)).comp ((ι (sigQuadraticForm p q)).comp
      ((LinearMap.inl ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _).comp (𝔼).symm.toLinearMap))) +
    ((TensorProduct.mk ℝ ℂ _ 1).comp ((ι (sigQuadraticForm p q)).comp
      ((LinearMap.inr ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _).comp (𝔼).symm.toLinearMap)))

theorem complexEucVector_apply (z : Fin (p + q) → ℝ) :
    complexEucVector p q z = (-I) ⊗ₜ ι _ (((𝔼).symm z).1, 0) + 1 ⊗ₜ ι _ (0, ((𝔼).symm z).2) := rfl

theorem complexEucVector_mul_self (z : Fin (p + q) → ℝ) :
    complexEucVector p q z * complexEucVector p q z =
      algebraMap ℝ _ (euclideanQuadraticForm (p + q) z) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (𝔼).surjective z
  rw [complexEucVector_apply, LinearEquiv.symm_apply_apply, euclideanQuadraticForm_append]
  have hxy := ι_mul_ι_add_swap (Q := sigQuadraticForm p q) ((x, 0) : (Fin p → ℝ) × (Fin q → ℝ))
    (0, y)
  rw [polar_sigQuadraticForm_inl_inr, map_zero] at hxy
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ι_sq_scalar, mul_one,
    one_mul, neg_mul_neg, I_mul_I]
  rw [add_assoc, ← add_assoc ((-I) ⊗ₜ _), ← TensorProduct.tmul_add, add_comm (ι _ (0, y) * _),
    hxy, TensorProduct.tmul_zero, zero_add, sigQuadraticForm_apply, sigQuadraticForm_apply]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def,
    TensorProduct.neg_tmul]
  module

/-- `ℂ_{p,q} → ℂ ⊗ Cl_{0,p+q}`. -/
def complexSigHom : ComplexSig p q →ₐ[ℂ] ComplexEuc (p + q) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
    (CliffordAlgebra.lift _ ⟨complexSigVector p q, complexSigVector_mul_self p q⟩)
    fun _ _ => Algebra.commute_algebraMap_left _ _

/-- `ℂ ⊗ Cl_{0,p+q} → ℂ_{p,q}`. -/
def complexEucHom : ComplexEuc (p + q) →ₐ[ℂ] ComplexSig p q :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
    (CliffordAlgebra.lift _ ⟨complexEucVector p q, complexEucVector_mul_self p q⟩)
    fun _ _ => Algebra.commute_algebraMap_left _ _

theorem complexSigHom_tmul_ι (c : ℂ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    complexSigHom p q (c ⊗ₜ ι _ v) = (c ⊗ₜ 1) * complexSigVector p q v := by
  rw [complexSigHom]
  erw [Algebra.TensorProduct.lift_tmul, CliffordAlgebra.lift_ι_apply]
  rfl

theorem complexEucHom_tmul_ι (c : ℂ) (z : Fin (p + q) → ℝ) :
    complexEucHom p q (c ⊗ₜ ι _ z) = (c ⊗ₜ 1) * complexEucVector p q z := by
  rw [complexEucHom]
  erw [Algebra.TensorProduct.lift_tmul, CliffordAlgebra.lift_ι_apply]
  rfl

theorem complexEucHom_comp_complexSigHom :
    (complexEucHom p q).comp (complexSigHom p q) = AlgHom.id ℂ _ := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (CliffordAlgebra.hom_ext ?_)
  refine LinearMap.ext fun ⟨x, y⟩ => ?_
  change complexEucHom p q (complexSigHom p q (1 ⊗ₜ ι _ (x, y))) = 1 ⊗ₜ ι _ (x, y)
  rw [complexSigHom_tmul_ι, ← Algebra.TensorProduct.one_def, one_mul, complexSigVector_apply,
    map_add, complexEucHom_tmul_ι, complexEucHom_tmul_ι, complexEucVector_apply,
    complexEucVector_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simp only [Prod.mk_zero_zero, map_zero, TensorProduct.tmul_zero, add_zero, zero_add,
    Algebra.TensorProduct.tmul_mul_tmul, mul_neg, I_mul_I, neg_neg, one_mul]
  rw [← TensorProduct.tmul_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem complexSigHom_comp_complexEucHom :
    (complexSigHom p q).comp (complexEucHom p q) = AlgHom.id ℂ _ := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (CliffordAlgebra.hom_ext ?_)
  refine LinearMap.ext fun z => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (𝔼).surjective z
  change complexSigHom p q (complexEucHom p q (1 ⊗ₜ ι _ (𝔼 (x, y)))) = 1 ⊗ₜ ι _ (𝔼 (x, y))
  rw [complexEucHom_tmul_ι, ← Algebra.TensorProduct.one_def, one_mul, complexEucVector_apply,
    LinearEquiv.symm_apply_apply, map_add, complexSigHom_tmul_ι, complexSigHom_tmul_ι,
    complexSigVector_apply, complexSigVector_apply]
  simp only [Prod.mk_zero_zero, map_zero, TensorProduct.tmul_zero, add_zero, zero_add,
    Algebra.TensorProduct.tmul_mul_tmul, neg_mul, I_mul_I, neg_neg, one_mul]
  rw [← TensorProduct.tmul_add, ← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- **`ℂ_{p,q} ≅ ℂ ⊗ Cl_{0,p+q}`** [DSS92, I.3.2.2, p. 85]: the complexified Clifford algebra
depends only on `p + q`. -/
def complexSigEquiv : ComplexSig p q ≃ₐ[ℂ] ComplexEuc (p + q) :=
  AlgEquiv.ofAlgHom (complexSigHom p q) (complexEucHom p q)
    (complexSigHom_comp_complexEucHom p q) (complexEucHom_comp_complexSigHom p q)

/-- Transport along `n = n'`. -/
def complexEucCongr {n n' : ℕ} (h : n = n') : ComplexEuc n ≃ₐ[ℂ] ComplexEuc n' := by
  subst h; exact AlgEquiv.refl

/-- **`ℂ_{p,q} ≅ ℂ_{p',q'}` for `p + q = p' + q'`** [DSS92, I.3.2.2, p. 85]. -/
def complexSigEquivOfAddEq {p q p' q' : ℕ} (h : p + q = p' + q') :
    ComplexSig p q ≃ₐ[ℂ] ComplexSig p' q' :=
  ((complexSigEquiv p q).trans (complexEucCongr h)).trans (complexSigEquiv p' q').symm

/-- **`ℂ_{p,q} ≅ ℂ(2^m)` for `p + q = 2m`** [DSS92, I.3.2.2, I.3.5, pp. 85, 88]. -/
def complexSigMatrixEquiv {m : ℕ} (h : p + q = 2 * m) :
    ComplexSig p q ≃ₐ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  ((complexSigEquiv p q).trans (complexEucCongr h)).trans (complexCliffordEquiv m)

/-- **`ℂ_{p,q} ≅ ℂ(2^m) × ℂ(2^m)` for `p + q = 2m + 1`** [DSS92, I.3.2.2, I.3.5, pp. 85, 88]. -/
def complexSigMatrixOddEquiv {m : ℕ} (h : p + q = 2 * m + 1) :
    ComplexSig p q ≃ₐ[ℂ]
      Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ × Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  ((complexSigEquiv p q).trans (complexEucCongr h)).trans (complexCliffordOddEquiv m)

/-! ### The chirality operator -/

/-- **The chirality operator** `θ = i^ν e_N` of `ℂ_{p,q}`, `ν = n(n − 1)/2 + q` [DSS92, I.3.2.3,
p. 85]. -/
def complexSigChirality : ComplexSig p q :=
  (I ^ ((p + q).choose 2 + q)) ⊗ₜ sigPseudoscalar p q

/-- **`θ² = 1`** [DSS92, I.3.2.3, p. 85]. -/
theorem complexSigChirality_mul_self : complexSigChirality p q * complexSigChirality p q = 1 := by
  rw [complexSigChirality, Algebra.TensorProduct.tmul_mul_tmul, sigPseudoscalar_mul_self, ← pow_add,
    ← two_mul, pow_mul, I_sq, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Complex.real_smul]
  push_cast
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, ← Algebra.TensorProduct.one_def]

/-- For even `p + q`, `θ` anticommutes with the vectors [DSS92, I.3.2.3, p. 85]. -/
theorem tmul_ι_mul_complexSigChirality (h : Even (p + q)) (c : ℂ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    (c ⊗ₜ ι _ v) * complexSigChirality p q = -(complexSigChirality p q * (c ⊗ₜ ι _ v)) := by
  rw [complexSigChirality, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    ι_mul_sigPseudoscalar h, mul_comm c, TensorProduct.tmul_neg]

/-! ### The structure of `ℂ_{p,q}` -/


/-- **`Z(ℂ_{p,q}) = ℂ` for `p + q` even** [DSS92, I.3.4, p. 87]. -/
theorem center_complexSig_eq_bot_of_even (hn : Even (p + q)) :
    Subalgebra.center ℂ (ComplexSig p q) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (mem_center_complex_tensor_iff x).1 hx
  have hc := center_sigCliffordAlgebra_eq_bot_of_even hn
  clear hx
  induction y using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [map_add]
    exact add_mem hu hv
  | tmul c z =>
    have hz : (z : SigCliffordAlgebra p q) ∈ (⊥ : Subalgebra ℝ (SigCliffordAlgebra p q)) :=
      hc ▸ z.2
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 hz
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Subalgebra.coe_val, ← hr]
    rw [Algebra.mem_bot]
    refine ⟨c * r, ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one r, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Complex.real_smul, mul_comm]

/-- **`Z(ℂ_{p,q}) = ℂ ⊕ ℂ e_N` for `p + q` odd** [DSS92, I.3.4, p. 87]. -/
theorem mem_center_complexSig_iff_of_odd (hn : Odd (p + q)) (x : ComplexSig p q) :
    x ∈ Subalgebra.center ℂ (ComplexSig p q) ↔
      ∃ a b : ℂ, x = a ⊗ₜ 1 + b ⊗ₜ sigPseudoscalar p q := by
  rw [mem_center_complex_tensor_iff]
  constructor
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | add u v hu hv =>
      obtain ⟨a, b, hab⟩ := hu
      obtain ⟨a', b', hab'⟩ := hv
      refine ⟨a + a', b + b', ?_⟩
      rw [map_add, hab, hab', TensorProduct.add_tmul, TensorProduct.add_tmul]
      abel
    | tmul c z =>
      obtain ⟨r, s, hrs⟩ := (mem_center_sigCliffordAlgebra_iff_of_odd hn z).1 z.2
      refine ⟨c * r, c * s, ?_⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Subalgebra.coe_val, hrs, sigMonomial_univ_eq_sigPseudoscalar,
        Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Complex.real_smul]
      rw [mul_comm c, mul_comm c]
  · rintro ⟨a, b, rfl⟩
    refine ⟨a ⊗ₜ ⟨1, one_mem _⟩ + b ⊗ₜ ⟨sigPseudoscalar p q, sigPseudoscalar_mem_center hn⟩, ?_⟩
    simp [Algebra.TensorProduct.map_tmul]

/-- For `p + q` odd the chirality operator is central. -/
theorem complexSigChirality_mem_center (hn : Odd (p + q)) :
    complexSigChirality p q ∈ Subalgebra.center ℂ (ComplexSig p q) :=
  (mem_center_complexSig_iff_of_odd p q hn _).2 ⟨0, I ^ ((p + q).choose 2 + q), by
    rw [complexSigChirality, TensorProduct.zero_tmul, zero_add]⟩

/-! ### The idempotents `(1 ± θ)/2` -/

/-- `(1 + θ)/2`. -/
def complexSigIdempotentPlus : ComplexSig p q := (1 / 2 : ℂ) • (1 + complexSigChirality p q)

/-- `(1 − θ)/2`. -/
def complexSigIdempotentMinus : ComplexSig p q := (1 / 2 : ℂ) • (1 - complexSigChirality p q)

theorem complexSigIdempotentPlus_add_minus :
    complexSigIdempotentPlus p q + complexSigIdempotentMinus p q = 1 := by
  rw [complexSigIdempotentPlus, complexSigIdempotentMinus, ← smul_add]
  rw [show (1 + complexSigChirality p q) + (1 - complexSigChirality p q) = (2 : ℂ) • 1 by
    rw [two_smul]; abel, smul_smul]
  norm_num

/-- **`(1 ± θ)/2` are idempotents with product `0`** [DSS92, I.3.4, p. 87]. -/
theorem isIdempotentElem_complexSigIdempotentPlus :
    IsIdempotentElem (complexSigIdempotentPlus p q) := by
  have h := complexSigChirality_mul_self p q
  rw [IsIdempotentElem, complexSigIdempotentPlus, smul_mul_smul_comm, add_mul, mul_add, mul_add,
    h]
  simp only [one_mul, mul_one]
  rw [show (1 : ComplexSig p q) + complexSigChirality p q + (complexSigChirality p q + 1) =
    (2 : ℂ) • (1 + complexSigChirality p q) by rw [two_smul]; abel, smul_smul]
  norm_num

theorem isIdempotentElem_complexSigIdempotentMinus :
    IsIdempotentElem (complexSigIdempotentMinus p q) := by
  have h := complexSigChirality_mul_self p q
  rw [IsIdempotentElem, complexSigIdempotentMinus, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub,
    h]
  simp only [one_mul, mul_one]
  rw [show (1 : ComplexSig p q) - complexSigChirality p q - (complexSigChirality p q - 1) =
    (2 : ℂ) • (1 - complexSigChirality p q) by rw [two_smul]; abel, smul_smul]
  norm_num

theorem complexSigIdempotentPlus_mul_minus :
    complexSigIdempotentPlus p q * complexSigIdempotentMinus p q = 0 := by
  have h := complexSigChirality_mul_self p q
  rw [complexSigIdempotentPlus, complexSigIdempotentMinus, smul_mul_smul_comm, add_mul, mul_sub,
    mul_sub, h]
  simp only [one_mul, mul_one]
  rw [show (1 : ComplexSig p q) - complexSigChirality p q + (complexSigChirality p q - 1) = 0 by
    abel, smul_zero]

/-- For `p + q` odd, `(1 ± θ)/2` are central. -/
theorem complexSigIdempotentPlus_mem_center (hn : Odd (p + q)) :
    complexSigIdempotentPlus p q ∈ Subalgebra.center ℂ (ComplexSig p q) :=
  Subalgebra.smul_mem _ (add_mem (one_mem _) (complexSigChirality_mem_center p q hn)) _

theorem complexSigIdempotentMinus_mem_center (hn : Odd (p + q)) :
    complexSigIdempotentMinus p q ∈ Subalgebra.center ℂ (ComplexSig p q) :=
  Subalgebra.smul_mem _ (sub_mem (one_mem _) (complexSigChirality_mem_center p q hn)) _

/-- For even `p + q`, `e_N` commutes with the even subalgebra `ℝ⁺_{p,q}`. -/
theorem commute_sigPseudoscalar_of_mem_even (h : Even (p + q)) {x : SigCliffordAlgebra p q}
    (hx : x ∈ evenOdd (sigQuadraticForm p q) 0) : Commute (sigPseudoscalar p q) x := by
  induction x, hx using even_induction with
  | algebraMap r => exact Algebra.commutes r _ |>.symm
  | add x y _ _ hx hy => exact hx.add_right hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    refine Commute.mul_right ?_ hx
    have h1 := ι_mul_sigPseudoscalar h m₁
    have h2 := ι_mul_sigPseudoscalar h m₂
    unfold Commute SemiconjBy
    rw [← mul_assoc, ← neg_neg (sigPseudoscalar p q * ι _ m₁), ← h1, mul_assoc, neg_mul, mul_assoc,
      ← neg_neg (sigPseudoscalar p q * ι _ m₂), ← h2, mul_neg, neg_neg]

/-- **For even `p + q`, the chirality operator commutes with `ℂ ⊗ ℝ⁺_{p,q}`** [DSS92, I.3.4, p. 87],
so `(1 ± θ)/2` are central idempotents of the even subalgebra. -/
theorem commute_complexSigChirality_tmul (h : Even (p + q)) (c : ℂ) {x : SigCliffordAlgebra p q}
    (hx : x ∈ evenOdd (sigQuadraticForm p q) 0) : Commute (complexSigChirality p q) (c ⊗ₜ x) := by
  unfold Commute SemiconjBy
  rw [complexSigChirality, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    (commute_sigPseudoscalar_of_mem_even p q h hx).eq, mul_comm c]

theorem commute_complexSigIdempotentPlus_tmul (h : Even (p + q)) (c : ℂ)
    {x : SigCliffordAlgebra p q} (hx : x ∈ evenOdd (sigQuadraticForm p q) 0) :
    Commute (complexSigIdempotentPlus p q) (c ⊗ₜ x) :=
  ((Commute.one_left _).add_left (commute_complexSigChirality_tmul p q h c hx)).smul_left _

theorem commute_complexSigIdempotentMinus_tmul (h : Even (p + q)) (c : ℂ)
    {x : SigCliffordAlgebra p q} (hx : x ∈ evenOdd (sigQuadraticForm p q) 0) :
    Commute (complexSigIdempotentMinus p q) (c ⊗ₜ x) :=
  ((Commute.one_left _).sub_left (commute_complexSigChirality_tmul p q h c hx)).smul_left _

/-! ### The bar-map -/

/-- The conjugation `a ↦ ā` of `ℝ_{p,q}`, reversion after the main involution. -/
def sigConj : SigCliffordAlgebra p q →ₗ[ℝ] SigCliffordAlgebra p q :=
  reverse.comp (involute : SigCliffordAlgebra p q →ₐ[ℝ] _).toLinearMap

theorem sigConj_mul (a b : SigCliffordAlgebra p q) :
    sigConj p q (a * b) = sigConj p q b * sigConj p q a := by
  simp [sigConj, reverse.map_mul]

theorem sigConj_sigConj (a : SigCliffordAlgebra p q) : sigConj p q (sigConj p q a) = a := by
  simp [sigConj, reverse_involute_commute.eq, reverse_reverse]

/-- **The bar-map** `c ⊗ a ↦ c̄ ⊗ ā` of `ℂ_{p,q}` [DSS92, I.3.3.1, p. 86]. -/
def complexSigBar : ComplexSig p q →ₗ[ℝ] ComplexSig p q :=
  TensorProduct.map Complex.conjAe.toLinearMap (sigConj p q)

theorem complexSigBar_tmul (c : ℂ) (a : SigCliffordAlgebra p q) :
    complexSigBar p q (c ⊗ₜ a) = (starRingEnd ℂ c) ⊗ₜ sigConj p q a := rfl

/-- **The bar-map is an anti-automorphism** [DSS92, I.3.3.1, p. 86]: `(xy)‾ = ȳ x̄`. -/
theorem complexSigBar_mul (x y : ComplexSig p q) :
    complexSigBar p q (x * y) = complexSigBar p q y * complexSigBar p q x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, mul_add]
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, add_mul]
    | tmul d b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, complexSigBar_tmul, complexSigBar_tmul,
        complexSigBar_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_comm, sigConj_mul]

/-- **The bar-map is an involution**. -/
theorem complexSigBar_complexSigBar (x : ComplexSig p q) :
    complexSigBar p q (complexSigBar p q x) = x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul c a => rw [complexSigBar_tmul, complexSigBar_tmul, Complex.conj_conj, sigConj_sigConj]

/-- **The bar-map is antilinear**: `(c x)‾ = c̄ x̄`. -/
theorem complexSigBar_smul (c : ℂ) (x : ComplexSig p q) :
    complexSigBar p q (c • x) = starRingEnd ℂ c • complexSigBar p q x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
  | tmul d a =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, complexSigBar_tmul, complexSigBar_tmul, map_mul,
      TensorProduct.smul_tmul', smul_eq_mul]

/-- On the vectors, `(c ⊗ v)‾ = −c̄ ⊗ v`. -/
theorem complexSigBar_tmul_ι (c : ℂ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    complexSigBar p q (c ⊗ₜ ι _ v) = -((starRingEnd ℂ c) ⊗ₜ ι _ v) := by
  rw [complexSigBar_tmul, sigConj, LinearMap.comp_apply, AlgHom.toLinearMap_apply, involute_ι,
    map_neg, reverse_ι, TensorProduct.tmul_neg]

end CliffordAnalysis
