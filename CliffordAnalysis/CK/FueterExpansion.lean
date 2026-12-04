/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.RightEquivalence

/-!
# The Fueter expansion with coefficients on the right

Classically, a CK-monogenic polynomial of degree `d` is written

`F = ∑_{|α| = d} F_α a_α`,

with the Clifford numbers `a_α` multiplying **on the right** of the Fueter monomials, and the
coefficients are unique.  The library had the ingredients — an explicit real basis of the
boundary space and the CK isomorphism — but no statement of this form: the real basis is indexed
by *pairs* (Clifford basis element, exponent), which is a basis over `ℝ`, not the classical
expansion over the Clifford numbers.

This file proves both halves, first on the boundary and then transported:

* `homogeneousClifford_rightExpansion` and `exists_unique_homogeneousClifford_rightExpansion` —
  a degree-`d` homogeneous boundary polynomial is `∑_α x^α a_α`, uniquely, with the coefficients
  given explicitly by `homogeneousCliffordRightCoeff`;
* `ckFueter_rightExpansion` and `exists_unique_ckFueter_rightExpansion` — a degree-`d`
  CK-monogenic polynomial is `∑_α F_{1,α} a_α`, uniquely, where `F_{1,α} = CK(x^α)` is the
  Fueter monomial and the coefficients `ckFueterCoeff` are those of its boundary datum.

The coefficients are therefore not merely asserted to exist: both expansions name them, and the
CK ones are by definition the monomial coefficients of `ckBoundaryEval F`.

## How uniqueness is obtained

Surjectivity of the assembly map is the real basis expansion, regrouped: the real basis vector
at `(S, α)` is `e_S x^α`, and collecting the `S` for fixed `α` produces the Clifford coefficient.
Injectivity is then free, by counting: the assembly map is a surjection between real vector
spaces of the same finite dimension, `#{α} · 2^n` on both sides.  No separate independence
argument is needed.

## What this is not

`F_{1,α}` here is `CK(x^α)`, the CK extension of the monomial, not by definition the symmetrized
ambient product `V_α` of `CK/Symmetrized.lean`; this file says nothing about the latter.
`CK/SymmetrizedGeneral.lean` proves `V_α = CK(x^α)` for every `α`, and `CK/FueterClassical.lean`
restates the expansion below in terms of `V_α`, which is then the classical Fueter expansion
verbatim.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

/-- Exponent vectors of fixed degree form a finite type; this makes them an index of finite
sums.  Classical, since the underlying `Finite` instance is. -/
noncomputable instance homogeneousExponentFintype (n d : ℕ) :
    Fintype (HomogeneousExponent n d) :=
  Fintype.ofFinite _

/-! ## The boundary expansion -/

/-- The assembled sum is homogeneous of degree `d`, since each summand is a degree-`d` monomial
with a constant Clifford coefficient. -/
theorem homogeneousCliffordRightAssembly_mem
    {n d : ℕ} (a : HomogeneousExponent n d → EuclideanCliffordAlgebra n) :
    ∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul (a α) (MvPolynomial.monomial α.1 1) ∈
      homogeneousCliffordSubmodule n d := by
  refine Submodule.sum_mem _ fun α _ => ?_
  refine CliffordPolynomial.tmul_mem_homogeneous (a α) ?_
  exact MvPolynomial.isHomogeneous_monomial _ α.2

/-- Assemble a family of Clifford coefficients into `∑_α x^α a_α`. -/
def homogeneousCliffordRightAssembly (n d : ℕ) :
    (HomogeneousExponent n d → EuclideanCliffordAlgebra n) →ₗ[ℝ]
      HomogeneousCliffordPolynomial n d where
  toFun a := ⟨∑ α : HomogeneousExponent n d,
      CliffordPolynomial.tmul (a α) (MvPolynomial.monomial α.1 1),
    homogeneousCliffordRightAssembly_mem a⟩
  map_add' a b := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => TensorProduct.add_tmul _ _ _
  map_smul' c a := by
    refine Subtype.ext ?_
    show ∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul (c • a α) (MvPolynomial.monomial α.1 1) =
      c • ∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul (a α) (MvPolynomial.monomial α.1 1)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ => TensorProduct.smul_tmul' c (a α) _

/-- Value of the assembly map; true by `rfl`, since the map is *defined* as that sum with the
homogeneity proof attached. -/
@[simp]
theorem homogeneousCliffordRightAssembly_apply
    {n d : ℕ} (a : HomogeneousExponent n d → EuclideanCliffordAlgebra n) :
    (homogeneousCliffordRightAssembly n d a).1 =
      ∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul (a α) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- **The coefficients of the right expansion, read off the real monomial basis.**  For a fixed
exponent `α`, collect the Clifford basis elements appearing with it.  Nothing here is a choice:
`homogeneousCliffordRightCoeff_unique` says these are the only coefficients that work. -/
noncomputable def homogeneousCliffordRightCoeff
    (n d : ℕ) (f : HomogeneousCliffordPolynomial n d)
    (α : HomogeneousExponent n d) : EuclideanCliffordAlgebra n :=
  ∑ s : Finset (Fin n),
    (homogeneousCliffordMonomialBasis n d).repr f (s, α) • euclideanCliffordBasis n s

/-- Assembling the coefficients returns the polynomial: the real monomial basis, regrouped by
exponent. -/
theorem homogeneousCliffordRightAssembly_rightCoeff
    (n d : ℕ) (f : HomogeneousCliffordPolynomial n d) :
    homogeneousCliffordRightAssembly n d (homogeneousCliffordRightCoeff n d f) = f := by
  classical
  refine Subtype.ext ?_
  rw [homogeneousCliffordRightAssembly_apply]
  simp only [homogeneousCliffordRightCoeff]
  have hsum : ∀ α : HomogeneousExponent n d,
      CliffordPolynomial.tmul
          (∑ s : Finset (Fin n),
            (homogeneousCliffordMonomialBasis n d).repr f (s, α) • euclideanCliffordBasis n s)
          (MvPolynomial.monomial α.1 1) =
        ∑ s : Finset (Fin n),
          (homogeneousCliffordMonomialBasis n d).repr f (s, α) •
            ((homogeneousCliffordMonomialBasis n d) (s, α)).1 := by
    intro α
    show (∑ s : Finset (Fin n),
        (homogeneousCliffordMonomialBasis n d).repr f (s, α) • euclideanCliffordBasis n s)
        ⊗ₜ[ℝ] (MvPolynomial.monomial α.1 1 : MvPolynomial (Fin n) ℝ) = _
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [homogeneousCliffordMonomialBasis_apply]
    exact TensorProduct.smul_tmul' _ _ _
  calc
    ∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul
          (∑ s : Finset (Fin n),
            (homogeneousCliffordMonomialBasis n d).repr f (s, α) • euclideanCliffordBasis n s)
          (MvPolynomial.monomial α.1 1)
        = ∑ α : HomogeneousExponent n d, ∑ s : Finset (Fin n),
            (homogeneousCliffordMonomialBasis n d).repr f (s, α) •
              ((homogeneousCliffordMonomialBasis n d) (s, α)).1 :=
          Finset.sum_congr rfl fun α _ => hsum α
    _ = ∑ s : Finset (Fin n), ∑ α : HomogeneousExponent n d,
            (homogeneousCliffordMonomialBasis n d).repr f (s, α) •
              ((homogeneousCliffordMonomialBasis n d) (s, α)).1 := Finset.sum_comm
    _ = (∑ i : Finset (Fin n) × HomogeneousExponent n d,
            (homogeneousCliffordMonomialBasis n d).repr f i •
              (homogeneousCliffordMonomialBasis n d) i).1 := by
          rw [Fintype.sum_prod_type]
          push_cast
          rfl
    _ = f.1 := by rw [Module.Basis.sum_repr (homogeneousCliffordMonomialBasis n d) f]

/-- Assembly is surjective, with `homogeneousCliffordRightCoeff` as the explicit section. -/
theorem homogeneousCliffordRightAssembly_surjective (n d : ℕ) :
    Function.Surjective (homogeneousCliffordRightAssembly n d) :=
  fun f => ⟨homogeneousCliffordRightCoeff n d f, homogeneousCliffordRightAssembly_rightCoeff n d f⟩

/-- Assembly is injective, by counting: both sides have real dimension `#{α} · 2 ^ n`. -/
theorem homogeneousCliffordRightAssembly_injective (n d : ℕ) :
    Function.Injective (homogeneousCliffordRightAssembly n d) := by
  classical
  have hdim :
      Module.finrank ℝ (HomogeneousExponent n d → EuclideanCliffordAlgebra n) =
        Module.finrank ℝ (HomogeneousCliffordPolynomial n d) := by
    rw [Module.finrank_pi_fintype ℝ, finrank_homogeneousCliffordPolynomial,
      Nat.card_prod, Nat.card_eq_fintype_card (α := Finset (Fin n)),
      Nat.card_eq_fintype_card (α := HomogeneousExponent n d), Fintype.card_finset,
      Fintype.card_fin]
    simp [finrank_euclideanCliffordAlgebra, mul_comm]
  have key :
      Function.Injective (homogeneousCliffordRightAssembly n d) ↔
        Function.Surjective (homogeneousCliffordRightAssembly n d) :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := HomogeneousExponent n d → EuclideanCliffordAlgebra n)
      (V₂ := HomogeneousCliffordPolynomial n d)
      (f := homogeneousCliffordRightAssembly n d) hdim
  exact key.mpr (homogeneousCliffordRightAssembly_surjective n d)

/-- **The boundary expansion, explicitly.**  A degree-`d` homogeneous boundary polynomial is
the sum of its monomials against the coefficients `homogeneousCliffordRightCoeff`. -/
theorem homogeneousClifford_rightExpansion
    {n d : ℕ} (f : HomogeneousCliffordPolynomial n d) :
    f.1 = ∑ α : HomogeneousExponent n d,
      CliffordPolynomial.tmul (homogeneousCliffordRightCoeff n d f α)
        (MvPolynomial.monomial α.1 1) :=
  (congrArg Subtype.val (homogeneousCliffordRightAssembly_rightCoeff n d f)).symm

/-- The coefficients are unique: any family with the same assembled sum is
`homogeneousCliffordRightCoeff`. -/
theorem homogeneousCliffordRightCoeff_unique
    {n d : ℕ} (f : HomogeneousCliffordPolynomial n d)
    (a : HomogeneousExponent n d → EuclideanCliffordAlgebra n)
    (ha : f.1 = ∑ α : HomogeneousExponent n d,
      CliffordPolynomial.tmul (a α) (MvPolynomial.monomial α.1 1)) :
    a = homogeneousCliffordRightCoeff n d f := by
  refine homogeneousCliffordRightAssembly_injective n d ?_
  rw [homogeneousCliffordRightAssembly_rightCoeff]
  exact Subtype.ext ha.symm

/-- **Every homogeneous boundary polynomial has a unique expansion with Clifford coefficients on
the right of the monomials**, namely `homogeneousCliffordRightCoeff`. -/
theorem exists_unique_homogeneousClifford_rightExpansion
    {n d : ℕ} (f : HomogeneousCliffordPolynomial n d) :
    ∃! a : HomogeneousExponent n d → EuclideanCliffordAlgebra n,
      f.1 = ∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul (a α) (MvPolynomial.monomial α.1 1) :=
  ⟨homogeneousCliffordRightCoeff n d f, homogeneousClifford_rightExpansion f,
    fun a ha => homogeneousCliffordRightCoeff_unique f a ha⟩

/-! ## The Fueter expansion -/

/-- The CK extension of a monomial is the Fueter monomial with coefficient `1`. -/
theorem ckExtension_monomial_eq_ckFueterMonomial
    {n : ℕ} (α : Fin n →₀ ℕ) :
    ckExtension (CliffordPolynomial.tmul 1 (MvPolynomial.monomial α 1)) =
      ckFueterMonomial 1 α :=
  rfl

/-- Extending an assembled boundary expansion term by term: the CK extension is right
Clifford-linear, so the coefficients stay on the right of the Fueter monomials. -/
theorem ckExtension_homogeneousCliffordRightAssembly
    {n d : ℕ} (c : HomogeneousExponent n d → EuclideanCliffordAlgebra n) :
    ckExtension (∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul (c α) (MvPolynomial.monomial α.1 1)) =
      ∑ α : HomogeneousExponent n d, ckRightMul (c α) (ckFueterMonomial 1 α.1) := by
  have hmap :
      ckExtensionRealLinearMap (∑ α : HomogeneousExponent n d,
          CliffordPolynomial.tmul (c α) (MvPolynomial.monomial α.1 1)) =
        ∑ α : HomogeneousExponent n d,
          ckExtensionRealLinearMap
            (CliffordPolynomial.tmul (c α) (MvPolynomial.monomial α.1 1)) :=
    map_sum _ _ _
  simp only [ckExtensionRealLinearMap_apply] at hmap
  rw [hmap]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hright : CliffordPolynomial.tmul (c α) (MvPolynomial.monomial α.1 1) =
      polynomialRightMul (c α) (CliffordPolynomial.tmul 1 (MvPolynomial.monomial α.1 1)) := by
    rw [polynomialRightMul_tmul, one_mul]
  rw [hright, ckExtension_ckRightMul, ckExtension_monomial_eq_ckFueterMonomial]

/-- The boundary datum of a homogeneous CK-monogenic polynomial, bundled with its degree. -/
def ckMonogenicBoundaryDatum {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    HomogeneousCliffordPolynomial n d :=
  ⟨ckBoundaryEval F.1,
    ckBoundaryEval_mem_homogeneous ((mem_homogeneousCKMonogenicSubmodule F.1).mp F.2).1⟩

/-- **The Fueter coefficients**: the coefficients of the boundary datum in the monomial
expansion.  They are the boundary Taylor coefficients, not an abstract choice. -/
noncomputable def ckFueterCoeff
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d))
    (α : HomogeneousExponent n d) : EuclideanCliffordAlgebra n :=
  homogeneousCliffordRightCoeff n d (ckMonogenicBoundaryDatum F) α

/-- **The Fueter expansion, explicitly.**  A degree-`d` CK-monogenic polynomial is the sum of
its Fueter monomials against the Clifford coefficients of its boundary datum, on the right. -/
theorem ckFueter_rightExpansion
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    F.1 = ∑ α : HomogeneousExponent n d,
      ckRightMul (ckFueterCoeff F α) (ckFueterMonomial 1 α.1) := by
  have hF : F.1 = ckExtension (ckMonogenicBoundaryDatum F).1 :=
    eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F.1
      ((mem_homogeneousCKMonogenicSubmodule F.1).mp F.2).2
  rw [hF, homogeneousClifford_rightExpansion (ckMonogenicBoundaryDatum F),
    ckExtension_homogeneousCliffordRightAssembly]
  rfl

/-- **The Fueter expansion.**  Every degree-`d` CK-monogenic polynomial is uniquely a sum of
Fueter monomials with Clifford coefficients on the right, and the coefficients are
`ckFueterCoeff`.

The coefficients are the boundary ones by construction: `ckFueterCoeff` is defined as the
monomial coefficients of `ckBoundaryEval F`. -/
theorem exists_unique_ckFueter_rightExpansion
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    ∃! a : HomogeneousExponent n d → EuclideanCliffordAlgebra n,
      F.1 = ∑ α : HomogeneousExponent n d,
        ckRightMul (a α) (ckFueterMonomial 1 α.1) := by
  refine ⟨ckFueterCoeff F, ckFueter_rightExpansion F, fun c hc => ?_⟩
  refine homogeneousCliffordRightCoeff_unique (ckMonogenicBoundaryDatum F) c ?_
  have hF : F.1 = ckExtension (ckMonogenicBoundaryDatum F).1 :=
    eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F.1
      ((mem_homogeneousCKMonogenicSubmodule F.1).mp F.2).2
  have hfc : ckExtension (ckMonogenicBoundaryDatum F).1 =
      ckExtension (∑ α : HomogeneousExponent n d,
        CliffordPolynomial.tmul (c α) (MvPolynomial.monomial α.1 1)) := by
    rw [ckExtension_homogeneousCliffordRightAssembly, ← hc, hF]
  have hbdry := congrArg ckBoundaryEval hfc
  rwa [ckBoundaryEval_ckExtension, ckBoundaryEval_ckExtension] at hbdry

end CliffordAnalysis
