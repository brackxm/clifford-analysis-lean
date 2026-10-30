/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Product

/-!
# The CK/Fueter algebra of polynomial monogenics

The CK/Fueter product is associative and bilinear, and the CK extension of the
boundary unit is a two-sided identity for it on CK-monogenic polynomials.  On
the real subspace `ckMonogenicSubmodule n` of polynomial CK-monogenic solutions
these facts assemble into an associative unital `ℝ`-algebra structure, and
boundary evaluation upgrades to an algebra equivalence

`ckMonogenicSubmodule n ≃ₐ[ℝ] CliffordPolynomial n`.

The multiplication installed here is the CK/Fueter product `ckProduct`, *not*
the ambient pointwise product of `CKPolynomial n`; the latter does not preserve
monogenicity, which is precisely why the transported product is needed.

The product is not commutative, but it commutes on two solutions whose restrictions to
`x₀ = 0` commute (`ckProduct_comm_of_commute`, [BDS82, 14.12 (ii)]); so the Fueter variables
`zᵢ = CK(xᵢ)` commute (`ckProduct_ckFueterVariable_comm`, [BDS82, 14.13.2]).
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The CK/Fueter product as multiplication on polynomial CK-monogenic
solutions.  It lands in the subspace because every CK product is monogenic.

**Warning: the coercion to `CKPolynomial n` is not multiplicative.**
`ckMonogenicSubmodule n` is a `Submodule ℝ (CKPolynomial n)` and `CKPolynomial n`
is itself a ring, but this instance installs `ckProduct` — *not* the restriction
of the ambient pointwise product — as `*`.  Hence

`↑(F * G) = ckProduct ↑F ↑G ≠ ↑F * ↑G`

in general, and both sides typecheck.  This is not a `SubringClass` and never
was, so no instance diamond arises; the hazard is purely that `*` on a subobject
of a ring means something other than that ring's product.  The simp lemma
`ckMonogenic_coe_mul` below rewrites in that direction silently, so a `simp` call
will quietly move between the two readings.  The failure is witnessed concretely
by `CliffordAnalysis.Examples.coe_mul_ne_mul_coe` in
`CliffordAnalysis/Examples/AmbientProduct.lean`, which exhibits two Fueter
variables in two spatial dimensions whose CK product and ambient product differ.
The reason the transported product is needed at all is that the ambient product
does not preserve monogenicity — also witnessed there, by
`Examples.ckDirac_ambient_mul_ne_zero`. -/
instance ckMonogenicMul (n : ℕ) : Mul (ckMonogenicSubmodule n) :=
  ⟨fun F G =>
    ⟨ckProduct F.1 G.1, mem_ckMonogenicSubmodule.mpr (ckDirac_ckProduct F.1 G.1)⟩⟩

/-- The CK extension of the boundary unit as the identity of the CK/Fueter
algebra.

Unlike multiplication (see `ckMonogenicMul`), the unit is not a second semantic trap:
`ckProductOne n = ckExtension 1` coincides with the ambient `(1 : CKPolynomial n)`
(`ckProductOne_eq_one`), since `D̲ 1 = 0` makes the CK series terminate at order zero, so the
coercion of this unit is the ambient unit (`ckMonogenic_coe_one_eq_one`).  That is a fact about
this one element; it does not make the coercion multiplicative. -/
instance ckMonogenicOne (n : ℕ) : One (ckMonogenicSubmodule n) :=
  ⟨⟨ckProductOne n, mem_ckMonogenicSubmodule.mpr (ckDirac_ckExtension _)⟩⟩

/-- Natural powers for the CK/Fueter product, transported from the boundary. -/
instance ckMonogenicPow (n : ℕ) : Pow (ckMonogenicSubmodule n) ℕ :=
  ⟨fun F k => ckExtensionLinearEquiv n (ckBoundaryEval F.1 ^ k)⟩

/-- Natural number literals, transported from the boundary. -/
instance ckMonogenicNatCast (n : ℕ) : NatCast (ckMonogenicSubmodule n) :=
  ⟨fun k => ckExtensionLinearEquiv n (k : CliffordPolynomial n)⟩

/-- Integer literals, transported from the boundary. -/
instance ckMonogenicIntCast (n : ℕ) : IntCast (ckMonogenicSubmodule n) :=
  ⟨fun k => ckExtensionLinearEquiv n (k : CliffordPolynomial n)⟩

/-- The coercion of a CK/Fueter product is the `ckProduct` of the coercions.

Read the direction carefully: this rewrites `↑(F * G)` to `ckProduct ↑F ↑G`, and
**not** to `↑F * ↑G`, which is a genuinely different element of the ring
`CKPolynomial n` (`CliffordAnalysis.Examples.coe_mul_ne_mul_coe`).  Because this
is a `@[simp]` lemma, any `simp` call moves silently between the two readings.

The equation itself is `rfl`, since `ckMonogenicMul` is defined by it; what is worth
reading is the direction, not the proof. -/
@[simp]
theorem ckMonogenic_coe_mul
    {n : ℕ} (F G : ckMonogenicSubmodule n) :
    ((F * G : ckMonogenicSubmodule n) : CKPolynomial n) =
      ckProduct F.1 G.1 :=
  rfl

/-- The coercion of the ring unit is `ckProductOne`, by `rfl`: the transported unit.  Unlike
`ckMonogenic_coe_mul`, it agrees with the unit of `CKPolynomial n`; see
`ckMonogenic_coe_one_eq_one`. -/
@[simp]
theorem ckMonogenic_coe_one
    (n : ℕ) :
    ((1 : ckMonogenicSubmodule n) : CKPolynomial n) = ckProductOne n :=
  rfl

/-- **The coercion of the CK/Fueter unit is the ambient unit** `1 : CKPolynomial n`.  The
coercion preserves `1` although it does not preserve `*` (`coe_mul_ne_mul_coe`). -/
theorem ckMonogenic_coe_one_eq_one
    (n : ℕ) :
    ((1 : ckMonogenicSubmodule n) : CKPolynomial n) = 1 :=
  ckProductOne_eq_one n

/-- The coercion of a transported power.

**The same direction hazard as `ckMonogenic_coe_mul`, and the sharper one.**
This rewrites `↑(F ^ k)` to `ckExtension (ckBoundaryEval ↑F ^ k)` — the power
taken on the *boundary* and re-extended — and **not** to `(↑F) ^ k`, the power
in the ring `CKPolynomial n`.  Those differ for the same reason `ckProduct ↑F ↑G`
differs from `↑F * ↑G` (`CliffordAnalysis.Examples.coe_mul_ne_mul_coe`), and
because this is a `@[simp]` lemma any `simp` call moves silently between them.

Unlike `ckMonogenic_coe_natCast` and `ckMonogenic_coe_intCast` below, which are
harmless because `ckExtension` fixes the constants, this one is a genuine trap:
`k ≥ 2` really does take the boundary route. -/
@[simp]
theorem ckMonogenic_coe_pow
    {n : ℕ} (F : ckMonogenicSubmodule n) (k : ℕ) :
    ((F ^ k : ckMonogenicSubmodule n) : CKPolynomial n) =
      ckExtension (ckBoundaryEval F.1 ^ k) :=
  ckExtensionLinearEquiv_apply _

/-- The coercion of a natural-number cast.  Safe, unlike `ckMonogenic_coe_pow`:
`ckExtension` is the identity on constants, so the transported and ambient
readings agree here. -/
@[simp]
theorem ckMonogenic_coe_natCast
    (n : ℕ) (k : ℕ) :
    ((k : ckMonogenicSubmodule n) : CKPolynomial n) =
      ckExtension (k : CliffordPolynomial n) :=
  ckExtensionLinearEquiv_apply _

/-- The coercion of an integer cast.  Safe, for the same reason as
`ckMonogenic_coe_natCast`. -/
@[simp]
theorem ckMonogenic_coe_intCast
    (n : ℕ) (k : ℤ) :
    ((k : ckMonogenicSubmodule n) : CKPolynomial n) =
      ckExtension (k : CliffordPolynomial n) :=
  ckExtensionLinearEquiv_apply _

/-- Boundary evaluation of polynomial CK-monogenic solutions, as a bare
function.  This is the injection along which the boundary ring structure is
pulled back. -/
def ckMonogenicBoundary (n : ℕ) :
    ckMonogenicSubmodule n → CliffordPolynomial n :=
  fun F => ckBoundaryEval F.1

theorem ckMonogenicBoundary_injective (n : ℕ) :
    Function.Injective (ckMonogenicBoundary n) :=
  ckBoundaryEvalMonogenicLinearMap_injective n

/-- Polynomial CK-monogenic solutions form a ring under the CK/Fueter product,
pulled back along boundary evaluation.

**Warning: this is not a subring of `CKPolynomial n`.**  Its multiplication is
the one from `ckMonogenicMul`, i.e. `ckProduct`, so the coercion to
`CKPolynomial n` is additive and `ℝ`-linear but *not* multiplicative; see the
docstring of `ckMonogenicMul` and the counterexample
`CliffordAnalysis.Examples.coe_mul_ne_mul_coe`. -/
instance ckMonogenicRing (n : ℕ) : Ring (ckMonogenicSubmodule n) :=
  Function.Injective.ring (ckMonogenicBoundary n)
    (ckMonogenicBoundary_injective n)
    (by simp [ckMonogenicBoundary])
    (by simp [ckMonogenicBoundary, ckProductOne])
    (fun F G => by simp [ckMonogenicBoundary])
    (fun F G => by simp [ckMonogenicBoundary])
    (fun F => by simp [ckMonogenicBoundary])
    (fun F G => by simp [ckMonogenicBoundary])
    (fun k F => by
      simp only [ckMonogenicBoundary, AddSubmonoidClass.coe_nsmul, map_nsmul])
    (fun k F => by
      simp only [ckMonogenicBoundary, AddSubgroupClass.coe_zsmul, map_zsmul])
    (fun F k => by simp [ckMonogenicBoundary])
    (fun k => by simp [ckMonogenicBoundary])
    (fun k => by simp [ckMonogenicBoundary])

/-- The ring multiplication on polynomial CK-monogenic solutions is the CK/Fueter
product.  True by `rfl`: `ckMonogenicMul` is *defined* by this formula and
`ckMonogenicRing` transports it unchanged.  The content sits in the second component,
the closure proof `ckDirac_ckProduct`, not in the equation. -/
theorem ckMonogenic_mul_def
    {n : ℕ} (F G : ckMonogenicSubmodule n) :
    (F * G : ckMonogenicSubmodule n) =
      ⟨ckProduct F.1 G.1,
        mem_ckMonogenicSubmodule.mpr (ckDirac_ckProduct F.1 G.1)⟩ :=
  rfl

/-- The ring unit of polynomial CK-monogenic solutions is the CK extension of the boundary
unit.  True by `rfl`: `ckMonogenicOne` is *defined* by this formula.  That it agrees with
the ambient `(1 : CKPolynomial n)` is `ckMonogenic_coe_one_eq_one`, from `ckProductOne_eq_one`;
see the docstring of `ckMonogenicOne`. -/
theorem ckMonogenic_one_def
    (n : ℕ) :
    (1 : ckMonogenicSubmodule n) =
      ⟨ckProductOne n, mem_ckMonogenicSubmodule.mpr (ckDirac_ckExtension _)⟩ :=
  rfl

/-- Polynomial CK-monogenic solutions form a real algebra: the CK/Fueter
product is real-bilinear.

**Warning: this is not a subalgebra of `CKPolynomial n`.**  As in
`ckMonogenicMul` and `ckMonogenicRing`, the product is `ckProduct` and the
coercion to `CKPolynomial n` does not commute with multiplication; see
`CliffordAnalysis.Examples.coe_mul_ne_mul_coe`. -/
instance ckMonogenicAlgebra (n : ℕ) : Algebra ℝ (ckMonogenicSubmodule n) :=
  Algebra.ofModule
    (fun c F G =>
      ckMonogenicBoundary_injective n (by
        simp [ckMonogenicBoundary, smul_mul_assoc]))
    (fun c F G =>
      ckMonogenicBoundary_injective n (by
        simp [ckMonogenicBoundary, mul_smul_comm]))

/-- Boundary evaluation upgrades the linear equivalence of `LinearEquivalence`
to an algebra equivalence: the CK/Fueter product is exactly transported
boundary multiplication. -/
def ckBoundaryAlgEquiv (n : ℕ) :
    ckMonogenicSubmodule n ≃ₐ[ℝ] CliffordPolynomial n :=
  AlgEquiv.ofLinearEquiv (ckBoundaryLinearEquiv n)
    (by simp [ckProductOne])
    (fun F G => by simp)

/-- The algebra equivalence has boundary evaluation as its underlying value, by `rfl`:
`AlgEquiv.ofLinearEquiv` changes no value.  Multiplicativity of that value is the
content, and it is supplied as a field. -/
@[simp]
theorem ckBoundaryAlgEquiv_apply
    {n : ℕ} (F : ckMonogenicSubmodule n) :
    ckBoundaryAlgEquiv n F = ckBoundaryEval F.1 :=
  rfl

/-- The finite CK extension, as an algebra equivalence from boundary
polynomials onto polynomial CK-monogenic solutions. -/
def ckExtensionAlgEquiv (n : ℕ) :
    CliffordPolynomial n ≃ₐ[ℝ] ckMonogenicSubmodule n :=
  (ckBoundaryAlgEquiv n).symm

@[simp]
theorem ckExtensionAlgEquiv_apply
    {n : ℕ} (f : CliffordPolynomial n) :
    (ckExtensionAlgEquiv n f : CKPolynomial n) = ckExtension f :=
  ckExtensionLinearEquiv_apply f

/-- **The CK product commutes when the restrictions commute** [BDS82, 14.12 (ii)]: if
`F(0, ·)` and `G(0, ·)` commute, then `F ⊙ G = G ⊙ F`. -/
theorem ckProduct_comm_of_commute {n : ℕ} {F G : CKPolynomial n}
    (h : Commute (ckBoundaryEval F) (ckBoundaryEval G)) : ckProduct F G = ckProduct G F := by
  rw [ckProduct, ckProduct, h.eq]

/-- **The Fueter variables commute under the CK product** [BDS82, 14.13.2]: `zᵢ ⊙ zⱼ = zⱼ ⊙ zᵢ`,
their restrictions `xᵢ`, `xⱼ` being real. -/
theorem ckProduct_ckFueterVariable_comm {n : ℕ} (i j : Fin n) :
    ckProduct (ckFueterVariable i) (ckFueterVariable j) =
      ckProduct (ckFueterVariable j) (ckFueterVariable i) := by
  refine ckProduct_comm_of_commute ?_
  rw [ckBoundaryEval_ckFueterVariable, ckBoundaryEval_ckFueterVariable]
  change (1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] MvPolynomial.X i * 1 ⊗ₜ[ℝ] MvPolynomial.X j =
    (1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] MvPolynomial.X j * 1 ⊗ₜ[ℝ] MvPolynomial.X i
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_comm (MvPolynomial.X i)]

end CliffordAnalysis
