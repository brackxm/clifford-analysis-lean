/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.HarmonicScalarPart
public import ClassicalAnalysis.PolynomialFischer.LaplacianSurjective

/-!
# Conjugate harmonic polynomials

[BDS02, Theorem 1, p. 1559]: let `Ω ⊂ ℝ^{m+1}` be normal with respect to the `e₀`-direction and
`U` a `Cl_{0,m}`-valued harmonic function in `Ω`.  Put

`H(x₀, x) = ∫_{x₀*}^{x₀} U(t, x) dt − h(x)`,   with `Δ_x h = ∂₀U(x₀*, x)`.

Then `H` is harmonic, `V = −∂_x H` is conjugate harmonic to `U`, and `U + e₀V = ∂_x e₀ H` is
monogenic.  [BDS02, Corollary 1] is the case of a real `U`, where `V` is vector-valued.  This file
proves the statement for polynomials on `Ω = ℝ^{n+1}`, `x₀* = 0`, in the library's CK setting.

## In the CK coordinates

The library has no `e₀`: `CKPolynomial n` is `Cl_{0,n}`-valued and `ckDirac = ∂₀ + D̲` is the
source's `e₀ ∂_x = ∂₀ + e₀ ∂_x` with `e₀` read as `1` (`R9`/`F10`).  What survives the reading is
the system [BDS02, (7), p. 1558] that defines conjugacy,

`∂₀V + D̲U = 0`,   `D̲V + ∂₀U = 0`,

and it is what is proved (`ckTimeDerivative_ckConjugateHarmonic_add`,
`ckSpatialDirac_ckConjugateHarmonic_add`), together with `U + V = D̄ H`
(`add_ckConjugateHarmonic`) and its monogenicity (`ckDirac_add_ckConjugateHarmonic`).  Adding the
two equations gives `D(U + V) = 0`; the converse is not available without `e₀`, which is why the
system, not the monogenicity of `U + V`, is the statement of `exists_ckConjugateHarmonic`.

## The argument

The potential is a real-linear map on scalar polynomials (`conjugatePotential`), applied
coefficientwise to `Cl_{0,n}`-valued ones (`ckConjugatePotential`), so a Clifford-valued `U` costs
nothing extra.  Its pieces are the primitive `∫₀^{x₀}` on monomials (`timePrimitive`), the
restriction to `x₀ = 0` (`timeRestriction`), and a right inverse `G` of the spatial Laplacian, the
source's `h`.  The source proves `H` harmonic by integrating `Δ_x U = −∂₀²U` under the integral
sign; here the same computation is an identity valid for *every* `U`,

`Δ_{n+1} H = ∫₀^{x₀} Δ_{n+1} U`   (`laplacian_conjugatePotential`),

from `∂₀ ∫₀^{x₀} = id`, `∫₀^{x₀} ∂₀ p = p − p(0, ·)` (`rename_timeRestriction`) and the
commutation of `∫₀^{x₀}` with the spatial derivatives.  Because it is an identity of linear
maps, it passes to the Clifford-valued case by the tensor product.  Then `∂₀ H = U`, and `V = −D̲H`
satisfies [BDS02, (7), p. 1558] through `D̲² = −∑ᵢ ∂ᵢ²`.

The source takes `h` from the surjectivity of `Δ_x` on `C^∞(Ω̃)` (Trèves); here it is
`scalarLaplacian_surjective` (`ClassicalAnalysis/PolynomialFischer/LaplacianSurjective.lean`), which needs `n ≥ 1`.

## Scope

Polynomials, `Ω = ℝ^{n+1}`, `x₀* = 0`.  The hypothesis `n ≥ 1` (the source's `m ≥ 1`) is needed:
on `ℝ¹` the harmonic `x₀` has no conjugate (`not_exists_ckConjugateHarmonic_timeCoordinate`).  The
conjugate is not unique — any `W(x)` with `D̲W = 0` can be added [BDS02, p. 1558] — and the
construction depends on the choice of `G`.  The Riesz system and the isomorphism of [Del07] built
on this are `CK/RieszSystem.lean`; smooth conjugates on normal domains are
`FunctionTheory/ConjugateHarmonic.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### The primitive in `x₀` and the restriction to `x₀ = 0` -/

/-- The primitive `∫₀^{x₀} · dt` on real polynomials in the CK variables, defined on monomials:
`x₀ᵃ xᵝ ↦ x₀ᵃ⁺¹ xᵝ / (a + 1)`. -/
def timePrimitive (n : ℕ) :
    MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ :=
  (basisMonomials (Option (Fin n)) ℝ).constr ℝ fun s =>
    monomial (s + Finsupp.single none 1) ((s none : ℝ) + 1)⁻¹

theorem timePrimitive_monomial (s : Option (Fin n) →₀ ℕ) (c : ℝ) :
    timePrimitive n (monomial s c) =
      monomial (s + Finsupp.single none 1) (c * ((s none : ℝ) + 1)⁻¹) := by
  rw [show monomial s c = c • (basisMonomials (Option (Fin n)) ℝ) s by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one],
    map_smul, timePrimitive, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

/-- `∂₀ ∫₀^{x₀} = id`. -/
theorem pderiv_none_timePrimitive (p : MvPolynomial (Option (Fin n)) ℝ) :
    pderiv none (timePrimitive n p) = p := by
  have h : (pderiv none).toLinearMap ∘ₗ timePrimitive n = LinearMap.id := by
    refine (basisMonomials (Option (Fin n)) ℝ).ext fun s => ?_
    have hpos : (s none : ℝ) + 1 ≠ 0 := by positivity
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, coe_basisMonomials,
      timePrimitive_monomial, pderiv_monomial, add_tsub_cancel_right, Finsupp.add_apply,
      Finsupp.single_eq_same, LinearMap.id_apply]
    congr 1
    push_cast
    field_simp
  exact LinearMap.congr_fun h p

/-- The primitive in `x₀` commutes with the spatial derivatives. -/
theorem pderiv_some_timePrimitive (i : Fin n) (p : MvPolynomial (Option (Fin n)) ℝ) :
    pderiv (some i) (timePrimitive n p) = timePrimitive n (pderiv (some i) p) := by
  have h : (pderiv (some i)).toLinearMap ∘ₗ timePrimitive n =
      timePrimitive n ∘ₗ (pderiv (some i)).toLinearMap := by
    refine (basisMonomials (Option (Fin n)) ℝ).ext fun s => ?_
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, coe_basisMonomials,
      timePrimitive_monomial, pderiv_monomial, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (show (none : Option (Fin n)) ≠ some i by simp),
      Finsupp.single_eq_of_ne (show (some i : Option (Fin n)) ≠ none by simp),
      Finsupp.tsub_apply, add_zero, tsub_zero, one_mul]
    by_cases hs : s (some i) = 0
    · simp [hs]
    · have hexp : s + Finsupp.single none 1 - Finsupp.single (some i) 1 =
          s - Finsupp.single (some i) 1 + Finsupp.single none 1 := by
        ext v
        rcases v with _ | j
        · simp
        · by_cases h : i = j
          · subst h
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [h]
      rw [hexp, mul_comm]
  exact LinearMap.congr_fun h p

/-- The restriction to `x₀ = 0`, as a polynomial in the spatial variables. -/
def timeRestriction (n : ℕ) :
    MvPolynomial (Option (Fin n)) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval fun v => Option.elim v 0 X

/-- `p(0, x) = p − ∫₀^{x₀} ∂₀ p`, read back in the CK variables. -/
theorem rename_timeRestriction (p : MvPolynomial (Option (Fin n)) ℝ) :
    rename some (timeRestriction n p) = p - timePrimitive n (pderiv none p) := by
  have h : (rename (some : Fin n → Option (Fin n))).toLinearMap ∘ₗ
      (timeRestriction n).toLinearMap =
      LinearMap.id - timePrimitive n ∘ₗ (pderiv none).toLinearMap := by
    refine (basisMonomials (Option (Fin n)) ℝ).ext fun s => ?_
    have hcomp : (rename (some : Fin n → Option (Fin n))).comp (timeRestriction n) =
        aeval fun v => Option.elim v 0 fun i => X (some i) := by
      rw [timeRestriction, comp_aeval]
      congr 1
      funext v
      cases v <;> simp
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coe_basisMonomials,
      LinearMap.sub_apply, LinearMap.id_apply, Derivation.coeFn_coe]
    rw [← AlgHom.comp_apply, hcomp, aeval_monomial, map_one, one_mul, pderiv_monomial, one_mul]
    by_cases hs : s none = 0
    · rw [hs, Nat.cast_zero, monomial_zero, map_zero, sub_zero, monomial_eq, C_1, one_mul]
      refine Finsupp.prod_congr fun v hv => ?_
      cases v with
      | none => exact absurd hs (Finsupp.mem_support_iff.mp hv)
      | some i => rfl
    · have hle : Finsupp.single none 1 ≤ s := by
        rw [Finsupp.single_le_iff]
        omega
      rw [timePrimitive_monomial, tsub_add_cancel_of_le hle, Finsupp.tsub_apply,
        Finsupp.single_eq_same, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel,
        mul_inv_cancel₀ (by exact_mod_cast hs), sub_self]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs) ?_
      simp [zero_pow hs]
  exact LinearMap.congr_fun h p

/-- Polynomials in the spatial variables do not depend on `x₀`. -/
theorem pderiv_none_rename_some (p : MvPolynomial (Fin n) ℝ) :
    pderiv none (rename (some : Fin n → Option (Fin n)) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp => simp [hp]

/-- The spatial Laplacian of a polynomial in the spatial variables is its scalar Laplacian. -/
theorem sum_pderiv_some_rename_some (p : MvPolynomial (Fin n) ℝ) :
    ∑ i : Fin n, pderiv (some i) (pderiv (some i) (rename (some : Fin n → Option (Fin n)) p)) =
      rename some (scalarLaplacian p) := by
  have hinj : Function.Injective (some : Fin n → Option (Fin n)) := Option.some_injective _
  simp only [pderiv_rename hinj, scalarLaplacian_apply, map_sum]

/-! ### The harmonic potential of [BDS02, Theorem 1] -/

/-- The harmonic potential `H = ∫₀^{x₀} U dt − h` of [BDS02, Theorem 1, p. 1559] on polynomials,
with `x₀* = 0`: `h` is `G` applied to `∂₀U(0, x)`, and `G` is any right inverse of the spatial
Laplacian (`scalarLaplacian_surjective` supplies one for `n ≥ 1`). -/
def conjugatePotential (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ :=
  timePrimitive n - (rename some).toLinearMap ∘ₗ G ∘ₗ (timeRestriction n).toLinearMap ∘ₗ
    (pderiv none).toLinearMap

theorem conjugatePotential_apply (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (U : MvPolynomial (Option (Fin n)) ℝ) :
    conjugatePotential G U =
      timePrimitive n U - rename some (G (timeRestriction n (pderiv none U))) :=
  rfl

/-- **`∂₀ H = U`** for every `U`. -/
theorem pderiv_none_conjugatePotential (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (U : MvPolynomial (Option (Fin n)) ℝ) :
    pderiv none (conjugatePotential G U) = U := by
  rw [conjugatePotential_apply, map_sub, pderiv_none_timePrimitive, pderiv_none_rename_some,
    sub_zero]

/-- **`Δ H = ∫₀^{x₀} Δ U`** for every `U`, once `G` is a right inverse of the Laplacian: so `H` is
harmonic whenever `U` is. -/
theorem laplacian_conjugatePotential {G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hG : ∀ q, scalarLaplacian (G q) = q) (U : MvPolynomial (Option (Fin n)) ℝ) :
    ∑ v, pderiv v (pderiv v (conjugatePotential G U)) =
      timePrimitive n (∑ v, pderiv v (pderiv v U)) := by
  simp only [Fintype.sum_option, map_add, map_sum]
  rw [pderiv_none_conjugatePotential]
  simp only [conjugatePotential_apply, map_sub, Finset.sum_sub_distrib,
    pderiv_some_timePrimitive, sum_pderiv_some_rename_some, hG, rename_timeRestriction]
  abel

/-! ### Clifford-valued potentials -/

/-- The primitive in `x₀`, coefficientwise on CK polynomials. -/
def ckTimePrimitive (n : ℕ) : CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor _ _ (timePrimitive n)

/-- The harmonic potential of [BDS02, Theorem 1] for a `Cl_{0,n}`-valued `U`, coefficientwise. -/
def ckConjugatePotential (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor _ _ (conjugatePotential G)

/-- True by `rfl`: `ckTimePrimitive` is `lTensor` of `timePrimitive`. -/
@[simp]
theorem ckTimePrimitive_tmul (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckTimePrimitive n (CKPolynomial.tmul a p) = CKPolynomial.tmul a (timePrimitive n p) :=
  rfl

/-- True by `rfl`: `ckConjugatePotential` is `lTensor` of `conjugatePotential`. -/
@[simp]
theorem ckConjugatePotential_tmul (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugatePotential G (CKPolynomial.tmul a p) =
      CKPolynomial.tmul a (conjugatePotential G p) :=
  rfl

/-- The potential of a scalar polynomial is the scalar potential. -/
theorem ckConjugatePotential_ofMvPolynomial
    (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugatePotential G (CKPolynomial.ofMvPolynomial p) =
      CKPolynomial.ofMvPolynomial (conjugatePotential G p) :=
  rfl

theorem ckLaplacian_tmul (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckLaplacian (CKPolynomial.tmul a p) = CKPolynomial.tmul a (∑ v, pderiv v (pderiv v p)) := by
  simp only [ckLaplacian, ckPartialDerivative_tmul, CKPolynomial.tmul, TensorProduct.tmul_sum]

theorem ckLaplacian_zero : ckLaplacian (0 : CKPolynomial n) = 0 := by
  simp only [ckLaplacian, map_zero, Finset.sum_const_zero]

theorem ckLaplacian_add (f g : CKPolynomial n) :
    ckLaplacian (f + g) = ckLaplacian f + ckLaplacian g := by
  simp only [ckLaplacian, map_add, Finset.sum_add_distrib]

theorem ckLaplacian_sub (f g : CKPolynomial n) :
    ckLaplacian (f - g) = ckLaplacian f - ckLaplacian g := by
  simp only [ckLaplacian, map_sub, Finset.sum_sub_distrib]

theorem ckSpatialDirac_neg (f : CKPolynomial n) : ckSpatialDirac (-f) = -ckSpatialDirac f := by
  rw [neg_eq_zero_sub, ckSpatialDirac_sub, ckSpatialDirac_zero, zero_sub]

/-- **`∂₀ H = U`**. -/
theorem ckTimeDerivative_ckConjugatePotential
    (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (f : CKPolynomial n) :
    ckTimeDerivative (ckConjugatePotential G f) = f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change ckTimeDerivative (ckConjugatePotential G (CKPolynomial.tmul a p)) =
        CKPolynomial.tmul a p
      rw [ckConjugatePotential_tmul, ckTimeDerivative_tmul, pderiv_none_conjugatePotential]
  | add f g hf hg => rw [map_add, map_add, hf, hg]

/-- **`Δ H = ∫₀^{x₀} Δ U`**. -/
theorem ckLaplacian_ckConjugatePotential
    {G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hG : ∀ q, scalarLaplacian (G q) = q) (f : CKPolynomial n) :
    ckLaplacian (ckConjugatePotential G f) = ckTimePrimitive n (ckLaplacian f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change ckLaplacian (ckConjugatePotential G (CKPolynomial.tmul a p)) =
        ckTimePrimitive n (ckLaplacian (CKPolynomial.tmul a p))
      rw [ckConjugatePotential_tmul, ckLaplacian_tmul, ckLaplacian_tmul, ckTimePrimitive_tmul,
        laplacian_conjugatePotential hG]
  | add f g hf hg => rw [map_add, ckLaplacian_add, hf, hg, ckLaplacian_add, map_add]

/-! ### [BDS02, Theorem 1] on polynomials -/

/-- The conjugate harmonic `V = −D̲ H` of [BDS02, Theorem 1 (ii)]. -/
def ckConjugateHarmonic (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (U : CKPolynomial n) : CKPolynomial n :=
  -ckSpatialDirac (ckConjugatePotential G U)

/-- `U + V = D̄ H` [BDS02, Theorem 1 (iii)]. -/
theorem add_ckConjugateHarmonic (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (U : CKPolynomial n) :
    U + ckConjugateHarmonic G U = ckConjugateDirac (ckConjugatePotential G U) := by
  rw [ckConjugateHarmonic, ckConjugateDirac, ckTimeDerivative_ckConjugatePotential,
    sub_eq_add_neg]

/-- The first equation of the system [BDS02, (7), p. 1558], `∂₀V + D̲U = 0`, for every `U`. -/
theorem ckTimeDerivative_ckConjugateHarmonic_add
    (G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (U : CKPolynomial n) :
    ckTimeDerivative (ckConjugateHarmonic G U) + ckSpatialDirac U = 0 := by
  rw [ckConjugateHarmonic, map_neg, ckTimeDerivative_ckSpatialDirac,
    ckTimeDerivative_ckConjugatePotential, neg_add_cancel]

section Harmonic

variable {G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
  (hG : ∀ q, scalarLaplacian (G q) = q) {U : CKPolynomial n} (hU : ckLaplacian U = 0)
include hG hU

/-- **The potential is harmonic** [BDS02, Theorem 1 (i)]. -/
theorem ckLaplacian_ckConjugatePotential_eq_zero : ckLaplacian (ckConjugatePotential G U) = 0 := by
  rw [ckLaplacian_ckConjugatePotential hG, hU, map_zero]

/-- **`U + V` is monogenic** [BDS02, Theorem 1 (iii)]. -/
theorem ckDirac_add_ckConjugateHarmonic : ckDirac (U + ckConjugateHarmonic G U) = 0 := by
  rw [add_ckConjugateHarmonic, ckDirac_ckConjugateDirac,
    ckLaplacian_ckConjugatePotential_eq_zero hG hU]

/-- The second equation of the system [BDS02, (7), p. 1558], `D̲V + ∂₀U = 0`. -/
theorem ckSpatialDirac_ckConjugateHarmonic_add :
    ckSpatialDirac (ckConjugateHarmonic G U) + ckTimeDerivative U = 0 := by
  have hΔ := ckLaplacian_ckConjugatePotential_eq_zero hG hU
  rw [ckLaplacian_eq_time_add_spatial, ckTimeDerivative_ckConjugatePotential] at hΔ
  rw [ckConjugateHarmonic, ckSpatialDirac_neg, ckSpatialDirac_sq, neg_neg, add_comm]
  exact hΔ

/-- **`V` is harmonic** [BDS02, Theorem 1 (ii)]. -/
theorem ckLaplacian_ckConjugateHarmonic : ckLaplacian (ckConjugateHarmonic G U) = 0 := by
  have hV : ckConjugateHarmonic G U = ckConjugateDirac (ckConjugatePotential G U) - U := by
    rw [← add_ckConjugateHarmonic]
    abel
  rw [hV, ckLaplacian_sub, ckLaplacian_eq_zero_of_ckDirac_eq_zero, hU, sub_zero]
  rw [ckDirac_ckConjugateDirac, ckLaplacian_ckConjugatePotential_eq_zero hG hU]

end Harmonic

/-- For `n ≥ 1` the spatial Laplacian has a linear right inverse. -/
theorem exists_scalarLaplacian_rightInverse (hn : 1 ≤ n) :
    ∃ G : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ,
      ∀ q, scalarLaplacian (G q) = q := by
  obtain ⟨G, hG⟩ := (scalarLaplacian (n := n)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (scalarLaplacian_surjective hn))
  exact ⟨G, fun q => LinearMap.congr_fun hG q⟩

/-- **[BDS02, Theorem 1] on polynomials, the potential**: every `Cl_{0,n}`-valued harmonic
polynomial `U` in `n + 1 ≥ 2` variables is `∂₀ H` for a harmonic `H` with `D̄ H` monogenic. -/
theorem exists_ckConjugatePotential (hn : 1 ≤ n) {U : CKPolynomial n}
    (hU : ckLaplacian U = 0) :
    ∃ H : CKPolynomial n,
      ckLaplacian H = 0 ∧ ckTimeDerivative H = U ∧ ckDirac (ckConjugateDirac H) = 0 := by
  obtain ⟨G, hG⟩ := exists_scalarLaplacian_rightInverse hn
  refine ⟨ckConjugatePotential G U, ckLaplacian_ckConjugatePotential_eq_zero hG hU,
    ckTimeDerivative_ckConjugatePotential G U, ?_⟩
  rw [ckDirac_ckConjugateDirac, ckLaplacian_ckConjugatePotential_eq_zero hG hU]

/-- **[BDS02, Theorem 1] on polynomials, the conjugate**: every `Cl_{0,n}`-valued harmonic
polynomial `U` in `n + 1 ≥ 2` variables has a harmonic conjugate `V`, solving the generalized
Cauchy–Riemann system [BDS02, (7), p. 1558] `∂₀V + D̲U = 0`, `D̲V + ∂₀U = 0`, so that `U + V` is
monogenic. -/
theorem exists_ckConjugateHarmonic (hn : 1 ≤ n) {U : CKPolynomial n} (hU : ckLaplacian U = 0) :
    ∃ V : CKPolynomial n,
      ckLaplacian V = 0 ∧ ckTimeDerivative V + ckSpatialDirac U = 0 ∧
        ckSpatialDirac V + ckTimeDerivative U = 0 ∧ ckDirac (U + V) = 0 := by
  obtain ⟨G, hG⟩ := exists_scalarLaplacian_rightInverse hn
  exact ⟨ckConjugateHarmonic G U, ckLaplacian_ckConjugateHarmonic hG hU,
    ckTimeDerivative_ckConjugateHarmonic_add G U, ckSpatialDirac_ckConjugateHarmonic_add hG hU,
    ckDirac_add_ckConjugateHarmonic hG hU⟩

/-- **[BDS02, Corollary 1] on polynomials**: a real harmonic `u` in `n + 1 ≥ 2` variables is
`∂₀ h` for a real harmonic `h`, and the paravector-valued `u − ∑ⱼ eⱼ ∂ⱼ h = D̄ h` is monogenic.
Named for its route, the potential of [BDS02, Theorem 1], so that it can sit beside other proofs
of the same statement. -/
theorem exists_harmonic_pderiv_none_eq_conjugatePotential (hn : 1 ≤ n) {u : MvPolynomial (Option (Fin n)) ℝ}
    (hu : ∑ v, pderiv v (pderiv v u) = 0) :
    ∃ h : MvPolynomial (Option (Fin n)) ℝ,
      ∑ v, pderiv v (pderiv v h) = 0 ∧ pderiv none h = u ∧
        ckDirac (CKPolynomial.ofMvPolynomial u -
          ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j) (pderiv (some j) h)) = 0 := by
  obtain ⟨G, hG⟩ := exists_scalarLaplacian_rightInverse hn
  have hh : ∑ v, pderiv v (pderiv v (conjugatePotential G u)) = 0 := by
    rw [laplacian_conjugatePotential hG, hu, map_zero]
  refine ⟨conjugatePotential G u, hh, pderiv_none_conjugatePotential G u, ?_⟩
  have hD := ckConjugateDirac_ofMvPolynomial (conjugatePotential G u)
  rw [pderiv_none_conjugatePotential] at hD
  rw [← hD, ckDirac_ckConjugateDirac, ckLaplacian_ofMvPolynomial, hh]
  simp [CKPolynomial.ofMvPolynomial]

/-- **For `n = 0` the theorem fails**: on `ℝ¹`, `x₀` is harmonic and has no conjugate, because
`D̲ = 0` and the second equation of [BDS02, (7), p. 1558] would force `∂₀ x₀ = 0`. -/
theorem not_exists_ckConjugateHarmonic_timeCoordinate :
    ckLaplacian (CKPolynomial.timeCoordinate (n := 0)) = 0 ∧
      ¬ ∃ V : CKPolynomial 0, ckSpatialDirac V + ckTimeDerivative CKPolynomial.timeCoordinate = 0 := by
  refine ⟨?_, ?_⟩
  · rw [CKPolynomial.timeCoordinate, ckLaplacian_ofMvPolynomial, Fintype.sum_option,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, pderiv_X_self, Derivation.map_one_eq_zero]
    simp [CKPolynomial.ofMvPolynomial]
  · rintro ⟨V, hV⟩
    rw [ckSpatialDirac_eq_sum, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      ckTimeDerivative_timeCoordinate] at hV
    have h := congrArg (ckScalarPart 0) hV
    rw [ckScalarPart_ofMvPolynomial, map_zero] at h
    exact one_ne_zero h

end CliffordAnalysis
