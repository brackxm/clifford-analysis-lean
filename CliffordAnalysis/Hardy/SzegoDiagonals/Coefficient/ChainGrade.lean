/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Adapters.CliffordAdapter
public import ClassicalAnalysis.SzegoDiagonals.Geometry.Centers

/-!
# Grade-four coordinate of the actual Clifford ball-kernel numerator

The coordinate here is the real linear coefficient of `firstFourBlade` in
the existing repository's canonical Euclidean Clifford basis. The proof
passes through its actual Clifford/exterior equivalence and Mathlib's
exterior-power coordinate determinant theorem; it introduces no abstract
grade oracle or assumed multiplication rule.

The final theorem identifies the numerator of the ordered three-edge
kernel chain with the determinant used by `CapCoefficient.firstMinor`,
for arbitrary actual sphere points in every dimension at least four.
This is the algebraic part of the cap-integral identification. It makes
no assertion about moving-domain kernel differentiability.
-/

@[expose] public section

noncomputable section

open CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

open ClassicalAnalysis

namespace CliffordAnalysis.SzegoDiagonals.ExistingChainGrade

open ExistingClifford

section ExteriorCoordinates

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder I] (b : Module.Basis I R M)

theorem exterior_repr_of_mem {k : ℕ} (s : Set.powersetCard I k)
    (x : ⋀[R]^k M) :
    b.ExteriorAlgebra.repr (x : ExteriorAlgebra R M) s.val =
      (b.exteriorPower k).repr x s := by
  classical
  change ((DirectSum.Decomposition.isInternal (fun n => ⋀[R]^n M)).collectedBasis
    b.exteriorPower).repr (x : ExteriorAlgebra R M)
      (Set.powersetCard.prodEquiv.symm s.val) = _
  have he : Set.powersetCard.prodEquiv.symm s.val = ⟨k, s⟩ := by
    apply Set.powersetCard.prodEquiv.injective
    simp
  rw [he]
  exact DirectSum.IsInternal.collectedBasis_repr_of_mem _ _ x.prop

theorem exterior_repr_of_mem_ne {k l : ℕ} (s : Set.powersetCard I l)
    (x : ⋀[R]^k M) (h : k ≠ l) :
    b.ExteriorAlgebra.repr (x : ExteriorAlgebra R M) s.val = 0 := by
  classical
  change ((DirectSum.Decomposition.isInternal (fun n => ⋀[R]^n M)).collectedBasis
    b.exteriorPower).repr (x : ExteriorAlgebra R M)
      (Set.powersetCard.prodEquiv.symm s.val) = _
  have he : Set.powersetCard.prodEquiv.symm s.val = ⟨l, s⟩ := by
    apply Set.powersetCard.prodEquiv.injective
    simp
  rw [he]
  exact DirectSum.IsInternal.collectedBasis_repr_of_mem_ne _ _ h x.prop

end ExteriorCoordinates

section Euclidean

variable {m : ℕ} (hm : 4 ≤ m)

local notation "V" => EuclideanPoint m
local notation "C" => EuclideanCliffordAlgebra m
local notation "E" => ExteriorAlgebra ℝ V
local notation "ιc" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "ιe" => ExteriorAlgebra.ι ℝ (M := V)

/-- The coordinate of an exterior algebra element on the blade `e₁ ∧ e₂ ∧ e₃ ∧ e₄`. -/
def exteriorFourCoordinate : E →ₗ[ℝ] ℝ :=
  (euclideanVectorBasis m).ExteriorAlgebra.coord (firstFourBlade m hm)

theorem gradeFourCoefficient_eq_exterior (x : C) :
    gradeFourCoefficient m hm x =
      exteriorFourCoordinate hm (CliffordAlgebra.equivExterior (euclideanQuadraticForm m) x) := by
  rfl

private def fourSubset : Set.powersetCard (Fin m) 4 :=
  ⟨firstFourBlade m hm, firstFourBlade_card m hm⟩

private theorem fourSubset_enumeration :
    Set.powersetCard.ofFinEmbEquiv.symm (fourSubset hm) = Fin.castLEOrderEmb hm := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  simp [fourSubset, firstFourBlade]

theorem exteriorFourCoordinate_ιMulti (v : Fin 4 → V) :
    exteriorFourCoordinate hm (ExteriorAlgebra.ιMulti ℝ 4 v) =
      Matrix.det (fun i j : Fin 4 => v i (Fin.castLE hm j)) := by
  change (euclideanVectorBasis m).ExteriorAlgebra.repr
    ((exteriorPower.ιMulti ℝ 4 v : ⋀[ℝ]^4 V) : E) (fourSubset hm).val = _
  rw [exterior_repr_of_mem, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, fourSubset_enumeration]
  rfl

theorem exteriorFourCoordinate_other_degree {k : ℕ} (hk : k ≠ 4) (v : Fin k → V) :
    exteriorFourCoordinate hm (ExteriorAlgebra.ιMulti ℝ k v) = 0 := by
  exact exterior_repr_of_mem_ne (euclideanVectorBasis m) (fourSubset hm)
    (exteriorPower.ιMulti ℝ k v) hk

@[simp]
theorem exteriorFourCoordinate_one : exteriorFourCoordinate hm (1 : E) = 0 := by
  simpa [ExteriorAlgebra.ιMulti_apply] using
    exteriorFourCoordinate_other_degree hm (by decide : 0 ≠ 4) (fun i => Fin.elim0 i)

@[simp]
theorem exteriorFourCoordinate_pair (u v : V) :
    exteriorFourCoordinate hm (ιe u * ιe v) = 0 := by
  simpa [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ] using
    exteriorFourCoordinate_other_degree hm (by decide : 2 ≠ 4) ![u, v]

theorem exteriorFourCoordinate_four (a b c d : V) :
    exteriorFourCoordinate hm (ιe a * ιe b * ιe c * ιe d) =
      Matrix.det (fun i j : Fin 4 => (![a, b, c, d] i) (Fin.castLE hm j)) := by
  simpa [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, mul_assoc] using
    exteriorFourCoordinate_ιMulti hm ![a, b, c, d]

@[simp]
theorem exteriorFourCoordinate_algebraMap (r : ℝ) :
    exteriorFourCoordinate hm (algebraMap ℝ E r) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem gradeFourCoefficient_pair (u v : V) :
    gradeFourCoefficient m hm (ιc u * ιc v) = 0 := by
  rw [gradeFourCoefficient_eq_exterior, CliffordAlgebra.equivExterior,
    CliffordAlgebra.changeFormEquiv_apply, CliffordAlgebra.changeForm_ι_mul_ι, map_sub]
  simp only [exteriorFourCoordinate_pair, exteriorFourCoordinate_algebraMap, sub_zero]

theorem gradeFourCoefficient_four (a b c d : V) :
    gradeFourCoefficient m hm (ιc a * ιc b * ιc c * ιc d) =
      Matrix.det (fun i j : Fin 4 => (![a, b, c, d] i) (Fin.castLE hm j)) := by
  rw [gradeFourCoefficient_eq_exterior, CliffordAlgebra.equivExterior,
    CliffordAlgebra.changeFormEquiv_apply]
  simp only [mul_assoc, CliffordAlgebra.changeForm_ι_mul, CliffordAlgebra.changeForm_ι,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_one, map_sub, map_smul, mul_sub,
    mul_smul_comm, sub_zero,
    Algebra.algebraMap_eq_smul_one, mul_one,
    map_sub, map_smul, exteriorFourCoordinate_pair,
    exteriorFourCoordinate_one, smul_zero, sub_zero]
  simpa only [mul_assoc] using exteriorFourCoordinate_four hm a b c d

theorem gradeFourCoefficient_one : gradeFourCoefficient m hm (1 : C) = 0 := by
  simpa only [map_one] using gradeFourCoefficient_scalar m hm 1

private theorem adjacent_edges (a b c : C) (hb : b * b = -1) :
    (a * b) * (b * c) = -(a * c) := by
  calc
    (a * b) * (b * c) = a * (b * b) * c := by simp only [mul_assoc]
    _ = -(a * c) := by rw [hb]; simp

private theorem adjacent_edges_scalar (a b c : C) (q : ℝ)
    (hb : b * b = q • (1 : C)) :
    (a * b) * (b * c) = q • (a * c) := by
  calc
    (a * b) * (b * c) = a * (b * b) * c := by simp only [mul_assoc]
    _ = _ := by rw [hb, mul_smul_comm, smul_mul_assoc, mul_one]

/-- The grade-four formula requires no unit-norm hypotheses.
Adjacent edges contract to scalar multiples of degree-two products,
which the grade-four coordinate annihilates. -/
theorem three_edge_gradeFour_unrestricted (a b c d : V) (r₁ r₂ r₃ : ℝ) :
    gradeFourCoefficient m hm
      ((1 + r₁ • (ιc a * ιc b)) * (1 + r₂ • (ιc b * ιc c)) *
        (1 + r₃ • (ιc c * ιc d))) =
      (r₁ * r₃) * Matrix.det
        (fun i j : Fin 4 => (![a, b, c, d] i) (Fin.castLE hm j)) := by
  have hb' : ιc b * ιc b = (-euclideanNormSq b) • (1 : C) := by
    rw [ι_mul_ι_self]
  have hc' : ιc c * ιc c = (-euclideanNormSq c) • (1 : C) := by
    rw [ι_mul_ι_self]
  have habc := adjacent_edges_scalar (ιc a) (ιc b) (ιc c) _ hb'
  have hbcd := adjacent_edges_scalar (ιc b) (ιc c) (ιc d) _ hc'
  have hacd := adjacent_edges_scalar (ιc a) (ιc c) (ιc d) _ hc'
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, habc, hbcd, hacd, 
    map_add, map_smul, gradeFourCoefficient_one, gradeFourCoefficient_pair,
    smul_zero, add_zero, zero_add]
  rw [show (ιc a * ιc b) * (ιc c * ιc d) = ιc a * ιc b * ιc c * ιc d by
    simp only [mul_assoc], gradeFourCoefficient_four]
  simp only [smul_eq_mul, mul_comm r₃ r₁]

/-- Only the separated first and third edges contribute to the grade-four
coordinate. The middle two vectors being unit is enough; no assumption on
the endpoint norms is needed. -/
theorem three_edge_gradeFour (a b c d : V) (r₁ r₂ r₃ : ℝ)
    (_hb : euclideanNormSq b = 1) (_hc : euclideanNormSq c = 1) :
    gradeFourCoefficient m hm
      ((1 + r₁ • (ιc a * ιc b)) * (1 + r₂ • (ιc b * ιc c)) *
        (1 + r₃ • (ιc c * ιc d))) =
      (r₁ * r₃) * Matrix.det
        (fun i j : Fin 4 => (![a, b, c, d] i) (Fin.castLE hm j)) := by
  exact three_edge_gradeFour_unrestricted hm a b c d r₁ r₂ r₃

/-- Coordinate form of the norm-independent numerator identity. -/
theorem three_edge_gradeFour_configuration_unrestricted (u : Fin 4 → V)
    (r₁ r₂ r₃ : ℝ) :
    gradeFourCoefficient m hm
      ((1 + r₁ • (ιc (u 0) * ιc (u 1))) *
        (1 + r₂ • (ιc (u 1) * ιc (u 2))) *
        (1 + r₃ • (ιc (u 2) * ιc (u 3)))) =
      (r₁ * r₃) * Matrix.det (fun i j : Fin 4 => u i (Fin.castLE hm j)) := by
  have hvec : ![u 0, u 1, u 2, u 3] = u := by
    funext i
    fin_cases i <;> rfl
  simpa only [hvec] using
    three_edge_gradeFour_unrestricted hm (u 0) (u 1) (u 2) (u 3) r₁ r₂ r₃

/-- The coordinate formulation used by the four-point cap integrand. -/
theorem three_edge_gradeFour_configuration (u : Fin 4 → V)
    (r₁ r₂ r₃ : ℝ) (_hu : ∀ i, euclideanNormSq (u i) = 1) :
    gradeFourCoefficient m hm
      ((1 + r₁ • (ιc (u 0) * ιc (u 1))) *
        (1 + r₂ • (ιc (u 1) * ιc (u 2))) *
        (1 + r₃ • (ιc (u 2) * ιc (u 3)))) =
      (r₁ * r₃) * Matrix.det (fun i j : Fin 4 => u i (Fin.castLE hm j)) := by
  exact three_edge_gradeFour_configuration_unrestricted hm u r₁ r₂ r₃

/-- The same identity on the actual upstream sphere, with exactly the minor
used by the concrete cap integral. -/
theorem three_edge_gradeFour_sphere (u : Fin 4 → unitSphere m)
    (r₁ r₂ r₃ : ℝ) :
    let v := ExistingCenters.configuration u
    gradeFourCoefficient m hm
      ((1 + r₁ • (ιc (v 0) * ιc (v 1))) *
        (1 + r₂ • (ιc (v 1) * ιc (v 2))) *
        (1 + r₃ • (ιc (v 2) * ιc (v 3)))) =
      (r₁ * r₃) * (CapCoefficient.firstMinor hm v).det := by
  exact three_edge_gradeFour_configuration hm (ExistingCenters.configuration u)
    r₁ r₂ r₃ (fun i => euclideanNormSq_euclideanSpaceEquiv (u i))

end Euclidean

end CliffordAnalysis.SzegoDiagonals.ExistingChainGrade
