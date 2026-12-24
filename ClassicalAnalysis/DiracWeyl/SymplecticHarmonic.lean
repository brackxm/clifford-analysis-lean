/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianHarmonicBranching
public import Mathlib.RingTheory.Derivation.Lie

/-!
# The operators `𝓔`, `𝓔†` of symplectic harmonic analysis on `ℂ[z, z̄]`, `ℝ^{4p} = ℂ^{2p}`

[BDeSELS14b, §§1–3]: on the complex-valued polynomials on `ℝ^{4p}`, written in the variables
`z₁, …, z_{2p}, z̄₁, …, z̄_{2p}` (`HZPoly (p + p)`; the paper's `z_{2k−1}`, `z_{2k}`, `z̄_{2k−1}`,
`z̄_{2k}` are `zOdd k`, `zEven k`, `zbOdd k`, `zbEven k`), the linear vector fields `x_a∂_b`
(`hzVecField`) are derivations, and a relation between them is checked on the variables
(`symp_derivation_ext`).

* **`𝓔 = ∑ₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}`, `𝓔† = ∑ₖ z̄_{2k}∂_{z_{2k−1}} − z̄_{2k−1}∂_{z_{2k}}`**
  (`sympE`, `sympEDagger`, from the derivations `sympEDer`, `sympEDaggerDer`);
* **Lemma 4**: `(E_{z̄} − E_z, 𝓔†, 𝓔)` is an `𝔰𝔩(2)`-triple (`isSlTwoTriple_symp`), `𝓔`, `𝓔†`
  commute with `|z|²` and `Δ` (`sympE_comm_hzNormSqOp`, `sympE_comm_hzLapOp`, …);
* **Lemma 5**: `⟨𝓔f, g⟩ = ⟨f, 𝓔†g⟩` for the Fischer form (`hermFischer_sympE`), from
  `⟨x_a∂_b f, g⟩ = ⟨f, x_b∂_a g⟩` (`hermFischer_hzVecField`);
* the harmonic `𝔰𝔩(2)` of §1: `[Δ/4, |z|²] = E_z + E_{z̄} + n` (`hzLapOp_comm_hzNormSqOp`) and
  `(E_z + E_{z̄} + n, ½|z|², −½Δ_{2n})` an `𝔰𝔩(2)`-triple (`isSlTwoTriple_harmonic`); commutators
  are transferred through Fischer adjoints (`comm_eq_of_hermFischer_adjoint`);
* the basis of `𝔰𝔭_{2p}(ℂ)` of [BDeSELS14, §4.2] acting on `ℂ[z, z̄]` through
  `Z_{ab} = z_a∂_{z_b} − z̄_b∂_{z̄_a}` (the image of the matrix unit `E_{ab}` of `𝔤𝔩_{2p}(ℂ)`):
  the Cartan elements `Z_{2j−1,2j−1} − Z_{2j,2j}` and the root vectors (`sympSpCartanDer`, …,
  `sympSpRootSumNegDer`), their adjoints, and **Lemma 3**: they commute with `𝓔` and `𝓔†`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

/-! ## Linear vector fields -/

section VecField
variable {n : ℕ}

/-- The linear vector field `x_a ∂_b` on `ℂ[z, zᶜ]`, a derivation. -/
def hzVecField (a b : Fin (n + n)) : Derivation ℂ (HZPoly n) (HZPoly n) :=
  (X a : HZPoly n) • pderiv b

theorem hzVecField_X (a b i : Fin (n + n)) :
    hzVecField a b (X i) = if b = i then X a else 0 := by
  simp [hzVecField, pderiv_X, Pi.single_apply, eq_comm]

theorem hzVecField_apply (a b : Fin (n + n)) (f : HZPoly n) :
    hzVecField a b f = X a * pderiv b f := rfl

end VecField

/-! ## The variables `z_{2j−1}`, `z_{2j}`, `z̄_{2j−1}`, `z̄_{2j}` -/

section Index
variable {p : ℕ}

/-- `z_{2j−1}`. -/
def zOdd (j : Fin p) : Fin (p + p + (p + p)) := Fin.castAdd (p + p) (Fin.castAdd p j)
/-- `z_{2j}`. -/
def zEven (j : Fin p) : Fin (p + p + (p + p)) := Fin.castAdd (p + p) (Fin.natAdd p j)
/-- `z̄_{2j−1}`. -/
def zbOdd (j : Fin p) : Fin (p + p + (p + p)) := Fin.natAdd (p + p) (Fin.castAdd p j)
/-- `z̄_{2j}`. -/
def zbEven (j : Fin p) : Fin (p + p + (p + p)) := Fin.natAdd (p + p) (Fin.natAdd p j)

private theorem val_zOdd (j : Fin p) : (zOdd j).val = j.val := rfl
private theorem val_zEven (j : Fin p) : (zEven j).val = p + j.val := rfl
private theorem val_zbOdd (j : Fin p) : (zbOdd j).val = p + p + j.val := rfl
private theorem val_zbEven (j : Fin p) : (zbEven j).val = p + p + (p + j.val) := rfl

@[simp] theorem zOdd_inj {j k : Fin p} : zOdd j = zOdd k ↔ j = k := by
  simp [Fin.ext_iff, val_zOdd]
@[simp] theorem zEven_inj {j k : Fin p} : zEven j = zEven k ↔ j = k := by
  simp [Fin.ext_iff, val_zEven]
@[simp] theorem zbOdd_inj {j k : Fin p} : zbOdd j = zbOdd k ↔ j = k := by
  simp [Fin.ext_iff, val_zbOdd]
@[simp] theorem zbEven_inj {j k : Fin p} : zbEven j = zbEven k ↔ j = k := by
  simp [Fin.ext_iff, val_zbEven]
@[simp] theorem zOdd_ne_zEven (j k : Fin p) : zOdd j ≠ zEven k := by
  simp [Fin.ext_iff, val_zOdd, val_zEven]; omega
@[simp] theorem zOdd_ne_zbOdd (j k : Fin p) : zOdd j ≠ zbOdd k := by
  simp [Fin.ext_iff, val_zOdd, val_zbOdd]; omega
@[simp] theorem zOdd_ne_zbEven (j k : Fin p) : zOdd j ≠ zbEven k := by
  simp [Fin.ext_iff, val_zOdd, val_zbEven]; omega
@[simp] theorem zEven_ne_zbOdd (j k : Fin p) : zEven j ≠ zbOdd k := by
  simp [Fin.ext_iff, val_zEven, val_zbOdd]; omega
@[simp] theorem zEven_ne_zbEven (j k : Fin p) : zEven j ≠ zbEven k := by
  simp [Fin.ext_iff, val_zEven, val_zbEven]; omega
@[simp] theorem zbOdd_ne_zbEven (j k : Fin p) : zbOdd j ≠ zbEven k := by
  simp [Fin.ext_iff, val_zbOdd, val_zbEven]; omega
@[simp] theorem zEven_ne_zOdd (j k : Fin p) : zEven j ≠ zOdd k := (zOdd_ne_zEven k j).symm
@[simp] theorem zbOdd_ne_zOdd (j k : Fin p) : zbOdd j ≠ zOdd k := (zOdd_ne_zbOdd k j).symm
@[simp] theorem zbEven_ne_zOdd (j k : Fin p) : zbEven j ≠ zOdd k := (zOdd_ne_zbEven k j).symm
@[simp] theorem zbOdd_ne_zEven (j k : Fin p) : zbOdd j ≠ zEven k := (zEven_ne_zbOdd k j).symm
@[simp] theorem zbEven_ne_zEven (j k : Fin p) : zbEven j ≠ zEven k := (zEven_ne_zbEven k j).symm
@[simp] theorem zbEven_ne_zbOdd (j k : Fin p) : zbEven j ≠ zbOdd k := (zbOdd_ne_zbEven k j).symm

/-- Every variable is one of `z_{2j−1}`, `z_{2j}`, `z̄_{2j−1}`, `z̄_{2j}`. -/
theorem symp_index_cases {P : Fin (p + p + (p + p)) → Prop} (h1 : ∀ j, P (zOdd j))
    (h2 : ∀ j, P (zEven j)) (h3 : ∀ j, P (zbOdd j)) (h4 : ∀ j, P (zbEven j)) (i) : P i := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · exact Fin.addCases (motive := fun a => P (Fin.castAdd (p + p) a)) h1 h2 a
  · exact Fin.addCases (motive := fun a => P (Fin.natAdd (p + p) a)) h3 h4 a

/-- Two derivations agreeing on the four kinds of variables are equal. -/
theorem symp_derivation_ext {D₁ D₂ : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p))}
    (h1 : ∀ j, D₁ (X (zOdd j)) = D₂ (X (zOdd j))) (h2 : ∀ j, D₁ (X (zEven j)) = D₂ (X (zEven j)))
    (h3 : ∀ j, D₁ (X (zbOdd j)) = D₂ (X (zbOdd j)))
    (h4 : ∀ j, D₁ (X (zbEven j)) = D₂ (X (zbEven j))) : D₁ = D₂ :=
  MvPolynomial.derivation_ext (symp_index_cases (P := fun i => D₁ (X i) = D₂ (X i)) h1 h2 h3 h4)

end Index

section Ops
variable {p : ℕ}

/-- **`𝓔 = ∑ₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}`** [BDeSELS14b, §3]. -/
def sympEDer (p : ℕ) : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) :=
  ∑ j : Fin p, (hzVecField (zOdd j) (zbEven j) - hzVecField (zEven j) (zbOdd j))

/-- **`𝓔† = ∑ₖ z̄_{2k}∂_{z_{2k−1}} − z̄_{2k−1}∂_{z_{2k}}`** [BDeSELS14b, §3]. -/
def sympEDaggerDer (p : ℕ) : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) :=
  ∑ j : Fin p, (hzVecField (zbEven j) (zOdd j) - hzVecField (zbOdd j) (zEven j))

/-- `E_z = ∑ zₐ∂_{zₐ}`. -/
def hzEulerDer (n : ℕ) : Derivation ℂ (HZPoly n) (HZPoly n) :=
  ∑ a : Fin n, hzVecField (Fin.castAdd n a) (Fin.castAdd n a)

/-- `E_{z̄} = ∑ z̄ₐ∂_{z̄ₐ}`. -/
def hzEulerDaggerDer (n : ℕ) : Derivation ℂ (HZPoly n) (HZPoly n) :=
  ∑ a : Fin n, hzVecField (Fin.natAdd n a) (Fin.natAdd n a)

@[simp] theorem sympEDer_zOdd (j : Fin p) : sympEDer p (X (zOdd j)) = 0 := by
  simp [sympEDer, hzVecField_X]
@[simp] theorem sympEDer_zEven (j : Fin p) : sympEDer p (X (zEven j)) = 0 := by
  simp [sympEDer, hzVecField_X]
@[simp] theorem sympEDer_zbOdd (j : Fin p) : sympEDer p (X (zbOdd j)) = -X (zEven j) := by
  simp [sympEDer, hzVecField_X]
@[simp] theorem sympEDer_zbEven (j : Fin p) : sympEDer p (X (zbEven j)) = X (zOdd j) := by
  simp [sympEDer, hzVecField_X]

@[simp] theorem sympEDaggerDer_zOdd (j : Fin p) : sympEDaggerDer p (X (zOdd j)) = X (zbEven j) := by
  simp [sympEDaggerDer, hzVecField_X]
@[simp] theorem sympEDaggerDer_zEven (j : Fin p) :
    sympEDaggerDer p (X (zEven j)) = -X (zbOdd j) := by
  simp [sympEDaggerDer, hzVecField_X]
@[simp] theorem sympEDaggerDer_zbOdd (j : Fin p) : sympEDaggerDer p (X (zbOdd j)) = 0 := by
  simp [sympEDaggerDer, hzVecField_X]
@[simp] theorem sympEDaggerDer_zbEven (j : Fin p) : sympEDaggerDer p (X (zbEven j)) = 0 := by
  simp [sympEDaggerDer, hzVecField_X]

end Ops

section Rel
variable {p : ℕ}

@[simp] theorem hzEulerDer_zOdd (j : Fin p) : hzEulerDer (p + p) (X (zOdd j)) = X (zOdd j) := by
  simp [hzEulerDer, hzVecField_X, zOdd]
@[simp] theorem hzEulerDer_zEven (j : Fin p) : hzEulerDer (p + p) (X (zEven j)) = X (zEven j) := by
  simp [hzEulerDer, hzVecField_X, zEven]
@[simp] theorem hzEulerDer_zbOdd (j : Fin p) : hzEulerDer (p + p) (X (zbOdd j)) = 0 := by
  simp [hzEulerDer, zbOdd, hzVecField_X]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.2 fun h =>
    absurd (congrArg Fin.val h) (by simp; omega)
@[simp] theorem hzEulerDer_zbEven (j : Fin p) : hzEulerDer (p + p) (X (zbEven j)) = 0 := by
  simp [hzEulerDer, zbEven, hzVecField_X]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.2 fun h =>
    absurd (congrArg Fin.val h) (by simp; omega)
@[simp] theorem hzEulerDaggerDer_zOdd (j : Fin p) : hzEulerDaggerDer (p + p) (X (zOdd j)) = 0 := by
  simp [hzEulerDaggerDer, zOdd, hzVecField_X]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.2 fun h =>
    absurd (congrArg Fin.val h) (by simp; omega)
@[simp] theorem hzEulerDaggerDer_zEven (j : Fin p) : hzEulerDaggerDer (p + p) (X (zEven j)) = 0 := by
  simp [hzEulerDaggerDer, zEven, hzVecField_X]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.2 fun h =>
    absurd (congrArg Fin.val h) (by simp; omega)
@[simp] theorem hzEulerDaggerDer_zbOdd (j : Fin p) :
    hzEulerDaggerDer (p + p) (X (zbOdd j)) = X (zbOdd j) := by
  simp [hzEulerDaggerDer, hzVecField_X, zbOdd]
@[simp] theorem hzEulerDaggerDer_zbEven (j : Fin p) :
    hzEulerDaggerDer (p + p) (X (zbEven j)) = X (zbEven j) := by
  simp [hzEulerDaggerDer, hzVecField_X, zbEven]

private theorem bracket_hzEulerDiff_sympEDagger :
    ⁅hzEulerDaggerDer (p + p) - hzEulerDer (p + p), sympEDaggerDer p⁆ = (2 : ℂ) • sympEDaggerDer p := by
  refine symp_derivation_ext (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) <;>
    first
      | (simp [Derivation.commutator_apply, two_smul]; done)
      | (simp [Derivation.commutator_apply, two_smul]; abel)

private theorem bracket_hzEulerDiff_sympE :
    ⁅hzEulerDaggerDer (p + p) - hzEulerDer (p + p), sympEDer p⁆ = (-2 : ℂ) • sympEDer p := by
  refine symp_derivation_ext (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) <;>
    first
      | (simp [Derivation.commutator_apply, two_smul]; done)
      | (simp [Derivation.commutator_apply, two_smul]; abel)

private theorem bracket_sympEDagger_sympE :
    ⁅sympEDaggerDer p, sympEDer p⁆ = hzEulerDaggerDer (p + p) - hzEulerDer (p + p) := by
  refine symp_derivation_ext (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) <;>
    simp [Derivation.commutator_apply]

private theorem bracket_hzEulerDer_sympE : ⁅hzEulerDer (p + p), sympEDer p⁆ = sympEDer p := by
  refine symp_derivation_ext (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) <;>
    simp [Derivation.commutator_apply]

private theorem bracket_hzEulerDaggerDer_sympE : ⁅hzEulerDaggerDer (p + p), sympEDer p⁆ = -sympEDer p := by
  refine symp_derivation_ext (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) <;>
    simp [Derivation.commutator_apply]

private theorem bracket_hzEulerDer_sympEDagger : ⁅hzEulerDer (p + p), sympEDaggerDer p⁆ = -sympEDaggerDer p := by
  refine symp_derivation_ext (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) <;>
    simp [Derivation.commutator_apply]

private theorem bracket_hzEulerDaggerDer_sympEDagger :
    ⁅hzEulerDaggerDer (p + p), sympEDaggerDer p⁆ = sympEDaggerDer p := by
  refine symp_derivation_ext (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) <;>
    simp [Derivation.commutator_apply]

end Rel

section EndOps
variable {p : ℕ}

private theorem castAdd_castAdd (j : Fin p) : Fin.castAdd (p + p) (Fin.castAdd p j) = zOdd j := rfl
private theorem castAdd_natAdd (j : Fin p) : Fin.castAdd (p + p) (Fin.natAdd p j) = zEven j := rfl
private theorem natAdd_castAdd (j : Fin p) : Fin.natAdd (p + p) (Fin.castAdd p j) = zbOdd j := rfl
private theorem natAdd_natAdd (j : Fin p) : Fin.natAdd (p + p) (Fin.natAdd p j) = zbEven j := rfl

theorem hzNormSq_symp :
    hzNormSq (p + p) = ∑ j : Fin p, (X (zOdd j) * X (zbOdd j) + X (zEven j) * X (zbEven j)) := by
  rw [hzNormSq, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem sympEDer_hzNormSq : sympEDer p (hzNormSq (p + p)) = 0 := by
  simp [hzNormSq_symp, Derivation.leibniz, mul_comm]

private theorem sympEDaggerDer_hzNormSq : sympEDaggerDer p (hzNormSq (p + p)) = 0 := by
  simp [hzNormSq_symp, Derivation.leibniz, mul_comm]

/-- **`𝓔`** as an operator on `ℂ[z, z̄]`. -/
def sympE (p : ℕ) : Module.End ℂ (HZPoly (p + p)) := (sympEDer p : HZPoly (p + p) →ₗ[ℂ] _)

/-- **`𝓔†`** as an operator on `ℂ[z, z̄]`. -/
def sympEDagger (p : ℕ) : Module.End ℂ (HZPoly (p + p)) := (sympEDaggerDer p : HZPoly (p + p) →ₗ[ℂ] _)

theorem sympE_apply (f : HZPoly (p + p)) : sympE p f = sympEDer p f := rfl

theorem sympEDagger_apply (f : HZPoly (p + p)) : sympEDagger p f = sympEDaggerDer p f := rfl

theorem hzEulerOp_eq (n : ℕ) : hzEulerOp n = (hzEulerDer n : HZPoly n →ₗ[ℂ] HZPoly n) := by
  refine LinearMap.ext fun f => ?_
  simp [hzEulerOp, hzEulerDer, hzVecField_apply, zVarMul_apply, zVarDer_apply]

theorem hzEulerDaggerOp_eq (n : ℕ) :
    hzEulerDaggerOp n = (hzEulerDaggerDer n : HZPoly n →ₗ[ℂ] HZPoly n) := by
  refine LinearMap.ext fun f => ?_
  simp [hzEulerDaggerOp, hzEulerDaggerDer, hzVecField_apply, zVarMul_apply, zVarDer_apply]

private theorem end_bracket {n : ℕ} {D₁ D₂ D₃ : Derivation ℂ (HZPoly n) (HZPoly n)}
    (h : ⁅D₁, D₂⁆ = D₃) :
    (D₁ : Module.End ℂ (HZPoly n)) * D₂ - D₂ * D₁ = D₃ := by
  rw [← h, Derivation.commutator_coe_linear_map, LieRing.of_associative_ring_bracket]

/-- **[BDeSELS14b, Lemma 4]**: `(E_{z̄} − E_z, 𝓔†, 𝓔)` is an `𝔰𝔩(2)`-triple:
(i) `[E_{z̄} − E_z, 𝓔†] = 2𝓔†`, (ii) `[E_{z̄} − E_z, 𝓔] = −2𝓔`, (iii) `[𝓔†, 𝓔] = E_{z̄} − E_z`. -/
theorem isSlTwoTriple_symp :
    IsSlTwoTriple (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) (sympEDagger p) (sympE p) where
  hx := by
    rw [hzEulerOp_eq, hzEulerDaggerOp_eq, ← Derivation.coe_sub_linearMap, sympEDagger,
      end_bracket bracket_hzEulerDiff_sympEDagger, Derivation.coe_smul_linearMap]
  hy := by
    rw [hzEulerOp_eq, hzEulerDaggerOp_eq, ← Derivation.coe_sub_linearMap, sympE,
      end_bracket bracket_hzEulerDiff_sympE, Derivation.coe_smul_linearMap]
  xy := by
    rw [hzEulerOp_eq, hzEulerDaggerOp_eq, ← Derivation.coe_sub_linearMap, sympE, sympEDagger,
      end_bracket bracket_sympEDagger_sympE]

theorem hzNormSqOp_apply (f : HZPoly (p + p)) : hzNormSqOp (p + p) f = hzNormSq (p + p) * f := by
  simp [hzNormSqOp, hzNormSq, zVarMul_apply, Finset.sum_mul, mul_assoc]

/-- **[BDeSELS14b, Lemma 4 (iv)]**: `[𝓔, |z|²] = 0`. -/
theorem sympE_comm_hzNormSqOp : sympE p * hzNormSqOp (p + p) = hzNormSqOp (p + p) * sympE p := by
  refine LinearMap.ext fun f => ?_
  simp [hzNormSqOp_apply, sympE_apply, Derivation.leibniz, sympEDer_hzNormSq]

/-- **[BDeSELS14b, Lemma 4 (iv)]**: `[𝓔†, |z|²] = 0`. -/
theorem sympEDagger_comm_hzNormSqOp :
    sympEDagger p * hzNormSqOp (p + p) = hzNormSqOp (p + p) * sympEDagger p := by
  refine LinearMap.ext fun f => ?_
  simp [hzNormSqOp_apply, sympEDagger_apply, Derivation.leibniz, sympEDaggerDer_hzNormSq]

/-- `⟨x_a ∂_b f, g⟩ = ⟨f, x_b ∂_a g⟩` for the Fischer form. -/
theorem hermFischer_hzVecField {n : ℕ} (a b : Fin (n + n)) (f g : HZPoly n) :
    hermFischer (hzVecField a b f) g = hermFischer f (hzVecField b a g) := by
  rw [hzVecField_apply, hermFischer_X_mul, hzVecField_apply, ← hermFischer_conj (X b * _) f,
    hermFischer_X_mul, hermFischer_conj]

/-- **[BDeSELS14b, Lemma 5]**: `𝓔` and `𝓔†` are adjoint for the Fischer form,
`⟨𝓔 f, g⟩ = ⟨f, 𝓔† g⟩`. -/
theorem hermFischer_sympE (f g : HZPoly (p + p)) :
    hermFischer (sympE p f) g = hermFischer f (sympEDagger p g) := by
  simp [sympE_apply, sympEDagger_apply, sympEDer, sympEDaggerDer, hermFischer_sum_left,
    hermFischer_sum_right, sub_eq_add_neg, hermFischer_hzVecField]

/-- `⟨𝓔† f, g⟩ = ⟨f, 𝓔 g⟩`. -/
theorem hermFischer_sympEDagger (f g : HZPoly (p + p)) :
    hermFischer (sympEDagger p f) g = hermFischer f (sympE p g) := by
  rw [← hermFischer_conj, ← hermFischer_sympE, hermFischer_conj]

/-- An operator identity read off the Fischer form. -/
private theorem eq_of_hermFischer_eq {m : ℕ} {u v : MvPolynomial (Fin m) ℂ}
    (h : ∀ f, hermFischer f u = hermFischer f v) : u = v := by
  have := h (u - v)
  rw [← sub_eq_zero, ← hermFischer_self_eq_zero_iff]
  simp only [sub_eq_add_neg, hermFischer_add_right, hermFischer_neg_right]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, this, sub_self]

/-- **[BDeSELS14b, Lemma 4 (v)]**: `[𝓔, Δ] = 0`. -/
theorem sympE_comm_hzLapOp : sympE p * hzLapOp (p + p) = hzLapOp (p + p) * sympE p := by
  refine LinearMap.ext fun g => eq_of_hermFischer_eq fun f => ?_
  simp only [mul_apply_eq_comp]
  rw [← hermFischer_sympEDagger, ← hermFischer_hzNormSqOp, ← hermFischer_hzNormSqOp,
    ← hermFischer_sympEDagger]
  congr 1
  simpa only [mul_apply_eq_comp] using (LinearMap.congr_fun sympEDagger_comm_hzNormSqOp f).symm

/-- **[BDeSELS14b, Lemma 4 (v)]**: `[𝓔†, Δ] = 0`. -/
theorem sympEDagger_comm_hzLapOp :
    sympEDagger p * hzLapOp (p + p) = hzLapOp (p + p) * sympEDagger p := by
  refine LinearMap.ext fun g => eq_of_hermFischer_eq fun f => ?_
  simp only [mul_apply_eq_comp]
  rw [← hermFischer_sympE, ← hermFischer_hzNormSqOp, ← hermFischer_hzNormSqOp,
    ← hermFischer_sympE]
  congr 1
  simpa only [mul_apply_eq_comp] using (LinearMap.congr_fun sympE_comm_hzNormSqOp f).symm

end EndOps

section Harmonic
variable {n : ℕ}

theorem hzNormSqOp_apply' (f : HZPoly n) : hzNormSqOp n f = hzNormSq n * f := by
  simp [hzNormSqOp, hzNormSq, zVarMul_apply, Finset.sum_mul, mul_assoc]

private theorem pderiv_castAdd_hzNormSq (j : Fin n) :
    pderiv (Fin.castAdd n j) (hzNormSq n) = X (Fin.natAdd n j) := by
  simp only [hzNormSq, map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply,
    eq_false (CliffordGens.natAdd_ne_castAdd _ _), CliffordGens.castAdd_eq_castAdd_iff, ite_false,
    mul_zero, zero_add]
  simp

private theorem pderiv_natAdd_hzNormSq (j : Fin n) :
    pderiv (Fin.natAdd n j) (hzNormSq n) = X (Fin.castAdd n j) := by
  simp only [hzNormSq, map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply,
    eq_false (CliffordGens.castAdd_ne_natAdd _ _), Fin.natAdd_inj, ite_false,
    mul_zero, add_zero]
  simp

private theorem pderiv_pderiv_hzNormSq_mul (j : Fin n) (f : HZPoly n) :
    pderiv (Fin.natAdd n j) (pderiv (Fin.castAdd n j) (hzNormSq n * f)) =
      hzNormSq n * pderiv (Fin.natAdd n j) (pderiv (Fin.castAdd n j) f) +
        X (Fin.castAdd n j) * pderiv (Fin.castAdd n j) f +
          X (Fin.natAdd n j) * pderiv (Fin.natAdd n j) f + f := by
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_castAdd_hzNormSq, pderiv_natAdd_hzNormSq,
    map_add, pderiv_X, Pi.single_eq_same]
  ring

/-- **`[Δ/4, |z|²] = E_z + E_{z̄} + n`** on `ℂ[z, z̄]`, `n` the complex dimension. -/
theorem hzLapOp_comm_hzNormSqOp :
    hzLapOp n * hzNormSqOp n - hzNormSqOp n * hzLapOp n =
      hzEulerOp n + hzEulerDaggerOp n + (n : ℂ) • 1 := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    hzNormSqOp_apply', hzLapOp, hzEulerOp, hzEulerDaggerOp, LinearMap.sum_apply, zVarDer_apply,
    zVarMul_apply, one_apply_eq_self, pderiv_pderiv_hzNormSq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  simp [nsmul_eq_mul, Finset.card_univ, MvPolynomial.smul_eq_C_mul]
  abel

/-- **Commutators of adjoints**: if `A`, `B`, `C` have the Fischer adjoints `A'`, `B'`, `C'` and
`[B', A'] = C'`, then `[A, B] = C`. -/
theorem comm_eq_of_hermFischer_adjoint {m : ℕ} {A A' B B' C C' : Module.End ℂ (MvPolynomial (Fin m) ℂ)}
    (hA : ∀ f g, hermFischer (A f) g = hermFischer f (A' g))
    (hB : ∀ f g, hermFischer (B f) g = hermFischer f (B' g))
    (hC : ∀ f g, hermFischer (C f) g = hermFischer f (C' g)) (h : B' * A' - A' * B' = C') :
    A * B - B * A = C := by
  have hA' : ∀ f g, hermFischer f (A g) = hermFischer (A' f) g := fun f g => by
    rw [← hermFischer_conj, hA, hermFischer_conj]
  have hB' : ∀ f g, hermFischer f (B g) = hermFischer (B' f) g := fun f g => by
    rw [← hermFischer_conj, hB, hermFischer_conj]
  have hC' : ∀ f g, hermFischer f (C g) = hermFischer (C' f) g := fun f g => by
    rw [← hermFischer_conj, hC, hermFischer_conj]
  refine LinearMap.ext fun g => eq_of_hermFischer_eq fun f => ?_
  rw [hC', ← h, LinearMap.sub_apply, LinearMap.sub_apply]
  simp only [mul_apply_eq_comp, sub_eq_add_neg, hermFischer_add_right,
    hermFischer_neg_right, hermFischer_add_left, hermFischer_neg_left, hA', hB']

/-- `|z|²` is adjoint to `Δ/4`, and `Δ/4` to `|z|²`. -/
private theorem hermFischer_hzLapOp (f g : HZPoly n) :
    hermFischer (hzLapOp n f) g = hermFischer f (hzNormSqOp n g) := by
  rw [← hermFischer_conj, ← hermFischer_hzNormSqOp, hermFischer_conj]

/-- `E_z` is self-adjoint. -/
theorem hermFischer_hzEulerOp (f g : HZPoly n) :
    hermFischer (hzEulerOp n f) g = hermFischer f (hzEulerOp n g) := by
  simp [hzEulerOp_eq, hzEulerDer, hermFischer_sum_left, hermFischer_sum_right,
    hermFischer_hzVecField]

/-- `E_{z̄}` is self-adjoint. -/
theorem hermFischer_hzEulerDaggerOp (f g : HZPoly n) :
    hermFischer (hzEulerDaggerOp n f) g = hermFischer f (hzEulerDaggerOp n g) := by
  simp [hzEulerDaggerOp_eq, hzEulerDaggerDer, hermFischer_sum_left, hermFischer_sum_right,
    hermFischer_hzVecField]

/-- A derivation past a multiplication: `[D, q·] = (D q)·`. -/
theorem derivation_comm_mulLeft (D : Derivation ℂ (HZPoly n) (HZPoly n)) (q : HZPoly n) :
    (D : Module.End ℂ (HZPoly n)) * LinearMap.mulLeft ℂ q - LinearMap.mulLeft ℂ q * D =
      LinearMap.mulLeft ℂ (D q) := by
  refine LinearMap.ext fun f => ?_
  simp [Derivation.leibniz]
  ring

theorem hzNormSqOp_eq_mulLeft : hzNormSqOp n = LinearMap.mulLeft ℂ (hzNormSq n) :=
  LinearMap.ext fun f => by rw [hzNormSqOp_apply']; rfl

@[simp] theorem hzEulerDer_X_castAdd (a : Fin n) :
    hzEulerDer n (X (Fin.castAdd n a)) = X (Fin.castAdd n a) := by
  simp [hzEulerDer, hzVecField_X]

private theorem hzEulerDer_X_natAdd (a : Fin n) : hzEulerDer n (X (Fin.natAdd n a)) = 0 := by
  simp [hzEulerDer, hzVecField_X]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.2 fun h =>
    absurd (congrArg Fin.val h) (by simp; omega)

@[simp] theorem hzEulerDaggerDer_X_castAdd (a : Fin n) :
    hzEulerDaggerDer n (X (Fin.castAdd n a)) = 0 := by
  simp [hzEulerDaggerDer, hzVecField_X]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.2 fun h =>
    absurd (congrArg Fin.val h) (by simp; omega)

private theorem hzEulerDaggerDer_X_natAdd (a : Fin n) :
    hzEulerDaggerDer n (X (Fin.natAdd n a)) = X (Fin.natAdd n a) := by
  simp [hzEulerDaggerDer, hzVecField_X]

private theorem hzEulerDer_hzNormSq : hzEulerDer n (hzNormSq n) = hzNormSq n := by
  simp only [hzNormSq, map_sum, Derivation.leibniz, smul_eq_mul, hzEulerDer_X_castAdd,
    hzEulerDer_X_natAdd, mul_zero, zero_add, mul_comm]

private theorem hzEulerDaggerDer_hzNormSq : hzEulerDaggerDer n (hzNormSq n) = hzNormSq n := by
  simp only [hzNormSq, map_sum, Derivation.leibniz, smul_eq_mul, hzEulerDaggerDer_X_castAdd,
    hzEulerDaggerDer_X_natAdd, mul_zero, add_zero]

theorem hzEulerOp_comm_hzNormSqOp :
    hzEulerOp n * hzNormSqOp n - hzNormSqOp n * hzEulerOp n = hzNormSqOp n := by
  rw [hzEulerOp_eq, hzNormSqOp_eq_mulLeft, derivation_comm_mulLeft, hzEulerDer_hzNormSq]

theorem hzEulerDaggerOp_comm_hzNormSqOp :
    hzEulerDaggerOp n * hzNormSqOp n - hzNormSqOp n * hzEulerDaggerOp n = hzNormSqOp n := by
  rw [hzEulerDaggerOp_eq, hzNormSqOp_eq_mulLeft, derivation_comm_mulLeft,
    hzEulerDaggerDer_hzNormSq]

theorem hzEulerOp_comm_hzLapOp :
    hzEulerOp n * hzLapOp n - hzLapOp n * hzEulerOp n = -hzLapOp n := by
  refine comm_eq_of_hermFischer_adjoint hermFischer_hzEulerOp hermFischer_hzLapOp
    (C' := -hzNormSqOp n) (fun f g => ?_) ?_
  · simp [hermFischer_hzLapOp]
  · rw [← neg_sub, hzEulerOp_comm_hzNormSqOp]

theorem hzEulerDaggerOp_comm_hzLapOp :
    hzEulerDaggerOp n * hzLapOp n - hzLapOp n * hzEulerDaggerOp n = -hzLapOp n := by
  refine comm_eq_of_hermFischer_adjoint hermFischer_hzEulerDaggerOp hermFischer_hzLapOp
    (C' := -hzNormSqOp n) (fun f g => ?_) ?_
  · simp [hermFischer_hzLapOp]
  · rw [← neg_sub, hzEulerDaggerOp_comm_hzNormSqOp]

/-- **The harmonic `𝔰𝔩(2)`** [BDeSELS14b, §1]: `H = E_z + E_{z̄} + n`, `X = ½|z|²`,
`Y = −½Δ_{2n} = −2∑ⱼ∂_{zⱼ}∂_{z̄ⱼ}` satisfy `[H, X] = 2X`, `[H, Y] = −2Y`, `[X, Y] = H`. -/
theorem isSlTwoTriple_harmonic :
    IsSlTwoTriple (hzEulerOp n + hzEulerDaggerOp n + (n : ℂ) • 1) ((1 / 2 : ℂ) • hzNormSqOp n)
      ((-2 : ℂ) • hzLapOp n) where
  hx := by
    have h1 := hzEulerOp_comm_hzNormSqOp (n := n)
    have h2 := hzEulerDaggerOp_comm_hzNormSqOp (n := n)
    rw [sub_eq_iff_eq_add] at h1 h2
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h2]
    module
  hy := by
    have h1 := hzEulerOp_comm_hzLapOp (n := n)
    have h2 := hzEulerDaggerOp_comm_hzLapOp (n := n)
    rw [sub_eq_iff_eq_add] at h1 h2
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h2]
    module
  xy := by
    have h := hzLapOp_comm_hzNormSqOp (n := n)
    rw [sub_eq_iff_eq_add] at h
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h]
    module

end Harmonic
section Sp
variable {p : ℕ}

local notation "vf" => hzVecField (n := p + p)

/-- The Cartan element `H_j = Z_{2j−1,2j−1} − Z_{2j,2j}` of `𝔰𝔭_{2p}(ℂ)` on `ℂ[z, z̄]`,
`Z_{ab} = z_a∂_{z_b} − z̄_b∂_{z̄_a}` the action of the matrix unit `E_{ab}` of `𝔤𝔩_{2p}(ℂ)`. -/
def sympSpCartanDer (j : Fin p) : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) :=
  (vf (zOdd j) (zOdd j) - vf (zbOdd j) (zbOdd j)) - (vf (zEven j) (zEven j) - vf (zbEven j) (zbEven j))

/-- The root vector `Z_{2j−1,2j}` of `2Lⱼ`. -/
def sympSpRootLongDer (j : Fin p) : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) :=
  vf (zOdd j) (zEven j) - vf (zbEven j) (zbOdd j)

/-- The root vector `Z_{2j,2j−1}` of `−2Lⱼ`. -/
def sympSpRootLongNegDer (j : Fin p) : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) :=
  vf (zEven j) (zOdd j) - vf (zbOdd j) (zbEven j)

/-- The root vector `Z_{2k,2j} − Z_{2j−1,2k−1}` of `Lⱼ − Lₖ`. -/
def sympSpRootDiffDer (j k : Fin p) : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) :=
  (vf (zEven k) (zEven j) - vf (zbEven j) (zbEven k)) - (vf (zOdd j) (zOdd k) - vf (zbOdd k) (zbOdd j))

/-- The root vector `−Z_{2k−1,2j} − Z_{2j−1,2k}` of `Lⱼ + Lₖ`. -/
def sympSpRootSumDer (j k : Fin p) : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) :=
  -(vf (zOdd k) (zEven j) - vf (zbEven j) (zbOdd k)) - (vf (zOdd j) (zEven k) - vf (zbEven k) (zbOdd j))

/-- The root vector `−Z_{2j,2k−1} − Z_{2k,2j−1}` of `−Lⱼ − Lₖ`. -/
def sympSpRootSumNegDer (j k : Fin p) : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) :=
  -(vf (zEven j) (zOdd k) - vf (zbOdd k) (zbEven j)) - (vf (zEven k) (zOdd j) - vf (zbOdd j) (zbEven k))

private theorem bracket_sympSpCartanDer_sympEDer (j : Fin p) : ⁅sympSpCartanDer j, sympEDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpCartanDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem bracket_sympSpCartanDer_sympEDaggerDer (j : Fin p) : ⁅sympSpCartanDer j, sympEDaggerDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpCartanDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem sympSpCartanDer_hzNormSq (j : Fin p) : sympSpCartanDer j (hzNormSq (p + p)) = 0 := by
  simp [hzNormSq_symp, Derivation.leibniz, sympSpCartanDer, hzVecField_X]
  ring

private theorem bracket_sympSpRootLongDer_sympEDer (j : Fin p) : ⁅sympSpRootLongDer j, sympEDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootLongDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem bracket_sympSpRootLongDer_sympEDaggerDer (j : Fin p) : ⁅sympSpRootLongDer j, sympEDaggerDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootLongDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem sympSpRootLongDer_hzNormSq (j : Fin p) : sympSpRootLongDer j (hzNormSq (p + p)) = 0 := by
  simp [hzNormSq_symp, Derivation.leibniz, sympSpRootLongDer, hzVecField_X]
  ring

private theorem bracket_sympSpRootLongNegDer_sympEDer (j : Fin p) : ⁅sympSpRootLongNegDer j, sympEDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootLongNegDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem bracket_sympSpRootLongNegDer_sympEDaggerDer (j : Fin p) : ⁅sympSpRootLongNegDer j, sympEDaggerDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootLongNegDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem sympSpRootLongNegDer_hzNormSq (j : Fin p) : sympSpRootLongNegDer j (hzNormSq (p + p)) = 0 := by
  simp [hzNormSq_symp, Derivation.leibniz, sympSpRootLongNegDer, hzVecField_X]
  ring

private theorem bracket_sympSpRootDiffDer_sympEDer (j k : Fin p) : ⁅sympSpRootDiffDer j k, sympEDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootDiffDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem bracket_sympSpRootDiffDer_sympEDaggerDer (j k : Fin p) : ⁅sympSpRootDiffDer j k, sympEDaggerDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootDiffDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem sympSpRootDiffDer_hzNormSq (j k : Fin p) : sympSpRootDiffDer j k (hzNormSq (p + p)) = 0 := by
  simp [hzNormSq_symp, Derivation.leibniz, sympSpRootDiffDer, hzVecField_X]
  ring

private theorem bracket_sympSpRootSumDer_sympEDer (j k : Fin p) : ⁅sympSpRootSumDer j k, sympEDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootSumDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem bracket_sympSpRootSumDer_sympEDaggerDer (j k : Fin p) : ⁅sympSpRootSumDer j k, sympEDaggerDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootSumDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem sympSpRootSumDer_hzNormSq (j k : Fin p) : sympSpRootSumDer j k (hzNormSq (p + p)) = 0 := by
  simp [hzNormSq_symp, Derivation.leibniz, sympSpRootSumDer, hzVecField_X]
  ring

private theorem bracket_sympSpRootSumNegDer_sympEDer (j k : Fin p) : ⁅sympSpRootSumNegDer j k, sympEDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootSumNegDer, hzVecField_X] <;> split_ifs <;> first | (simp_all; done) | (simp_all; abel)

private theorem bracket_sympSpRootSumNegDer_sympEDaggerDer (j k : Fin p) : ⁅sympSpRootSumNegDer j k, sympEDaggerDer p⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply, sympSpRootSumNegDer, hzVecField_X] <;> split_ifs <;> simp_all

private theorem sympSpRootSumNegDer_hzNormSq (j k : Fin p) : sympSpRootSumNegDer j k (hzNormSq (p + p)) = 0 := by
  simp [hzNormSq_symp, Derivation.leibniz, sympSpRootSumNegDer, hzVecField_X]
  ring

private theorem hermFischer_sympSpCartanDer (j : Fin p) (f g : HZPoly (p + p)) :
    hermFischer (sympSpCartanDer j f) g = hermFischer f (sympSpCartanDer j g) := by
  simp [sympSpCartanDer, sub_eq_add_neg, hermFischer_hzVecField]

private theorem hermFischer_sympSpRootLongDer (j : Fin p) (f g : HZPoly (p + p)) :
    hermFischer (sympSpRootLongDer j f) g = hermFischer f (sympSpRootLongNegDer j g) := by
  simp [sympSpRootLongDer, sympSpRootLongNegDer, sub_eq_add_neg, hermFischer_hzVecField]

private theorem hermFischer_sympSpRootLongNegDer (j : Fin p) (f g : HZPoly (p + p)) :
    hermFischer (sympSpRootLongNegDer j f) g = hermFischer f (sympSpRootLongDer j g) := by
  simp [sympSpRootLongDer, sympSpRootLongNegDer, sub_eq_add_neg, hermFischer_hzVecField]

private theorem hermFischer_sympSpRootDiffDer (j k : Fin p) (f g : HZPoly (p + p)) :
    hermFischer (sympSpRootDiffDer j k f) g = hermFischer f (sympSpRootDiffDer k j g) := by
  simp [sympSpRootDiffDer, sub_eq_add_neg, hermFischer_hzVecField]

private theorem hermFischer_sympSpRootSumDer (j k : Fin p) (f g : HZPoly (p + p)) :
    hermFischer (sympSpRootSumDer j k f) g = hermFischer f (sympSpRootSumNegDer j k g) := by
  simp [sympSpRootSumDer, sympSpRootSumNegDer, sub_eq_add_neg, hermFischer_hzVecField]

private theorem hermFischer_sympSpRootSumNegDer (j k : Fin p) (f g : HZPoly (p + p)) :
    hermFischer (sympSpRootSumNegDer j k f) g = hermFischer f (sympSpRootSumDer j k g) := by
  simp [sympSpRootSumDer, sympSpRootSumNegDer, sub_eq_add_neg, hermFischer_hzVecField]

end Sp
section Gens
variable {p : ℕ}

/-- The derivations of the basis of `𝔰𝔭_{2p}(ℂ)`: the Cartan elements, the long root vectors of
`±2Lⱼ`, the root vectors of `Lⱼ − Lₖ` (`j ≠ k`) and of `±(Lⱼ + Lₖ)` (`j < k`). -/
def sympSpGensDer (p : ℕ) : Set (Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p))) :=
  Set.range sympSpCartanDer ∪ Set.range sympSpRootLongDer ∪ Set.range sympSpRootLongNegDer ∪
    {D | ∃ j k, j ≠ k ∧ D = sympSpRootDiffDer j k} ∪ {D | ∃ j k, j < k ∧ D = sympSpRootSumDer j k} ∪
    {D | ∃ j k, j < k ∧ D = sympSpRootSumNegDer j k}

/-- **The basis of `𝔰𝔭_{2p}(ℂ)` acting on `ℂ[z, z̄]`** [BDeSELS14b, §2], [BDeSELS14, §4.2]. -/
def sympSpGens (p : ℕ) : Set (Module.End ℂ (HZPoly (p + p))) :=
  (fun D : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) => (D : Module.End ℂ (HZPoly (p + p)))) ''
    sympSpGensDer p

/-- The Cartan elements `H_j` of `𝔰𝔭_{2p}(ℂ)` on `ℂ[z, z̄]`. -/
def sympSpCartan (j : Fin p) : Module.End ℂ (HZPoly (p + p)) := (sympSpCartanDer j : _ →ₗ[ℂ] _)

/-- The positive root vectors: those of `2Lⱼ`, `Lⱼ − Lₖ` and `Lⱼ + Lₖ`, `j < k`. -/
def sympSpRaising (p : ℕ) : Set (Module.End ℂ (HZPoly (p + p))) :=
  (fun D : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p)) => (D : Module.End ℂ (HZPoly (p + p)))) ''
    (Set.range sympSpRootLongDer ∪ {D | ∃ j k, j < k ∧ D = sympSpRootDiffDer j k} ∪
      {D | ∃ j k, j < k ∧ D = sympSpRootSumDer j k})

theorem sympSpCartan_mem_sympSpGens (j : Fin p) : sympSpCartan j ∈ sympSpGens p :=
  ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))), rfl⟩

theorem sympSpRaising_subset_sympSpGens : sympSpRaising p ⊆ sympSpGens p := by
  rintro _ ⟨D, ((⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩), rfl⟩
  · exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))), rfl⟩
  · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨j, k, hjk.ne, rfl⟩)), rfl⟩
  · exact ⟨_, Or.inl (Or.inr ⟨j, k, hjk, rfl⟩), rfl⟩

/-- Each basis derivation commutes with `𝓔` and `𝓔†`, kills `|z|²` and has a basis derivation as
Fischer adjoint. -/
theorem sympSpGensDer_props {D : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p))}
    (hD : D ∈ sympSpGensDer p) :
    ⁅D, sympEDer p⁆ = 0 ∧ ⁅D, sympEDaggerDer p⁆ = 0 ∧ D (hzNormSq (p + p)) = 0 ∧
      ∃ D' ∈ sympSpGensDer p, ∀ f g, hermFischer (D f) g = hermFischer f (D' g) := by
  rcases hD with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩) |
    ⟨j, k, hjk, rfl⟩
  · exact ⟨bracket_sympSpCartanDer_sympEDer j, bracket_sympSpCartanDer_sympEDaggerDer j,
      sympSpCartanDer_hzNormSq j, _, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))),
      hermFischer_sympSpCartanDer j⟩
  · exact ⟨bracket_sympSpRootLongDer_sympEDer j, bracket_sympSpRootLongDer_sympEDaggerDer j,
      sympSpRootLongDer_hzNormSq j, _, Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))),
      hermFischer_sympSpRootLongDer j⟩
  · exact ⟨bracket_sympSpRootLongNegDer_sympEDer j, bracket_sympSpRootLongNegDer_sympEDaggerDer j,
      sympSpRootLongNegDer_hzNormSq j, _, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))),
      hermFischer_sympSpRootLongNegDer j⟩
  · exact ⟨bracket_sympSpRootDiffDer_sympEDer j k, bracket_sympSpRootDiffDer_sympEDaggerDer j k,
      sympSpRootDiffDer_hzNormSq j k, _, Or.inl (Or.inl (Or.inr ⟨k, j, hjk.symm, rfl⟩)),
      hermFischer_sympSpRootDiffDer j k⟩
  · exact ⟨bracket_sympSpRootSumDer_sympEDer j k, bracket_sympSpRootSumDer_sympEDaggerDer j k,
      sympSpRootSumDer_hzNormSq j k, _, Or.inr ⟨j, k, hjk, rfl⟩, hermFischer_sympSpRootSumDer j k⟩
  · exact ⟨bracket_sympSpRootSumNegDer_sympEDer j k, bracket_sympSpRootSumNegDer_sympEDaggerDer j k,
      sympSpRootSumNegDer_hzNormSq j k, _, Or.inl (Or.inr ⟨j, k, hjk, rfl⟩),
      hermFischer_sympSpRootSumNegDer j k⟩

/-- **[BDeSELS14b, Lemma 3]**: `𝓔` commutes with `𝔰𝔭_{2p}(ℂ)`. -/
theorem sympE_commute_sympSpGens {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpGens p) :
    sympE p * g = g * sympE p := by
  obtain ⟨D, hD, rfl⟩ := hg
  have := end_bracket (sympSpGensDer_props hD).1
  rw [Derivation.coe_zero_linearMap, sub_eq_zero] at this
  exact this.symm

/-- **[BDeSELS14b, Lemma 3]**: `𝓔†` commutes with `𝔰𝔭_{2p}(ℂ)`. -/
theorem sympEDagger_commute_sympSpGens {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpGens p) :
    sympEDagger p * g = g * sympEDagger p := by
  obtain ⟨D, hD, rfl⟩ := hg
  have := end_bracket (sympSpGensDer_props hD).2.1
  rw [Derivation.coe_zero_linearMap, sub_eq_zero] at this
  exact this.symm

/-- `𝔰𝔭_{2p}(ℂ)` commutes with `Δ`. -/
theorem hzLapOp_commute_sympSpGens {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpGens p) :
    hzLapOp (p + p) * g = g * hzLapOp (p + p) := by
  obtain ⟨D, hD, rfl⟩ := hg
  obtain ⟨D', hD', hadj⟩ := (sympSpGensDer_props hD).2.2.2
  have h := comm_eq_of_hermFischer_adjoint (A := (D : Module.End ℂ (HZPoly (p + p)))) (C := 0)
    (C' := 0) hadj hermFischer_hzLapOp (fun f g => by simp) (B' := hzNormSqOp (p + p)) (by
      rw [hzNormSqOp_eq_mulLeft, ← neg_sub, derivation_comm_mulLeft, (sympSpGensDer_props hD').2.2.1,
        LinearMap.mulLeft_zero_eq_zero, neg_zero])
  rw [sub_eq_zero] at h
  exact h.symm

end Gens

section Bidegree

variable {n : ℕ} {k l : ℤ} {v : HPoly ℂ n}

theorem hzVecField_eq (a b : Fin (n + n)) :
    (hzVecField a b : Module.End ℂ (HZPoly n)) = zVarMul a * zVarDer b := rfl

private theorem hzVecField_castAdd_castAdd_mem (i j : Fin n) (hv : v ∈ hPolyHom ℂ n k l) :
    hzPolyOp ℂ (hzVecField (Fin.castAdd n i) (Fin.castAdd n j)) v ∈ hPolyHom ℂ n k l := by
  rw [hzVecField_eq, hzPolyOp_mul, mul_apply_eq_comp]
  simpa using zVarMul_castAdd_mem i (zVarDer_castAdd_mem j hv)

private theorem hzVecField_natAdd_natAdd_mem (i j : Fin n) (hv : v ∈ hPolyHom ℂ n k l) :
    hzPolyOp ℂ (hzVecField (Fin.natAdd n i) (Fin.natAdd n j)) v ∈ hPolyHom ℂ n k l := by
  rw [hzVecField_eq, hzPolyOp_mul, mul_apply_eq_comp]
  simpa using zVarMul_natAdd_mem i (zVarDer_natAdd_mem j hv)

private theorem hzVecField_castAdd_natAdd_mem (i j : Fin n) (hv : v ∈ hPolyHom ℂ n k l) :
    hzPolyOp ℂ (hzVecField (Fin.castAdd n i) (Fin.natAdd n j)) v ∈ hPolyHom ℂ n (k + 1) (l - 1) := by
  rw [hzVecField_eq, hzPolyOp_mul, mul_apply_eq_comp]
  exact zVarMul_castAdd_mem i (zVarDer_natAdd_mem j hv)

private theorem hzVecField_natAdd_castAdd_mem (i j : Fin n) (hv : v ∈ hPolyHom ℂ n k l) :
    hzPolyOp ℂ (hzVecField (Fin.natAdd n i) (Fin.castAdd n j)) v ∈ hPolyHom ℂ n (k - 1) (l + 1) := by
  rw [hzVecField_eq, hzPolyOp_mul, mul_apply_eq_comp]
  exact zVarMul_natAdd_mem i (zVarDer_castAdd_mem j hv)

private theorem hzPolyOp_derivation_sub (D₁ D₂ : Derivation ℂ (HZPoly n) (HZPoly n)) :
    hzPolyOp ℂ ((D₁ - D₂ : Derivation ℂ (HZPoly n) (HZPoly n)) : Module.End ℂ (HZPoly n)) =
      hzPolyOp ℂ (D₁ : Module.End ℂ (HZPoly n)) - hzPolyOp ℂ D₂ := by
  rw [Derivation.coe_sub_linearMap, hzPolyOp_sub]

private theorem hzPolyOp_derivation_neg (D : Derivation ℂ (HZPoly n) (HZPoly n)) :
    hzPolyOp ℂ ((-D : Derivation ℂ (HZPoly n) (HZPoly n)) : Module.End ℂ (HZPoly n)) =
      -hzPolyOp ℂ (D : Module.End ℂ (HZPoly n)) := by
  rw [Derivation.coe_neg_linearMap]
  exact map_neg (LinearMap.rTensorHom ℂ) (D : Module.End ℂ (HZPoly n))

end Bidegree

section SympBidegree

variable {p : ℕ} {k l : ℤ} {v : HPoly ℂ (p + p)}

private theorem sympE_mem_hPolyHom (hv : v ∈ hPolyHom ℂ (p + p) k l) :
    hzPolyOp ℂ (sympE p) v ∈ hPolyHom ℂ (p + p) (k + 1) (l - 1) := by
  rw [sympE, sympEDer, Derivation.coe_sum_linearMap, hzPolyOp_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [hzPolyOp_derivation_sub, LinearMap.sub_apply]
  exact sub_mem (hzVecField_castAdd_natAdd_mem _ _ hv) (hzVecField_castAdd_natAdd_mem _ _ hv)

private theorem sympEDagger_mem_hPolyHom (hv : v ∈ hPolyHom ℂ (p + p) k l) :
    hzPolyOp ℂ (sympEDagger p) v ∈ hPolyHom ℂ (p + p) (k - 1) (l + 1) := by
  rw [sympEDagger, sympEDaggerDer, Derivation.coe_sum_linearMap, hzPolyOp_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [hzPolyOp_derivation_sub, LinearMap.sub_apply]
  exact sub_mem (hzVecField_natAdd_castAdd_mem _ _ hv) (hzVecField_natAdd_castAdd_mem _ _ hv)

/-- The basis of `𝔰𝔭_{2p}(ℂ)` keeps the bidegree. -/
private theorem sympSpGensDer_mem_hPolyHom {D : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p))}
    (hD : D ∈ sympSpGensDer p) (hv : v ∈ hPolyHom ℂ (p + p) k l) :
    hzPolyOp ℂ (D : Module.End ℂ (HZPoly (p + p))) v ∈ hPolyHom ℂ (p + p) k l := by
  have cc := fun i j : Fin (p + p) => hzVecField_castAdd_castAdd_mem i j hv
  have nn := fun i j : Fin (p + p) => hzVecField_natAdd_natAdd_mem i j hv
  rcases hD with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, -, rfl⟩) | ⟨j, k, -, rfl⟩) |
    ⟨j, k, -, rfl⟩ <;>
  simp only [sympSpCartanDer, sympSpRootLongDer, sympSpRootLongNegDer, sympSpRootDiffDer,
    sympSpRootSumDer, sympSpRootSumNegDer, hzPolyOp_derivation_sub, hzPolyOp_derivation_neg,
    LinearMap.sub_apply, LinearMap.neg_apply]
  · exact sub_mem (sub_mem (cc _ _) (nn _ _)) (sub_mem (cc _ _) (nn _ _))
  · exact sub_mem (cc _ _) (nn _ _)
  · exact sub_mem (cc _ _) (nn _ _)
  · exact sub_mem (sub_mem (cc _ _) (nn _ _)) (sub_mem (cc _ _) (nn _ _))
  · exact sub_mem (neg_mem (sub_mem (cc _ _) (nn _ _))) (sub_mem (cc _ _) (nn _ _))
  · exact sub_mem (neg_mem (sub_mem (cc _ _) (nn _ _))) (sub_mem (cc _ _) (nn _ _))

end SympBidegree

section Spaces

variable {p : ℕ}

variable (p) in
/-- **`P_{a,b}(ℝ^{4p}; ℂ)`**, the polynomials of bidegree `(a, b)` in `(z, z̄)`, for integer
`a`, `b` (`⊥` if one is negative). -/
def sympPoly (a b : ℤ) : Submodule ℂ (HZPoly (p + p)) :=
  (hPolyHom ℂ (p + p) a b).map (hzRid (p + p)).toLinearMap

variable (p) in
/-- **`H_{a,b}(ℝ^{4p}; ℂ)`**, the harmonic polynomials of bidegree `(a, b)` (`⊥` if `a < 0` or
`b < 0`). -/
def sympHarm (a b : ℤ) : Submodule ℂ (HZPoly (p + p)) :=
  (hPolyHarm ℂ (p + p) a b).map (hzRid (p + p)).toLinearMap

instance (a b : ℤ) : FiniteDimensional ℂ (sympPoly p a b) := by
  unfold sympPoly; infer_instance

instance (a b : ℤ) : FiniteDimensional ℂ (sympHarm p a b) := by
  have : FiniteDimensional ℂ (hPolyHarm ℂ (p + p) a b) :=
    Submodule.finiteDimensional_of_le inf_le_left
  unfold sympHarm; infer_instance

theorem sympPoly_natCast (a b : ℕ) : sympPoly p a b = hzBihom (p + p) a b := map_hzRid_hPolyHom a b

theorem sympHarm_natCast (a b : ℕ) : sympHarm p a b = hzHarm (p + p) a b :=
  map_hzRid_hPolyHarm a b

theorem sympHarm_le_sympPoly (a b : ℤ) : sympHarm p a b ≤ sympPoly p a b :=
  Submodule.map_mono inf_le_left

theorem sympPoly_eq_bot_of_neg_left {a b : ℤ} (ha : a < 0) : sympPoly p a b = ⊥ := by
  rw [sympPoly, hPolyHom_eq_bot_of_neg_left ha, Submodule.map_bot]

theorem sympPoly_eq_bot_of_neg_right {a b : ℤ} (hb : b < 0) : sympPoly p a b = ⊥ := by
  rw [sympPoly, hPolyHom_eq_bot_of_neg_right hb, Submodule.map_bot]

theorem sympHarm_eq_bot_of_neg_left {a b : ℤ} (ha : a < 0) : sympHarm p a b = ⊥ :=
  eq_bot_iff.2 ((sympHarm_le_sympPoly a b).trans (sympPoly_eq_bot_of_neg_left ha).le)

theorem sympHarm_eq_bot_of_neg_right {a b : ℤ} (hb : b < 0) : sympHarm p a b = ⊥ :=
  eq_bot_iff.2 ((sympHarm_le_sympPoly a b).trans (sympPoly_eq_bot_of_neg_right hb).le)

/-- An operator moving the bidegrees of `ℂ[z, z̄] ⊗ ℂ` moves those of `ℂ[z, z̄]`. -/
private theorem mem_sympPoly_of_hPolyHom {T : Module.End ℂ (HZPoly (p + p))} {a b a' b' : ℤ}
    (h : ∀ v ∈ hPolyHom ℂ (p + p) a b, hzPolyOp ℂ T v ∈ hPolyHom ℂ (p + p) a' b')
    {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) : T f ∈ sympPoly p a' b' := by
  obtain ⟨v, hv, rfl⟩ := hf
  exact ⟨_, h v hv, hzRid_hzPolyOp T v⟩

theorem mem_sympHarm {a b : ℤ} {f : HZPoly (p + p)} :
    f ∈ sympHarm p a b ↔ f ∈ sympPoly p a b ∧ hzLapOp (p + p) f = 0 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv.1, rfl⟩, by rw [LinearEquiv.coe_coe, ← hzRid_hzPolyOp, LinearMap.mem_ker.1 hv.2,
      map_zero]⟩
  · rintro ⟨⟨v, hv, rfl⟩, h⟩
    refine ⟨v, ⟨hv, LinearMap.mem_ker.2 ((hzRid (p + p)).injective ?_)⟩, rfl⟩
    rw [hzRid_hzPolyOp, map_zero]
    exact h

theorem hzEulerOp_of_mem_sympPoly {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) :
    hzEulerOp (p + p) f = (a : ℂ) • f := by
  obtain ⟨v, hv, rfl⟩ := hf
  rw [LinearEquiv.coe_coe, ← hzRid_hzPolyOp, hzEulerOp_of_mem hv, map_smul]

theorem hzEulerDaggerOp_of_mem_sympPoly {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) :
    hzEulerDaggerOp (p + p) f = (b : ℂ) • f := by
  obtain ⟨v, hv, rfl⟩ := hf
  rw [LinearEquiv.coe_coe, ← hzRid_hzPolyOp, hzEulerDaggerOp_of_mem hv, map_smul]

private theorem sympE_mem_sympPoly {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) :
    sympE p f ∈ sympPoly p (a + 1) (b - 1) :=
  mem_sympPoly_of_hPolyHom (fun _ hv => sympE_mem_hPolyHom hv) hf

private theorem sympEDagger_mem_sympPoly {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) :
    sympEDagger p f ∈ sympPoly p (a - 1) (b + 1) :=
  mem_sympPoly_of_hPolyHom (fun _ hv => sympEDagger_mem_hPolyHom hv) hf

/-- `𝓔 : H_{a,b} → H_{a+1,b−1}`. -/
theorem sympE_mem_sympHarm {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p a b) :
    sympE p f ∈ sympHarm p (a + 1) (b - 1) := by
  rw [mem_sympHarm] at hf ⊢
  refine ⟨sympE_mem_sympPoly hf.1, ?_⟩
  rw [← mul_apply_eq_comp, ← sympE_comm_hzLapOp, mul_apply_eq_comp, hf.2, map_zero]

/-- `𝓔† : H_{a,b} → H_{a−1,b+1}`. -/
theorem sympEDagger_mem_sympHarm {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p a b) :
    sympEDagger p f ∈ sympHarm p (a - 1) (b + 1) := by
  rw [mem_sympHarm] at hf ⊢
  refine ⟨sympEDagger_mem_sympPoly hf.1, ?_⟩
  rw [← mul_apply_eq_comp, ← sympEDagger_comm_hzLapOp, mul_apply_eq_comp, hf.2, map_zero]

/-- `𝔰𝔭_{2p}(ℂ)` keeps `H_{a,b}`. -/
theorem sympSpGens_mem_sympHarm {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpGens p)
    {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p a b) : g f ∈ sympHarm p a b := by
  rw [mem_sympHarm] at hf ⊢
  obtain ⟨D, hD, rfl⟩ := id hg
  refine ⟨mem_sympPoly_of_hPolyHom (fun _ hv => sympSpGensDer_mem_hPolyHom hD hv) hf.1, ?_⟩
  rw [← mul_apply_eq_comp, hzLapOp_commute_sympSpGens hg, mul_apply_eq_comp, hf.2, map_zero]

end Spaces

/-! ## Corollary 1: the two `𝔰𝔩(2)`s commute -/

section Cor1

variable {p : ℕ}

private theorem bracket_hzEulerDer_hzEulerDaggerDer :
    ⁅hzEulerDer (p + p), hzEulerDaggerDer (p + p)⁆ = 0 := by
  refine symp_derivation_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    simp [Derivation.commutator_apply]

private theorem comm_of_bracket {n : ℕ} {D₁ D₂ : Derivation ℂ (HZPoly n) (HZPoly n)}
    (h : ⁅D₁, D₂⁆ = 0) : (D₁ : Module.End ℂ (HZPoly n)) * D₂ = D₂ * D₁ := by
  have := end_bracket h
  rwa [Derivation.coe_zero_linearMap, sub_eq_zero] at this

/-- `E_z` and `E_{z̄}` commute. -/
private theorem hzEulerOp_commute_hzEulerDaggerOp :
    hzEulerOp (p + p) * hzEulerDaggerOp (p + p) = hzEulerDaggerOp (p + p) * hzEulerOp (p + p) := by
  rw [hzEulerOp_eq, hzEulerDaggerOp_eq]
  exact comm_of_bracket bracket_hzEulerDer_hzEulerDaggerDer

/-- `𝓔` commutes with `E_z + E_{z̄}`. -/
private theorem sympE_commute_hzEulerSum :
    sympE p * (hzEulerOp (p + p) + hzEulerDaggerOp (p + p)) =
      (hzEulerOp (p + p) + hzEulerDaggerOp (p + p)) * sympE p := by
  have h1 := end_bracket (bracket_hzEulerDer_sympE (p := p))
  have h2 := end_bracket (bracket_hzEulerDaggerDer_sympE (p := p))
  rw [Derivation.coe_neg_linearMap] at h2
  rw [hzEulerOp_eq, hzEulerDaggerOp_eq, sympE, mul_add, add_mul]
  rw [sub_eq_iff_eq_add] at h1 h2
  rw [h1, h2]
  abel

/-- `𝓔†` commutes with `E_z + E_{z̄}`. -/
private theorem sympEDagger_commute_hzEulerSum :
    sympEDagger p * (hzEulerOp (p + p) + hzEulerDaggerOp (p + p)) =
      (hzEulerOp (p + p) + hzEulerDaggerOp (p + p)) * sympEDagger p := by
  have h1 := end_bracket (bracket_hzEulerDer_sympEDagger (p := p))
  have h2 := end_bracket (bracket_hzEulerDaggerDer_sympEDagger (p := p))
  rw [Derivation.coe_neg_linearMap] at h1
  rw [hzEulerOp_eq, hzEulerDaggerOp_eq, sympEDagger, mul_add, add_mul]
  rw [sub_eq_iff_eq_add] at h1 h2
  rw [h1, h2]
  abel

/-- `E_{z̄} − E_z` commutes with `|z|²`. -/
private theorem hzEulerDiff_commute_hzNormSqOp :
    (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) * hzNormSqOp (p + p) =
      hzNormSqOp (p + p) * (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) := by
  have h1 := hzEulerOp_comm_hzNormSqOp (n := p + p)
  have h2 := hzEulerDaggerOp_comm_hzNormSqOp (n := p + p)
  rw [sub_eq_iff_eq_add] at h1 h2
  rw [sub_mul, mul_sub, h1, h2]
  abel

/-- `E_{z̄} − E_z` commutes with `Δ`. -/
private theorem hzEulerDiff_commute_hzLapOp :
    (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) * hzLapOp (p + p) =
      hzLapOp (p + p) * (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) := by
  have h1 := hzEulerOp_comm_hzLapOp (n := p + p)
  have h2 := hzEulerDaggerOp_comm_hzLapOp (n := p + p)
  rw [sub_eq_iff_eq_add] at h1 h2
  rw [sub_mul, mul_sub, h1, h2]
  abel

/-- `E_{z̄} − E_z` commutes with `E_z + E_{z̄} + 2p`. -/
private theorem hzEulerDiff_commute_harmonicH :
    (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) *
        (hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1) =
      (hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1) *
        (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) := by
  have h := hzEulerOp_commute_hzEulerDaggerOp (p := p)
  simp only [mul_add, add_mul, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
    h]
  module

/-- **[BDeSELS14b, Corollary 1]**: the harmonic triple `(E_z + E_{z̄} + 2p, ½|z|², −½Δ)` and the
triple `(E_{z̄} − E_z, 𝓔†, 𝓔)` are `𝔰𝔩(2)`-triples whose elements commute pairwise, so they span
`𝔰𝔩(2) ⊕ 𝔰𝔩(2) ≅ 𝔰𝔬(4)`. -/
theorem corollary_1_commute :
    IsSlTwoTriple (hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1)
        ((1 / 2 : ℂ) • hzNormSqOp (p + p)) ((-2 : ℂ) • hzLapOp (p + p)) ∧
      IsSlTwoTriple (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) (sympEDagger p) (sympE p) ∧
      ∀ A ∈ ({hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1,
          (1 / 2 : ℂ) • hzNormSqOp (p + p), (-2 : ℂ) • hzLapOp (p + p)} :
            Set (Module.End ℂ (HZPoly (p + p)))),
        ∀ B ∈ ({hzEulerDaggerOp (p + p) - hzEulerOp (p + p), sympEDagger p, sympE p} :
            Set (Module.End ℂ (HZPoly (p + p)))), A * B = B * A := by
  refine ⟨isSlTwoTriple_harmonic, isSlTwoTriple_symp, ?_⟩
  have hE1 : sympE p * ((p + p : ℕ) : ℂ) • (1 : Module.End ℂ (HZPoly (p + p))) =
      ((p + p : ℕ) : ℂ) • 1 * sympE p := by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hE2 : sympEDagger p * ((p + p : ℕ) : ℂ) • (1 : Module.End ℂ (HZPoly (p + p))) =
      ((p + p : ℕ) : ℂ) • 1 * sympEDagger p := by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl)
  · exact hzEulerDiff_commute_harmonicH.symm
  · rw [mul_add, add_mul, ← hE2, ← sympEDagger_commute_hzEulerSum]
  · rw [mul_add, add_mul, ← hE1, ← sympE_commute_hzEulerSum]
  · rw [smul_mul_assoc, mul_smul_comm, hzEulerDiff_commute_hzNormSqOp]
  · rw [smul_mul_assoc, mul_smul_comm, sympEDagger_comm_hzNormSqOp]
  · rw [smul_mul_assoc, mul_smul_comm, sympE_comm_hzNormSqOp]
  · rw [smul_mul_assoc, mul_smul_comm, hzEulerDiff_commute_hzLapOp]
  · rw [smul_mul_assoc, mul_smul_comm, sympEDagger_comm_hzLapOp]
  · rw [smul_mul_assoc, mul_smul_comm, sympE_comm_hzLapOp]

end Cor1

end ClassicalAnalysis
