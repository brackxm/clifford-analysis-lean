/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.ComplexClifford
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.Central.End
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The Fock space realization of the spinors

[DSS92, I.4.7, pp. 110–120]: the spinor space of `ℂ_{2m}` realized as the exterior algebra
`Λ ℂ^m` (the Fock space), `ℂ_{2m}` acting through the creation operators `a†ⱼ ξ = wⱼ ∧ ξ`
(`fockCreate`) and the annihilation operators `aⱼ ξ = wⱼ* ⌋ ξ` (`fockAnnihilate`), subject to the
canonical anticommutation relations `aⱼ a†ₖ + a†ₖ aⱼ = δⱼₖ` (`fockAnnihilate_create_add`), all
others anticommuting (`fockCreate_anticomm`, `fockAnnihilate_anticomm`). The generators
`e_{2j} ↦ a†ⱼ − aⱼ`, `e_{2j+1} ↦ i (a†ⱼ + aⱼ)` anticommute and square to `−1`, so
`ℂ ⊗ Cl_{0,2m} ≅ End(Λ ℂ^m)` (`fockEquiv`), injective by simplicity and onto by dimension,
`dim Λ ℂ^m = 2^m`.

The chirality `θ = i^m γ_N` is, up to sign, the parity `ξ ↦ ξ̂` of the Fock space
(`fockChirality_eq_or`), so the Weyl spinors are the even and the odd forms [DSS92, I.4.3.2 (3),
p. 97]: both anticommute with the generators (`fockGen_mul_fockChirality`, `fockGen_mul_fockParity`,
the parity through `contractLeft_involute`), so `θ ξ̂` commutes with all of `End(Λ ℂ^m)`
(`commute_of_commute_fockGen`), is central, hence a scalar, of square `1`.

Pure spinors [DSS92, I.4.9.2, p. 128]: the vectors annihilating a nonzero spinor form an isotropic
subspace (`sum_mul_eq_zero_of_fockVector_eq_zero`), `v v' + v' v = −2 ⟨v, v'⟩`
(`fockVector_anticomm`); the vacuum `1` is annihilated exactly by the `v` with `v₀ⱼ + i v₁ⱼ = 0`
(`fockVector_one_eq_zero_iff`), a subspace of dimension `m` (`finrank_ker_vacuumConstraint`),
maximal, as no isotropic subspace of `ℂ^{2m}` is larger (`finrank_le_of_isotropic`): `1` is a pure
spinor (`vacuum_isPure`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct

namespace CliffordAnalysis

variable (m : ℕ)

/-- The Fock space `Λ ℂ^m`. -/
abbrev FockSpace := ExteriorAlgebra ℂ (Fin m → ℂ)

variable {m}

/-- The creation operator `a†ⱼ ξ = wⱼ ∧ ξ`. -/
def fockCreate (j : Fin m) : Module.End ℂ (FockSpace m) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j 1))

/-- The annihilation operator `aⱼ ξ = wⱼ* ⌋ ξ`. -/
def fockAnnihilate (j : Fin m) : Module.End ℂ (FockSpace m) :=
  contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j)

theorem fockCreate_anticomm (j k : Fin m) :
    fockCreate j * fockCreate k + fockCreate k * fockCreate j = 0 := by
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, fockCreate, LinearMap.mulLeft_apply,
    LinearMap.zero_apply, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

theorem fockAnnihilate_anticomm (j k : Fin m) :
    fockAnnihilate j * fockAnnihilate k + fockAnnihilate k * fockAnnihilate j = 0 := by
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, fockAnnihilate, LinearMap.zero_apply]
  rw [contractLeft_comm, neg_add_cancel]

/-- **The canonical anticommutation relations** `aⱼ a†ₖ + a†ₖ aⱼ = δⱼₖ`. -/
theorem fockAnnihilate_create_add (j k : Fin m) :
    fockAnnihilate j * fockCreate k + fockCreate k * fockAnnihilate j =
      if j = k then 1 else 0 := by
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, fockAnnihilate, fockCreate,
    LinearMap.mulLeft_apply]
  rw [show ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ)) =
    CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin m → ℂ)) (Pi.single k 1) from rfl,
    contractLeft_ι_mul, sub_add_cancel, LinearMap.proj_apply, Pi.single_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem fockCreate_mul_self (j : Fin m) : fockCreate j * fockCreate j = 0 := by
  refine LinearMap.ext fun ξ => ?_
  simp only [Module.End.mul_apply, fockCreate, LinearMap.mulLeft_apply, LinearMap.zero_apply,
    ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

theorem fockAnnihilate_mul_self (j : Fin m) : fockAnnihilate j * fockAnnihilate j = 0 :=
  LinearMap.ext fun ξ => contractLeft_contractLeft _ ξ

/-- The anticommutator of two linear combinations. -/
theorem anticomm_smul_add {R : Type*} [Ring R] [Algebra ℂ R] (X₁ X₂ Y₁ Y₂ : R) (α β γ δ : ℂ) :
    (α • X₁ + β • X₂) * (γ • Y₁ + δ • Y₂) + (γ • Y₁ + δ • Y₂) * (α • X₁ + β • X₂) =
      (α * γ) • (X₁ * Y₁ + Y₁ * X₁) + (α * δ) • (X₁ * Y₂ + Y₂ * X₁) +
        (β * γ) • (X₂ * Y₁ + Y₁ * X₂) + (β * δ) • (X₂ * Y₂ + Y₂ * X₂) := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add]
  module

/-- The generators on `Fin 2 × Fin m`: `a†ⱼ − aⱼ` and `i (a†ⱼ + aⱼ)`. -/
def fockPairGen (p : Fin 2 × Fin m) : Module.End ℂ (FockSpace m) :=
  if p.1 = 0 then (1 : ℂ) • fockCreate p.2 + (-1 : ℂ) • fockAnnihilate p.2
  else Complex.I • fockCreate p.2 + Complex.I • fockAnnihilate p.2

/-- **The generators square to `−1`.** -/
theorem fockPairGen_mul_self (p : Fin 2 × Fin m) : fockPairGen p * fockPairGen p = -1 := by
  have h := anticomm_smul_add (fockCreate p.2) (fockAnnihilate p.2) (fockCreate p.2)
    (fockAnnihilate p.2)
  have hc := fockCreate_mul_self p.2
  have ha := fockAnnihilate_mul_self p.2
  have hca := fockAnnihilate_create_add p.2 p.2
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hca
  have hca' : fockCreate p.2 * fockAnnihilate p.2 + fockAnnihilate p.2 * fockCreate p.2 = 1 := by
    rw [add_comm]; exact hca
  have key : fockPairGen p * fockPairGen p + fockPairGen p * fockPairGen p =
      (-2 : ℂ) • (1 : Module.End ℂ (FockSpace m)) := by
    unfold fockPairGen
    split_ifs
    · rw [h, hc, ha, hca, hca']
      simp only [add_zero, smul_zero, zero_add, ← add_smul]
      congr 1
      ring
    · rw [h, hc, ha, hca, hca']
      simp only [add_zero, smul_zero, zero_add, ← add_smul]
      congr 1
      rw [Complex.I_mul_I]
      ring
  have h2 : (2 : ℂ) • (fockPairGen p * fockPairGen p) =
      (2 : ℂ) • (-1 : Module.End ℂ (FockSpace m)) := by
    rw [two_smul, key, smul_neg, ← neg_smul]
  exact smul_right_injective _ two_ne_zero h2

/-- **Distinct generators anticommute.** -/
theorem fockPairGen_anticomm (p q : Fin 2 × Fin m) (hpq : p ≠ q) :
    fockPairGen p * fockPairGen q = -(fockPairGen q * fockPairGen p) := by
  rw [eq_neg_iff_add_eq_zero]
  obtain ⟨s, j⟩ := p
  obtain ⟨t, k⟩ := q
  by_cases hjk : j = k
  · subst hjk
    have hst : s ≠ t := fun h => hpq (by rw [h])
    have hc := fockCreate_mul_self j
    have ha := fockAnnihilate_mul_self j
    have hca := fockAnnihilate_create_add j j
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hca
    have hca' : fockCreate j * fockAnnihilate j + fockAnnihilate j * fockCreate j = 1 := by
      rw [add_comm]; exact hca
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst |
      (simp only [fockPairGen, Fin.zero_eta, Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
       refine (anticomm_smul_add _ _ _ _ _ _ _ _).trans ?_
       rw [hc, ha, hca, hca']
       simp only [add_zero, smul_zero, zero_add, ← add_smul]
       convert zero_smul ℂ (1 : Module.End ℂ (FockSpace m)) using 2
       ring)
  · have h11 := fockCreate_anticomm j k
    have h22 := fockAnnihilate_anticomm j k
    have h21 := fockAnnihilate_create_add j k
    have h12 := fockAnnihilate_create_add k j
    simp only [hjk, ↓reduceIte] at h21
    simp only [Ne.symm hjk, ↓reduceIte] at h12
    rw [add_comm] at h12
    unfold fockPairGen
    split_ifs <;>
      refine (anticomm_smul_add _ _ _ _ _ _ _ _).trans ?_ <;>
      rw [h11, h12, h21, h22] <;> simp

variable (m)

/-- The `2m` generators, through `Fin 2 × Fin m ≃ Fin (2m)`. -/
def fockGen (i : Fin (2 * m)) : Module.End ℂ (FockSpace m) :=
  fockPairGen (finProdFinEquiv.symm i)

/-- `Cl_{0,2m} → End(Λ ℂ^m)`, `eᵢ ↦` the `i`th generator. -/
def cliffordFockHom : EuclideanCliffordAlgebra (2 * m) →ₐ[ℝ] Module.End ℂ (FockSpace m) :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ (fockGen m),
    linearCombination_mul_self_of_anticommute _ (fun _ => fockPairGen_mul_self _)
      (fun _ _ h => fockPairGen_anticomm _ _ (finProdFinEquiv.symm.injective.ne h))⟩

/-- `ℂ ⊗ Cl_{0,2m} → End(Λ ℂ^m)`. -/
def complexFockHom : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) →ₐ[ℂ] Module.End ℂ (FockSpace m) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) (cliffordFockHom m)
    fun z _ => Algebra.commute_algebraMap_left z _

theorem complexFockHom_tmul (z : ℂ) (a : EuclideanCliffordAlgebra (2 * m)) :
    complexFockHom m (z ⊗ₜ a) = algebraMap ℂ _ z * cliffordFockHom m a :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem finrank_fockSpace : Module.finrank ℂ (FockSpace m) = 2 ^ m := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra, Fintype.card_finset,
    Fintype.card_fin]

theorem complexFockHom_bijective : Function.Bijective (complexFockHom m) := by
  have : FiniteDimensional ℂ (FockSpace m) :=
    Module.Finite.of_basis (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra
  have : Nontrivial (FockSpace m) := by
    rw [← Module.finrank_pos_iff (R := ℂ), finrank_fockSpace]
    positivity
  have hinj : Function.Injective (complexFockHom m) := injective_of_complexClifford _
  refine ⟨hinj, ?_⟩
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) :=
    Module.Finite.of_basis ((euclideanCliffordBasis (2 * m)).baseChange ℂ)
  have hd : Module.finrank ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) =
      Module.finrank ℂ (Module.End ℂ (FockSpace m)) := by
    rw [Module.finrank_baseChange, finrank_euclideanCliffordAlgebra, Module.finrank_linearMap,
      finrank_fockSpace, pow_mul, ← mul_pow]
    norm_num
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (complexFockHom m).toLinearMap)).mp hinj

/-- **The Fock space realization** [DSS92, I.4.7, p. 110]: `ℂ_{2m} ≅ End(Λ ℂ^m)`. -/
def fockEquiv : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) ≃ₐ[ℂ] Module.End ℂ (FockSpace m) :=
  AlgEquiv.ofBijective (complexFockHom m) (complexFockHom_bijective m)

section Parity

variable {m}

theorem contractLeft_involute (d : Module.Dual ℂ (Fin m → ℂ)) (x : FockSpace m) :
    contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) d (involute x) =
      -involute (contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) d x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contractLeft_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | ι_mul x v hx =>
    rw [map_mul, involute_ι, neg_mul, map_neg, contractLeft_ι_mul, hx, contractLeft_ι_mul, map_sub,
      map_smul, map_mul, involute_ι]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]

variable (m)

/-- The parity `ξ ↦ ξ̂` of `Λ ℂ^m`, `+1` on even and `−1` on odd forms. -/
def fockParity : Module.End ℂ (FockSpace m) :=
  (involute : FockSpace m →ₐ[ℂ] FockSpace m).toLinearMap

variable {m}

theorem fockParity_one : fockParity m (1 : FockSpace m) = 1 := by
  simp [fockParity]

theorem fockParity_mul_create (j : Fin m) :
    fockParity m * fockCreate j = -(fockCreate j * fockParity m) := by
  refine LinearMap.ext fun ξ => ?_
  simp only [Module.End.mul_apply, fockParity, fockCreate, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, LinearMap.neg_apply, map_mul]
  rw [show ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ)) =
    CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin m → ℂ)) (Pi.single j 1) from rfl, involute_ι,
    neg_mul]

theorem fockParity_mul_annihilate (j : Fin m) :
    fockParity m * fockAnnihilate j = -(fockAnnihilate j * fockParity m) := by
  refine LinearMap.ext fun ξ => ?_
  simp only [Module.End.mul_apply, fockParity, fockAnnihilate, AlgHom.toLinearMap_apply,
    LinearMap.neg_apply]
  rw [contractLeft_involute, neg_neg]

theorem fockParity_mul_self : fockParity m * fockParity m = 1 :=
  LinearMap.ext fun ξ => involute_involute ξ

end Parity

section Chirality

/-- The chirality `θ = i^m γ_N` in the Fock model. -/
def fockChirality : Module.End ℂ (FockSpace m) :=
  Complex.I ^ m • cliffordFockHom m (euclideanPseudoscalar (2 * m))

variable {m}

theorem cliffordFockHom_gen (i : Fin (2 * m)) :
    cliffordFockHom m (ι (euclideanQuadraticForm (2 * m)) (standardBasisVector i)) =
      fockGen m i := by
  rw [cliffordFockHom, CliffordAlgebra.lift_ι_apply]
  change Fintype.linearCombination ℝ (fockGen m) (Pi.single i 1) = _
  rw [Fintype.linearCombination_apply_single, one_smul]

theorem fockGen_mul_fockChirality (i : Fin (2 * m)) :
    fockGen m i * fockChirality m = -(fockChirality m * fockGen m i) := by
  rw [fockChirality, mul_smul_comm, smul_mul_assoc, ← cliffordFockHom_gen, ← map_mul,
    gen_mul_euclideanPseudoscalar_two_mul, map_neg, map_mul, smul_neg]

theorem fockChirality_mul_self : fockChirality m * fockChirality m = 1 := by
  rw [fockChirality, smul_mul_smul_comm, ← map_mul, euclideanCliffordMonomial_mul_self,
    Finset.card_univ, Fintype.card_fin, neg_one_pow_card_pseudoscalar, map_smul, map_one,
    ← pow_add, ← two_mul, pow_mul, Complex.I_sq]
  have h : ((-1 : ℝ) ^ m) • (1 : Module.End ℂ (FockSpace m)) = ((-1 : ℂ) ^ m) • 1 :=
    LinearMap.ext fun ξ => by
      simp only [LinearMap.smul_apply, Module.End.one_apply]
      rw [← Complex.coe_smul]
      push_cast
      rfl
  rw [h, smul_smul, ← mul_pow]
  norm_num

theorem fockGen_mul_fockParity (i : Fin (2 * m)) :
    fockGen m i * fockParity m = -(fockParity m * fockGen m i) := by
  have hc := fun j => (neg_eq_iff_eq_neg.mpr (fockParity_mul_create (m := m) j)).symm
  have ha := fun j => (neg_eq_iff_eq_neg.mpr (fockParity_mul_annihilate (m := m) j)).symm
  rw [fockGen, fockPairGen]
  split_ifs <;>
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc, ha, smul_neg, neg_add]


/-- An endomorphism commuting with the generators commutes with everything. -/
theorem commute_of_commute_fockGen {X : Module.End ℂ (FockSpace m)}
    (h : ∀ i, Commute X (fockGen m i)) (Y : Module.End ℂ (FockSpace m)) : Commute X Y := by
  have hcl : ∀ a : EuclideanCliffordAlgebra (2 * m), Commute X (cliffordFockHom m a) := by
    intro a
    induction a using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | ι v =>
      rw [cliffordFockHom, CliffordAlgebra.lift_ι_apply]
      change Commute X (Fintype.linearCombination ℝ (fockGen m) v)
      rw [Fintype.linearCombination_apply]
      exact Commute.sum_right _ _ _ fun i _ => (h i).smul_right _
    | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
  obtain ⟨z, rfl⟩ := (complexFockHom_bijective m).2 Y
  induction z using TensorProduct.inductionOn with
  | tmul w a =>
    rw [complexFockHom_tmul]
    exact (Algebra.commute_algebraMap_right _ _).mul_right (hcl a)
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

/-- **The chirality is the parity of the Fock space, up to sign** [DSS92, I.4.3.2 (3), p. 97]: the
Weyl spinors `S^±` are the even and the odd forms `Λ^{even} ℂ^m`, `Λ^{odd} ℂ^m`. `θ` and the parity
both anticommute with the generators, so `θ π` is central, a scalar of square `1`. -/
theorem fockChirality_eq_or :
    fockChirality m = fockParity m ∨ fockChirality m = -fockParity m := by
  set θ := fockChirality m
  set π := fockParity m
  have hP : ∀ i, Commute (θ * π) (fockGen m i) := fun i => by
    have h1 : π * fockGen m i + fockGen m i * π = 0 := by
      rw [fockGen_mul_fockParity, add_neg_cancel]
    have h2 : θ * fockGen m i + fockGen m i * θ = 0 := by
      rw [fockGen_mul_fockChirality, add_neg_cancel]
    rw [Commute, SemiconjBy, ← sub_eq_zero]
    calc θ * π * fockGen m i - fockGen m i * (θ * π)
        = θ * (π * fockGen m i + fockGen m i * π) - (θ * fockGen m i + fockGen m i * θ) * π := by
          noncomm_ring
      _ = 0 := by rw [h1, h2, mul_zero, zero_mul, sub_zero]
  have hc : θ * π ∈ Subalgebra.center ℂ (Module.End ℂ (FockSpace m)) :=
    Subalgebra.mem_center_iff.mpr fun Y => (commute_of_commute_fockGen hP Y).eq.symm
  obtain ⟨c, hcθ⟩ := Algebra.mem_bot.mp
    (Algebra.IsCentral.out (K := ℂ) (D := Module.End ℂ (FockSpace m)) hc)
  have hθθ : θ * θ = 1 := fockChirality_mul_self
  have hππ : π * π = 1 := fockParity_mul_self
  have hsq : (θ * π) * (θ * π) = 1 := by
    have hcomm := (commute_of_commute_fockGen hP θ).eq
    have : θ * π * θ = π := by
      rw [hcomm, ← mul_assoc, hθθ, one_mul]
    rw [← mul_assoc, this, hππ]
  rw [← hcθ, ← map_mul, ← map_one (algebraMap ℂ (Module.End ℂ (FockSpace m)))] at hsq
  have : FiniteDimensional ℂ (FockSpace m) :=
    Module.Finite.of_basis (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra
  have : Nontrivial (FockSpace m) := by
    rw [← Module.finrank_pos_iff (R := ℂ), finrank_fockSpace]
    positivity
  have hc2 := (algebraMap ℂ (Module.End ℂ (FockSpace m))).injective hsq
  have hθ : θ = algebraMap ℂ _ c * π := by
    rw [hcθ, mul_assoc, hππ, mul_one]
  rcases mul_self_eq_one_iff.mp hc2 with rfl | rfl
  · left; rw [hθ, map_one, one_mul]
  · right; rw [hθ, map_neg, map_one]; exact neg_one_mul π

end Chirality

section PureSpinor

variable {m}

/-- The complex vector `v ↦ ∑ vₚ γₚ` acting on the Fock space. -/
def fockVector (v : Fin 2 × Fin m → ℂ) : Module.End ℂ (FockSpace m) :=
  ∑ p, v p • fockPairGen p

/-- **`v v' + v' v = −2 ⟨v, v'⟩`** for complex vectors. -/
theorem fockVector_anticomm (v v' : Fin 2 × Fin m → ℂ) :
    fockVector v * fockVector v' + fockVector v' * fockVector v =
      (-2 * ∑ p, v p * v' p) • (1 : Module.End ℂ (FockSpace m)) := by
  have hpair : ∀ p q, fockPairGen p * fockPairGen q + fockPairGen q * fockPairGen p =
      if p = q then (-2 : ℂ) • (1 : Module.End ℂ (FockSpace m)) else 0 := by
    intro p q
    split_ifs with h
    · subst h
      rw [fockPairGen_mul_self]
      module
    · rw [fockPairGen_anticomm p q h, neg_add_cancel]
  have e1 : fockVector v * fockVector v' =
      ∑ p, ∑ q, (v p * v' q) • (fockPairGen p * fockPairGen q) := by
    simp only [fockVector, Finset.sum_mul_sum, smul_mul_smul_comm]
  have e2 : fockVector v' * fockVector v =
      ∑ p, ∑ q, (v p * v' q) • (fockPairGen q * fockPairGen p) := by
    simp only [fockVector, Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  rw [e1, e2, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← smul_add, hpair, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The annihilator of a spinor is isotropic** [DSS92, I.4.9.2, p. 128]: if `v a = v' a = 0` for a
nonzero `a`, then `⟨v, v'⟩ = 0`. -/
theorem sum_mul_eq_zero_of_fockVector_eq_zero {v v' : Fin 2 × Fin m → ℂ} {a : FockSpace m}
    (ha : a ≠ 0) (hv : fockVector v a = 0) (hv' : fockVector v' a = 0) :
    ∑ p, v p * v' p = 0 := by
  have h := LinearMap.congr_fun (fockVector_anticomm v v') a
  simp only [LinearMap.add_apply, Module.End.mul_apply, hv, hv', map_zero, add_zero,
    LinearMap.smul_apply, Module.End.one_apply] at h
  have := (smul_eq_zero.mp h.symm).resolve_right ha
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  linear_combination (-(1 / 2 : ℂ)) * this

/-- **The vacuum is a pure spinor** [DSS92, I.4.9.2, p. 128]: `v · 1 = 0` exactly when
`v₀ⱼ + i v₁ⱼ = 0` for every `j`. -/
theorem fockVector_one_eq_zero_iff (v : Fin 2 × Fin m → ℂ) :
    fockVector v 1 = 0 ↔ ∀ j, v (0, j) + Complex.I * v (1, j) = 0 := by
  have hc : ∀ j, fockCreate j (1 : FockSpace m) = ExteriorAlgebra.ι ℂ (Pi.single j 1) := fun j => by
    simp [fockCreate]
  have ha : ∀ j, fockAnnihilate j (1 : FockSpace m) = 0 := fun j => by
    simp [fockAnnihilate]
  have hsum : fockVector v 1 =
      ExteriorAlgebra.ι ℂ (fun j => v (0, j) + Complex.I * v (1, j)) := by
    simp only [fockVector, LinearMap.sum_apply, LinearMap.smul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, fockPairGen, Fin.isValue, ↓reduceIte, one_ne_zero,
      LinearMap.add_apply, hc, ha, smul_zero, add_zero, one_smul]
    have hf : (fun j => v (0, j) + Complex.I * v (1, j)) =
        ∑ j, (v (0, j) + Complex.I * v (1, j)) • (Pi.single j 1 : Fin m → ℂ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_smul, ← add_smul, mul_comm (v (1, j))]
  rw [hsum, ← map_zero (ExteriorAlgebra.ι ℂ), ExteriorAlgebra.ι_inj, funext_iff]
  rfl

/-- The linear map `v ↦ (v₀ⱼ + i v₁ⱼ)ⱼ`, whose kernel annihilates the vacuum. -/
def vacuumConstraint : (Fin 2 × Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ where
  toFun v j := v (0, j) + Complex.I * v (1, j)
  map_add' v w := funext fun j => by simp only [Pi.add_apply]; ring
  map_smul' c v := funext fun j => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **The annihilator of the vacuum has dimension `m`**, half of `2m`: a maximal isotropic
subspace [DSS92, I.4.9.2, p. 128]. -/
theorem finrank_ker_vacuumConstraint :
    Module.finrank ℂ (LinearMap.ker (vacuumConstraint (m := m))) = m := by
  have hsurj : Function.Surjective (vacuumConstraint (m := m)) := fun y =>
    ⟨fun p => if p.1 = 0 then y p.2 else 0, funext fun j => by simp [vacuumConstraint]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (vacuumConstraint (m := m))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  omega

theorem fockVector_one_eq_zero_iff_mem_ker (v : Fin 2 × Fin m → ℂ) :
    fockVector v 1 = 0 ↔ v ∈ LinearMap.ker (vacuumConstraint (m := m)) := by
  rw [fockVector_one_eq_zero_iff, LinearMap.mem_ker, funext_iff]
  rfl

/-- **An isotropic subspace of `ℂ^{2m}` has dimension at most `m`**: it lies in its own orthogonal,
of dimension `2m` minus its own, the form `∑ vₚ wₚ` being nondegenerate. -/
theorem finrank_le_of_isotropic (W : Submodule ℂ (Fin 2 × Fin m → ℂ))
    (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) : Module.finrank ℂ W ≤ m := by
  set B := Matrix.toBilin' (1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ)
  have hB : B.Nondegenerate :=
    (Matrix.nondegenerate_toBilin'_iff).mpr (Matrix.nondegenerate_of_det_ne_zero (by simp))
  have hBapply : ∀ v w : Fin 2 × Fin m → ℂ, B v w = ∑ p, v p * w p := fun v w => by
    simp [B, Matrix.toBilin'_apply, Matrix.one_apply, Finset.sum_ite_eq, mul_comm]
  have hle : W ≤ B.orthogonal W := fun w hw => by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    show B v w = 0
    rw [hBapply]
    exact hW v hv w hw
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.BilinForm.finrank_orthogonal hB W
  have h3 : Module.finrank ℂ (Fin 2 × Fin m → ℂ) = 2 * m := by simp
  rw [h3] at h2
  omega

/-- **The vacuum is a pure spinor** [DSS92, I.4.9.2, p. 128]: its annihilator is a maximal isotropic
subspace, isotropic and of the largest possible dimension `m`. -/
theorem vacuum_isPure :
    (∀ v ∈ LinearMap.ker (vacuumConstraint (m := m)),
      ∀ w ∈ LinearMap.ker (vacuumConstraint (m := m)), ∑ p, v p * w p = 0) ∧
    Module.finrank ℂ (LinearMap.ker (vacuumConstraint (m := m))) = m ∧
    ∀ W : Submodule ℂ (Fin 2 × Fin m → ℂ), (∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) →
      Module.finrank ℂ W ≤ m := by
  refine ⟨fun v hv w hw => ?_, finrank_ker_vacuumConstraint, finrank_le_of_isotropic⟩
  have h1 : (1 : FockSpace m) ≠ 0 := one_ne_zero
  exact sum_mul_eq_zero_of_fockVector_eq_zero h1 ((fockVector_one_eq_zero_iff_mem_ker v).mpr hv)
    ((fockVector_one_eq_zero_iff_mem_ker w).mpr hw)

end PureSpinor

end CliffordAnalysis
