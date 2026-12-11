/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.MetricComplexClifford
public import ClassicalAnalysis.Algebra.WittIdempotent
public import CliffordAnalysis.Euclidean.FockSpace

/-!
# The Witt basis of `ℂ_{2n}`

[BDeSS08b, §2.2]: in `ℂ_{2n} = ℂ ⊗ ℝ_{0,2n}`, here `ℂ ⊗[ℝ] Cl_{0,n+n}` (the papers' `2n` is
`n + n`, their `e_{n+j}` the generator `Fin.natAdd n j`), the vectors `eₐ = 1 ⊗ eₐ` are
anticommuting square roots of `−1` (`complexEucGens`), so the Witt basis
`𝔣ⱼ = ½(eⱼ − i e_{n+j})`, `𝔣ⱼ† = −½(eⱼ + i e_{n+j})` (`hermWitt`, `hermWittDagger`) satisfies the
Grassmann and duality identities of `ClassicalAnalysis/Algebra/CliffordGenerators.lean`; and
`𝔣ⱼ†` is the Hermitean conjugate of `𝔣ⱼ`, `λ† = c̄ ⊗ ā` (`complexCliffordConj_hermWitt`), an
anti-involution (`complexCliffordConj_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

/-- The vectors `eₐ = 1 ⊗ eₐ` of `ℂ ⊗ Cl_{0,m}`, anticommuting square roots of `−1`. -/
def complexEucGens (m : ℕ) : CliffordGens (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) m where
  G a := (1 : ℂ) ⊗ₜ euclideanCliffordGenerator a
  G_sq a := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, euclideanCliffordGenerator_sq,
      tmul_neg, Algebra.TensorProduct.one_def]
  G_anticomm a b h := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      euclideanCliffordGenerator, euclideanCliffordGenerator, ι_standardBasisVector_mul_comm h,
      tmul_neg]

variable {n : ℕ}

/-- **The Witt element `𝔣ⱼ = ½(eⱼ − i e_{n+j})`** of `ℂ_{2n}`. -/
def hermWitt (j : Fin n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) :=
  (complexEucGens (n + n)).witt j

/-- **The Witt element `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`** of `ℂ_{2n}`. -/
def hermWittDagger (j : Fin n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) :=
  (complexEucGens (n + n)).wittDagger j

theorem complexCliffordConj_one_tmul_generator {m : ℕ} (a : Fin m) :
    complexCliffordConj m ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator a) =
      -((1 : ℂ) ⊗ₜ euclideanCliffordGenerator a) := by
  rw [complexCliffordConj_tmul, map_one, euclideanCliffordGenerator, cliffordConj_ι, tmul_neg]

private theorem complexCliffordConj_smul_one_tmul_generator {m : ℕ} (c : ℂ) (a : Fin m) :
    complexCliffordConj m (c • (1 : ℂ) ⊗ₜ euclideanCliffordGenerator a) =
      -((starRingEnd ℂ c) • (1 : ℂ) ⊗ₜ euclideanCliffordGenerator a) := by
  rw [TensorProduct.smul_tmul', complexCliffordConj_tmul, TensorProduct.smul_tmul',
    euclideanCliffordGenerator, cliffordConj_ι, tmul_neg, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]

/-- **`𝔣ⱼ†` is the Hermitean conjugate of `𝔣ⱼ`** [BDeSS08b, §2.2]. -/
theorem complexCliffordConj_hermWitt (j : Fin n) :
    complexCliffordConj (n + n) (hermWitt j) = hermWittDagger j := by
  rw [hermWitt, hermWittDagger, CliffordGens.witt_eq, CliffordGens.wittDagger_eq]
  simp only [complexEucGens, smul_sub, smul_add, smul_smul, map_sub]
  rw [complexCliffordConj_smul_one_tmul_generator, complexCliffordConj_smul_one_tmul_generator]
  simp only [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

/-! ## The primitive idempotent of `ℂ_{2n}` is nonzero -/

/-- The index of the Fock generator for `eₐ`: `eⱼ ↦ (0, j)`, `e_{n+j} ↦ (1, j)`. -/
def hermFockIndex (a : Fin (n + n)) : Fin 2 × Fin n :=
  Sum.elim (fun j => ((0 : Fin 2), j)) (fun j => ((1 : Fin 2), j)) (finSumFinEquiv.symm a)

private theorem hermFockIndex_injective : Function.Injective (hermFockIndex (n := n)) := by
  intro a b h
  apply finSumFinEquiv.symm.injective
  simp only [hermFockIndex] at h
  generalize finSumFinEquiv.symm a = x at h ⊢
  generalize finSumFinEquiv.symm b = y at h ⊢
  rcases x with j | j <;> rcases y with k | k <;> simp_all

/-- The sign of the Fock generator for `eₐ`: `+1` for `eⱼ`, `−1` for `e_{n+j}`. -/
def hermFockSign (a : Fin (n + n)) : ℂ :=
  Sum.elim (fun _ => (1 : ℂ)) (fun _ => (-1 : ℂ)) (finSumFinEquiv.symm a)

private theorem hermFockSign_sq (a : Fin (n + n)) : hermFockSign a * hermFockSign a = 1 := by
  simp only [hermFockSign]
  generalize finSumFinEquiv.symm a = x
  rcases x with j | j <;> simp

/-- The generators `eⱼ ↦ a†ⱼ − aⱼ`, `e_{n+j} ↦ −i(a†ⱼ + aⱼ)` on the Fock space `Λ ℂⁿ`. -/
def hermFockGen (a : Fin (n + n)) : Module.End ℂ (FockSpace n) :=
  hermFockSign a • fockPairGen (hermFockIndex a)

theorem hermFockGen_mul_self (a : Fin (n + n)) : hermFockGen a * hermFockGen a = -1 := by
  rw [hermFockGen, smul_mul_smul_comm, hermFockSign_sq, fockPairGen_mul_self, one_smul]

theorem hermFockGen_anticomm (a b : Fin (n + n)) (h : a ≠ b) :
    hermFockGen a * hermFockGen b = -(hermFockGen b * hermFockGen a) := by
  rw [hermFockGen, hermFockGen, smul_mul_smul_comm, smul_mul_smul_comm,
    fockPairGen_anticomm _ _ (hermFockIndex_injective.ne h), mul_comm (hermFockSign b), smul_neg]

/-- `ℂ ⊗ Cl_{0,n+n} → End(Λ ℂⁿ)`. -/
def hermFockHom : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) →ₐ[ℂ] Module.End ℂ (FockSpace n) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
    (CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ hermFockGen,
      linearCombination_mul_self_of_anticommute _ hermFockGen_mul_self hermFockGen_anticomm⟩)
    fun z _ => Algebra.commute_algebraMap_left z _

private theorem hermFockHom_tmul (z : ℂ) (x : EuclideanCliffordAlgebra (n + n)) :
    hermFockHom (z ⊗ₜ x) = algebraMap ℂ _ z * CliffordAlgebra.lift _
      ⟨Fintype.linearCombination ℝ hermFockGen,
        linearCombination_mul_self_of_anticommute _ hermFockGen_mul_self hermFockGen_anticomm⟩ x :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem hermFockHom_gen (a : Fin (n + n)) :
    hermFockHom ((complexEucGens (n + n)).G a) = hermFockGen a := by
  show hermFockHom ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator a) = _
  rw [hermFockHom_tmul, map_one, one_mul, euclideanCliffordGenerator, CliffordAlgebra.lift_ι_apply]
  change Fintype.linearCombination ℝ hermFockGen (Pi.single a 1) = _
  rw [Fintype.linearCombination_apply_single, one_smul]

private theorem hermFockHom_hermWittIdem_one (j : Fin n) :
    hermFockHom ((complexEucGens (n + n)).wittIdem j) (1 : FockSpace n) = 1 := by
  have hw : hermFockHom ((complexEucGens (n + n)).witt j) = -fockAnnihilate j := by
    rw [CliffordGens.witt_eq, map_smul, map_sub, map_smul, hermFockHom_gen, hermFockHom_gen]
    simp only [hermFockGen, hermFockIndex, hermFockSign, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, fockPairGen]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, smul_add, smul_sub,
      smul_smul]
    herm_scalars
  have hwd : hermFockHom ((complexEucGens (n + n)).wittDagger j) = -fockCreate j := by
    rw [CliffordGens.wittDagger_eq, map_neg, map_smul, map_add, map_smul, hermFockHom_gen,
      hermFockHom_gen]
    simp only [hermFockGen, hermFockIndex, hermFockSign, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, fockPairGen]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, smul_add,
      smul_smul]
    herm_scalars
  have h0 : fockAnnihilate j (1 : FockSpace n) = 0 := by
    simp [fockAnnihilate]
  have h1 := congrArg (fun T : Module.End ℂ (FockSpace n) => T 1) (fockAnnihilate_create_add j j)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, h0, map_zero, add_zero, ↓reduceIte,
    one_apply_eq_self] at h1
  rw [CliffordGens.wittIdem, map_mul, hw, hwd, mul_apply_eq_comp, LinearMap.neg_apply,
    LinearMap.neg_apply, map_neg, neg_neg, h1]

/-- **The primitive idempotent `I` of `ℂ_{2n}` is nonzero**: its image on the Fock space fixes the
vacuum. -/
theorem hermIdem_ne_zero : (complexEucGens (n + n)).hermIdem ≠ 0 := by
  intro h
  have key : ∀ l : List (Fin n), hermFockHom ((l.map (complexEucGens (n + n)).wittIdem).prod)
      (1 : FockSpace n) = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih,
        hermFockHom_hermWittIdem_one]
  have := key (List.ofFn id)
  rw [List.map_ofFn, Function.comp_id, ← CliffordGens.hermIdem, h, map_zero,
    LinearMap.zero_apply] at this
  exact zero_ne_one this

/-! ## The `h`-inner product of vectors (Lemma 3) -/

/-- The `h`-inner product `(λ, μ) = [λ† μ]₀` of `ℂ_{2n}`. -/
def hermInner (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) : ℂ :=
  complexCliffordCoord (n + n) ∅ (complexCliffordConj (n + n) x * y)

private theorem complexCliffordCoord_vecG (u : Fin (n + n) → ℂ) (S : Finset (Fin (n + n))) :
    complexCliffordCoord (n + n) S ((complexEucGens (n + n)).vecG u) =
      ∑ a, if {a} = S then u a else 0 := by
  simp only [CliffordGens.vecG, complexEucGens, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, complexCliffordCoord_tmul,
    euclideanCliffordGenerator, ← euclideanCliffordBasis_singleton, Module.Basis.repr_self,
    Finsupp.single_apply]
  split_ifs <;> simp

/-- **`(Σ uₐ eₐ, Σ vₐ eₐ) = Σ ūₐ vₐ`**: the `h`-inner product of complex vectors [BDeSS08b, §2.1]. -/
private theorem hermInner_vecG (u v : Fin (n + n) → ℂ) :
    hermInner ((complexEucGens (n + n)).vecG u) ((complexEucGens (n + n)).vecG v) =
      ∑ a, starRingEnd ℂ (u a) * v a := by
  rw [hermInner, complexCliffordCoord_empty_conj_mul]
  simp only [complexCliffordCoord_vecG, map_sum, apply_ite (starRingEnd ℂ), map_zero,
    Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.singleton_inj, Finset.sum_ite_eq']

/-- **[BDeSS08b, Lemma 3]**: `(𝔣ⱼ, 𝔣ₖ) = ½ δⱼₖ = (𝔣ⱼ†, 𝔣ₖ†)`, `(𝔣ⱼ†, 𝔣ₖ) = 0 = (𝔣ⱼ, 𝔣ₖ†)`. -/
theorem hermInner_hermWitt (j k : Fin n) :
    hermInner (hermWitt j) (hermWitt k) = (if j = k then 1 / 2 else 0) ∧
    hermInner (hermWittDagger j) (hermWittDagger k) = (if j = k then 1 / 2 else 0) ∧
    hermInner (hermWittDagger j) (hermWitt k) = 0 ∧ hermInner (hermWitt j) (hermWittDagger k) = 0 := by
  simp only [hermWitt, hermWittDagger, CliffordGens.witt, CliffordGens.wittDagger, hermInner_vecG,
    Fin.sum_univ_add, CliffordGens.wittCoeff, CliffordGens.wittDaggerCoeff, Fin.append_left,
    Fin.append_right, Pi.single_apply, apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul,
    mul_ite, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases eq_or_ne j k with rfl | h <;>
    simp [*, Ne.symm, Finset.sum_ite_eq', Complex.conj_I, map_div₀, map_ofNat] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

/-- The `h`-vector `∑ 𝔣ⱼ zⱼ` as the complex vector `½ ∑ zⱼ eⱼ − (i/2) ∑ zⱼ e_{n+j}`. -/
private theorem hvec_eq_vecG (z : Fin n → ℂ) :
    (complexEucGens (n + n)).hvec z =
      (complexEucGens (n + n)).vecG (Fin.append (fun j => z j / 2) (fun j => -(Complex.I * z j / 2))) := by
  simp only [CliffordGens.hvec, CliffordGens.witt, CliffordGens.vecG, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    simp only [CliffordGens.wittCoeff, Fin.append_left, Fin.append_right] <;>
    simp [Pi.single_apply] <;> ring

/-- The `h`-conjugate `∑ 𝔣ⱼ† z̄ⱼ` as the complex vector `−½ ∑ z̄ⱼ eⱼ − (i/2) ∑ z̄ⱼ e_{n+j}`. -/
private theorem hvecDagger_eq_vecG (z : Fin n → ℂ) :
    (complexEucGens (n + n)).hvecDagger z =
      (complexEucGens (n + n)).vecG (Fin.append (fun j => -(starRingEnd ℂ (z j) / 2))
        (fun j => -(Complex.I * starRingEnd ℂ (z j) / 2))) := by
  simp only [CliffordGens.hvecDagger, CliffordGens.wittDagger, CliffordGens.vecG, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    simp only [CliffordGens.wittDaggerCoeff, Fin.append_left, Fin.append_right] <;>
    simp [Pi.single_apply] <;> ring

/-- **[BDeSS08b, Lemma 10]**: for `h`-vectors `z₁ = ∑ 𝔣ⱼ z₁ⱼ`, `z₂ = ∑ 𝔣ⱼ z₂ⱼ`,
(i) `(z₁, z₂) = ½ ∑ z̄₁ⱼ z₂ⱼ`, (ii) `(z₁†, z₂†) = ½ ∑ z₁ⱼ z̄₂ⱼ`, (iii) `(z₁, z₂†) = 0 = (z₂†, z₁)`. -/
theorem hermInner_hvec (z₁ z₂ : Fin n → ℂ) :
    hermInner ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvec z₂) =
        (1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (z₁ j) * z₂ j ∧
      hermInner ((complexEucGens (n + n)).hvecDagger z₁)
          ((complexEucGens (n + n)).hvecDagger z₂) =
        (1 / 2 : ℂ) * ∑ j, z₁ j * starRingEnd ℂ (z₂ j) ∧
      hermInner ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvecDagger z₂) = 0 ∧
      hermInner ((complexEucGens (n + n)).hvecDagger z₂) ((complexEucGens (n + n)).hvec z₁) = 0 := by
  simp only [hvec_eq_vecG, hvecDagger_eq_vecG, hermInner_vecG, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_,
    Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_⟩ <;>
    simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_conj, map_ofNat] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

end CliffordAnalysis
