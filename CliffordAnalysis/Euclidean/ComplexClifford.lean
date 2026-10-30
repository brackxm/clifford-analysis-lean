/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.RealMatrix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The complex Clifford algebras: `ℂ_{2m} ≅ ℂ(2^m)`, `ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)`

[DSS92, I.3.5, p. 88]: the complex Clifford algebra `ℂ_n = ℂ ⊗ ℝ_{0,n}` is, for `n = 2m`, the
algebra of `2^m × 2^m` complex matrices (`complexCliffordEquiv`), and for `n = 2m + 1` the product
of two copies of it (`complexCliffordOddEquiv`).

The complexification of a central simple real algebra is simple (`isSimpleRing_complex_tensor`),
[DSS92, I.3.4, p. 87] for `ℂ_{2m}`: an element of `ℂ ⊗ A` is `1 ⊗ a + i ⊗ b`
(`exists_eq_one_tmul_add_I_tmul`), and a nonzero two-sided ideal `I` either contains some `1 ⊗ a`,
`a ≠ 0`, hence `1`, or, the `b` occurring in `I` forming a nonzero ideal of `A`, an element
`1 ⊗ a₀ + i ⊗ 1` with `a₀` central, hence real, a unit. `Cl_{0,2m}` is central simple
(`center_eq_bot_of_even`, `isSimpleRing_of_even`). The `2m` anticommuting matrices of square `−1`
are built by induction, `γⱼ ⊗ Z`, `1 ⊗ iX`, `1 ⊗ J` (`exists_complexCliffordGen`), skew-Hermitian,
so that the conjugation becomes the conjugate transpose (`cliffordComplexGenHom_star`); the map is
injective, hence bijective, both sides of complex dimension `4^m`. For `n = 2m + 1` the last
generator goes to `(ω, −ω)`, `ω = i^{m+1} γ_N` the chirality element, of square `−1` and
anticommuting with the `γⱼ` (`complexChirality_mul_self`,
`complexCliffordGen_mul_complexChirality`);
the image contains the diagonal, through `Cl_{0,2m} ↪ Cl_{0,2m+1}`, and
`(1, 0) = ½((1, 1) − (ω, −ω)(ω, ω))`, so the map is onto, hence bijective. The source argues by
`ℂ_{n+2} ≅ ℂ_n ⊗ ℂ_2` and `ℂ_2 ≅ ℂ(2)`. The even subalgebras follow, `ℂ⁺_{n+1} ≅ ℂ_n`
(`complexEvenEquiv`, `complexEvenOddEquiv`, `complexEvenEvenEquiv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct Matrix Kronecker

namespace CliffordAnalysis

section Complexification

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- **Every element of `ℂ ⊗ A` is `1 ⊗ a + i ⊗ b`.** -/
theorem exists_eq_one_tmul_add_I_tmul (x : ℂ ⊗[ℝ] A) :
    ∃ a b : A, x = (1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    refine ⟨z.re • a, z.im • a, ?_⟩
    have e1 : ((z.re : ℂ)) ⊗ₜ[ℝ] a = (1 : ℂ) ⊗ₜ (z.re • a) := by
      rw [← smul_tmul, Complex.real_smul, mul_one]
    have e2 : ((z.im : ℂ) * Complex.I) ⊗ₜ[ℝ] a = Complex.I ⊗ₜ (z.im • a) := by
      rw [← smul_tmul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_tmul, e1, e2]
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [tmul_add, tmul_add]; abel⟩

/-- The real part `z ⊗ a ↦ (Re z) a`. -/
def complexTensorRe : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  TensorProduct.lift ((LinearMap.lsmul ℝ A).comp Complex.reLm)

/-- The imaginary part `z ⊗ a ↦ (Im z) a`. -/
def complexTensorIm : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  TensorProduct.lift ((LinearMap.lsmul ℝ A).comp Complex.imLm)

theorem complexTensorRe_apply (a b : A) :
    complexTensorRe ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) = a := by
  simp [complexTensorRe]

theorem complexTensorIm_apply (a b : A) :
    complexTensorIm ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) = b := by
  simp [complexTensorIm]

/-- **The complexification of a central simple real algebra is simple.** -/
theorem isSimpleRing_complex_tensor [IsSimpleRing A] (hc : Subalgebra.center ℝ A = ⊥) :
    IsSimpleRing (ℂ ⊗[ℝ] A) := by
  have : Nontrivial A := inferInstance
  have hinj1 : ∀ a : A, (1 : ℂ) ⊗ₜ[ℝ] a = 0 → a = 0 := fun a h => by
    have := congrArg complexTensorRe h
    rwa [show (1 : ℂ) ⊗ₜ[ℝ] a = (1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ 0 by simp, complexTensorRe_apply,
      map_zero] at this
  have : Nontrivial (ℂ ⊗[ℝ] A) := ⟨⟨1, 0, fun h => one_ne_zero (hinj1 1 h)⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  -- the ideal of `A` of the `a` with `1 ⊗ a ∈ I`
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk' {a | (1 : ℂ) ⊗ₜ[ℝ] a ∈ I}
    (by simp [I.zero_mem]) (fun ha hb => by simpa [tmul_add] using I.add_mem ha hb)
    (fun ha => by simpa [tmul_neg] using I.neg_mem ha)
    (fun {x y} hy => by
      have := I.mul_mem_left ((1 : ℂ) ⊗ₜ[ℝ] x) _ hy
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this)
    (fun {x y} hx => by
      have := I.mul_mem_right _ ((1 : ℂ) ⊗ₜ[ℝ] y) hx
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this)
  have hJ : ∀ a, (1 : ℂ) ⊗ₜ[ℝ] a ∈ I ↔ a ∈ J := fun a => by simp [J]
  rcases IsSimpleRing.simple.eq_bot_or_eq_top J with hJ0 | hJ1
  · -- the ideal of `A` of the `b` with some `1 ⊗ a + i ⊗ b ∈ I`
    have hJa : ∀ a, (1 : ℂ) ⊗ₜ[ℝ] a ∈ I → a = 0 := fun a h => by
      rw [hJ, hJ0] at h
      exact (TwoSidedIdeal.mem_bot _).mp h
    let K : TwoSidedIdeal A := TwoSidedIdeal.mk'
      {b | ∃ a, (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ b ∈ I}
      ⟨0, by simp [I.zero_mem]⟩
      (fun {x y} ⟨a, ha⟩ ⟨c, hc⟩ => ⟨a + c, by
        convert I.add_mem ha hc using 1
        rw [tmul_add, tmul_add]
        abel⟩)
      (fun {x} ⟨a, ha⟩ => ⟨-a, by
        convert I.neg_mem ha using 1
        rw [neg_add, ← tmul_neg, ← tmul_neg]⟩)
      (fun {x y} ⟨a, ha⟩ => ⟨x * a, by
        have := I.mul_mem_left ((1 : ℂ) ⊗ₜ[ℝ] x) _ ha
        rwa [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul] at this⟩)
      (fun {x y} ⟨a, ha⟩ => ⟨a * y, by
        have := I.mul_mem_right _ ((1 : ℂ) ⊗ₜ[ℝ] y) ha
        rwa [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_one] at this⟩)
    have hK : K ≠ ⊥ := by
      intro hK0
      obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        simp only [not_exists, not_and, not_not] at h
        exact hI (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx))
      obtain ⟨a, b, rfl⟩ := exists_eq_one_tmul_add_I_tmul x
      have hb : b ∈ K := by simp only [K, TwoSidedIdeal.mem_mk']; exact ⟨a, hx⟩
      rw [hK0, TwoSidedIdeal.mem_bot] at hb
      subst hb
      rw [tmul_zero, add_zero] at hx hx0
      exact hx0 (by rw [hJa a hx, tmul_zero])
    have h1K : (1 : A) ∈ K := by
      rcases IsSimpleRing.simple.eq_bot_or_eq_top K with h | h
      · exact absurd h hK
      · rw [h]; exact TwoSidedIdeal.mem_top _
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, (1 : ℂ) ⊗ₜ[ℝ] a₀ + Complex.I ⊗ₜ (1 : A) ∈ I := by
      simpa [K] using h1K
    have hcen : a₀ ∈ Subalgebra.center ℝ A := by
      rw [Subalgebra.mem_center_iff]
      intro c
      have h1 := I.mul_mem_left ((1 : ℂ) ⊗ₜ[ℝ] c) _ ha₀
      have h2 := I.mul_mem_right _ ((1 : ℂ) ⊗ₜ[ℝ] c) ha₀
      have h3 := I.sub_mem h1 h2
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        add_sub_add_right_eq_sub, ← tmul_sub] at h3
      exact sub_eq_zero.mp (hJa _ h3)
    rw [hc, Algebra.mem_bot] at hcen
    obtain ⟨α, hα⟩ := hcen
    have hy : algebraMap ℂ (ℂ ⊗[ℝ] A) ((α : ℂ) + Complex.I) ∈ I := by
      have e : algebraMap ℂ (ℂ ⊗[ℝ] A) ((α : ℂ) + Complex.I) =
          (1 : ℂ) ⊗ₜ a₀ + Complex.I ⊗ₜ (1 : A) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          add_tmul, ← hα, Algebra.algebraMap_eq_smul_one, ← smul_tmul, Complex.real_smul, mul_one]
      rw [e]
      exact ha₀
    have hu : ((α : ℂ) + Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    refine (TwoSidedIdeal.one_mem_iff I).mp ?_
    have := I.mul_mem_left (algebraMap ℂ (ℂ ⊗[ℝ] A) ((α : ℂ) + Complex.I)⁻¹) _ hy
    rwa [← map_mul, inv_mul_cancel₀ hu, map_one] at this
  · refine (TwoSidedIdeal.one_mem_iff I).mp ?_
    rw [Algebra.TensorProduct.one_def, hJ, hJ1]
    exact TwoSidedIdeal.mem_top _

end Complexification

section Generators

theorem pauliX_conjTranspose : (pauliX : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, conjTranspose_apply]

theorem pauliZ_conjTranspose : (pauliZ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, conjTranspose_apply]

theorem pauliJ_conjTranspose : (pauliJ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = -pauliJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliJ, conjTranspose_apply]

/-- **`2m` anticommuting skew-Hermitian complex `2^m × 2^m` matrices of square `−1`**, by
induction: `γⱼ ⊗ Z`, `1 ⊗ iX`, `1 ⊗ J`. -/
theorem exists_complexCliffordGen (m : ℕ) :
    ∃ g : Fin (2 * m) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ,
      (∀ i, g i * g i = -1) ∧ (∀ i j, i ≠ j → g i * g j = -(g j * g i)) ∧
        ∀ i, (g i)ᴴ = -g i := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨g, hsq, hanti, hskew⟩ := ih
    let G : Fin (2 * m + 2) → Matrix (Fin (2 ^ m) × Fin 2) (Fin (2 ^ m) × Fin 2) ℂ :=
      Fin.append (fun j => g j ⊗ₖ pauliZ) ![1 ⊗ₖ (Complex.I • pauliX), 1 ⊗ₖ pauliJ]
    have hGsq : ∀ i, G i * G i = -1 := by
      intro i
      induction i using Fin.addCases with
      | left i =>
        simp [G, Fin.append_left, ← mul_kronecker_mul, hsq, pauliZ_mul_self, neg_kronecker]
      | right i =>
        fin_cases i <;>
          simp [G, Fin.append_right, ← mul_kronecker_mul, pauliX_mul_self, pauliJ_mul_self,
            kronecker_neg, smul_smul]
    have hGanti : ∀ i j, i ≠ j → G i * G j = -(G j * G i) := by
      intro i j hij
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          have hij' : i ≠ j := fun h => hij (by rw [h])
          simp [G, Fin.append_left, ← mul_kronecker_mul, hanti i j hij', pauliZ_mul_self,
            neg_kronecker]
        | right j =>
          fin_cases j <;>
            simp [G, Fin.append_left, Fin.append_right, ← mul_kronecker_mul, pauliZ_mul_pauliX,
              pauliX_mul_pauliZ, pauliZ_mul_pauliJ, pauliJ_mul_pauliZ, kronecker_neg]
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          fin_cases i <;>
            simp [G, Fin.append_left, Fin.append_right, ← mul_kronecker_mul, pauliZ_mul_pauliX,
              pauliX_mul_pauliZ, pauliZ_mul_pauliJ, pauliJ_mul_pauliZ, kronecker_neg]
        | right j =>
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
            simp [G, Fin.append_right, ← mul_kronecker_mul, pauliX_mul_pauliJ, pauliJ_mul_pauliX,
              kronecker_neg]
    have hGskew : ∀ i, (G i)ᴴ = -G i := by
      intro i
      induction i using Fin.addCases with
      | left i =>
        simp [G, Fin.append_left, conjTranspose_kronecker, hskew, pauliZ_conjTranspose,
          neg_kronecker]
      | right i =>
        fin_cases i <;>
          simp [G, Fin.append_right, conjTranspose_kronecker, pauliX_conjTranspose,
            pauliJ_conjTranspose, kronecker_neg, conjTranspose_smul]
    let e : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) :=
      Fintype.equivFinOfCardEq (by simp [pow_succ])
    refine ⟨fun i => Matrix.reindexAlgEquiv ℂ ℂ e (G i), fun i => ?_, fun i j hij => ?_,
      fun i => ?_⟩
    · rw [← map_mul, hGsq, map_neg, map_one]
    · rw [← map_mul, ← map_mul, hGanti i j hij, map_neg]
    · show (Matrix.reindexAlgEquiv ℂ ℂ e (G i))ᴴ = -Matrix.reindexAlgEquiv ℂ ℂ e (G i)
      rw [Matrix.coe_reindexAlgEquiv, conjTranspose_reindex, hGskew]
      ext a b
      simp

/-- The generators of `ℂ(2^m)`. -/
def complexCliffordGen (m : ℕ) : Fin (2 * m) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Classical.choose (exists_complexCliffordGen m)

theorem complexCliffordGen_mul_self (m : ℕ) (i : Fin (2 * m)) :
    complexCliffordGen m i * complexCliffordGen m i = -1 :=
  (Classical.choose_spec (exists_complexCliffordGen m)).1 i

theorem complexCliffordGen_anticommute (m : ℕ) (i j : Fin (2 * m)) (h : i ≠ j) :
    complexCliffordGen m i * complexCliffordGen m j =
      -(complexCliffordGen m j * complexCliffordGen m i) :=
  (Classical.choose_spec (exists_complexCliffordGen m)).2.1 i j h

/-- The generators are skew-Hermitian. -/
theorem complexCliffordGen_conjTranspose (m : ℕ) (i : Fin (2 * m)) :
    (complexCliffordGen m i)ᴴ = -complexCliffordGen m i :=
  (Classical.choose_spec (exists_complexCliffordGen m)).2.2 i

/-- `Cl_{0,2m} → ℂ(2^m)`, `eᵢ ↦ γᵢ`. -/
def cliffordComplexGenHom (m : ℕ) :
    EuclideanCliffordAlgebra (2 * m) →ₐ[ℝ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ (complexCliffordGen m),
    linearCombination_mul_self_of_anticommute _ (complexCliffordGen_mul_self m)
      (complexCliffordGen_anticommute m)⟩

/-- **Conjugation is the conjugate transpose**: `γ(ā) = γ(a)ᴴ`, the generators being
skew-Hermitian. -/
theorem cliffordComplexGenHom_star (m : ℕ) (x : EuclideanCliffordAlgebra (2 * m)) :
    cliffordComplexGenHom m (star x) = (cliffordComplexGenHom m x)ᴴ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [star_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, conjTranspose_smul,
      conjTranspose_one, star_trivial]
  | ι v =>
    rw [star_ι, map_neg, cliffordComplexGenHom, CliffordAlgebra.lift_ι_apply]
    change -Fintype.linearCombination ℝ (complexCliffordGen m) v =
      (Fintype.linearCombination ℝ (complexCliffordGen m) v)ᴴ
    simp only [Fintype.linearCombination_apply, conjTranspose_sum, conjTranspose_smul,
      star_trivial, complexCliffordGen_conjTranspose, smul_neg, Finset.sum_neg_distrib]
  | mul x y hx hy => rw [star_mul, map_mul, map_mul, hx, hy, conjTranspose_mul]
  | add x y hx hy => rw [star_add, map_add, map_add, hx, hy, conjTranspose_add]

/-- `ℂ ⊗ Cl_{0,2m} → ℂ(2^m)`. -/
def complexCliffordHom (m : ℕ) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) →ₐ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) (cliffordComplexGenHom m)
    fun z _ => Algebra.commute_algebraMap_left z _

/-- **An algebra map out of `ℂ_{2m}` into a nontrivial ring is injective**, `ℂ_{2m}` being simple. -/
theorem injective_of_complexClifford {m : ℕ} {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B]
    (f : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) →ₐ[ℂ] B) : Function.Injective f := by
  have : IsSimpleRing (EuclideanCliffordAlgebra (2 * m)) := isSimpleRing_of_even (even_two_mul m)
  have : IsSimpleRing (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) :=
    isSimpleRing_complex_tensor (center_eq_bot_of_even (even_two_mul m))
  exact RingHom.injective f.toRingHom

theorem complexCliffordHom_bijective (m : ℕ) : Function.Bijective (complexCliffordHom m) := by
  have hinj : Function.Injective (complexCliffordHom m) := injective_of_complexClifford _
  refine ⟨hinj, ?_⟩
  have : Module.Finite ℝ (EuclideanCliffordAlgebra (2 * m)) :=
    Module.Finite.of_basis (euclideanCliffordBasis (2 * m))
  have hd : Module.finrank ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) =
      Module.finrank ℂ (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) := by
    rw [Module.finrank_baseChange, finrank_euclideanCliffordAlgebra, Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one, pow_mul, ← mul_pow]
    norm_num
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) :=
    Module.Finite.of_basis ((euclideanCliffordBasis (2 * m)).baseChange ℂ)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (complexCliffordHom m).toLinearMap)).mp hinj

/-- **`ℂ_{2m} ≅ ℂ(2^m)`** [DSS92, I.3.5, p. 88]. -/
def complexCliffordEquiv (m : ℕ) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) ≃ₐ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  AlgEquiv.ofBijective (complexCliffordHom m) (complexCliffordHom_bijective m)

end Generators

section Odd

variable (m : ℕ)

local notation "𝕄" => Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ

theorem cliffordComplexGenHom_ι_standardBasisVector (i : Fin (2 * m)) :
    cliffordComplexGenHom m (ι (euclideanQuadraticForm (2 * m)) (standardBasisVector i)) =
      complexCliffordGen m i := by
  rw [cliffordComplexGenHom, CliffordAlgebra.lift_ι_apply]
  change Fintype.linearCombination ℝ (complexCliffordGen m) (Pi.single i 1) = _
  rw [Fintype.linearCombination_apply_single, one_smul]

/-- The chirality element `ω = i^{m+1} γ_N`, `γ_N` the image of `e_N`. -/
def complexChirality : 𝕄 :=
  Complex.I ^ (m + 1) • cliffordComplexGenHom m (euclideanPseudoscalar (2 * m))

theorem neg_one_pow_card_pseudoscalar :
    (-1 : ℝ) ^ (2 * m + (2 * m).choose 2) = (-1) ^ m := by
  have h : 2 * m + (2 * m).choose 2 = m + 2 * (m * m) := by
    rw [Nat.choose_two_right]
    rcases m with _ | m
    · rfl
    · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (m + 1) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
      ring
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem complexChirality_mul_self : complexChirality m * complexChirality m = -1 := by
  rw [complexChirality, smul_mul_smul_comm, ← map_mul, euclideanCliffordMonomial_mul_self,
    Finset.card_univ, Fintype.card_fin, neg_one_pow_card_pseudoscalar, map_smul, map_one,
    ← pow_add, ← two_mul, pow_mul, Complex.I_sq, ← Complex.coe_smul]
  rw [smul_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, ← pow_add,
    show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
    neg_one_smul]

/-- In even dimension the generators anticommute with the pseudoscalar `e_N`. -/
theorem gen_mul_euclideanPseudoscalar_two_mul (i : Fin (2 * m)) :
    ι (euclideanQuadraticForm (2 * m)) (standardBasisVector i) * euclideanPseudoscalar (2 * m) =
      -(euclideanPseudoscalar (2 * m) *
        ι (euclideanQuadraticForm (2 * m)) (standardBasisVector i)) := by
  have hm : 0 < m := by have := i.2; omega
  rw [gen_mul_euclideanCliffordMonomial_eq, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ,
    pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul]

/-- `γⱼ` anticommutes with the image `γ_N` of the pseudoscalar. -/
theorem complexCliffordGen_mul_pseudoscalar (i : Fin (2 * m)) :
    complexCliffordGen m i * cliffordComplexGenHom m (euclideanPseudoscalar (2 * m)) =
      -(cliffordComplexGenHom m (euclideanPseudoscalar (2 * m)) * complexCliffordGen m i) := by
  rw [← cliffordComplexGenHom_ι_standardBasisVector, ← map_mul,
    gen_mul_euclideanPseudoscalar_two_mul, map_neg, map_mul]

theorem complexCliffordGen_mul_complexChirality (i : Fin (2 * m)) :
    complexCliffordGen m i * complexChirality m =
      -(complexChirality m * complexCliffordGen m i) := by
  rw [complexChirality, mul_smul_comm, smul_mul_assoc, complexCliffordGen_mul_pseudoscalar,
    smul_neg]

/-- The generators of `ℂ(2^m) × ℂ(2^m)`: `(γⱼ, γⱼ)` and `(ω, −ω)`. -/
def complexOddGen : Fin (2 * m + 1) → 𝕄 × 𝕄 :=
  Fin.snoc (fun j => (complexCliffordGen m j, complexCliffordGen m j))
    (complexChirality m, -complexChirality m)

theorem complexOddGen_mul_self (i : Fin (2 * m + 1)) :
    complexOddGen m i * complexOddGen m i = -1 := by
  induction i using Fin.lastCases with
  | last =>
    simp only [complexOddGen, Fin.snoc_last]
    ext1 <;> simp [complexChirality_mul_self]
  | cast i =>
    simp only [complexOddGen, Fin.snoc_castSucc]
    ext1 <;> simp [complexCliffordGen_mul_self]

theorem complexOddGen_anticommute (i j : Fin (2 * m + 1)) (h : i ≠ j) :
    complexOddGen m i * complexOddGen m j = -(complexOddGen m j * complexOddGen m i) := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl h
    | cast j =>
      simp only [complexOddGen, Fin.snoc_last, Fin.snoc_castSucc]
      ext1 <;> simp [complexCliffordGen_mul_complexChirality]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [complexOddGen, Fin.snoc_last, Fin.snoc_castSucc]
      ext1 <;> simp [complexCliffordGen_mul_complexChirality]
    | cast j =>
      have hij : i ≠ j := fun hij => h (by rw [hij])
      simp only [complexOddGen, Fin.snoc_castSucc]
      ext1 <;> simp [complexCliffordGen_anticommute m i j hij]

/-- `Cl_{0,2m+1} → ℂ(2^m) × ℂ(2^m)`. -/
def cliffordComplexOddHom : EuclideanCliffordAlgebra (2 * m + 1) →ₐ[ℝ] 𝕄 × 𝕄 :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ (complexOddGen m),
    linearCombination_mul_self_of_anticommute _ (complexOddGen_mul_self m)
      (complexOddGen_anticommute m)⟩

/-- `ℂ ⊗ Cl_{0,2m+1} → ℂ(2^m) × ℂ(2^m)`. -/
def complexCliffordOddHom : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m + 1) →ₐ[ℂ] 𝕄 × 𝕄 :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) (cliffordComplexOddHom m)
    fun z _ => Algebra.commute_algebraMap_left z _

theorem complexCliffordOddHom_tmul (z : ℂ) (a : EuclideanCliffordAlgebra (2 * m + 1)) :
    complexCliffordOddHom m (z ⊗ₜ a) = algebraMap ℂ _ z * cliffordComplexOddHom m a :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem complexCliffordHom_tmul (z : ℂ) (a : EuclideanCliffordAlgebra (2 * m)) :
    complexCliffordHom m (z ⊗ₜ a) = algebraMap ℂ _ z * cliffordComplexGenHom m a :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem complexCliffordEquiv_symm_cliffordComplexGenHom
    (x : EuclideanCliffordAlgebra (2 * m)) :
    (complexCliffordEquiv m).symm (cliffordComplexGenHom m x) = 1 ⊗ₜ x := by
  rw [AlgEquiv.symm_apply_eq]
  change _ = complexCliffordHom m (1 ⊗ₜ x)
  rw [complexCliffordHom_tmul, map_one, one_mul]

theorem cliffordComplexOddHom_ι (v : Fin (2 * m + 1) → ℝ) :
    cliffordComplexOddHom m (ι _ v) = Fintype.linearCombination ℝ (complexOddGen m) v :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- `ℝ^{2m} ↪ ℝ^{2m+1}`, the last coordinate `0`. -/
def snocZero (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ where
  toFun v := Fin.snoc v 0
  map_add' v w := funext fun i => by
    induction i using Fin.lastCases <;> simp
  map_smul' c v := funext fun i => by
    induction i using Fin.lastCases <;> simp

theorem euclideanQuadraticForm_snocZero (n : ℕ) (v : Fin n → ℝ) :
    euclideanQuadraticForm (n + 1) (snocZero n v) = euclideanQuadraticForm n v := by
  simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_castSucc,
    snocZero]

/-- `Cl_{0,n} → Cl_{0,n+1}`, induced by `ℝⁿ ↪ ℝ^{n+1}`. -/
def cliffordSnoc (n : ℕ) : EuclideanCliffordAlgebra n →ₐ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  CliffordAlgebra.lift _ ⟨ι _ ∘ₗ snocZero n, fun v => by
    rw [LinearMap.comp_apply, ι_sq_scalar, euclideanQuadraticForm_snocZero]⟩

theorem cliffordComplexOddHom_comp_cliffordSnoc :
    (cliffordComplexOddHom m).comp (cliffordSnoc (2 * m)) =
      ((AlgHom.id ℝ 𝕄).prod (AlgHom.id ℝ 𝕄)).comp (cliffordComplexGenHom m) := by
  refine CliffordAlgebra.hom_ext (LinearMap.ext fun v => ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, cliffordSnoc,
    cliffordComplexOddHom, cliffordComplexGenHom, CliffordAlgebra.lift_ι_apply,
    LinearMap.comp_apply, AlgHom.prod_apply, AlgHom.id_apply]
  simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, snocZero, complexOddGen,
    Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem complexCliffordOddHom_surjective : Function.Surjective (complexCliffordOddHom m) := by
  have hdiag : ∀ A : 𝕄, (A, A) ∈ (complexCliffordOddHom m).range := by
    intro A
    obtain ⟨x, rfl⟩ := (complexCliffordHom_bijective m).2 A
    refine ⟨Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (cliffordSnoc (2 * m)) x, ?_⟩
    show complexCliffordOddHom m
        (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (cliffordSnoc (2 * m)) x) =
      (complexCliffordHom m x, complexCliffordHom m x)
    induction x using TensorProduct.inductionOn with
    | tmul z a =>
      have h := AlgHom.congr_fun (cliffordComplexOddHom_comp_cliffordSnoc m) a
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.prod_apply, AlgHom.id_apply] at h
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, complexCliffordOddHom_tmul,
        complexCliffordHom_tmul, h]
      ext1 <;> simp [Algebra.algebraMap_eq_smul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Prod.mk_add_mk]
  have hch : (complexChirality m, -complexChirality m) ∈ (complexCliffordOddHom m).range := by
    refine ⟨(1 : ℂ) ⊗ₜ ι _ (Pi.single (Fin.last (2 * m)) 1), ?_⟩
    show complexCliffordOddHom m _ = _
    rw [complexCliffordOddHom_tmul, map_one, one_mul, cliffordComplexOddHom_ι]
    rw [Fintype.linearCombination_apply_single, one_smul, complexOddGen, Fin.snoc_last]
  have h10 : ((1 : 𝕄), (0 : 𝕄)) ∈ (complexCliffordOddHom m).range := by
    have hm := (complexCliffordOddHom m).range.mul_mem hch (hdiag (complexChirality m))
    have h1 := hdiag 1
    have : ((1 : 𝕄), (0 : 𝕄)) = (2⁻¹ : ℂ) • ((1, 1) - (complexChirality m, -complexChirality m) *
        (complexChirality m, complexChirality m)) := by
      ext1 <;> simp [complexChirality_mul_self, ← two_smul ℂ (1 : 𝕄), smul_smul]
    rw [this]
    exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ h1 hm) _
  intro ⟨A, B⟩
  have hA := (complexCliffordOddHom m).range.mul_mem (hdiag A) h10
  have hB := (complexCliffordOddHom m).range.mul_mem (hdiag B)
    ((complexCliffordOddHom m).range.sub_mem (hdiag 1) h10)
  have : (A, B) = (A, A) * (1, 0) + (B, B) * ((1, 1) - (1, 0)) := by ext1 <;> simp
  rw [this] at *
  exact (complexCliffordOddHom m).range.add_mem hA hB

theorem complexCliffordOddHom_bijective : Function.Bijective (complexCliffordOddHom m) := by
  refine ⟨?_, complexCliffordOddHom_surjective m⟩
  have : Module.Finite ℝ (EuclideanCliffordAlgebra (2 * m + 1)) :=
    Module.Finite.of_basis (euclideanCliffordBasis (2 * m + 1))
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m + 1)) :=
    Module.Finite.of_basis ((euclideanCliffordBasis (2 * m + 1)).baseChange ℂ)
  have hd : Module.finrank ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m + 1)) =
      Module.finrank ℂ (𝕄 × 𝕄) := by
    rw [Module.finrank_baseChange, finrank_euclideanCliffordAlgebra, Module.finrank_prod,
      Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one, pow_succ, pow_mul, ← mul_pow]
    norm_num
    ring
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (complexCliffordOddHom m).toLinearMap)).mpr (complexCliffordOddHom_surjective m)

/-- **`ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)`** [DSS92, I.3.5, p. 88]. -/
def complexCliffordOddEquiv : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m + 1) ≃ₐ[ℂ] 𝕄 × 𝕄 :=
  AlgEquiv.ofBijective (complexCliffordOddHom m) (complexCliffordOddHom_bijective m)

end Odd

section Even

/-- **`ℂ⁺_{n+1} ≅ ℂ_n`** [DSS92, I.3.3, p. 86]: the complexified even subalgebra. -/
def complexEvenEquiv (n : ℕ) :
    ℂ ⊗[ℝ] CliffordAlgebra.even (euclideanQuadraticForm (n + 1)) ≃ₐ[ℂ]
      ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  Algebra.TensorProduct.congr AlgEquiv.refl (euclideanEvenEquiv n).symm

/-- **`ℂ⁺_{2m+1} ≅ ℂ(2^m)`** [DSS92, I.3.5, Remark (2), p. 89]. -/
def complexEvenOddEquiv (m : ℕ) :
    ℂ ⊗[ℝ] CliffordAlgebra.even (euclideanQuadraticForm (2 * m + 1)) ≃ₐ[ℂ]
      Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  (complexEvenEquiv (2 * m)).trans (complexCliffordEquiv m)

/-- **`ℂ⁺_{2m+2} ≅ ℂ(2^m) × ℂ(2^m)`** [DSS92, I.3.5, Remark (2), p. 89]. -/
def complexEvenEvenEquiv (m : ℕ) :
    ℂ ⊗[ℝ] CliffordAlgebra.even (euclideanQuadraticForm (2 * m + 1 + 1)) ≃ₐ[ℂ]
      Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ × Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  (complexEvenEquiv (2 * m + 1)).trans (complexCliffordOddEquiv m)

end Even

end CliffordAnalysis
