/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.WeylSpinor

/-!
# The spinor representations in odd dimension

[DSS92, I.4.4.2, p. 99]: for `n = 2m + 1`, `ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)` (`complexCliffordOddEquiv`),
and its two factors `ℂ^{2^m}` are inequivalent irreducible `Pin(2m+1)`-modules
(`eq_top_of_pinGroup_oddSpinor`, `eq_zero_of_intertwine_oddSpinor`); `Spin(2m+1)` lies in
`Cl⁺_{0,2m+1} ≅ Cl_{0,2m}` (`euclideanEvenEquiv`), and `S_{2m} = ℂ^{2^m}` is an irreducible
`Spin(2m+1)`-module (`eq_top_of_spinGroup_odd`).

`Pin(2m+1)` contains the generators, so a subspace or a map compatible with it is compatible with
all of `Cl_{0,2m+1}`, hence with `ℂ_{2m+1}`, whose image in either factor is every matrix, and in
which `(1, 0)` is attained.

The chirality `ω = i^{m+1} γ_N` is skew-Hermitian (`complexChirality_conjTranspose`), so all the
generators `(γⱼ, γⱼ)`, `(ω, −ω)` are, the conjugation becomes the conjugate transpose in both
factors (`cliffordComplexOddHom_star`), and `Pin(2m+1)` acts unitarily on both
(`cliffordComplexOddHom_mem_unitaryGroup`), the odd analogue of [DSS92, I.4.6.2, p. 107].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Matrix TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝕄" => Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ

variable (m)

/-- **The factors of `ℂ_{2m+1}` are irreducible `Pin(2m+1)`-modules** [DSS92, I.4.4.2, p. 99], for
either projection `π` onto a factor. -/
theorem eq_top_of_pinGroup_oddSpinor (π : 𝕄 × 𝕄 →ₐ[ℂ] 𝕄) (hπ : Function.Surjective π)
    (W : Submodule ℂ (Fin (2 ^ m) → ℂ)) (hW : W ≠ ⊥)
    (h : ∀ s ∈ pinGroup (euclideanQuadraticForm (2 * m + 1)), ∀ v ∈ W,
      π (cliffordComplexOddHom m s) *ᵥ v ∈ W) : W = ⊤ := by
  have hall := mulVec_mem_of_gen ((π.restrictScalars ℝ).comp (cliffordComplexOddHom m)) W
    fun i v hv => h _ (gen_mem_pinGroup i) v hv
  refine eq_top_of_forall_mulVec_mem W hW fun A v hv => ?_
  obtain ⟨y, rfl⟩ := hπ A
  obtain ⟨x, rfl⟩ := (complexCliffordOddHom_bijective m).2 y
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    rw [complexCliffordOddHom_tmul, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mulVec]
    exact W.smul_mem z (hall a v hv)
  | add x y hx hy =>
    rw [map_add, map_add, add_mulVec]
    exact W.add_mem hx hy

/-- **The two factors of `ℂ_{2m+1}` are inequivalent `Pin(2m+1)`-modules** [DSS92, I.4.4.2, p. 99]:
a map intertwining them vanishes, `(1, 0)` lying in the image of `ℂ_{2m+1}`. -/
theorem eq_zero_of_intertwine_oddSpinor (T : (Fin (2 ^ m) → ℂ) →ₗ[ℂ] Fin (2 ^ m) → ℂ)
    (h : ∀ s ∈ pinGroup (euclideanQuadraticForm (2 * m + 1)), ∀ v,
      T ((cliffordComplexOddHom m s).1 *ᵥ v) = (cliffordComplexOddHom m s).2 *ᵥ T v) : T = 0 := by
  have hall := intertwine_of_gen ((AlgHom.fst ℝ 𝕄 𝕄).comp (cliffordComplexOddHom m))
    ((AlgHom.snd ℝ 𝕄 𝕄).comp (cliffordComplexOddHom m)) T
    fun i v => h _ (gen_mem_pinGroup i) v
  have hC : ∀ x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m + 1), ∀ v,
      T ((complexCliffordOddHom m x).1 *ᵥ v) = (complexCliffordOddHom m x).2 *ᵥ T v := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul z a =>
      intro v
      simp only [complexCliffordOddHom_tmul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, Prod.smul_fst, Prod.smul_snd, smul_mulVec, map_smul]
      exact congrArg (z • ·) (hall a v)
    | add x y hx hy =>
      intro v
      rw [map_add, Prod.fst_add, Prod.snd_add, add_mulVec, add_mulVec, map_add, hx, hy]
  obtain ⟨x, hx⟩ := (complexCliffordOddHom_bijective m).2 ((1 : 𝕄), (0 : 𝕄))
  refine LinearMap.ext fun v => ?_
  have := hC x v
  rw [hx, one_mulVec, zero_mulVec] at this
  exact this

theorem mem_even_of_mem_evenOdd_zero {n : ℕ} {x : EuclideanCliffordAlgebra n}
    (hx : x ∈ evenOdd (euclideanQuadraticForm n) 0) : x ∈ even (euclideanQuadraticForm n) := by
  rw [← even_toSubmodule] at hx
  exact hx

/-- **`S_{2m}` is an irreducible `Spin(2m+1)`-module** [DSS92, I.4.4.2, p. 99], `Spin(2m+1)` acting
through `Cl⁺_{0,2m+1} ≅ Cl_{0,2m}`. -/
theorem eq_top_of_spinGroup_odd (W : Submodule ℂ (Fin (2 ^ m) → ℂ)) (hW : W ≠ ⊥)
    (h : ∀ s (hs : s ∈ spinGroup (euclideanQuadraticForm (2 * m + 1))), ∀ v ∈ W,
      cliffordComplexGenHom m ((euclideanEvenEquiv (2 * m)).symm ⟨s, hs.2⟩) *ᵥ v ∈ W) :
    W = ⊤ := by
  set ε := euclideanEvenEquiv (2 * m)
  have heven : ∀ x (hx : x ∈ evenOdd (euclideanQuadraticForm (2 * m + 1)) 0), ∀ v ∈ W,
      cliffordComplexGenHom m (ε.symm ⟨x, mem_even_of_mem_evenOdd_zero hx⟩) *ᵥ v ∈ W := by
    intro x hx
    induction x, hx using CliffordAlgebra.even_induction with
    | algebraMap r =>
      intro v hv
      rw [show (⟨algebraMap ℝ _ r, _⟩ : even (euclideanQuadraticForm (2 * m + 1))) =
        algebraMap ℝ _ r from rfl, AlgEquiv.commutes, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_of_tower_mem _ r hv
    | add x y hx' hy' hx hy =>
      intro v hv
      rw [show (⟨x + y, _⟩ : even (euclideanQuadraticForm (2 * m + 1))) =
        ⟨x, mem_even_of_mem_evenOdd_zero hx'⟩ + ⟨y, mem_even_of_mem_evenOdd_zero hy'⟩ from rfl,
        map_add, map_add, add_mulVec]
      exact W.add_mem (hx v hv) (hy v hv)
    | ι_mul_ι_mul a b x hx' hx =>
      intro v hv
      have hab : (ι _ a * ι _ b : EuclideanCliffordAlgebra (2 * m + 1)) ∈
          evenOdd (euclideanQuadraticForm (2 * m + 1)) 0 := ι_mul_ι_mem_evenOdd_zero _ _ _
      rw [show (⟨ι _ a * ι _ b * x, _⟩ : even (euclideanQuadraticForm (2 * m + 1))) =
        ⟨ι _ a * ι _ b, mem_even_of_mem_evenOdd_zero hab⟩ *
          ⟨x, mem_even_of_mem_evenOdd_zero hx'⟩ from rfl, map_mul, map_mul, ← mulVec_mulVec]
      have hsum : (⟨ι _ a * ι _ b, mem_even_of_mem_evenOdd_zero hab⟩ :
          even (euclideanQuadraticForm (2 * m + 1))) =
          ∑ i, ∑ j, (a i * b j) • (⟨ι _ (standardBasisVector i) * ι _ (standardBasisVector j),
            (gen_mul_gen_mem_spinGroup i j).2⟩ : even (euclideanQuadraticForm (2 * m + 1))) := by
        refine Subtype.ext ?_
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        rw [ι_eq_sum_smul_generator a, ι_eq_sum_smul_generator b,
          Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          smul_mul_smul_comm _ _ _ _
      rw [hsum, map_sum, map_sum, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_sum, map_sum, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, map_smul, smul_mulVec]
      exact Submodule.smul_of_tower_mem _ _ (h _ (gen_mul_gen_mem_spinGroup i j) _ (hx v hv))
  have hall : ∀ c : EuclideanCliffordAlgebra (2 * m), ∀ v ∈ W,
      cliffordComplexGenHom m c *ᵥ v ∈ W := fun c v hv => by
    have hc : ((ε c : even _) : EuclideanCliffordAlgebra (2 * m + 1)) ∈
        evenOdd (euclideanQuadraticForm (2 * m + 1)) 0 := by
      rw [← even_toSubmodule]
      exact (ε c).2
    have := heven _ hc v hv
    rwa [show (⟨((ε c : even _) : EuclideanCliffordAlgebra (2 * m + 1)), _⟩ :
      even (euclideanQuadraticForm (2 * m + 1))) = ε c from rfl, AlgEquiv.symm_apply_apply] at this
  refine eq_top_of_mulVec_mem m W hW fun x v hv => ?_
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    rw [complexCliffordHom_tmul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec]
    exact W.smul_mem z (hall a v hv)
  | add x y hx hy =>
    rw [map_add, add_mulVec]
    exact W.add_mem hx hy

theorem euclideanCliffordMonomial_mem_pinGroup {n : ℕ} (s : Finset (Fin n)) :
    euclideanCliffordMonomial n s ∈ pinGroup (euclideanQuadraticForm n) := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact gen_mem_pinGroup i

/-- The chirality `ω = i^{m+1} γ_N` is skew-Hermitian: unitary, of square `−1`. -/
theorem complexChirality_conjTranspose : (complexChirality m)ᴴ = -complexChirality m := by
  have hU : (complexChirality m)ᴴ * complexChirality m = 1 := by
    rw [complexChirality, conjTranspose_smul, smul_mul_smul_comm,
      ← cliffordComplexGenHom_star, ← map_mul,
      pinGroup.star_mul_self_of_mem (euclideanCliffordMonomial_mem_pinGroup _), map_one,
      star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg,
      one_pow, one_smul]
  calc (complexChirality m)ᴴ
      = (complexChirality m)ᴴ * (complexChirality m * -complexChirality m) := by
        rw [mul_neg, complexChirality_mul_self, neg_neg, mul_one]
    _ = -complexChirality m := by rw [← mul_assoc, hU, one_mul]

theorem complexOddGen_conjTranspose (i : Fin (2 * m + 1)) :
    ((complexOddGen m i).1ᴴ, (complexOddGen m i).2ᴴ) = -complexOddGen m i := by
  induction i using Fin.lastCases with
  | last =>
    simp [complexOddGen, complexChirality_conjTranspose]
  | cast i =>
    simp [complexOddGen, complexCliffordGen_conjTranspose]

/-- **Conjugation is the conjugate transpose in both factors** of `ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)`. -/
theorem cliffordComplexOddHom_star (x : EuclideanCliffordAlgebra (2 * m + 1)) :
    cliffordComplexOddHom m (star x) =
      ((cliffordComplexOddHom m x).1ᴴ, (cliffordComplexOddHom m x).2ᴴ) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [star_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    ext1 <;> simp
  | ι v =>
    rw [star_ι, map_neg, cliffordComplexOddHom, CliffordAlgebra.lift_ι_apply]
    change -Fintype.linearCombination ℝ (complexOddGen m) v =
      ((Fintype.linearCombination ℝ (complexOddGen m) v).1ᴴ,
        (Fintype.linearCombination ℝ (complexOddGen m) v).2ᴴ)
    have h := fun i => congrArg Prod.fst (complexOddGen_conjTranspose (m := m) i)
    have h' := fun i => congrArg Prod.snd (complexOddGen_conjTranspose (m := m) i)
    simp only [Prod.fst_neg, Prod.snd_neg] at h h'
    ext1 <;> simp [Fintype.linearCombination_apply, Prod.fst_sum, Prod.snd_sum, conjTranspose_sum,
      conjTranspose_smul, h, h', Finset.sum_neg_distrib]
  | mul x y hx hy =>
    rw [star_mul, map_mul, map_mul, hx, hy]
    ext1 <;> simp [conjTranspose_mul]
  | add x y hx hy =>
    rw [star_add, map_add, map_add, hx, hy]
    ext1 <;> simp [conjTranspose_add]

/-- **`Pin(2m+1)` acts unitarily on both odd spinor spaces**, the odd analogue of [DSS92, I.4.6.2,
Theorem 1, p. 107], which the source states for `S_{2m}`. -/
theorem cliffordComplexOddHom_mem_unitaryGroup {s : EuclideanCliffordAlgebra (2 * m + 1)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m + 1))) :
    (cliffordComplexOddHom m s).1 ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ ∧
      (cliffordComplexOddHom m s).2 ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
  have h := congrArg (cliffordComplexOddHom m) (pinGroup.mul_star_self_of_mem hs)
  rw [map_mul, cliffordComplexOddHom_star, map_one] at h
  exact ⟨Matrix.mem_unitaryGroup_iff.mpr (congrArg Prod.fst h),
    Matrix.mem_unitaryGroup_iff.mpr (congrArg Prod.snd h)⟩

end CliffordAnalysis
