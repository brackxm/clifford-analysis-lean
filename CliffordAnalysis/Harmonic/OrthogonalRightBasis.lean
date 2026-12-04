/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.JacobiProductRightBasis

/-!
# Orthogonal bases of `M⁺(n; s)` over the Clifford algebra, by Theorem 4.5

After Theorem 4.5, [DSS92, II.4, p. 263] observes that splitting `ℝ^m` repeatedly reduces the
construction of an orthogonal basis of `M⁺(m; s; C)` to `M⁺(1; k; C)` and `M⁺(2; ℓ; C)`. This file
carries the recursion out with `ℝ^{1+n} = ℝ¹ × ℝⁿ` only, from the basis `{1}` of `M⁺(1; 0)`.

* `polyInvolute_jacobiFactor` — `(S_{s,k,ℓ} F)^ = (−1)^{s−k−ℓ} S_{s,k,ℓ} F̂`; with
  `polyInvolute_mul` and `polyInvolute_polyEmbed`, the `M^{(i,j)}_{k,ℓ}` built from factors of pure
  parity have pure parity.
* `range_cliffordConstLinear`, `constantRightBasis` — `M⁺(n; 0) = Cl_{0,n}`, with the basis `{1}`
  over `Cl_{0,n}`.
* `exists_rightBasis_one` — the case `m = 1` ([DSS92, II.4 (I), p. 263]).
* `hasOrthogonalRightBasis_one_add`, `hasOrthogonalRightBasis` — **for `n ≥ 1` and every `s`,
  `M⁺(n; s)` has a basis over `Cl_{0,n}` of mutually orthogonal elements of pure parity**
  (`HasOrthogonalRightBasis`): by induction on `n`, Theorem 4.5 over the Clifford algebra
  (`Harmonic/JacobiProductRightBasis.lean`) applied to `ℝ¹ × ℝⁿ`.

## Deviations from the source

The recursion splits off one coordinate at a time, so `M⁺(2; ℓ)` (`Polynomial/BasisConstruction.lean`)
is not used. The elements are of pure parity, which is the part of the source's
`Γ(0, m) ∪ {0}`-valuedness the recursion needs; that they are `Γ(0, m) ∪ {0}`-valued is not
formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ### The grade involution of Clifford polynomials -/

section Involute

variable {m n : ℕ}

theorem polyInvolute_tmul (c : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polyInvolute n (c ⊗ₜ[ℝ] p) = CliffordAlgebra.involute c ⊗ₜ[ℝ] p :=
  rfl

theorem polyInvolute_mul (F G : CliffordPolynomial n) :
    polyInvolute n (F * G) = polyInvolute n F * polyInvolute n G := by
  induction F using TensorProduct.inductionOn with
  | tmul c p =>
      induction G using TensorProduct.inductionOn with
      | tmul d q =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, polyInvolute_tmul, polyInvolute_tmul,
            polyInvolute_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_mul]
      | add G₁ G₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
  | add F₁ F₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]

theorem polyInvolute_smul (c : EuclideanCliffordAlgebra n) (F : CliffordPolynomial n) :
    polyInvolute n (c • F) = CliffordAlgebra.involute c • polyInvolute n F := by
  rw [← cliffordConst_mul_eq_smul, ← cliffordConst_mul_eq_smul, polyInvolute_mul, cliffordConst,
    polyInvolute_tmul, cliffordConst]

theorem polyInvolute_cliffordConst (c : EuclideanCliffordAlgebra n) :
    polyInvolute n (cliffordConst c) = cliffordConst (CliffordAlgebra.involute c) :=
  rfl

theorem polyInvolute_one : polyInvolute n (1 : CliffordPolynomial n) = 1 := by
  rw [← cliffordConst_one, polyInvolute_cliffordConst, map_one]

theorem polyInvolute_coordinateMultiplication (i : Fin n) (F : CliffordPolynomial n) :
    polyInvolute n (polynomialCoordinateMultiplication i F) =
      polynomialCoordinateMultiplication i (polyInvolute n F) := by
  induction F using TensorProduct.inductionOn with
  | tmul c p => rfl
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]

theorem polyInvolute_blockPosition (S : Finset (Fin n)) (F : CliffordPolynomial n) :
    polyInvolute n (blockPosition S F) = -blockPosition S (polyInvolute n F) := by
  rw [blockPosition, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change polyInvolute n (euclideanCliffordGenerator i • polynomialCoordinateMultiplication i F) =
    -(euclideanCliffordGenerator i • polynomialCoordinateMultiplication i (polyInvolute n F))
  rw [polyInvolute_smul, polyInvolute_coordinateMultiplication, euclideanCliffordGenerator,
    CliffordAlgebra.involute_ι, ← cliffordConst_mul_eq_smul, ← cliffordConst_mul_eq_smul, cliffordConst,
    cliffordConst, TensorProduct.neg_tmul]
  exact neg_mul (α := CliffordPolynomial n) _ _

theorem polyInvolute_blockRadiusSqMap_pow (S : Finset (Fin n)) (i : ℕ) (F : CliffordPolynomial n) :
    polyInvolute n ((blockRadiusSqMap S ^ i) F) = (blockRadiusSqMap S ^ i) (polyInvolute n F) := by
  induction i generalizing F with
  | zero => rfl
  | succ i ih =>
      simp only [pow_succ, mul_apply_eq_comp, blockRadiusSqMap_apply, map_neg,
        polyInvolute_blockPosition, neg_neg, ih]

theorem polyInvolute_radialMonomial (S T : Finset (Fin n)) (i j : ℕ) (F : CliffordPolynomial n) :
    polyInvolute n (radialMonomial S T i j F) = radialMonomial S T i j (polyInvolute n F) := by
  rw [radialMonomial, radialMonomial, polyInvolute_blockRadiusSqMap_pow,
    polyInvolute_blockRadiusSqMap_pow]

theorem polyInvolute_jacobiHomogeneousMul (S T : Finset (Fin n)) (N : ℕ) (x y : ℝ)
    (F : CliffordPolynomial n) :
    polyInvolute n (jacobiHomogeneousMul S T N x y F) =
      jacobiHomogeneousMul S T N x y (polyInvolute n F) := by
  simp only [jacobiHomogeneousMul, map_sum, map_smul, polyInvolute_radialMonomial]

/-- **`S_{s,k,ℓ}` shifts the parity by `s − k − ℓ`**: `(S_{s,k,ℓ} F)^ = (−1)^{s−k−ℓ} S_{s,k,ℓ} F̂`. -/
theorem polyInvolute_jacobiFactor (S T : Finset (Fin n)) (s k l : ℕ) (F : CliffordPolynomial n) :
    polyInvolute n (jacobiFactor S T s k l F) =
      (-1 : ℝ) ^ (s - (k + l)) • jacobiFactor S T s k l (polyInvolute n F) := by
  unfold jacobiFactor
  split_ifs with h₁ h₂
  · rw [h₁, Nat.sub_self, pow_zero, one_smul]
  · obtain ⟨r, hr⟩ := h₂
    rw [hr, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    simp only [jacobiFactorEven, map_sub, polyInvolute_jacobiHomogeneousMul,
      polyInvolute_blockPosition, map_neg, neg_neg]
  · rw [Nat.not_even_iff_odd] at h₂
    have hneg : ∀ x : CliffordPolynomial n, (-1 : ℝ) • x = -x := fun x => neg_one_smul ℝ x
    rw [h₂.neg_one_pow, hneg]
    simp only [jacobiFactorOdd, map_sub, map_smul, polyInvolute_jacobiHomogeneousMul,
      polyInvolute_blockPosition, smul_neg, neg_sub, sub_neg_eq_add]
    abel

theorem cliffordMap_involute {Q₁ : QuadraticForm ℝ (Fin m → ℝ)} {Q₂ : QuadraticForm ℝ (Fin n → ℝ)}
    (f : Q₁ →qᵢ Q₂) (c : CliffordAlgebra Q₁) :
    CliffordAlgebra.map f (CliffordAlgebra.involute c) =
      CliffordAlgebra.involute (CliffordAlgebra.map f c) := by
  have h : (CliffordAlgebra.map f).comp CliffordAlgebra.involute =
      CliffordAlgebra.involute.comp (CliffordAlgebra.map f) :=
    CliffordAlgebra.hom_ext (LinearMap.ext fun v => by simp)
  exact DFunLike.congr_fun h c

theorem polyInvolute_polyEmbed (e : Fin m ↪ Fin n) (F : CliffordPolynomial m) :
    polyInvolute n (polyEmbed e F) = polyEmbed e (polyInvolute m F) := by
  induction F using TensorProduct.inductionOn with
  | tmul c p =>
      rw [polyEmbed_tmul, polyInvolute_tmul, polyInvolute_tmul, polyEmbed_tmul, cliffordMap_involute]
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]

end Involute

/-! ### The constants -/

section Constants

variable {n : ℕ}

theorem cliffordConst_mem_homogeneousMonogenicSubmodule (c : EuclideanCliffordAlgebra n) :
    cliffordConst c ∈ homogeneousMonogenicSubmodule n 0 := by
  have hh : cliffordConst c ∈ homogeneousCliffordSubmodule n 0 :=
    ⟨c ⊗ₜ[ℝ] (⟨1, MvPolynomial.isHomogeneous_one _ _⟩ : ScalarHomogeneousPolynomial n 0), rfl⟩
  exact (mem_homogeneousMonogenicSubmodule _).2 ⟨hh, polynomialDirac_eq_zero_of_mem_homogeneous_zero hh⟩

theorem cliffordPolynomialRealize_cliffordConst (c : EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : cliffordPolynomialRealize n (cliffordConst c) x = c := by
  rw [show cliffordConst c = CliffordPolynomial.tmul c 1 from rfl, cliffordPolynomialRealize_tmul,
    map_one, one_smul]

/-- `c ↦ c` as a real-linear map into the Clifford polynomials. -/
def cliffordConstLinear (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] CliffordPolynomial n :=
  (TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ)).flip 1

theorem cliffordConstLinear_apply (c : EuclideanCliffordAlgebra n) :
    cliffordConstLinear n c = cliffordConst c :=
  rfl

theorem cliffordConstLinear_injective : Function.Injective (cliffordConstLinear n) := fun c d h => by
  have := congrArg (fun F => cliffordPolynomialRealize n F 0) h
  simpa only [cliffordConstLinear_apply, cliffordPolynomialRealize_cliffordConst] using this

/-- **`M⁺(n; 0) = Cl_{0,n}`**, `n ≥ 1`: the homogeneous monogenic polynomials of degree `0` are the
constants. -/
theorem range_cliffordConstLinear (hn : 0 < n) :
    LinearMap.range (cliffordConstLinear n) = homogeneousMonogenicSubmodule n 0 := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact cliffordConst_mem_homogeneousMonogenicSubmodule c
  · rw [LinearMap.finrank_range_of_inj cliffordConstLinear_injective,
      Module.finrank_eq_card_basis (euclideanCliffordBasis n), Fintype.card_finset, Fintype.card_fin]
    have h := finrank_homogeneousMonogenic_closedForm hn 0
    rw [Nat.choose_zero_right, mul_one] at h
    exact h.symm

/-- The basis `e_A` of `M⁺(n; 0) = Cl_{0,n}`, `n ≥ 1`, indexed as a basis over `Cl_{0,n}` with the
single generator `1`. -/
def constantRightBasis {n : ℕ} (hn : 0 < n) :
    Module.Basis (Unit × Finset (Fin n)) ℝ (HomogeneousMonogenicPolynomial n 0) :=
  ((euclideanCliffordBasis n).map
    ((LinearEquiv.ofInjective _ cliffordConstLinear_injective).trans
      (LinearEquiv.ofEq _ _ (range_cliffordConstLinear hn)))).reindex
    (Equiv.punitProd (Finset (Fin n))).symm

theorem constantRightBasis_apply {n : ℕ} (hn : 0 < n) (i : Unit) (A : Finset (Fin n)) :
    (constantRightBasis hn (i, A) : CliffordPolynomial n) =
      1 * cliffordConst (euclideanCliffordBasis n A) := by
  rw [constantRightBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, one_mul]
  rfl

end Constants

/-! ### The recursion -/

/-- **`M⁺(n; s)` has an orthogonal basis over `Cl_{0,n}` of pure parity**: a family `(Pᵢ)` with
`(i, A) ↦ Pᵢ e_A` a real basis of `M⁺(n; s)`, each `Pᵢ` with Clifford coefficients of one parity,
mutually orthogonal in `L₂(S^{n−1})`. -/
def HasOrthogonalRightBasis (n s : ℕ) : Prop :=
  ∃ (ι : Type) (P : ι → CliffordPolynomial n)
    (B : Module.Basis (ι × Finset (Fin n)) ℝ (HomogeneousMonogenicPolynomial n s)),
    (∀ i A, (B (i, A) : CliffordPolynomial n) = P i * cliffordConst (euclideanCliffordBasis n A)) ∧
    (∀ i, ∃ t : ℕ, polyInvolute n (P i) = (-1 : ℝ) ^ t • P i) ∧
    Pairwise fun i j => sphereInner (sphereRestrict n (P i)) (sphereRestrict n (P j)) = 0

/-- **The case `m = 1`** ([DSS92, II.4 (I), p. 263]): `M⁺(1; 0) = Cl_{0,1}` has the basis `{1}`
over `Cl_{0,1}`, even, with `(1, 1)` real, and `M⁺(1; k) = 0` for `k ≥ 1`. -/
theorem exists_rightBasis_one (k : ℕ) :
    ∃ (ι : Type) (P : ι → CliffordPolynomial 1)
      (B : Module.Basis (ι × Finset (Fin 1)) ℝ (HomogeneousMonogenicPolynomial 1 k)),
      (∀ i A, (B (i, A) : CliffordPolynomial 1) = P i * cliffordConst (euclideanCliffordBasis 1 A)) ∧
      (∀ i, polyInvolute 1 (P i) = (-1 : ℝ) ^ 0 • P i) ∧
      (∀ i, ∃ c : ℝ, sphereInner (sphereRestrict 1 (P i)) (sphereRestrict 1 (P i)) =
        algebraMap ℝ _ c) ∧
      Pairwise fun i j => sphereInner (sphereRestrict 1 (P i)) (sphereRestrict 1 (P j)) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨Unit, fun _ => 1, constantRightBasis one_pos, constantRightBasis_apply one_pos,
      fun _ => by rw [polyInvolute_one, pow_zero, one_smul], fun _ => ⟨(sphereMeasure 1).real Set.univ, ?_⟩,
      fun i j h => (h (Subsingleton.elim i j)).elim⟩
    have h1 : sphereRestrict 1 (1 : CliffordPolynomial 1) = fun _ => 1 := by
      funext ω
      rw [sphereRestrict_apply, ← cliffordConst_one, cliffordPolynomialRealize_cliffordConst]
    rw [h1, sphereInner]
    simp only [cliffordConj_one, mul_one]
    rw [sphereIntegral_const, Algebra.algebraMap_eq_smul_one]
  · have : Subsingleton (HomogeneousMonogenicPolynomial 1 k) :=
      Module.finrank_zero_iff.1 (finrank_homogeneousMonogenic_one_dim hk)
    exact ⟨Empty, Empty.elim, Module.Basis.empty _, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun i => i.elim⟩

/-- **The recursion step** ([DSS92, II.4, Theorem 4.5 and p. 263]), `ℝ^{1+n} = ℝ¹ × ℝⁿ`, `n ≥ 1`:
orthogonal bases of pure parity of every `M⁺(n; ℓ)` give one of `M⁺(1 + n; s)`, the
`M^{(1,j)}_{0,ℓ} = S_{s,0,ℓ} P_ℓ^{(j)}(x₂)` (`jacobiProductRightBasis`), of parity shifted by `s − ℓ`
(`polyInvolute_jacobiFactor`). -/
theorem hasOrthogonalRightBasis_one_add {n : ℕ} (hn : 0 < n)
    (h : ∀ l, HasOrthogonalRightBasis n l) (s : ℕ) : HasOrthogonalRightBasis (1 + n) s := by
  choose ι P B hB hpar horth using h
  choose t ht using hpar
  choose ι₁ P₁ B₁ hB₁ hpar₁ hreal₁ horth₁ using exists_rightBasis_one
  have hmem : ∀ {m k : ℕ} {κ : Type} (Q : κ → CliffordPolynomial m)
      (D : Module.Basis (κ × Finset (Fin m)) ℝ (HomogeneousMonogenicPolynomial m k)),
      (∀ i A, (D (i, A) : CliffordPolynomial m) = Q i * cliffordConst (euclideanCliffordBasis m A)) →
      ∀ i, Q i ∈ homogeneousMonogenicSubmodule m k := fun Q D hD i => by
    have := (D (i, ∅)).2
    rwa [hD, euclideanCliffordBasis_empty, cliffordConst_one, mul_one] at this
  refine ⟨Σ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}, ι₁ q.1.1 × ι q.1.2,
    fun x => jacobiFactor (firstBlock 1 n) (secondBlock 1 n) s x.1.1.1 x.1.1.2
      (polyEmbed (Fin.castAddEmb n) (P₁ _ x.2.1) * polyEmbed (Fin.natAddEmb 1) (P _ x.2.2)),
    jacobiProductRightBasis one_pos hn s t B₁ B, ?_, ?_, ?_⟩
  · rintro ⟨q, i, j⟩ C
    exact jacobiProductRightBasis_apply one_pos hn s t B₁ B P₁ P hB₁ hB ht q i j C
  · rintro ⟨q, i, j⟩
    refine ⟨s - (q.1.1 + q.1.2) + t _ j, ?_⟩
    rw [polyInvolute_jacobiFactor, polyInvolute_mul, polyInvolute_polyEmbed, polyInvolute_polyEmbed,
      hpar₁, pow_zero, one_smul, ht, map_smul, mul_smul_comm, ← jacobiFactorLinearMap_apply,
      map_smul, jacobiFactorLinearMap_apply, smul_smul, ← pow_add]
  · exact sphereInner_jacobiFactor_polyEmbed_mul_eq_zero_of_ne one_pos hn s P₁ P
      (fun k => hmem _ _ (hB₁ k)) (fun l => hmem _ _ (hB l)) horth₁ hreal₁ horth

/-- **Orthogonal bases of `M⁺(n; s)` over `Cl_{0,n}`** ([DSS92, II.4, Theorem 4.5 and p. 263]): for
`n ≥ 1` and every `s`, `M⁺(n; s)` has a basis over `Cl_{0,n}` of mutually orthogonal elements of
pure parity, built by Theorem 4.5 from `ℝⁿ = ℝ¹ × ⋯ × ℝ¹` and the basis `{1}` of `M⁺(1; 0)`. -/
theorem hasOrthogonalRightBasis {n : ℕ} (hn : 0 < n) (s : ℕ) : HasOrthogonalRightBasis n s := by
  induction n, Nat.succ_le_of_lt hn using Nat.le_induction generalizing s with
  | base =>
      obtain ⟨ι, P, B, hB, hpar, -, horth⟩ := exists_rightBasis_one s
      exact ⟨ι, P, B, hB, fun i => ⟨0, hpar i⟩, horth⟩
  | succ n hn' ih =>
      have := hasOrthogonalRightBasis_one_add (by omega) (fun l => ih (by omega) l) s
      rwa [Nat.add_comm 1 n] at this

end CliffordAnalysis
