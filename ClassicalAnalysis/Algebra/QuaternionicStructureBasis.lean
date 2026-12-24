/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.QuaternionicLinear
import ClassicalAnalysis.Algebra.CliffordGenerators

/-!
# Orthonormal bases adapted to a quaternionic structure

[BDeSELS17], Lemma 3 and Proposition 8. A real Euclidean space `V` of dimension `4p` with two
anti-commuting complex structures `I`, `J` preserving the scalar product has an orthonormal basis
in which `I` and `J` are the standard matrices `I_{4p}` (`standardComplexStructure (p + p)`) and
`J_{4p}` (`quaternionicJ p`) of [BDeSELS14, §3]: Lemma 3, for an abstract space
(`exists_orthonormalBasis_quaternionicStructure`, matrices of `I`, `J` in the basis) and for
`ℝ^{4p}` (`exists_orthogonal_conj_quaternionicStructure`, `O I Oᵀ = I_{4p}`, `O J Oᵀ = J_{4p}`
with `O` orthogonal). Proposition 8: `SO_Q(V) = {A ∈ SO(V) : AI = IA, AJ = JA}` is isomorphic to
`Sp(p)` (`nonempty_symplecticEquiv_specialOrthogonalJ_inf`), conjugation by `O` carrying it onto
`SO_Q(4p)` of [BDeSELS14, Proposition 5] (`symplecticEquivSpecialOrthogonalQ`).

Departures. The paper proves Lemma 3 through the complexification of `V` and a symplectic form;
here it is a quaternionic Gram–Schmidt: for a unit vector `v`, the four vectors
`v, −I v, −J v, I J v` are orthonormal, the orthogonal complement of the span of such blocks is
`I`- and `J`-invariant, and a unit vector of it starts the next block. The basis is indexed as in
`QuaternionicLinear`: the block of the `j`-th vector `v` sits at `(0, castAdd j)`,
`(1, castAdd j)`, `(0, natAdd j)`, `(1, natAdd j)`, which is what makes `I` and `J` act by the
columns of `I_{4p}` and `J_{4p}`. `V` is `ℝ^{4p}` with index type `Fin 2 × Fin (p + p)` in the
matrix form, matrices acting on columns.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix Module Quaternion
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

/-! ### Quaternionic blocks -/

section Block

variable (I J : E →ₗ[ℝ] E)

/-- The block `v, −I v, −J v, I J v` of a vector `v`, at `(a, c) = (0,0), (1,0), (0,1), (1,1)`. -/
private def qop (a c : Fin 2) (x : E) : E :=
  if a = 0 then (if c = 0 then x else -J x) else (if c = 0 then -I x else I (J x))

variable {I J}

private theorem inner_skew (hI : ∀ x, I (I x) = -x) (hIo : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫)
    (x y : E) : ⟪I x, y⟫ = -⟪x, I y⟫ := by
  have h := hIo x (I y)
  rw [hI, inner_neg_right] at h
  linarith

private theorem I_qop_zero (c : Fin 2) (x : E) :
    I (qop I J 0 c x) = -qop I J 1 c x := by
  fin_cases c <;> simp [qop]

private theorem I_qop_one (hI : ∀ x, I (I x) = -x) (c : Fin 2) (x : E) :
    I (qop I J 1 c x) = qop I J 0 c x := by
  fin_cases c <;> simp [qop, hI]

private theorem J_qop (hJ : ∀ x, J (J x) = -x)
    (hIJ : ∀ x, I (J x) = -J (I x)) (x : E) :
    J (qop I J 0 0 x) = -qop I J 0 1 x ∧ J (qop I J 1 0 x) = qop I J 1 1 x ∧
      J (qop I J 0 1 x) = qop I J 0 0 x ∧ J (qop I J 1 1 x) = -qop I J 1 0 x := by
  have hJI : ∀ y, J (I y) = -I (J y) := fun y => by rw [hIJ, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [qop, hJ, hJI]

private theorem orthonormal_qop (hI : ∀ x, I (I x) = -x) (hJ : ∀ x, J (J x) = -x)
    (hIJ : ∀ x, I (J x) = -J (I x)) (hIo : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫)
    (hJo : ∀ x y, ⟪J x, J y⟫ = ⟪x, y⟫) {v : E} (hv : ‖v‖ = 1) :
    Orthonormal ℝ (fun s : Fin 2 × Fin 2 => qop I J s.1 s.2 v) := by
  have hJI : ∀ y, J (I y) = -I (J y) := fun y => by rw [hIJ, neg_neg]
  have h0 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hIv : ⟪v, I v⟫ = 0 := by
    have := inner_skew hI hIo v v
    rw [real_inner_comm] at this
    linarith
  have hJv : ⟪v, J v⟫ = 0 := by
    have := inner_skew hJ hJo v v
    rw [real_inner_comm] at this
    linarith
  have hKv : ⟪v, I (J v)⟫ = 0 := by
    have h1 := inner_skew hI hIo v (J v)
    have h2 := inner_skew hJ hJo (I v) v
    rw [hJI, inner_neg_left, real_inner_comm] at h2
    linarith
  have hIJv : ⟪I v, J v⟫ = 0 := by rw [inner_skew hI hIo, hKv, neg_zero]
  have hIKv : ⟪I v, I (J v)⟫ = 0 := by rw [hIo, hJv]
  have hJKv : ⟪J v, I (J v)⟫ = 0 := by
    rw [hIJ, inner_neg_right, hJo, hIv, neg_zero]
  have hII : ⟪I v, I v⟫ = 1 := by rw [hIo, h0]
  have hJJ : ⟪J v, J v⟫ = 1 := by rw [hJo, h0]
  have hKK : ⟪I (J v), I (J v)⟫ = 1 := by rw [hIo, hJJ]
  have c1 : ⟪I v, v⟫ = 0 := by rw [real_inner_comm, hIv]
  have c2 : ⟪J v, v⟫ = 0 := by rw [real_inner_comm, hJv]
  have c3 : ⟪I (J v), v⟫ = 0 := by rw [real_inner_comm, hKv]
  have c4 : ⟪J v, I v⟫ = 0 := by rw [real_inner_comm, hIJv]
  have c5 : ⟪I (J v), I v⟫ = 0 := by rw [real_inner_comm, hIKv]
  have c6 : ⟪I (J v), J v⟫ = 0 := by rw [real_inner_comm, hJKv]
  have nrm : ∀ x : E, ⟪x, x⟫ = 1 → ‖x‖ = 1 := fun x h => by
    rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]
  have nI := nrm _ hII
  have nJ := nrm _ hJJ
  have nK := nrm _ hKK
  rw [orthonormal_iff_ite]
  rintro ⟨a, c⟩ ⟨a', c'⟩
  fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
    simp [qop, hv, nI, nJ, nK, hIv, hJv, hKv, hIJv, hIKv, hJKv, c1, c2, c3, c4, c5, c6]

/-- The blocks of a family `u`, indexed by `(j, a, c)`. -/
private def qfam {k : ℕ} (u : Fin k → E) (s : Fin k × Fin 2 × Fin 2) : E :=
  qop I J s.2.1 s.2.2 (u s.1)

private theorem exists_qfam [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4 * p)
    (hI : ∀ x, I (I x) = -x) (hJ : ∀ x, J (J x) = -x)
    (hIJ : ∀ x, I (J x) = -J (I x)) (hIo : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫)
    (hJo : ∀ x y, ⟪J x, J y⟫ = ⟪x, y⟫) :
    ∀ k ≤ p, ∃ u : Fin k → E, Orthonormal ℝ (qfam (I := I) (J := J) u) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, orthonormal_iff_ite.mpr fun s => s.1.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hu⟩ := ih (by omega)
    set W := Submodule.span ℝ (Set.range (qfam (I := I) (J := J) u)) with hWdef
    -- `W` is `I`- and `J`-invariant
    have hJq := fun x => J_qop hJ hIJ (I := I) (J := J) x
    have hIW : ∀ z ∈ W, I z ∈ W := by
      intro z hz
      have hle : W ≤ W.comap I := by
        rw [hWdef, Submodule.span_le]
        rintro _ ⟨⟨j, a, c⟩, rfl⟩
        change I (qop I J a c (u j)) ∈ W
        rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
        · rw [I_qop_zero]
          exact W.neg_mem (Submodule.subset_span ⟨(j, 1, c), rfl⟩)
        · rw [I_qop_one hI]
          exact Submodule.subset_span ⟨(j, 0, c), rfl⟩
      exact hle hz
    have hJW : ∀ z ∈ W, J z ∈ W := by
      intro z hz
      have hle : W ≤ W.comap J := by
        rw [hWdef, Submodule.span_le]
        rintro _ ⟨⟨j, a, c⟩, rfl⟩
        change J (qop I J a c (u j)) ∈ W
        obtain ⟨e1, e2, e3, e4⟩ := hJq (u j)
        rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
        · rw [e1]
          exact W.neg_mem (Submodule.subset_span ⟨(j, 0, 1), rfl⟩)
        · rw [e3]
          exact Submodule.subset_span ⟨(j, 0, 0), rfl⟩
        · rw [e2]
          exact Submodule.subset_span ⟨(j, 1, 1), rfl⟩
        · rw [e4]
          exact W.neg_mem (Submodule.subset_span ⟨(j, 1, 0), rfl⟩)
      exact hle hz
    have hIWo : ∀ y ∈ Wᗮ, I y ∈ Wᗮ := fun y hy => by
      rw [Submodule.mem_orthogonal] at hy ⊢
      intro z hz
      rw [real_inner_comm, inner_skew hI hIo, real_inner_comm, hy _ (hIW z hz), neg_zero]
    have hJWo : ∀ y ∈ Wᗮ, J y ∈ Wᗮ := fun y hy => by
      rw [Submodule.mem_orthogonal] at hy ⊢
      intro z hz
      rw [real_inner_comm, inner_skew hJ hJo, real_inner_comm, hy _ (hJW z hz), neg_zero]
    -- a unit vector orthogonal to `W`
    have hWtop : W ≠ ⊤ := by
      intro h
      have h1 := finrank_range_le_card (R := ℝ) (qfam (I := I) (J := J) u)
      change finrank ℝ W ≤ _ at h1
      rw [h, finrank_top, hE] at h1
      simp only [Fintype.card_prod, Fintype.card_fin] at h1
      omega
    have hWo : Wᗮ ≠ ⊥ := by rwa [Ne, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWo
    set v := (‖w‖⁻¹ : ℝ) • w
    have hv : ‖v‖ = 1 := norm_smul_inv_norm hw0
    have hvW : v ∈ Wᗮ := Wᗮ.smul_mem _ hw
    have hqW : ∀ a c, qop I J a c v ∈ Wᗮ := by
      intro a c
      fin_cases a <;> fin_cases c <;> simp only [qop] <;> simp
      · exact hvW
      · exact hJWo _ hvW
      · exact hIWo _ hvW
      · exact hIWo _ (hJWo _ hvW)
    have hblk := orthonormal_qop hI hJ hIJ hIo hJo hv
    rw [orthonormal_iff_ite] at hu hblk
    refine ⟨Fin.snoc (α := fun _ => E) u v, orthonormal_iff_ite.mpr ?_⟩
    rintro ⟨j, a, c⟩ ⟨j', a', c'⟩
    have hmem : ∀ i a c, qop I J a c (u i) ∈ W := fun i a c =>
      Submodule.subset_span ⟨(i, a, c), rfl⟩
    induction j using Fin.lastCases with
    | last =>
      induction j' using Fin.lastCases with
      | last =>
        simpa [qfam, Prod.ext_iff] using hblk (a, c) (a', c')
      | cast j' =>
        simp only [qfam, Fin.snoc_last, Fin.snoc_castSucc]
        rw [Submodule.inner_left_of_mem_orthogonal (hmem j' a' c') (hqW a c)]
        simp [Prod.ext_iff, Fin.castSucc_ne_last, eq_comm (a := Fin.last k)]
    | cast j =>
      induction j' using Fin.lastCases with
      | last =>
        simp only [qfam, Fin.snoc_last, Fin.snoc_castSucc]
        rw [Submodule.inner_right_of_mem_orthogonal (hmem j a c) (hqW a' c')]
        simp [Prod.ext_iff, Fin.castSucc_ne_last]
      | cast j' =>
        simpa [qfam, Prod.ext_iff] using hu (j, a, c) (j', a', c')

end Block

/-! ### Lemma 3 -/

private theorem standardComplexStructure_col {m : ℕ} (k : Fin m) (x : Fin 2 × Fin m) :
    standardComplexStructure m x (0, k) = -(if x = (1, k) then 1 else 0) ∧
      standardComplexStructure m x (1, k) = if x = (0, k) then 1 else 0 := by
  obtain ⟨a, r⟩ := x
  have hn : ∀ P : Prop, [Decidable P] → (if P then (-1 : ℝ) else 0) = -if P then 1 else 0 :=
    fun P _ => by split_ifs <;> simp
  refine ⟨?_, ?_⟩ <;> rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
    simp [standardComplexStructure, Prod.ext_iff, hn]

private theorem quaternionicJ_col (j : Fin p) (x : Fin 2 × Fin (p + p)) :
    quaternionicJ p x (0, Fin.castAdd p j) = -(if x = (0, Fin.natAdd p j) then 1 else 0) ∧
      quaternionicJ p x (1, Fin.castAdd p j) = (if x = (1, Fin.natAdd p j) then 1 else 0) ∧
      quaternionicJ p x (0, Fin.natAdd p j) = (if x = (0, Fin.castAdd p j) then 1 else 0) ∧
      quaternionicJ p x (1, Fin.natAdd p j) = -(if x = (1, Fin.castAdd p j) then 1 else 0) := by
  obtain ⟨a, r⟩ := x
  have h1 := CliffordGens.castAdd_ne_natAdd (n := p)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
    induction r using Fin.addCases <;>
    simp [quaternionicJ, Prod.ext_iff, quaternionicOmega_castAdd_natAdd,
      quaternionicOmega_natAdd_castAdd, quaternionicOmega_natAdd_natAdd, Matrix.one_apply,
      eq_comm, h1]

/-- **[BDeSELS17, Lemma 3]**, abstract form: a real inner product space of dimension `4p` with two
anti-commuting complex structures `I`, `J` preserving the scalar product has an orthonormal basis,
indexed by `Fin 2 × Fin (p + p)`, in which the matrices of `I` and `J` are `I_{4p}`
(`standardComplexStructure (p + p)`) and `J_{4p}` (`quaternionicJ p`). Proof by quaternionic
Gram–Schmidt (a departure, see the module docstring). -/
theorem exists_orthonormalBasis_quaternionicStructure [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 4 * p) {I J : E →ₗ[ℝ] E} (hI : ∀ x, I (I x) = -x)
    (hJ : ∀ x, J (J x) = -x) (hIJ : ∀ x, I (J x) = -J (I x))
    (hIo : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫) (hJo : ∀ x y, ⟪J x, J y⟫ = ⟪x, y⟫) :
    ∃ b : OrthonormalBasis (Fin 2 × Fin (p + p)) ℝ E,
      LinearMap.toMatrix b.toBasis b.toBasis I = standardComplexStructure (p + p) ∧
        LinearMap.toMatrix b.toBasis b.toBasis J = quaternionicJ p := by
  obtain ⟨u, hu⟩ := exists_qfam hE hI hJ hIJ hIo hJo p le_rfl
  set e : Fin 2 × Fin (p + p) → Fin p × Fin 2 × Fin 2 := fun x =>
    (((blockIndexEquiv p).symm x.2).1, x.1, ((blockIndexEquiv p).symm x.2).2) with he
  have he_inj : Function.Injective e := by
    rintro ⟨a, r⟩ ⟨a', r'⟩ h
    simp only [he, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : (blockIndexEquiv p).symm r = (blockIndexEquiv p).symm r' := Prod.ext h1 h3
    rw [h2, (blockIndexEquiv p).symm.injective this]
  set F := qfam (I := I) (J := J) u ∘ e with hFdef
  have hF : Orthonormal ℝ F := hu.comp e he_inj
  have hcard : Fintype.card (Fin 2 × Fin (p + p)) = finrank ℝ E := by
    simp only [Fintype.card_prod, Fintype.card_fin, hE]
    ring
  set b := OrthonormalBasis.mk hF (hF.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb : ∀ x, b x = F x := fun x => by simp [b]
  have hFc : ∀ a j, F (a, Fin.castAdd p j) = qop I J a 0 (u j) := fun a j => by
    simp [hFdef, he, qfam, blockIndexEquiv]
  have hFn : ∀ a j, F (a, Fin.natAdd p j) = qop I J a 1 (u j) := fun a j => by
    simp [hFdef, he, qfam, blockIndexEquiv]
  rw [orthonormal_iff_ite] at hF
  have hJq := fun j => J_qop hJ hIJ (I := I) (J := J) (u j)
  refine ⟨b, ?_, ?_⟩ <;> ext ⟨a', r'⟩ ⟨a, r⟩ <;>
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hb, hb]
  · induction r using Fin.addCases with
    | left j =>
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · rw [hFc, I_qop_zero, ← hFc, inner_neg_right, hF, (standardComplexStructure_col _ _).1]
      · rw [hFc, I_qop_one hI, ← hFc, hF, (standardComplexStructure_col _ _).2]
    | right j =>
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · rw [hFn, I_qop_zero, ← hFn, inner_neg_right, hF, (standardComplexStructure_col _ _).1]
      · rw [hFn, I_qop_one hI, ← hFn, hF, (standardComplexStructure_col _ _).2]
  · induction r using Fin.addCases with
    | left j =>
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · rw [hFc, (hJq j).1, ← hFn, inner_neg_right, hF, (quaternionicJ_col _ _).1]
      · rw [hFc, (hJq j).2.1, ← hFn, hF, (quaternionicJ_col _ _).2.1]
    | right j =>
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · rw [hFn, (hJq j).2.2.1, ← hFc, hF, (quaternionicJ_col _ _).2.2.1]
      · rw [hFn, (hJq j).2.2.2, ← hFc, inner_neg_right, hF, (quaternionicJ_col _ _).2.2.2]

/-- **[BDeSELS17, Lemma 3]**, matrix form: for orthogonal `I`, `J` on `ℝ^{4p}` (index type
`Fin 2 × Fin (p + p)`) with `I² = J² = −1` and `I J = −J I` there is an orthogonal `O` with
`O I Oᵀ = I_{4p}` and `O J Oᵀ = J_{4p}`; the rows of `O` are the orthonormal basis of
`exists_orthonormalBasis_quaternionicStructure`. -/
theorem exists_orthogonal_conj_quaternionicStructure
    {I J : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ}
    (hIo : I ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ)
    (hJo : J ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ)
    (hI : I * I = -1) (hJ : J * J = -1) (hIJ : I * J = -(J * I)) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ,
      O * I * Oᵀ = standardComplexStructure (p + p) ∧ O * J * Oᵀ = quaternionicJ p := by
  have hsq : ∀ {M : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ}, M * M = -1 →
      ∀ x : EuclideanSpace ℝ (Fin 2 × Fin (p + p)),
        Matrix.toEuclideanLin M (Matrix.toEuclideanLin M x) = -x := fun hM x => by
    ext i
    simp [Matrix.toLpLin_apply, mulVec_mulVec, hM, neg_mulVec]
  have hiso : ∀ {M : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ},
      M ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ →
      ∀ x y : EuclideanSpace ℝ (Fin 2 × Fin (p + p)),
        ⟪Matrix.toEuclideanLin M x, Matrix.toEuclideanLin M y⟫ = ⟪x, y⟫ := fun hM x y => by
    have hMM := (mem_orthogonalGroup_iff' _ _).mp hM
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hMM, vecMul_one]
  have hanti : ∀ x : EuclideanSpace ℝ (Fin 2 × Fin (p + p)),
      Matrix.toEuclideanLin I (Matrix.toEuclideanLin J x) =
        -Matrix.toEuclideanLin J (Matrix.toEuclideanLin I x) := fun x => by
    ext i
    simp [Matrix.toLpLin_apply, mulVec_mulVec, hIJ, neg_mulVec]
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2 × Fin (p + p))) = 4 * p := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  obtain ⟨b, hbI, hbJ⟩ := exists_orthonormalBasis_quaternionicStructure hE (hsq hI) (hsq hJ)
    hanti (hiso hIo) (hiso hJo)
  set O : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ :=
    Matrix.of fun z x => WithLp.ofLp (b z) x with hO
  have hent : ∀ (M : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ) (z z'),
      (O * M * Oᵀ) z z' = ⟪b z, Matrix.toEuclideanLin M (b z')⟫ := fun M z z' => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial,
      Matrix.mul_apply, transpose_apply, hO, Matrix.of_apply, mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hrepr : ∀ (f : EuclideanSpace ℝ (Fin 2 × Fin (p + p)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2 × Fin (p + p))) (z z'),
      LinearMap.toMatrix b.toBasis b.toBasis f z z' = ⟪b z, f (b z')⟫ := fun f z z' => by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  refine ⟨O, ?_, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff]
    ext z z'
    have h := hent 1 z z'
    rw [Matrix.mul_one] at h
    rw [h, Matrix.toLpLin_apply, one_mulVec, WithLp.toLp_ofLp, b.inner_eq_ite, Matrix.one_apply]
  · ext z z'
    rw [hent, ← hrepr, hbI]
  · ext z z'
    rw [hent, ← hrepr, hbJ]

/-! ### Proposition 8 -/

section Conj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem conj_mem_specialOrthogonalGroup {O A : Matrix ι ι ℝ} (hO : O * Oᵀ = 1)
    (hA : A ∈ specialOrthogonalGroup ι ℝ) : O * A * Oᵀ ∈ specialOrthogonalGroup ι ℝ := by
  have hO' : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
  have hc : ∀ X : Matrix ι ι ℝ, Oᵀ * (O * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hO', Matrix.one_mul]
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hA ⊢
  refine ⟨?_, ?_⟩
  · simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hc, ← Matrix.mul_assoc A, hA.1, Matrix.one_mul, hO]
  · have hdet := congrArg det hO
    rw [det_mul, det_transpose, det_one] at hdet
    rw [det_mul, det_mul, det_transpose, hA.2, mul_one, hdet]

private theorem conj_commute_iff {O M B : Matrix ι ι ℝ} (hO : O * Oᵀ = 1) (hO' : Oᵀ * O = 1) :
    Oᵀ * B * O * M = M * (Oᵀ * B * O) ↔ B * (O * M * Oᵀ) = O * M * Oᵀ * B := by
  have hc : ∀ X : Matrix ι ι ℝ, Oᵀ * (O * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hO', Matrix.one_mul]
  have hc' : ∀ X : Matrix ι ι ℝ, O * (Oᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hO, Matrix.one_mul]
  constructor
  · intro h
    have h' := congrArg (fun X => O * X * Oᵀ) h
    simp only [Matrix.mul_assoc, hc', hO, Matrix.mul_one] at h' ⊢
    exact h'
  · intro h
    have h' := congrArg (fun X => Oᵀ * X * O) h
    simp only [Matrix.mul_assoc, hc, hO', Matrix.mul_one] at h' ⊢
    exact h'

/-- Conjugation `A ↦ O A Oᵀ` by an orthogonal `O`, an automorphism of `SO(n)`. -/
private def conjEquiv (O : Matrix ι ι ℝ) (hO : O * Oᵀ = 1) (hO' : Oᵀ * O = 1) :
    specialOrthogonalGroup ι ℝ ≃* specialOrthogonalGroup ι ℝ where
  toFun A := ⟨O * A.1 * Oᵀ, conj_mem_specialOrthogonalGroup hO A.2⟩
  invFun B := ⟨Oᵀ * B.1 * O, by
    have := conj_mem_specialOrthogonalGroup (O := Oᵀ) (by rwa [transpose_transpose]) B.2
    rwa [transpose_transpose] at this⟩
  left_inv A := Subtype.ext <| by
    change Oᵀ * (O * A.1 * Oᵀ) * O = A.1
    simp only [Matrix.mul_assoc, hO', Matrix.mul_one]
    rw [← Matrix.mul_assoc, hO', Matrix.one_mul]
  right_inv B := Subtype.ext <| by
    change O * (Oᵀ * B.1 * O) * Oᵀ = B.1
    simp only [Matrix.mul_assoc, hO, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hO, Matrix.one_mul]
  map_mul' A B := Subtype.ext <| by
    change O * (A.1 * B.1) * Oᵀ = O * A.1 * Oᵀ * (O * B.1 * Oᵀ)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Oᵀ O, hO', Matrix.one_mul]

end Conj

/-- **[BDeSELS17, Proposition 8]**: for orthogonal anti-commuting complex structures `I`, `J` on
`ℝ^{4p}`, `SO_Q = {A ∈ SO(4p) : A I = I A, A J = J A}` is isomorphic to
`Sp(p) = unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])`. Conjugation by the `O` of Lemma 3
(`exists_orthogonal_conj_quaternionicStructure`) carries it onto `SO_Q(4p)` of [BDeSELS14,
Proposition 5], which is `Sp(p)` by `symplecticEquivSpecialOrthogonalQ`. -/
theorem nonempty_symplecticEquiv_specialOrthogonalJ_inf
    {I J : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ}
    (hIo : I ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ)
    (hJo : J ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ)
    (hI : I * I = -1) (hJ : J * J = -1) (hIJ : I * J = -(J * I)) :
    Nonempty (unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) ≃*
      ↥(specialOrthogonalJ I ⊓ specialOrthogonalJ J)) := by
  obtain ⟨O, hO, hOI, hOJ⟩ := exists_orthogonal_conj_quaternionicStructure hIo hJo hI hJ hIJ
  have hO1 := (mem_orthogonalGroup_iff _ _).mp hO
  have hO2 := (mem_orthogonalGroup_iff' _ _).mp hO
  set c := conjEquiv O hO1 hO2
  have hmap : (specialOrthogonalJ I ⊓ specialOrthogonalJ J).map
      (c : specialOrthogonalGroup _ ℝ →* specialOrthogonalGroup _ ℝ) = specialOrthogonalQ p := by
    ext B
    rw [show B ∈ (specialOrthogonalJ I ⊓ specialOrthogonalJ J).map
        (c : specialOrthogonalGroup _ ℝ →* specialOrthogonalGroup _ ℝ) ↔
          c.symm B ∈ specialOrthogonalJ I ⊓ specialOrthogonalJ J from Subgroup.mem_map_equiv,
      Subgroup.mem_inf, mem_specialOrthogonalJ, mem_specialOrthogonalJ,
      mem_specialOrthogonalQ]
    change Oᵀ * B.1 * O * I = I * (Oᵀ * B.1 * O) ∧ Oᵀ * B.1 * O * J = J * (Oᵀ * B.1 * O) ↔ _
    rw [conj_commute_iff hO1 hO2, conj_commute_iff hO1 hO2, hOI, hOJ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      rw [quaternionicK, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
  exact ⟨(symplecticEquivSpecialOrthogonalQ p).trans
    ((c.subgroupMap _).trans (MulEquiv.subgroupCongr hmap)).symm⟩
