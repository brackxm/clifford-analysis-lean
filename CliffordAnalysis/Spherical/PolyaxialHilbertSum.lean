/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Spherical.PolyaxialCompleteness

/-!
# `L₂(S^{m_1−1} × ⋯ × S^{m_N−1}; Cl_{0,m})` is the Hilbert sum of the `M_{(k)}`

[DSS92, II.2.1, p. 229] splits `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_n}`, `m_j ≥ 1`, `∑_j m_j = m`, into
the consecutive blocks of coordinates `M_j = {m_1 + ⋯ + m_{j−1} + 1, …, m_1 + ⋯ + m_j}`, takes
the product of spheres `S = ∏_j S^{m_j−1}` with `dΣ(ω) = ∏_j dΣ(ω_j)` and, on p. 230, the inner
product `(f, g) = ∫_S f̄(ω) g(ω) dΣ(ω)` of `L₂(S; V)`. [DSS92, II.2.2, Theorem 2.2.1, printed
"Theorem 1.2.1", pp. 232–234] states that every `f ∈ L₂(S; V)` is `f = ∑_{(k)} Π_{(k)} f`,
with `Π_{(k)} = ∑_σ P^σ_{(k)}` ((2.3), p. 232) the orthogonal projection onto
`M_{(k)} = ∑_σ ⊕ M^σ_{(k)}`, `M^σ_{(k)} = {ω^σ P(ω) : P ∈ M⁰_{(k)}}` (p. 231; Remarks 2.2.2 (1),
printed "Remarks 1.2.2", pp. 234–235). The proof there writes out `n = 2` and leaves the general
case to an induction on `n` "completely similar" to it (p. 234). This file proves the theorem
for any number `N` of blocks, with `V = Cl_{0,m}`; `Spherical/PolyaxialCompleteness.lean` is the
case of two blocks.

## Main results

* `polyDim`, `polyBlock`, `polyFlattenEquiv` — `ℝ^m`, `m = m_1 + ⋯ + m_N` (`polyDim_eq_sum`),
  its blocks `M_j` (pairwise disjoint, nonempty, covering: `polyBlock_disjoint`,
  `polyBlock_nonempty`, `biUnion_polyBlock`) and the identification
  `ℝ^{m_1} × ⋯ × ℝ^{m_N} ≃ ℝ^m`, which carries `∏_j dx_j` to `dx`
  (`measurePreserving_polyFlattenEquiv`) and the scaling of one block `x_j ↦ t x_j` to
  `blockScale` of `M_j` (`blockScale_polyFlattenEquiv`).
* `integral_prod_gaussian_smul_of_homogeneous` — **the Gaussian integral of a function
  homogeneous of degree `d_j` in each block** `x_j` is `∏_j c(m_j + d_j)` times its integral
  over `S = ∏_j S^{m_j−1}` (`polySphereMeasure`), `c(m) = 2^{m/2−1} Γ(m/2)`: Fubini and the
  polar formula, by induction on the number of blocks.
* `hermiteInner_eq_smul_polySphereInner` — hence the Gaussian pairing of polynomials homogeneous
  in each block is a positive multiple of the pairing `polySphereInner` on `S`, and
  `polySphereInner_blockPositionMonomial_eq_zero` — **`M^σ_{(k)} ⊥ M^τ_{(l)}` on `S`** unless
  `σ = τ` and `(k) = (l)`, from `hermiteInner_blockPositionMonomial_eq_zero`.
* `denseRange_polySphereRestrictAlgHom`, `denseRange_polySphereRestrictCoord`,
  `denseRange_polySphereRestrictL2` — **Stone–Weierstrass on `S`**: restrictions of polynomials
  are dense in `C(S, ℝ)`, `C(S, Cl_{0,m})` and `L₂(S; Cl_{0,m})` (`PolySphereL2`).
* `polySphereRestrict_polyaxialFischerPiece` — on `S`, where `r_j = 1`, the piece `r^{2i} x^σ P`
  of the block Fischer decomposition `polyaxialFischer_isInternal` restricts to `ω^σ P(ω)`, so
  every polynomial restricts into `∑_{σ,(k)} M^σ_{(k)}`
  (`range_polySphereRestrictL2_le_iSup_polySpherePieceL2`).
* `polySpherePieceL2_isHilbertSum` — **`L₂(S; V) = ⨁̂_{σ,(k)} M^σ_{(k)}`**, `σ ∈ {0, 1}ᴺ`,
  `(k) ∈ ℕᴺ`, the `M^σ_{(k)}` (`polySpherePieceL2`) finite-dimensional and mutually orthogonal.
* `polySphereMonogenicL2_isHilbertSum` — **`L₂(S; V) = ⨁̂_{(k)} M_{(k)}`** ([DSS92, II.2.2,
  Theorem 2.2.1]); with `Π_{(k)}` the orthogonal projection onto `M_{(k)}`
  (`polySphereMonogenicL2`), `f = ∑_{(k)} Π_{(k)} f` in `L₂(S; V)`
  (`hasSum_polySphereMonogenicProjection`), uniquely
  (`polySphereMonogenicProjection_eq_of_hasSum`), with Parseval
  (`hasSum_norm_sq_polySphereMonogenicProjection`), and `f = ∑_{σ,(k)} P^σ_{(k)} f`
  (`hasSum_polySpherePieceProjection`).

## Conventions and deviations

`V` is `Cl_{0,m}` itself, real, as in `Spherical/PolyaxialCompleteness.lean`; `L₂(S; V)` is the
real Hilbert space of `∫_S [f̄ g]₀ dΣ`, on the Euclidean coordinates of `Cl_{0,m}`. `ℝ^m` is
`EuclideanPoint (polyDim m)` with `polyDim m` defined by recursion on `N`
(`polyDim m = m_1 + polyDim (m_2, …, m_N)`), and the blocks are the source's consecutive
`M_j`. `M^σ_{(k)}` is the space of restrictions of `x^σ P`, `P ∈ M⁺_{(k)}`
(`blockMonogenicSubmodule`). Any `N` is allowed, where the source has `n ≥ 2` and refers the
case `n = 1` to its Theorem 1.3.4 (p. 233); `N = 0` is the trivial case of a point. The proof is
not the source's, which applies the one-sphere decomposition and the kernels `C⁺_{m_j,k_j}` one
block at a time (pp. 232–234): density comes from Stone–Weierstrass on `S` and the algebraic
block Fischer decomposition `polyaxialFischer_isInternal`, orthogonality from the Gaussian
pairing (`Spherical/PolyaxialOrthogonality.lean`, for any number of blocks) and the `N`-block
bridge `hermiteInner_eq_smul_polySphereInner`; the induction on `N` is in that bridge, through
`Fin.cons` and `Fin.append`. The two-block statements of `Spherical/PolyaxialCompleteness.lean`
are not rederived from these: `polyDim ![a, b]` unfolds to `a + (b + 0)`, not `a + b`, and the
identification of the two settings is not formalized.

## What is not here

The integral representation of `P^σ_{(k)}` through the kernels `C⁺_{m_j,k_j}` ((2.2), p. 232),
`Π_{(k)} = Π(k_n) ⋯ Π(k_1)` (Remarks 2.2.2 (2), p. 235), and the Lemma of 2.3.1
(`L₂(Ω; V) = ∑ Π_{(k)}` on a `Spin(m_1) × ⋯ × Spin(m_n)`-invariant domain, p. 235).

See the reference key in `references.md`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CliffordAnalysis

/-! ## The splitting `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}` -/

/-- The dimension `m = m_1 + ⋯ + m_N` of `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`
([DSS92, II.2.1, p. 229]), by recursion on the number of blocks. -/
def polyDim : {N : ℕ} → (Fin N → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, m => m 0 + polyDim (fun j => m j.succ)

/-- `m = m_1 + (m_2 + ⋯ + m_N)`, unfolding the definition. -/
theorem polyDim_succ {N : ℕ} (m : Fin (N + 1) → ℕ) :
    polyDim m = m 0 + polyDim (fun j => m j.succ) :=
  rfl

/-- `polyDim m = ∑_j m_j`. -/
theorem polyDim_eq_sum : ∀ {N : ℕ} (m : Fin N → ℕ), polyDim m = ∑ j, m j
  | 0, _ => rfl
  | _ + 1, m => by rw [polyDim_succ, polyDim_eq_sum, Fin.sum_univ_succ]

/-- The coordinate of `ℝ^m` carrying the `r`-th coordinate of the block `j`: the block `M_j` is
`{m_1 + ⋯ + m_{j−1} + 1, …, m_1 + ⋯ + m_j}` ([DSS92, II.2.1, p. 229]). -/
def polyIndex : {N : ℕ} → (m : Fin N → ℕ) → (j : Fin N) → Fin (m j) → Fin (polyDim m)
  | 0, _, j => j.elim0
  | _ + 1, m, j => Fin.cases (motive := fun j => Fin (m j) → Fin (polyDim m))
      (fun r => Fin.castAdd (polyDim (fun j => m j.succ)) r)
      (fun j r => Fin.natAdd (m 0) (polyIndex (fun j => m j.succ) j r)) j

/-- The first block is `{1, …, m_1}`. -/
theorem polyIndex_zero {N : ℕ} (m : Fin (N + 1) → ℕ) (r : Fin (m 0)) :
    polyIndex m 0 r = Fin.castAdd (polyDim (fun j => m j.succ)) r :=
  rfl

/-- The later blocks are shifted by `m_1`. -/
theorem polyIndex_succ {N : ℕ} (m : Fin (N + 1) → ℕ) (j : Fin N) (r : Fin (m j.succ)) :
    polyIndex m j.succ r = Fin.natAdd (m 0) (polyIndex (fun j => m j.succ) j r) :=
  rfl

/-- Every coordinate of `ℝ^m` lies in some block. -/
theorem exists_polyIndex_eq : ∀ {N : ℕ} (m : Fin N → ℕ) (i : Fin (polyDim m)),
    ∃ j r, polyIndex m j r = i
  | 0, _, i => i.elim0
  | _ + 1, m, i => by
      refine Fin.addCases (fun r => ⟨0, r, rfl⟩) (fun i => ?_) i
      obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq (fun j => m j.succ) i
      exact ⟨j.succ, r, rfl⟩

/-- Coordinates of different blocks are different. -/
theorem polyIndex_block_eq : ∀ {N : ℕ} (m : Fin N → ℕ) {j j' : Fin N} {r : Fin (m j)}
    {r' : Fin (m j')}, polyIndex m j r = polyIndex m j' r' → j = j'
  | 0, _, j, _, _, _, _ => j.elim0
  | _ + 1, m, j, j', r, r', h => by
      induction j using Fin.cases <;> induction j' using Fin.cases
      · rfl
      case succ.succ j j' =>
        rw [polyIndex_succ, polyIndex_succ] at h
        exact congrArg Fin.succ (polyIndex_block_eq (fun j => m j.succ) ((Fin.natAdd_inj _).1 h))
      all_goals
        have h' := congrArg Fin.val h
        simp only [polyIndex_zero, polyIndex_succ, Fin.val_castAdd, Fin.val_natAdd] at h'
        omega

/-- Within a block, `polyIndex` is injective. -/
theorem polyIndex_injective : ∀ {N : ℕ} (m : Fin N → ℕ) (j : Fin N),
    Function.Injective (polyIndex m j)
  | 0, _, j => j.elim0
  | _ + 1, m, j => by
      induction j using Fin.cases with
      | zero => exact fun r r' h => Fin.castAdd_inj.1 h
      | succ j =>
          exact fun r r' h => polyIndex_injective (fun j => m j.succ) j ((Fin.natAdd_inj _).1 h)

/-- **The block `M_j`** of coordinates of `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`
([DSS92, II.2.1, p. 229]). -/
def polyBlock {N : ℕ} (m : Fin N → ℕ) (j : Fin N) : Finset (Fin (polyDim m)) :=
  Finset.univ.map ⟨polyIndex m j, polyIndex_injective m j⟩

/-- Membership in `M_j`. -/
theorem mem_polyBlock {N : ℕ} {m : Fin N → ℕ} {j : Fin N} {i : Fin (polyDim m)} :
    i ∈ polyBlock m j ↔ ∃ r, polyIndex m j r = i := by
  simp [polyBlock]

/-- The `r`-th coordinate of block `j` lies in `M_{j'}` iff `j = j'`. -/
theorem polyIndex_mem_polyBlock {N : ℕ} {m : Fin N → ℕ} {j j' : Fin N} (r : Fin (m j)) :
    polyIndex m j r ∈ polyBlock m j' ↔ j = j' := by
  rw [mem_polyBlock]
  exact ⟨fun ⟨_, h⟩ => (polyIndex_block_eq m h).symm, by rintro rfl; exact ⟨r, rfl⟩⟩

/-- The blocks are pairwise disjoint. -/
theorem polyBlock_disjoint {N : ℕ} (m : Fin N → ℕ) (j j' : Fin N) (h : j ≠ j') :
    Disjoint (polyBlock m j) (polyBlock m j') := by
  refine Finset.disjoint_left.2 fun i hi hi' => ?_
  obtain ⟨r, rfl⟩ := mem_polyBlock.1 hi
  exact h ((polyIndex_mem_polyBlock r).1 hi')

/-- The block `M_j` is nonempty when `m_j ≥ 1`. -/
theorem polyBlock_nonempty {N : ℕ} {m : Fin N → ℕ} (hm : ∀ j, 0 < m j) (j : Fin N) :
    (polyBlock m j).Nonempty :=
  ⟨_, mem_polyBlock.2 ⟨⟨0, hm j⟩, rfl⟩⟩

/-- The blocks cover the coordinates of `ℝ^m`. -/
theorem biUnion_polyBlock {N : ℕ} (m : Fin N → ℕ) :
    Finset.univ.biUnion (polyBlock m) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
  exact ⟨j, mem_polyBlock.2 ⟨r, rfl⟩⟩

/-! ## Flattening `ℝ^{m_1} × ⋯ × ℝ^{m_N}` to `ℝ^m` -/

/-- `Fin.cons` as a measurable equivalence `α 0 × ∏_j α (j + 1) ≃ ∏_j α j`. -/
def finConsMeasurableEquiv {N : ℕ} (α : Fin (N + 1) → Type*) [∀ i, MeasurableSpace (α i)] :
    α 0 × (∀ j : Fin N, α j.succ) ≃ᵐ ∀ j, α j where
  toEquiv := Fin.consEquiv α
  measurable_toFun := by
    refine Measurable.of_eval fun i => ?_
    induction i using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j : Fin N => measurable_pi_apply j.succ)

/-- `finConsMeasurableEquiv` is `Fin.cons`; true by `rfl`. -/
@[simp]
theorem finConsMeasurableEquiv_apply {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (p : α 0 × (∀ j : Fin N, α j.succ)) :
    finConsMeasurableEquiv α p = Fin.cons p.1 p.2 :=
  rfl

/-- **`Fin.cons` carries `μ_0 ⊗ ∏_j μ_{j+1}` to `∏_j μ_j`.** -/
theorem measurePreserving_finConsMeasurableEquiv {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (finConsMeasurableEquiv α)
      ((μ 0).prod (Measure.pi fun j : Fin N => μ j.succ)) (Measure.pi μ) := by
  refine ⟨(finConsMeasurableEquiv α).measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [(finConsMeasurableEquiv α).map_apply, Fin.prod_univ_succ,
    ← Measure.pi_pi (fun j : Fin N => μ j.succ), ← Measure.prod_prod]
  congr 1
  ext ⟨x, f⟩
  simp [Fin.forall_fin_succ]

/-- **The flattening** `ℝ^{m_1} × ⋯ × ℝ^{m_N} ≃ ℝ^m`, `(x_1, …, x_N) ↦ x`
([DSS92, II.2.1, p. 229]), by recursion on the number of blocks through `Fin.append`. -/
def polyFlattenEquiv : {N : ℕ} → (m : Fin N → ℕ) →
    ((j : Fin N) → EuclideanPoint (m j)) ≃ᵐ EuclideanPoint (polyDim m)
  | 0, _ => MeasurableEquiv.ofUniqueOfUnique _ (Fin 0 → ℝ)
  | _ + 1, m => (finConsMeasurableEquiv fun j => EuclideanPoint (m j)).symm.trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
        (polyFlattenEquiv (fun j => m j.succ))).trans
        (appendMeasurableEquiv (m 0) (polyDim (fun j => m j.succ))))

/-- `(x_1, …, x_N) ↦ (x_1, (x_2, …, x_N))` followed by `Fin.append`. -/
theorem polyFlattenEquiv_succ_apply {N : ℕ} (m : Fin (N + 1) → ℕ)
    (x : (j : Fin (N + 1)) → EuclideanPoint (m j)) :
    polyFlattenEquiv m x =
      Fin.append (x 0) (polyFlattenEquiv (fun j => m j.succ) (Fin.tail x)) := by
  change appendMeasurableEquiv _ _ (x 0, polyFlattenEquiv (fun j => m j.succ) (Fin.tail x)) = _
  rw [appendMeasurableEquiv_apply]

/-- The flattening puts the `r`-th coordinate of `x_j` at `polyIndex m j r`. -/
theorem polyFlattenEquiv_polyIndex : ∀ {N : ℕ} (m : Fin N → ℕ)
    (x : (j : Fin N) → EuclideanPoint (m j)) (j : Fin N) (r : Fin (m j)),
    polyFlattenEquiv m x (polyIndex m j r) = x j r
  | 0, _, _, j, _ => j.elim0
  | _ + 1, m, x, j, r => by
      rw [polyFlattenEquiv_succ_apply]
      induction j using Fin.cases with
      | zero => rw [polyIndex_zero, Fin.append_left]
      | succ j =>
          rw [polyIndex_succ, Fin.append_right, polyFlattenEquiv_polyIndex]
          rfl

/-- **Lebesgue measure on `ℝ^m` is the product of those on the `ℝ^{m_j}`**:
`dx = ∏_j dx_j` ([DSS92, II.2.1, p. 229]). -/
theorem measurePreserving_polyFlattenEquiv : ∀ {N : ℕ} (m : Fin N → ℕ),
    MeasurePreserving (polyFlattenEquiv m)
  | 0, m => by
      change MeasurePreserving (MeasurableEquiv.ofUniqueOfUnique
        ((j : Fin 0) → EuclideanPoint (m j)) (Fin 0 → ℝ)) (Measure.pi fun _ => volume)
          (Measure.pi fun _ => volume)
      refine ⟨MeasurableEquiv.measurable _, ?_⟩
      ext s hs
      rw [Measure.map_apply (MeasurableEquiv.measurable _) hs]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [hne.eq_univ, Set.preimage_univ, Measure.pi_univ, Measure.pi_univ]
        simp
  | _ + 1, m =>
      (measurePreserving_appendMeasurableEquiv (a := m 0) (b := polyDim (fun j => m j.succ))).comp
        (((MeasurePreserving.id (volume : Measure (EuclideanPoint (m 0)))).prod
          (measurePreserving_polyFlattenEquiv (fun j => m j.succ))).comp
          (measurePreserving_finConsMeasurableEquiv
            fun j => (volume : Measure (EuclideanPoint (m j)))).symm)

/-- The flattening is continuous. -/
theorem continuous_polyFlattenEquiv {N : ℕ} (m : Fin N → ℕ) :
    Continuous (polyFlattenEquiv m) := by
  refine continuous_pi fun i => ?_
  obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
  simp only [polyFlattenEquiv_polyIndex]
  exact (continuous_apply r).comp (continuous_apply j)

/-- The Gaussian on `ℝ^m` is the product of those on the blocks. -/
theorem gaussian_polyFlattenEquiv : ∀ {N : ℕ} (m : Fin N → ℕ)
    (x : (j : Fin N) → EuclideanPoint (m j)),
    gaussian (polyFlattenEquiv m x) = ∏ j, gaussian (x j)
  | 0, m, _ => by
      have : IsEmpty (Fin (polyDim m)) := (inferInstance : IsEmpty (Fin 0))
      simp [gaussian_eq_prod]
  | _ + 1, m, x => by
      rw [polyFlattenEquiv_succ_apply]
      change gaussian (Fin.append (x 0) (polyFlattenEquiv (fun j => m j.succ) (Fin.tail x)) :
        EuclideanPoint (m 0 + polyDim fun j => m j.succ)) = _
      rw [gaussian_append, gaussian_polyFlattenEquiv, Fin.prod_univ_succ]
      rfl

/-- **Scaling one block**: `x ↦ (x_1, …, t x_j, …, x_N)` is `blockScale` of the block `M_j`. -/
theorem blockScale_polyFlattenEquiv {N : ℕ} (m : Fin N → ℕ)
    (x : (j : Fin N) → EuclideanPoint (m j)) (j : Fin N) (t : ℝ) :
    blockScale (polyBlock m j) t (polyFlattenEquiv m x) =
      polyFlattenEquiv m (Function.update x j (t • x j)) := by
  funext i
  obtain ⟨j', r, rfl⟩ := exists_polyIndex_eq m i
  simp only [blockScale, polyFlattenEquiv_polyIndex, polyIndex_mem_polyBlock]
  rcases eq_or_ne j' j with rfl | h <;> simp [*]

/-! ## The product of spheres `S = S^{m_1−1} × ⋯ × S^{m_N−1}` -/

/-- **The product of spheres** `S = ∏_j S^{m_j−1}` ([DSS92, II.2.1, p. 229]). -/
abbrev PolySphere {N : ℕ} (m : Fin N → ℕ) := (j : Fin N) → unitSphere (m j)

/-- The surface measure `dΣ(ω) = ∏_j dΣ(ω_j)` of `S` ([DSS92, II.2.1, p. 229]). -/
def polySphereMeasure {N : ℕ} (m : Fin N → ℕ) : Measure (PolySphere m) :=
  Measure.pi fun j => sphereMeasure (m j)

instance {N : ℕ} (m : Fin N → ℕ) : IsFiniteMeasure (polySphereMeasure m) := by
  unfold polySphereMeasure; infer_instance

/-- The point `ω = (ω_1, …, ω_N)` of `S ⊂ ℝ^m`. -/
def polySpherePoint {N : ℕ} (m : Fin N → ℕ) (p : PolySphere m) : EuclideanPoint (polyDim m) :=
  polyFlattenEquiv m fun j => euclideanSpaceEquiv (m j) (p j)

/-- `ω ↦ ω ∈ ℝ^m` is continuous on `S`. -/
theorem continuous_polySpherePoint {N : ℕ} (m : Fin N → ℕ) :
    Continuous (polySpherePoint m) :=
  (continuous_polyFlattenEquiv m).comp (continuous_pi fun j =>
    (euclideanSpaceEquiv (m j)).continuous.comp (continuous_subtype_val.comp (continuous_apply j)))

/-- The point `ω` determines `(ω_1, …, ω_N)`. -/
theorem polySpherePoint_injective {N : ℕ} (m : Fin N → ℕ) :
    Function.Injective (polySpherePoint m) := by
  intro p q h
  have h' := (polyFlattenEquiv m).injective h
  funext j
  exact Subtype.ext ((euclideanSpaceEquiv (m j)).injective (congrFun h' j))

/-! ## Gaussian integrals of functions homogeneous in each block -/

/-- `(x_0, y) ↦ (x_0, y_1, …, y_N)` is continuous. -/
theorem continuous_finCons_prod {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, TopologicalSpace (α i)] :
    Continuous fun p : α 0 × (∀ j : Fin N, α j.succ) => (Fin.cons p.1 p.2 : ∀ j, α j) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero => exact continuous_fst
  | succ j => exact (continuous_apply j).comp continuous_snd

/-- `y ↦ (x_0, y_1, …, y_N)` is continuous. -/
theorem continuous_finCons_right {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, TopologicalSpace (α i)] (x : α 0) :
    Continuous fun y : ∀ j : Fin N, α j.succ => (Fin.cons x y : ∀ j, α j) :=
  continuous_finCons_prod.comp (continuous_const.prodMk continuous_id)

/-- **The Gaussian integral of a function homogeneous in each block is an integral over `S`**:
for `F` continuous on `ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, with
`F(x_1, …, r x_j, …, x_N) = r^{d_j} F(x)` for `r > 0`, and `γ F` integrable,

`∫ ∏_j e^{−|x_j|²/2} F(x) dx = ∏_j c(m_j + d_j) · ∫_S F(ω) dΣ(ω)`,

`c(m) = 2^{m/2−1} Γ(m/2)` (`gaussianRadialFactor`): Fubini and the polar formula
`integral_gaussian_smul_homogeneous`, one block at a time. -/
theorem integral_prod_gaussian_smul_of_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (m : Fin N → ℕ) (hm : ∀ j, 0 < m j)
    (d : Fin N → ℕ) (F : ((j : Fin N) → EuclideanPoint (m j)) → E) (hF : Continuous F)
    (hhom : ∀ x j (r : ℝ), 0 < r → F (Function.update x j (r • x j)) = r ^ d j • F x)
    (hint : Integrable fun x => (∏ j, gaussian (x j)) • F x) :
    ∫ x, (∏ j, gaussian (x j)) • F x =
      (∏ j, gaussianRadialFactor (m j + d j)) •
        ∫ p, F (fun j => euclideanSpaceEquiv (m j) (p j)) ∂polySphereMeasure m := by
  induction N with
  | zero =>
      change ∫ x, (∏ j, gaussian (x j)) • F x ∂(Measure.pi fun _ => volume) = _
      rw [polySphereMeasure, Measure.pi_of_empty, Measure.pi_of_empty, integral_dirac,
        integral_dirac]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
      congr 1
      exact Subsingleton.elim _ _
  | succ N ih =>
      set e := finConsMeasurableEquiv fun j => EuclideanPoint (m j)
      set μ' : Measure ((j : Fin N) → EuclideanPoint (m j.succ)) :=
        Measure.pi fun j => volume with hμ'
      have hmp : MeasurePreserving e ((volume : Measure (EuclideanPoint (m 0))).prod μ')
          (volume : Measure ((j : Fin (N + 1)) → EuclideanPoint (m j))) :=
        measurePreserving_finConsMeasurableEquiv fun j => volume
      set g : ((j : Fin (N + 1)) → EuclideanPoint (m j)) → E :=
        fun x => (∏ j, gaussian (x j)) • F x with hg
      have hge : ∀ x0 y, g (e (x0, y)) =
          (∏ j, gaussian (y j)) • (gaussian x0 • F (Fin.cons x0 y)) := by
        intro x0 y
        simp only [hg, e, finConsMeasurableEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ, mul_smul]
        exact smul_comm _ _ _
      have hint' : Integrable (fun p => g (e p))
          ((volume : Measure (EuclideanPoint (m 0))).prod μ') :=
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
      set G : EuclideanPoint (m 0) → E := fun x0 => ∫ p, F (Fin.cons x0 fun j =>
        euclideanSpaceEquiv (m j.succ) (p j)) ∂polySphereMeasure (fun j => m j.succ) with hG
      have hinner : ∀ᵐ x0 ∂(volume : Measure (EuclideanPoint (m 0))),
          ∫ y, g (e (x0, y)) ∂μ' =
            (∏ j : Fin N, gaussianRadialFactor (m j.succ + d j.succ)) • gaussian x0 • G x0 := by
        filter_upwards [hint'.prod_right_ae] with x0 hx0
        simp only [hge] at hx0 ⊢
        have h := ih (fun j => m j.succ) (fun j => hm j.succ) (fun j => d j.succ)
          (fun y => gaussian x0 • F (Fin.cons x0 y))
          (continuous_const.smul
            (hF.comp (continuous_finCons_right (α := fun j => EuclideanPoint (m j)) x0)))
          (fun y j r hr => by
            rw [smul_comm (r ^ d j.succ), ← hhom _ _ r hr, Fin.cons_succ, Fin.cons_update]) hx0
        refine h.trans ?_
        rw [hG, integral_smul]
      have hGhom : ∀ (p : unitSphere (m 0)) (r : ℝ), 0 < r →
          G (r • euclideanSpaceEquiv (m 0) p) = r ^ d 0 • G (euclideanSpaceEquiv (m 0) p) := by
        intro p r hr
        rw [hG, ← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        dsimp only
        rw [← hhom _ _ r hr, Fin.update_cons_zero, Fin.cons_zero]
      have hc₀ : (2 : ℝ) ^ ((((m 0 : ℕ) : ℝ) + ((d 0 : ℕ) : ℝ)) / 2 - 1) *
          Real.Gamma ((((m 0 : ℕ) : ℝ) + ((d 0 : ℕ) : ℝ)) / 2) =
            gaussianRadialFactor (m 0 + d 0) := by
        rw [gaussianRadialFactor]
        push_cast
        ring_nf
      have hpolar := integral_gaussian_smul_homogeneous (hm 0) G (d 0) hGhom
      rw [hc₀] at hpolar
      -- Fubini on the product of spheres
      set eS := finConsMeasurableEquiv fun j => unitSphere (m j)
      have hmpS : MeasurePreserving eS ((sphereMeasure (m 0)).prod
          (polySphereMeasure (fun j => m j.succ))) (polySphereMeasure m) :=
        measurePreserving_finConsMeasurableEquiv fun j => sphereMeasure (m j)
      set H : PolySphere m → E := fun p => F fun j => euclideanSpaceEquiv (m j) (p j) with hH
      have hHc : Continuous H := hF.comp (continuous_pi fun j =>
        (euclideanSpaceEquiv (m j)).continuous.comp
          (continuous_subtype_val.comp (continuous_apply j)))
      have hHint : Integrable (fun q => H (eS q))
          ((sphereMeasure (m 0)).prod (polySphereMeasure (fun j => m j.succ))) :=
        (hHc.comp continuous_finCons_prod).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hS : ∫ p, H p ∂polySphereMeasure m =
          ∫ p0, G (euclideanSpaceEquiv (m 0) p0) ∂sphereMeasure (m 0) := by
        rw [← hmpS.integral_comp' H, integral_prod _ hHint]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p0 => ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        simp only [hH, eS, finConsMeasurableEquiv_apply]
        congr 1
        funext j
        induction j using Fin.cases <;> rfl
      calc ∫ x, (∏ j, gaussian (x j)) • F x
          = ∫ p, g (e p) ∂((volume : Measure (EuclideanPoint (m 0))).prod μ') :=
            (hmp.integral_comp' g).symm
        _ = ∫ x0, ∫ y, g (e (x0, y)) ∂μ' := integral_prod _ hint'
        _ = ∫ x0, (∏ j : Fin N, gaussianRadialFactor (m j.succ + d j.succ)) •
              gaussian x0 • G x0 := integral_congr_ae hinner
        _ = _ := by
            rw [integral_smul, hpolar, ← hS, smul_smul, Fin.prod_univ_succ, mul_comm]

/-! ## Restrictions of polynomials to `S` and the bridge from the Gaussian pairing -/

section Polynomials

variable {N : ℕ} {m : Fin N → ℕ}

/-- The restriction `P(ω)` to `S = ∏_j S^{m_j−1}` of a Clifford polynomial on `ℝ^m`. -/
def polySphereRestrict (P : CliffordPolynomial (polyDim m)) :
    PolySphere m → EuclideanCliffordAlgebra (polyDim m) :=
  fun p => cliffordPolynomialRealize (polyDim m) P (polySpherePoint m p)

/-- **The Clifford-valued inner product of `L₂(S; V)`**, `(f, g) = ∫_S f̄(ω) g(ω) dΣ(ω)`
([DSS92, II.2.1, p. 230]), integrated coordinatewise as `biSphereInner`. -/
def polySphereInner (f g : PolySphere m → EuclideanCliffordAlgebra (polyDim m)) :
    EuclideanCliffordAlgebra (polyDim m) :=
  (euclideanCliffordCoordinateEquiv (polyDim m)).symm
    (∫ p, euclideanCliffordCoordinateEquiv (polyDim m) (cliffordConj (f p) * g p)
      ∂polySphereMeasure m)

/-- The coordinates of `x ↦ P̄(x) Q(x)` are continuous. -/
theorem continuous_coordinates_conj_mul_realize {n : ℕ} (P Q : CliffordPolynomial n) :
    Continuous fun x => euclideanCliffordCoordinateEquiv n
      (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x) := by
  have hmul : Continuous (cliffordCoordinateMul (n := n)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hP := (cliffordPolynomialRealize_smooth P).continuous
  have hQ := (cliffordPolynomialRealize_smooth Q).continuous
  have hconj : Continuous fun x => euclideanCliffordCoordinateEquiv n
      (cliffordConj (cliffordPolynomialRealize n P x)) := by
    refine ((cliffordConjCoordinates n).continuous.comp hP).congr fun x => ?_
    simp [cliffordConjCoordinates_apply]
  refine ((hmul.comp hconj).clm_apply hQ).congr fun x => ?_
  simp

/-- **The Gaussian inner product on `ℝ^m` is a pairing on `S = ∏_j S^{m_j−1}`.**  For `P`, `Q`
homogeneous of degrees `k_j`, `l_j` in the block `x_j` (`E_j P = k_j P`, `E_j Q = l_j Q`) and
`m_j ≥ 1`,

`∫_{ℝ^m} P̄ Q e^{−|x|²/2} dx = ∏_j c(m_j + k_j + l_j) · ∫_S P̄(ω) Q(ω) dΣ(ω)`,

`c(m) = 2^{m/2−1} Γ(m/2)` (`gaussianRadialFactor`); for two blocks this is
`hermiteInner_eq_smul_biSphereInner`. -/
theorem hermiteInner_eq_smul_polySphereInner (hm : ∀ j, 0 < m j)
    {P Q : CliffordPolynomial (polyDim m)} {k l : Fin N → ℕ}
    (hP : ∀ j, blockEuler (polyBlock m j) P = (k j : ℝ) • P)
    (hQ : ∀ j, blockEuler (polyBlock m j) Q = (l j : ℝ) • Q) :
    hermiteInner P Q = (∏ j, gaussianRadialFactor (m j + (k j + l j))) •
      polySphereInner (polySphereRestrict P) (polySphereRestrict Q) := by
  set H : EuclideanPoint (polyDim m) → EuclideanCliffordCoordinates (polyDim m) := fun x =>
    euclideanCliffordCoordinateEquiv (polyDim m)
      (cliffordConj (cliffordPolynomialRealize (polyDim m) P x) *
        cliffordPolynomialRealize (polyDim m) Q x) with hH
  have hterm : ∀ x, gaussianTerm 1 P 1 Q x = gaussian x • H x := by
    intro x
    simp [gaussianTerm, hH, map_smul]
  have hmp := measurePreserving_polyFlattenEquiv m
  have hint : Integrable fun x : (j : Fin N) → EuclideanPoint (m j) =>
      (∏ j, gaussian (x j)) • H (polyFlattenEquiv m x) := by
    have h := (hmp.integrable_comp_emb (polyFlattenEquiv m).measurableEmbedding).mpr
      (integrable_gaussianTerm 1 P 1 Q)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, hterm, gaussian_polyFlattenEquiv]
  have hhom : ∀ (x : (j : Fin N) → EuclideanPoint (m j)) j (r : ℝ), 0 < r →
      H (polyFlattenEquiv m (Function.update x j (r • x j))) =
        r ^ (k j + l j) • H (polyFlattenEquiv m x) := by
    intro x j r _
    simp only [hH, ← blockScale_polyFlattenEquiv,
      cliffordPolynomialRealize_blockScale_of_blockEuler _ (hP j),
      cliffordPolynomialRealize_blockScale_of_blockEuler _ (hQ j), map_smul, smul_mul_smul_comm,
      pow_add]
  have h := integral_prod_gaussian_smul_of_homogeneous m hm (fun j => k j + l j)
    (fun x => H (polyFlattenEquiv m x))
    ((continuous_coordinates_conj_mul_realize P Q).comp (continuous_polyFlattenEquiv m))
    hhom hint
  have h1 : ∫ x, gaussianTerm 1 P 1 Q x =
      ∫ x, (∏ j, gaussian (x j)) • H (polyFlattenEquiv m x) := by
    rw [← hmp.integral_comp' (gaussianTerm 1 P 1 Q)]
    simp only [hterm, gaussian_polyFlattenEquiv]
  rw [hermiteInner_eq, h1, h, map_smul]
  rfl

/-- **The spaces `M^σ_{(k)}` are mutually orthogonal in `L₂(S; V)`** ([DSS92, II.2.2,
Remarks 2.2.2 (1), p. 234], printed "Remarks 1.2.2"), for `S = ∏_j S^{m_j−1}`, `m_j ≥ 1`: for
`P`, `Q` inner separately spherical monogenic of degrees `(k)`, `(l)` and `σ, τ ∈ {0, 1}ᴺ`,
`∫_S (ω^σ P(ω))‾ ω^τ Q(ω) dΣ(ω) = 0` unless `σ = τ` and `(k) = (l)`. -/
theorem polySphereInner_blockPositionMonomial_eq_zero (hm : ∀ j, 0 < m j) {k l : Fin N → ℕ}
    {P Q : CliffordPolynomial (polyDim m)}
    (hPD : ∀ j, blockDirac (polyBlock m j) P = 0)
    (hPE : ∀ j, blockEuler (polyBlock m j) P = (k j : ℝ) • P)
    (hQD : ∀ j, blockDirac (polyBlock m j) Q = 0)
    (hQE : ∀ j, blockEuler (polyBlock m j) Q = (l j : ℝ) • Q) {s t : Fin N → Bool}
    (h : s ≠ t ∨ k ≠ l) :
    polySphereInner (polySphereRestrict (blockPositionMonomial (polyBlock m) s P))
      (polySphereRestrict (blockPositionMonomial (polyBlock m) t Q)) = 0 := by
  have hd := polyBlock_disjoint m
  have h0 := hermiteInner_blockPositionMonomial_eq_zero _ hd hPD hPE hQD hQE h
  rw [hermiteInner_eq_smul_polySphereInner hm
    (blockEuler_blockPositionMonomial _ hd k hPE s)
    (blockEuler_blockPositionMonomial _ hd l hQE t)] at h0
  refine (smul_eq_zero_iff_right (Finset.prod_pos fun j _ => ?_).ne').1 h0
  exact gaussianRadialFactor_pos (by have := hm j; omega)

end Polynomials

/-! ## Stone–Weierstrass on `S` -/

section Completeness

variable {N : ℕ} {m : Fin N → ℕ}

/-- The `i`-th coordinate function `ω ↦ ωᵢ` on `S ⊂ ℝ^m`, as a continuous map. -/
def polySphereCoordinate (m : Fin N → ℕ) (i : Fin (polyDim m)) : C(PolySphere m, ℝ) :=
  ⟨fun p => polySpherePoint m p i, (continuous_apply i).comp (continuous_polySpherePoint m)⟩

/-- Restriction of real polynomials on `ℝ^m` to `S`, as an algebra homomorphism into
`C(S, ℝ)`. -/
def polySphereRestrictAlgHom (m : Fin N → ℕ) :
    MvPolynomial (Fin (polyDim m)) ℝ →ₐ[ℝ] C(PolySphere m, ℝ) :=
  MvPolynomial.aeval (polySphereCoordinate m)

/-- The continuous restriction is evaluation at the point `ω` of `S`. -/
@[simp]
theorem polySphereRestrictAlgHom_apply (p : MvPolynomial (Fin (polyDim m)) ℝ)
    (q : PolySphere m) :
    polySphereRestrictAlgHom m p q = MvPolynomial.eval (polySpherePoint m q) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polySphereRestrictAlgHom]
  | add p r hp hr => simp only [map_add, ContinuousMap.add_apply, hp, hr]
  | mul_X p i hp =>
      simp only [polySphereRestrictAlgHom] at hp ⊢
      rw [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X, MvPolynomial.eval_mul,
        MvPolynomial.eval_X]
      rfl

/-- **Stone–Weierstrass on `S = ∏_j S^{m_j−1}`**: restrictions of real polynomials on `ℝ^m`
are dense in `C(S, ℝ)`; the coordinate functions separate points. -/
theorem denseRange_polySphereRestrictAlgHom : DenseRange (polySphereRestrictAlgHom m) :=
  denseRange_aeval_of_injective _ fun _ _ h =>
    polySpherePoint_injective m (funext fun i => congrFun h i)

/-- Restriction of Clifford polynomials to `S`, as continuous coordinate functions. -/
def polySphereRestrictCoord (m : Fin N → ℕ) :
    CliffordPolynomial (polyDim m) →ₗ[ℝ]
      C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)) where
  toFun P := ⟨fun q => euclideanCliffordCoordinateEquiv (polyDim m) (polySphereRestrict P q),
    (cliffordPolynomialRealize_smooth P).continuous.comp (continuous_polySpherePoint m)⟩
  map_add' P Q := ContinuousMap.ext fun q => by simp [polySphereRestrict]
  map_smul' c P := ContinuousMap.ext fun q => by simp [polySphereRestrict]

/-- Value of the continuous restriction; true by `rfl`. -/
@[simp]
theorem polySphereRestrictCoord_apply (P : CliffordPolynomial (polyDim m)) (q : PolySphere m) :
    polySphereRestrictCoord m P q =
      euclideanCliffordCoordinateEquiv (polyDim m) (polySphereRestrict P q) :=
  rfl

/-- The Clifford polynomial `∑_S e_S p_S` has coordinate functions `p_S` on `S`. -/
theorem polySphereRestrictCoord_sum_tmul
    (p : Finset (Fin (polyDim m)) → MvPolynomial (Fin (polyDim m)) ℝ) (q : PolySphere m)
    (T : Finset (Fin (polyDim m))) :
    polySphereRestrictCoord m
        (∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis (polyDim m) S) (p S)) q T =
      polySphereRestrictAlgHom m (p T) q := by
  classical
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [polySphereRestrictCoord_apply, polySphereRestrict,
    euclideanCliffordCoordinateEquiv_realize_tmul,
    euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    polySphereRestrictAlgHom_apply]

/-- **Stone–Weierstrass for Clifford-valued functions on `S`**: restrictions of Clifford
polynomials are dense in `C(S, Cl_{0,m})`, coordinatewise. -/
theorem denseRange_polySphereRestrictCoord : DenseRange (polySphereRestrictCoord m) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hd := Metric.denseRange_iff.mp (denseRange_polySphereRestrictAlgHom (m := m))
  have hcoord : ∀ S : Finset (Fin (polyDim m)), ∃ p : MvPolynomial (Fin (polyDim m)) ℝ,
      dist ((ContinuousMap.eval S).comp f) (polySphereRestrictAlgHom m p) < ε / 2 :=
    fun S => hd _ _ (half_pos hε)
  choose p hp using hcoord
  refine ⟨∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis (polyDim m) S) (p S), ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (ContinuousMap.dist_le (half_pos hε).le).2 fun q =>
    (dist_pi_le_iff (half_pos hε).le).2 fun T => ?_
  have h := (ContinuousMap.dist_apply_le_dist q).trans (hp T).le
  rwa [polySphereRestrictCoord_sum_tmul]

/-! ## The Hilbert space `L₂(S; Cl_{0,m})` -/

/-- **`L₂(S; Cl_{0,m})`** for `S = ∏_j S^{m_j−1}` ([DSS92, II.2.1, p. 230]), the Hilbert space
of the real pairing `∫_S [f̄ g]₀ dΣ`: square-integrable functions on `S` with values in the
monomial coordinates of `Cl_{0,m}`, taken with the Euclidean norm. -/
abbrev PolySphereL2 (m : Fin N → ℕ) :=
  Lp (EuclideanSpace ℝ (Finset (Fin (polyDim m)))) 2 (polySphereMeasure m)

/-- Continuous coordinate functions on `S`, as classes in `PolySphereL2 m`. -/
def polySphereContinuousL2 (m : Fin N → ℕ) :
    C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)) →L[ℝ] PolySphereL2 m :=
  ((cliffordCoordinatesEuclideanEquiv (polyDim m)).toContinuousLinearMap.compLpL 2
      (polySphereMeasure m)).comp
    (ContinuousMap.toLp (E := EuclideanCliffordCoordinates (polyDim m)) 2
      (polySphereMeasure m) ℝ)

/-- The class of `polySphereContinuousL2 F` is represented by `F`, in Euclidean coordinates. -/
theorem polySphereContinuousL2_ae_eq
    (F : C(PolySphere m, EuclideanCliffordCoordinates (polyDim m))) :
    polySphereContinuousL2 m F =ᵐ[polySphereMeasure m]
      fun q => cliffordCoordinatesEuclideanEquiv (polyDim m) (F q) := by
  set L := (cliffordCoordinatesEuclideanEquiv (polyDim m)).toContinuousLinearMap
  filter_upwards [L.coeFn_compLpL (μ := polySphereMeasure m) (p := 2)
      (ContinuousMap.toLp (E := EuclideanCliffordCoordinates (polyDim m)) 2
        (polySphereMeasure m) ℝ F),
    ContinuousMap.coeFn_toLp (E := EuclideanCliffordCoordinates (polyDim m)) (𝕜 := ℝ) (p := 2)
      (polySphereMeasure m) F] with q h₁ h₂
  exact h₁.trans (by rw [h₂]; rfl)

/-- The change of coordinates `Lp (EuclideanCliffordCoordinates) → PolySphereL2` is onto. -/
theorem compLpL_cliffordCoordinatesEuclideanEquiv_polySphere_surjective :
    Function.Surjective
      ((cliffordCoordinatesEuclideanEquiv (polyDim m)).toContinuousLinearMap.compLpL
        2 (polySphereMeasure m)) := by
  intro g
  set L := (cliffordCoordinatesEuclideanEquiv (polyDim m)).toContinuousLinearMap
  set L' := (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm.toContinuousLinearMap
  refine ⟨L'.compLpL 2 (polySphereMeasure m) g, Lp.ext ?_⟩
  filter_upwards
    [L.coeFn_compLpL (μ := polySphereMeasure m) (p := 2) (L'.compLpL 2 (polySphereMeasure m) g),
    L'.coeFn_compLpL (μ := polySphereMeasure m) (p := 2) g] with q h₁ h₂
  rw [h₁, h₂]
  simp [L, L']

/-- **Continuous functions are dense in `L₂(S; V)`**: the product of the surface measures is
finite on the compact metric space `S`, hence weakly regular. -/
theorem denseRange_polySphereContinuousL2 : DenseRange (polySphereContinuousL2 m) :=
  compLpL_cliffordCoordinatesEuclideanEquiv_polySphere_surjective.denseRange.comp
    (ContinuousMap.toLp_denseRange (EuclideanCliffordCoordinates (polyDim m))
      (polySphereMeasure m) ℝ ENNReal.ofNat_ne_top)
    (ContinuousLinearMap.continuous _)

/-- Restriction of Clifford polynomials to `S`, as classes in `L₂(S; V)`. -/
def polySphereRestrictL2 (m : Fin N → ℕ) :
    CliffordPolynomial (polyDim m) →ₗ[ℝ] PolySphereL2 m :=
  (polySphereContinuousL2 m).toLinearMap ∘ₗ polySphereRestrictCoord m

/-- **Restrictions of polynomials are dense in `L₂(S; V)`.** -/
theorem denseRange_polySphereRestrictL2 : DenseRange (polySphereRestrictL2 m) :=
  denseRange_polySphereContinuousL2.comp denseRange_polySphereRestrictCoord
    (polySphereContinuousL2 m).continuous

/-- Polynomials with the same restriction to `S` have the same class in `L₂(S; V)`. -/
theorem polySphereRestrictL2_congr {P Q : CliffordPolynomial (polyDim m)}
    (h : polySphereRestrict P = polySphereRestrict Q) :
    polySphereRestrictL2 m P = polySphereRestrictL2 m Q := by
  have hc : polySphereRestrictCoord m P = polySphereRestrictCoord m Q :=
    ContinuousMap.ext fun q => by
      rw [polySphereRestrictCoord_apply, polySphereRestrictCoord_apply, h]
  simp only [polySphereRestrictL2, LinearMap.comp_apply, hc]

/-- The coordinates of `ω ↦ P̄(ω) Q(ω)` on `S` are continuous. -/
theorem continuous_polySphere_conjMul (P Q : CliffordPolynomial (polyDim m)) :
    Continuous fun q : PolySphere m => euclideanCliffordCoordinateEquiv (polyDim m)
      (cliffordConj (polySphereRestrict P q) * polySphereRestrict Q q) :=
  (continuous_coordinates_conj_mul_realize P Q).comp (continuous_polySpherePoint m)

/-- **The inner product of `L₂(S; V)` on restricted polynomials is the scalar part of the
Clifford-valued pairing**: `⟪P|_S, Q|_S⟫ = [(P|_S, Q|_S)]₀ = ∫_S [P̄(ω) Q(ω)]₀ dΣ(ω)`. -/
theorem inner_polySphereRestrictL2 (P Q : CliffordPolynomial (polyDim m)) :
    inner ℝ (polySphereRestrictL2 m P) (polySphereRestrictL2 m Q) =
      cliffordScalarCoord (polyDim m)
        (polySphereInner (polySphereRestrict P) (polySphereRestrict Q)) := by
  set L : EuclideanCliffordCoordinates (polyDim m) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (cliffordScalarCoord (polyDim m) ∘ₗ
      (euclideanCliffordCoordinateEquiv (polyDim m)).symm.toLinearMap) with hLdef
  have hL : ∀ c, L (euclideanCliffordCoordinateEquiv (polyDim m) c) =
      cliffordScalarCoord (polyDim m) c := fun c => by simp [L]
  have hint : Integrable (fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (cliffordConj (polySphereRestrict P q) * polySphereRestrict Q q)) (polySphereMeasure m) :=
    (continuous_polySphere_conjMul P Q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [L2.inner_def]
  calc ∫ q, inner ℝ (polySphereRestrictL2 m P q) (polySphereRestrictL2 m Q q)
          ∂polySphereMeasure m
      = ∫ q, L (euclideanCliffordCoordinateEquiv (polyDim m)
          (cliffordConj (polySphereRestrict P q) * polySphereRestrict Q q))
            ∂polySphereMeasure m := by
        refine integral_congr_ae ?_
        filter_upwards [polySphereContinuousL2_ae_eq (polySphereRestrictCoord m P),
          polySphereContinuousL2_ae_eq (polySphereRestrictCoord m Q)] with q h₁ h₂
        change inner ℝ (polySphereContinuousL2 m (polySphereRestrictCoord m P) q)
          (polySphereContinuousL2 m (polySphereRestrictCoord m Q) q) = _
        rw [h₁, h₂, hL, polySphereRestrictCoord_apply, polySphereRestrictCoord_apply]
        exact inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv _ _
    _ = L (∫ q, euclideanCliffordCoordinateEquiv (polyDim m)
          (cliffordConj (polySphereRestrict P q) * polySphereRestrict Q q)
            ∂polySphereMeasure m) :=
        L.integral_comp_comm hint
    _ = _ := by simp [L, polySphereInner]

/-! ## On `S` the radial factors are `1` -/

/-- **`r_j² = 1` on `S`**: `|ω_j|² = 1`. -/
theorem eval_polySpherePoint_blockRadiusSq (q : PolySphere m) (j : Fin N) :
    MvPolynomial.eval (polySpherePoint m q) (blockRadiusSq (polyBlock m j)) = 1 := by
  simp only [blockRadiusSq, polyBlock, map_sum, map_pow, MvPolynomial.eval_X,
    Finset.sum_map, Function.Embedding.coeFn_mk, polySpherePoint, polyFlattenEquiv_polyIndex]
  simpa [euclideanSpaceEquiv] using sum_sq_of_mem_unitSphere (q j).2

/-- **On `S` the piece `r^{2i} x^σ P` of the block Fischer decomposition is `ω^σ P(ω)`**: the
radial factor `r_1^{2i_1} ⋯ r_N^{2i_N}` is `1` there. -/
theorem polySphereRestrict_polyaxialFischerPiece (i : Fin N →₀ ℕ) (s : Fin N → Bool)
    (P : CliffordPolynomial (polyDim m)) :
    polySphereRestrict (polyaxialFischerPiece (polyBlock m) i s P) =
      polySphereRestrict (blockPositionMonomial (polyBlock m) s P) := by
  funext q
  simp only [polySphereRestrict, polyaxialFischerPiece_apply,
    cliffordPolynomialRealize_polynomialScalarMul, blockRadial_monomial, map_prod, map_pow,
    eval_polySpherePoint_blockRadiusSq, one_pow, Finset.prod_const_one, one_smul]

/-- The class in `L₂(S; V)` of the piece `r^{2i} x^σ P` is that of `x^σ P`. -/
theorem polySphereRestrictL2_polyaxialFischerPiece (i : Fin N →₀ ℕ) (s : Fin N → Bool)
    (P : CliffordPolynomial (polyDim m)) :
    polySphereRestrictL2 m (polyaxialFischerPiece (polyBlock m) i s P) =
      polySphereRestrictL2 m (blockPositionMonomial (polyBlock m) s P) :=
  polySphereRestrictL2_congr (polySphereRestrict_polyaxialFischerPiece i s P)

/-! ## The spaces `M^σ_{(k)}` and `M_{(k)}` -/

/-- **`M^σ_{(k)} = {ω^σ P(ω) : P ∈ M⁰_{(k)}}`** ([DSS92, II.2.2, p. 231]) for
`S = ∏_j S^{m_j−1}`, as a subspace of `L₂(S; V)`: the restrictions of
`x^σ P = x_1^{σ_1} ⋯ x_N^{σ_N} P` for `P` inner separately spherical monogenic of degree `(k)`
(`blockMonogenicSubmodule`), written as the pieces `r^0 x^σ P` of the block Fischer
decomposition. -/
def polySpherePieceL2 (m : Fin N → ℕ) (s : Fin N → Bool) (k : Fin N → ℕ) :
    Submodule ℝ (PolySphereL2 m) :=
  (blockMonogenicSubmodule (polyBlock m) k).map
    (polySphereRestrictL2 m ∘ₗ polyaxialFischerPiece (polyBlock m) 0 s)

/-- Membership in `M^σ_{(k)}`: the class of some `x^σ P`, `P ∈ M⁺_{(k)}`. -/
theorem mem_polySpherePieceL2 {s : Fin N → Bool} {k : Fin N → ℕ} {f : PolySphereL2 m} :
    f ∈ polySpherePieceL2 m s k ↔ ∃ P ∈ blockMonogenicSubmodule (polyBlock m) k,
      polySphereRestrictL2 m (blockPositionMonomial (polyBlock m) s P) = f := by
  simp only [polySpherePieceL2, Submodule.mem_map, LinearMap.comp_apply,
    polySphereRestrictL2_polyaxialFischerPiece]

/-- **`M_{(k)} = ∑_σ ⊕ M^σ_{(k)}`**, the separately spherical monogenics of degree `(k)` on
`S = ∏_j S^{m_j−1}` ([DSS92, II.2.2, p. 231]), as a subspace of `L₂(S; V)`. -/
def polySphereMonogenicL2 (m : Fin N → ℕ) (k : Fin N → ℕ) : Submodule ℝ (PolySphereL2 m) :=
  ⨆ s, polySpherePieceL2 m s k

/-- `M⁺_{(k)}` consists of homogeneous polynomials of degree `k_1 + ⋯ + k_N`: the blocks cover
the coordinates, so `E = E_1 + ⋯ + E_N`. -/
theorem blockMonogenicSubmodule_polyBlock_le (k : Fin N → ℕ) :
    blockMonogenicSubmodule (polyBlock m) k ≤
      (homogeneousCliffordSubmodule (polyDim m) (∑ j, k j)).restrictScalars ℝ := by
  intro P hP
  have hE : polynomialEuler P = ((∑ j, k j : ℕ) : ℝ) • P := by
    rw [← blockEuler_univ, ← biUnion_polyBlock m, blockEuler_apply,
      Finset.sum_biUnion fun j _ j' _ h => polyBlock_disjoint m j j' h]
    simp only [← blockEuler_apply, fun j => (hP j).2, Nat.cast_sum, Finset.sum_smul]
  exact mem_homogeneous_of_polynomialEuler_eq hE

instance blockMonogenicSubmodule_polyBlock.instFiniteDimensional (k : Fin N → ℕ) :
    FiniteDimensional ℝ (blockMonogenicSubmodule (polyBlock m) k) :=
  Submodule.finiteDimensional_of_le (blockMonogenicSubmodule_polyBlock_le k)

instance polySpherePieceL2.instFiniteDimensional (s : Fin N → Bool) (k : Fin N → ℕ) :
    FiniteDimensional ℝ (polySpherePieceL2 m s k) :=
  Module.Finite.map _ _

instance polySphereMonogenicL2.instFiniteDimensional (k : Fin N → ℕ) :
    FiniteDimensional ℝ (polySphereMonogenicL2 m k) := by
  unfold polySphereMonogenicL2
  infer_instance

/-! ## Orthogonality -/

/-- **The spaces `M^σ_{(k)}` are mutually orthogonal in `L₂(S; V)`** ([DSS92, II.2.2,
Remarks 2.2.2 (1), p. 234], printed "Remarks 1.2.2"), `m_j ≥ 1`: `M^σ_{(k)} ⊥ M^τ_{(l)}`
unless `σ = τ` and `(k) = (l)`. -/
theorem polySpherePieceL2_isOrtho (hm : ∀ j, 0 < m j) {s t : Fin N → Bool}
    {k l : Fin N → ℕ} (h : s ≠ t ∨ k ≠ l) :
    polySpherePieceL2 m s k ⟂ polySpherePieceL2 m t l := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro f hf g hg
  obtain ⟨P, hP, rfl⟩ := mem_polySpherePieceL2.1 hf
  obtain ⟨Q, hQ, rfl⟩ := mem_polySpherePieceL2.1 hg
  rw [inner_polySphereRestrictL2, polySphereInner_blockPositionMonomial_eq_zero hm
    (fun j => (hP j).1) (fun j => (hP j).2) (fun j => (hQ j).1) (fun j => (hQ j).2) h, map_zero]

/-- **`M_{(k)} ⊥ M_{(l)}` in `L₂(S; V)` for `(k) ≠ (l)`** ([DSS92, II.2.2, Remarks 2.2.2 (2),
p. 235], printed "Remarks 1.2.2"), `m_j ≥ 1`. -/
theorem polySphereMonogenicL2_isOrtho (hm : ∀ j, 0 < m j) {k l : Fin N → ℕ} (hkl : k ≠ l) :
    polySphereMonogenicL2 m k ⟂ polySphereMonogenicL2 m l := by
  simp only [polySphereMonogenicL2, Submodule.isOrtho_iSup_left, Submodule.isOrtho_iSup_right]
  exact fun s t => polySpherePieceL2_isOrtho hm (Or.inr hkl)

/-! ## Density -/

/-- **Every polynomial restricts into `∑_{σ,(k)} M^σ_{(k)}`**: by the block Fischer
decomposition `polyaxialFischer_isInternal`, a polynomial is a finite sum of pieces
`r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, and on `S` each piece is `ω^σ P(ω)`. -/
theorem range_polySphereRestrictL2_le_iSup_polySpherePieceL2 (hm : ∀ j, 0 < m j) :
    LinearMap.range (polySphereRestrictL2 m) ≤
      ⨆ t : (Fin N → Bool) × (Fin N → ℕ), polySpherePieceL2 m t.1 t.2 := by
  rw [LinearMap.range_eq_map, ← (polyaxialFischer_isInternal (polyBlock m)
    (polyBlock_disjoint m) (polyBlock_nonempty hm)).submodule_iSup_eq_top,
    Submodule.map_iSup]
  refine iSup_le fun t => ?_
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem (t.2.1, t.2.2) (mem_polySpherePieceL2.2 ⟨P, hP, ?_⟩)
  exact (polySphereRestrictL2_polyaxialFischerPiece t.1 t.2.1 P).symm

/-- **The `M^σ_{(k)}` span a dense subspace of `L₂(S; V)`**, `m_j ≥ 1`. -/
theorem iSup_polySpherePieceL2_topologicalClosure (hm : ∀ j, 0 < m j) :
    (⨆ t : (Fin N → Bool) × (Fin N → ℕ), polySpherePieceL2 m t.1 t.2).topologicalClosure =
      ⊤ := by
  have h : (LinearMap.range (polySphereRestrictL2 m)).topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range]
    exact denseRange_polySphereRestrictL2
  exact eq_top_iff.2 (h.ge.trans (Submodule.topologicalClosure_mono
    (range_polySphereRestrictL2_le_iSup_polySpherePieceL2 hm)))

/-- **The `M_{(k)}` span a dense subspace of `L₂(S; V)`**, `m_j ≥ 1`. -/
theorem iSup_polySphereMonogenicL2_topologicalClosure (hm : ∀ j, 0 < m j) :
    (⨆ k, polySphereMonogenicL2 m k).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 ((iSup_polySpherePieceL2_topologicalClosure hm).ge.trans
    (Submodule.topologicalClosure_mono (iSup_le fun t => ?_)))
  exact le_iSup_of_le t.2 (le_iSup_of_le t.1 le_rfl)

/-! ## The Hilbert sums -/

/-- **`L₂(S; V) = ⨁̂_{σ,(k)} M^σ_{(k)}`** ([DSS92, II.2.2, Theorem 2.2.1 and Remarks 2.2.2 (1),
pp. 232–235], printed "Theorem 1.2.1", "Remarks 1.2.2"), for `S = S^{m_1−1} × ⋯ × S^{m_N−1}`,
`m_j ≥ 1`: the spaces `M^σ_{(k)}`, `σ ∈ {0, 1}ᴺ`, `(k) ∈ ℕᴺ`, form a Hilbert sum of
`L₂(S; V)`. -/
theorem polySpherePieceL2_isHilbertSum (hm : ∀ j, 0 < m j) :
    IsHilbertSum ℝ (fun t : (Fin N → Bool) × (Fin N → ℕ) => polySpherePieceL2 m t.1 t.2)
      fun t => (polySpherePieceL2 m t.1 t.2).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _
    (orthogonalFamily_iff_pairwise.2 fun t t' htt => polySpherePieceL2_isOrtho hm (by
      by_contra! h
      exact htt (Prod.ext h.1 h.2)))
    (iSup_polySpherePieceL2_topologicalClosure hm).ge

/-- **`L₂(S; V) = ⨁̂_{(k)} M_{(k)}`** ([DSS92, II.2.2, Theorem 2.2.1, printed "Theorem 1.2.1",
pp. 232–234]), for `S = S^{m_1−1} × ⋯ × S^{m_N−1}`, `m_j ≥ 1`: the spaces of separately
spherical monogenics `M_{(k)}`, `(k) ∈ ℕᴺ`, form a Hilbert sum of `L₂(S; V)`. -/
theorem polySphereMonogenicL2_isHilbertSum (hm : ∀ j, 0 < m j) :
    IsHilbertSum ℝ (fun k => polySphereMonogenicL2 m k)
      fun k => (polySphereMonogenicL2 m k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _
    (orthogonalFamily_iff_pairwise.2 fun _ _ hkl => polySphereMonogenicL2_isOrtho hm hkl)
    (iSup_polySphereMonogenicL2_topologicalClosure hm).ge

/-- **`f = ∑_{(k)} Π_{(k)} f`** ([DSS92, II.2.2, Theorem 2.2.1, printed "Theorem 1.2.1",
pp. 232–233]), for `S = S^{m_1−1} × ⋯ × S^{m_N−1}`, `m_j ≥ 1`: with `Π_{(k)}` the orthogonal
projection of `L₂(S; V)` onto `M_{(k)}` (Remarks 2.2.2 (1), p. 234), every `f ∈ L₂(S; V)` is the
`L₂`-convergent sum of its components. -/
theorem hasSum_polySphereMonogenicProjection (hm : ∀ j, 0 < m j) (f : PolySphereL2 m) :
    HasSum (fun k => (polySphereMonogenicL2 m k).starProjection f) f :=
  hasSum_starProjection_of_isHilbertSum (polySphereMonogenicL2_isHilbertSum hm) f

/-- **The expansion is unique**: if `f = ∑_{(k)} f_{(k)}` with `f_{(k)} ∈ M_{(k)}`, then
`f_{(k)} = Π_{(k)} f`. -/
theorem polySphereMonogenicProjection_eq_of_hasSum (hm : ∀ j, 0 < m j)
    {g : (Fin N → ℕ) → PolySphereL2 m} (hg : ∀ k, g k ∈ polySphereMonogenicL2 m k)
    {f : PolySphereL2 m} (hf : HasSum g f) (k : Fin N → ℕ) :
    (polySphereMonogenicL2 m k).starProjection f = g k :=
  starProjection_eq_of_hasSum (polySphereMonogenicL2_isHilbertSum hm).OrthogonalFamily hg hf k

/-- **Parseval on `S`**: `‖f‖² = ∑_{(k)} ‖Π_{(k)} f‖²`. -/
theorem hasSum_norm_sq_polySphereMonogenicProjection (hm : ∀ j, 0 < m j)
    (f : PolySphereL2 m) :
    HasSum (fun k => ‖(polySphereMonogenicL2 m k).starProjection f‖ ^ 2) (‖f‖ ^ 2) :=
  hasSum_norm_sq_starProjection_of_isHilbertSum (polySphereMonogenicL2_isHilbertSum hm) f

/-- **`f = ∑_{σ,(k)} P^σ_{(k)} f`** ([DSS92, II.2.2, Theorem 2.2.1 and Remarks 2.2.2 (1),
pp. 232–234]), with `P^σ_{(k)}` the orthogonal projection of `L₂(S; V)` onto `M^σ_{(k)}`,
`m_j ≥ 1`. -/
theorem hasSum_polySpherePieceProjection (hm : ∀ j, 0 < m j) (f : PolySphereL2 m) :
    HasSum
      (fun t : (Fin N → Bool) × (Fin N → ℕ) => (polySpherePieceL2 m t.1 t.2).starProjection f)
      f :=
  hasSum_starProjection_of_isHilbertSum (polySpherePieceL2_isHilbertSum hm) f

end Completeness

end CliffordAnalysis
