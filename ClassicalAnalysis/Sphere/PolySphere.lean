/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.Sphere.Moments
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Products of spheres

[DSS92, II.2.1, p. 229] splits `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}` into the consecutive blocks of
coordinates `M_j` and takes the product of spheres `S = ∏_j S^{m_j−1}` with `dΣ(ω) = ∏_j dΣ(ω_j)`.
Here: the blocks `polyBlock m`, of `polyDim m = ∑_j m_j` coordinates, the flattening
`polyFlattenEquiv` of `∏_j ℝ^{m_j}` onto `ℝ^{polyDim m}`, measure preserving
(`measurePreserving_polyFlattenEquiv`) and carrying the Gaussian to the product of Gaussians
(`gaussian_polyFlattenEquiv`); the product of spheres `PolySphere m` with its measure
`polySphereMeasure m`, finite; the point `polySpherePoint` of `ℝ^{polyDim m}` it carries, injective,
and its radial version `polySphereRadialPoint`; the restriction of real polynomials to `S` as an
algebra homomorphism into `C(S, ℝ)`, dense (`denseRange_polySphereRestrictAlgHom`, Stone–Weierstrass);
`∫ e^{−|x|²/2} x^α` over the product (`integral_prod_gaussian_smul_of_homogeneous`); the block radius
`blockRadiusSq S = ∑_{j ∈ S} x_j²`; and the two-block case `S^{a−1} × S^{b−1}` (`biSphereMeasure`,
`appendMeasurableEquiv`, `firstBlock`, `secondBlock`, `blockScale`).  Split out of
`CliffordAnalysis/Spherical/Polyaxial/PolyaxialHilbertSum.lean`, `PolyaxialOrthogonality.lean`,
`PolySphereRadialProjection.lean` and `Polynomial/PolyaxialLaurent.lean` on 2026-12-02 (decision D26),
where the Clifford-valued `L₂(S; Cl_{0,m})` and its Hilbert sum stay.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace ClassicalAnalysis

variable {n : ℕ}

/-- The squared block radius `r_S² = ∑_{i ∈ S} xᵢ²`. -/
def blockRadiusSq {n : ℕ} (S : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ i ∈ S, MvPolynomial.X i ^ 2

/-- `∂ᵢ r_S² = 2xᵢ` for `i ∈ S` and `0` otherwise. -/
theorem pderiv_blockRadiusSq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    MvPolynomial.pderiv i (blockRadiusSq S) =
      if i ∈ S then 2 * MvPolynomial.X i else 0 := by
  classical
  rw [blockRadiusSq, map_sum, Finset.sum_congr rfl fun b _ =>
    (show MvPolynomial.pderiv i (MvPolynomial.X b ^ 2 : MvPolynomial (Fin n) ℝ) =
        if b = i then 2 * MvPolynomial.X i else 0 by
      by_cases hb : b = i
      · subst hb
        simp
      · simp [MvPolynomial.pderiv_X_of_ne hb, hb])]
  simp [Finset.sum_ite_eq']

/-- Scaling the coordinates of one block, `x ↦ (t x_S, x_{Sᶜ})`. -/
def blockScale (S : Finset (Fin n)) (t : ℝ) (x : EuclideanPoint n) : EuclideanPoint n :=
  fun i => if i ∈ S then t * x i else x i

/-- The coefficients of the scalar block Euler operator `∑_{i ∈ S} xᵢ ∂ᵢ`:
the coefficient of `x^α` is multiplied by `∑_{i ∈ S} αᵢ`. -/
theorem coeff_sum_X_mul_pderiv (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) :
    (∑ i ∈ S, MvPolynomial.X i * MvPolynomial.pderiv i p).coeff α =
      (∑ i ∈ S, (α i : ℝ)) * p.coeff α := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
      simp only [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, Finset.sum_mul]
      by_cases h : β = α <;> simp [h]
  | add p q hp hq =>
      have h : ∀ r r' : MvPolynomial (Fin n) ℝ, (r + r').coeff α = r.coeff α + r'.coeff α :=
        fun r r' => by simp
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      rw [h, h, hp, hq, mul_add]

section TwoBlocks

variable {a b : ℕ}

/-- The first block `M₁ = {1, …, a}` of `ℝ^{a+b} = ℝ^a × ℝ^b`. -/
def firstBlock (a b : ℕ) : Finset (Fin (a + b)) :=
  Finset.univ.map (Fin.castAddEmb b)

/-- The second block `M₂ = {a + 1, …, a + b}` of `ℝ^{a+b} = ℝ^a × ℝ^b`. -/
def secondBlock (a b : ℕ) : Finset (Fin (a + b)) :=
  Finset.univ.map (Fin.natAddEmb a)

/-- The splitting `ℝ^{a+b} = ℝ^a × ℝ^b` as a family of two blocks. -/
def twoBlocks (a b : ℕ) : Fin 2 → Finset (Fin (a + b)) :=
  ![firstBlock a b, secondBlock a b]

theorem castAdd_mem_firstBlock (i : Fin a) : Fin.castAdd b i ∈ firstBlock a b := by
  simp [firstBlock]

theorem natAdd_not_mem_firstBlock (j : Fin b) : Fin.natAdd a j ∉ firstBlock a b := by
  simp only [firstBlock, Finset.mem_map, Finset.mem_univ, true_and, Fin.castAddEmb_apply,
    not_exists]
  intro i h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem natAdd_mem_secondBlock (j : Fin b) : Fin.natAdd a j ∈ secondBlock a b := by
  simp [secondBlock]

theorem castAdd_not_mem_secondBlock (i : Fin a) : Fin.castAdd b i ∉ secondBlock a b := by
  simp only [secondBlock, Finset.mem_map, Finset.mem_univ, true_and, Fin.natAddEmb_apply,
    not_exists]
  intro j h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The two blocks are disjoint. -/
theorem twoBlocks_disjoint (a b : ℕ) :
    ∀ j j', j ≠ j' → Disjoint (twoBlocks a b j) (twoBlocks a b j') := by
  have h : Disjoint (firstBlock a b) (secondBlock a b) := Finset.disjoint_left.2 fun _ hx hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact castAdd_not_mem_secondBlock i hy
  intro j j' hjj'
  fin_cases j <;> fin_cases j' <;> first | exact absurd rfl hjj' | exact h | exact h.symm

/-- Scaling the first block of `(u, v)`. -/
theorem blockScale_firstBlock_append (t : ℝ) (u : EuclideanPoint a) (v : EuclideanPoint b) :
    blockScale (firstBlock a b) t (Fin.append u v) = Fin.append (t • u) v := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [blockScale, castAdd_mem_firstBlock, natAdd_not_mem_firstBlock]

/-- Scaling the second block of `(u, v)`. -/
theorem blockScale_secondBlock_append (t : ℝ) (u : EuclideanPoint a) (v : EuclideanPoint b) :
    blockScale (secondBlock a b) t (Fin.append u v) = Fin.append u (t • v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [blockScale, castAdd_not_mem_secondBlock, natAdd_mem_secondBlock]

/-- `ℝ^a × ℝ^b ≃ ℝ^{a+b}`, `(u, v) ↦ (u, v)`, as a measurable equivalence. -/
def appendMeasurableEquiv (a b : ℕ) :
    EuclideanPoint a × EuclideanPoint b ≃ᵐ EuclideanPoint (a + b) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ) finSumFinEquiv)

theorem appendMeasurableEquiv_apply (p : EuclideanPoint a × EuclideanPoint b) :
    appendMeasurableEquiv a b p = Fin.append p.1 p.2 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [appendMeasurableEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm]

/-- **Lebesgue measure on `ℝ^{a+b}` is the product of those on `ℝ^a` and `ℝ^b`.** -/
theorem measurePreserving_appendMeasurableEquiv :
    MeasurePreserving (appendMeasurableEquiv a b) :=
  (volume_measurePreserving_sumPiEquivProdPi_symm _).trans
    (volume_measurePreserving_piCongrLeft _ _)

/-- The Gaussian of `(u, v)` is the product of those of `u` and `v`. -/
theorem gaussian_append (u : EuclideanPoint a) (v : EuclideanPoint b) :
    gaussian (Fin.append u v) = gaussian u * gaussian v := by
  rw [gaussian_eq_prod, gaussian_eq_prod, gaussian_eq_prod, Fin.prod_univ_add]
  simp

/-- The point `ω = (ω₁, ω₂)` of `S = S^{a−1} × S^{b−1} ⊂ ℝ^{a+b}` ([DSS92, II.2.1, p. 229]). -/
def biSpherePoint (p : unitSphere a × unitSphere b) : EuclideanPoint (a + b) :=
  Fin.append (euclideanSpaceEquiv a p.1) (euclideanSpaceEquiv b p.2)

theorem continuous_biSpherePoint : Continuous (biSpherePoint (a := a) (b := b)) := by
  refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [biSpherePoint, Fin.append_left]
    exact (continuous_apply i).comp ((euclideanSpaceEquiv a).continuous.comp
      (continuous_subtype_val.comp continuous_fst))
  · simp only [biSpherePoint, Fin.append_right]
    exact (continuous_apply j).comp ((euclideanSpaceEquiv b).continuous.comp
      (continuous_subtype_val.comp continuous_snd))

/-- The surface measure `dΣ(ω) = dΣ(ω₁) dΣ(ω₂)` of `S = S^{a−1} × S^{b−1}`
([DSS92, II.2.1, p. 229]). -/
def biSphereMeasure (a b : ℕ) : Measure (unitSphere a × unitSphere b) :=
  (sphereMeasure a).prod (sphereMeasure b)

instance : IsFiniteMeasure (biSphereMeasure a b) := by
  unfold biSphereMeasure; infer_instance

/-- The product of the surface measures charges every nonempty open subset of `S`. -/
instance : (biSphereMeasure a b).IsOpenPosMeasure := by
  unfold biSphereMeasure; infer_instance

end TwoBlocks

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

/-- **`r_j² = 1` on `S`**: `|ω_j|² = 1`. -/
theorem eval_polySpherePoint_blockRadiusSq (q : PolySphere m) (j : Fin N) :
    MvPolynomial.eval (polySpherePoint m q) (blockRadiusSq (polyBlock m j)) = 1 := by
  simp only [blockRadiusSq, polyBlock, map_sum, map_pow, MvPolynomial.eval_X,
    Finset.sum_map, Function.Embedding.coeFn_mk, polySpherePoint, polyFlattenEquiv_polyIndex]
  simpa [euclideanSpaceEquiv] using sum_sq_of_mem_unitSphere (q j).2

end Completeness

section Radial

variable {N : ℕ} {m : Fin N → ℕ}

/-- The point `(ρ_1 ω_1, …, ρ_N ω_N)` of the product of spheres of radii `ρ_j`
([DSS92, II.2.3.1, p. 235]: `x = ∑_j r_j ω_j`). -/
def polySphereRadialPoint (m : Fin N → ℕ) (ρ : Fin N → ℝ) (q : PolySphere m) :
    EuclideanPoint (polyDim m) :=
  polyFlattenEquiv m fun j => ρ j • euclideanSpaceEquiv (m j) (q j)

theorem continuous_polySphereRadialPoint (ρ : Fin N → ℝ) :
    Continuous (polySphereRadialPoint m ρ) :=
  (continuous_polyFlattenEquiv m).comp (continuous_pi fun j => by
    have h : Continuous fun q : PolySphere m => euclideanSpaceEquiv (m j) (q j) :=
      (euclideanSpaceEquiv (m j)).continuous.comp (continuous_subtype_val.comp (continuous_apply j))
    exact (continuous_const (y := ρ j)).smul h)

theorem polySphereRadialPoint_one (q : PolySphere m) :
    polySphereRadialPoint m (fun _ => 1) q = polySpherePoint m q := by
  simp [polySphereRadialPoint, polySpherePoint]

end Radial

end ClassicalAnalysis
