/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.BiSphereSupBound
public import CliffordAnalysis.Spherical.Polyaxial.PolySphereRadialProjection

/-!
# Pointwise bounds on a product of `N` spheres

On `S = S^{m_1−1} × ⋯ × S^{m_N−1} ⊂ ℝ^m`, `m_j ≥ 1`, the projections `Π_{(k)}` of the polyaxial
decomposition are bounded pointwise by the `L₂(S)` norm, with a constant depending only on `(k)`
— the estimate behind the locally uniform convergence of the polyaxial expansion [DSS92, II.2.3,
Lemma 2.3.1 and Theorem 2.3.3, pp. 235–238], where `Π_{(k)}` acts on the sphere variables for
fixed radii. This is the `N`-block form of `Spherical/Polyaxial/BiSphereSupBound.lean`, on the blocks
`polyBlock` of `Spherical/Polyaxial/PolyaxialHilbertSum.lean`.

* **Fubini.** `sq_le_prod_mul_integral_polySphere` — if a continuous `F` on `S` satisfies
  `F(ω)² ≤ c_j ∫ F(…, η_j, …)² dσ(η_j)` in each block separately, then
  `F(ω)² ≤ ∏_j c_j ∫_S F² dΣ`, by induction on `N` through `Fin.cons`.
* **Slices.** `polySlice m j x q` is `q` with the coordinates outside the block `j` fixed at those
  of `x` (`eval_polySlice`); it commutes with the derivatives of the block (`polySlice_pderiv`), so
  the coordinates of a polynomial `F` with `∂_{x_j}² F = 0`, `E_j F = d F` are spherical harmonics
  of degree `d` in `x_j` (`polySlice_coordinate_mem_scalarHarmonicSubmodule`).
* **The pieces.** For `P ∈ M⁺_{(k)}` the coordinates of `x^σ P` are harmonic of degree
  `k_j + σ_j` in every block, and
  `∑_s q_s(ω)² ≤ ∏_j (dim H_{k_j+σ_j}(m_j)/σ_{m_j}) ‖(x^σ P)|_S‖²`
  (`sum_sq_eval_polySpherePoint_piece_le`), from the one-sphere bound
  `abs_scalarSphereRestrict_le` in each block.
* **`Π_{(k)}`.** At radii `ρ_j`, `(Π_{(k)} f)(ρ_1ω_1, …, ρ_Nω_N) = ∑_σ ω^σ P_σ(ω)` with
  `P_σ ∈ M⁺_{(k)}` (`exists_polySphereRadialRestrictCoord_polyaxialProjection`); the pieces are
  mutually orthogonal (`polySpherePieceL2_isOrtho`), so each has norm at most
  `‖Π_{(k)} f(ρ·)|_S‖ ≤ ‖f(ρ·)|_S‖` (`starProjection_polySphereRadialRestrictL2`), and
  `|(Π_{(k)} f)(ρ_1ω_1, …, ρ_Nω_N)| ≤ K_{(k)} ‖f(ρ·)|_S‖`,
  `K_{(k)} = ∑_σ ∏_j √(dim H_{k_j+σ_j}(m_j)/σ_{m_j})` (`polySupConst`;
  `norm_polySphereRadialRestrictCoord_polyaxialProjection_le`, on `S` itself
  `norm_polySphereRestrictCoord_polyaxialProjection_le`), `|·|` the Euclidean norm of the
  coordinates.

## Deviations from the source

The source does not write out this bound; it passes from `L₂` to locally uniform convergence
through its Theorem 0.2.10 (p. 238). The bound here is the reproducing-kernel estimate of each
`H_j(m_j)`, applied one block at a time.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## A product bound by Fubini -/

/-- **Sup-by-`L₂` bounds multiply over a product of spheres**: if a continuous `F` on
`S = S^{m_1−1} × ⋯ × S^{m_N−1}` satisfies, in each block `j` separately (the other variables
fixed), `F(ω)² ≤ c_j ∫ F(…, η_j, …)² dσ(η_j)`, then `F(ω)² ≤ ∏_j c_j ∫_S F² dΣ`: Fubini, one block
at a time. -/
theorem sq_le_prod_mul_integral_polySphere {N : ℕ} (m : Fin N → ℕ) (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j) (F : PolySphere m → ℝ) (hF : Continuous F)
    (h : ∀ (j : Fin N) (p : PolySphere m),
      F p ^ 2 ≤ c j * ∫ η, F (Function.update p j η) ^ 2 ∂sphereMeasure (m j))
    (p : PolySphere m) :
    F p ^ 2 ≤ (∏ j, c j) * ∫ p', F p' ^ 2 ∂polySphereMeasure m := by
  induction N with
  | zero =>
      have hp : ∀ p' : PolySphere m, p' = p := fun p' => Subsingleton.elim _ _
      rw [polySphereMeasure, Measure.pi_of_empty, integral_dirac]
      simp [hp]
  | succ N ih =>
      set m' : Fin N → ℕ := fun j => m j.succ
      set eS := finConsMeasurableEquiv fun j => unitSphere (m j)
      have hmpS : MeasurePreserving eS ((sphereMeasure (m 0)).prod (polySphereMeasure m'))
          (polySphereMeasure m) :=
        measurePreserving_finConsMeasurableEquiv fun j => sphereMeasure (m j)
      have hsq : Continuous fun p' => F p' ^ 2 := hF.pow 2
      have hint : Integrable (fun q => F (eS q) ^ 2)
          ((sphereMeasure (m 0)).prod (polySphereMeasure m')) :=
        (hsq.comp (continuous_finCons_prod (α := fun j => unitSphere (m j)))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hS : ∫ p', F p' ^ 2 ∂polySphereMeasure m =
          ∫ η, ∫ y, F (Fin.cons η y) ^ 2 ∂polySphereMeasure m' ∂sphereMeasure (m 0) := by
        rw [← hmpS.integral_comp' (fun p' => F p' ^ 2), integral_prod _ hint]
        rfl
      have hupd : ∀ η : unitSphere (m 0), Function.update p 0 η = Fin.cons η (Fin.tail p) := by
        intro η
        funext j
        induction j using Fin.cases with
        | zero => simp
        | succ j => simp [Fin.tail]
      -- the inner bound, for every `η`
      have hB : ∀ η : unitSphere (m 0), F (Function.update p 0 η) ^ 2 ≤
          (∏ j : Fin N, c j.succ) * ∫ y, F (Fin.cons η y) ^ 2 ∂polySphereMeasure m' := by
        intro η
        rw [hupd]
        refine ih m' (fun j => c j.succ) (fun j => hc j.succ) (fun y => F (Fin.cons η y))
          (hF.comp (continuous_finCons_right (α := fun j => unitSphere (m j)) η))
          (fun j y => by simpa only [← Fin.cons_update] using h j.succ (Fin.cons η y)) (Fin.tail p)
      have hc₁ : Integrable (fun η : unitSphere (m 0) => F (Function.update p 0 η) ^ 2)
          (sphereMeasure (m 0)) :=
        (hsq.comp (continuous_const.update 0 continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hc₂ : Integrable (fun η : unitSphere (m 0) =>
          ∫ y, F (Fin.cons η y) ^ 2 ∂polySphereMeasure m') (sphereMeasure (m 0)) :=
        hint.integral_prod_left
      have hmono : ∫ η, F (Function.update p 0 η) ^ 2 ∂sphereMeasure (m 0) ≤
          (∏ j : Fin N, c j.succ) * ∫ p', F p' ^ 2 ∂polySphereMeasure m := by
        rw [hS, ← integral_const_mul]
        exact integral_mono hc₁ (hc₂.const_mul _) hB
      calc F p ^ 2 ≤ c 0 * ∫ η, F (Function.update p 0 η) ^ 2 ∂sphereMeasure (m 0) := h 0 p
        _ ≤ c 0 * ((∏ j : Fin N, c j.succ) * ∫ p', F p' ^ 2 ∂polySphereMeasure m) :=
            mul_le_mul_of_nonneg_left hmono (hc 0)
        _ = _ := by rw [Fin.prod_univ_succ, mul_assoc]

/-! ## Slicing a polynomial in one block -/

section Slice

variable {N : ℕ} (m : Fin N → ℕ)

open Classical in
/-- The variables of the slice in the block `j` at `x`: `X_r` at the `r`-th coordinate of the
block `j`, and the constant `x_i` at a coordinate `i` of another block. -/
def polySliceVar (j : Fin N) (x : EuclideanPoint (polyDim m)) (i : Fin (polyDim m)) :
    MvPolynomial (Fin (m j)) ℝ :=
  if h : ∃ r, polyIndex m j r = i then X h.choose else C (x i)

/-- **`q(x_1, …, ·, …, x_N)`**, the polynomial on `ℝ^{m_j}` obtained from `q` on `ℝ^m` by fixing
the coordinates outside the block `j` at those of `x`. -/
def polySlice (j : Fin N) (x : EuclideanPoint (polyDim m)) :
    MvPolynomial (Fin (polyDim m)) ℝ →ₐ[ℝ] MvPolynomial (Fin (m j)) ℝ :=
  aeval (polySliceVar m j x)

variable {m}

theorem polySliceVar_polyIndex_self (j : Fin N) (x : EuclideanPoint (polyDim m)) (r : Fin (m j)) :
    polySliceVar m j x (polyIndex m j r) = X r := by
  unfold polySliceVar
  split_ifs with h
  · rw [polyIndex_injective m j h.choose_spec]
  · exact absurd ⟨r, rfl⟩ h

theorem polySliceVar_of_not_mem (j : Fin N) (x : EuclideanPoint (polyDim m))
    {i : Fin (polyDim m)} (hi : ¬ ∃ r, polyIndex m j r = i) :
    polySliceVar m j x i = C (x i) := by
  simp only [polySliceVar, hi, ↓reduceDIte]

theorem polySlice_X_polyIndex (j : Fin N) (x : EuclideanPoint (polyDim m)) (r : Fin (m j)) :
    polySlice m j x (X (polyIndex m j r)) = X r := by
  rw [polySlice, aeval_X, polySliceVar_polyIndex_self]

/-- **Evaluating the slice** at `y ∈ ℝ^{m_j}` evaluates `q` at `x` with its block `j` replaced
by `y`. -/
theorem eval_polySlice (j : Fin N) (x : (j : Fin N) → EuclideanPoint (m j))
    (y : EuclideanPoint (m j)) (q : MvPolynomial (Fin (polyDim m)) ℝ) :
    eval y (polySlice m j (polyFlattenEquiv m x) q) =
      eval (polyFlattenEquiv m (Function.update x j y)) q := by
  have h : (aeval y).comp (polySlice m j (polyFlattenEquiv m x)) =
      aeval (polyFlattenEquiv m (Function.update x j y)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨j', r, rfl⟩ := exists_polyIndex_eq m i
    rcases eq_or_ne j' j with rfl | hj
    · simp [polySlice_X_polyIndex, polyFlattenEquiv_polyIndex]
    · have hi : ¬ ∃ r', polyIndex m j r' = polyIndex m j' r := fun ⟨r', h⟩ =>
        hj (polyIndex_block_eq m h).symm
      simp [polySlice, polySliceVar_of_not_mem j _ hi, polyFlattenEquiv_polyIndex,
        Function.update_of_ne hj]
  exact congrArg (fun φ : MvPolynomial (Fin (polyDim m)) ℝ →ₐ[ℝ] ℝ => φ q) h

/-- Slicing in the block `j` commutes with the partial derivatives of that block. -/
theorem polySlice_pderiv (j : Fin N) (x : EuclideanPoint (polyDim m)) (r : Fin (m j))
    (q : MvPolynomial (Fin (polyDim m)) ℝ) :
    polySlice m j x (pderiv (polyIndex m j r) q) = pderiv r (polySlice m j x q) := by
  have hX : ∀ i, polySlice m j x (pderiv (polyIndex m j r) (X i)) =
      pderiv r (polySlice m j x (X i)) := by
    intro i
    by_cases hi : ∃ r', polyIndex m j r' = i
    · obtain ⟨r', rfl⟩ := hi
      rw [polySlice_X_polyIndex, pderiv_X, pderiv_X]
      by_cases hrr : r = r'
      · subst hrr; simp
      · have hne : polyIndex m j r ≠ polyIndex m j r' := fun h =>
          hrr (polyIndex_injective m j h)
        simp [Ne.symm hne, Ne.symm hrr]
    · have hne : polyIndex m j r ≠ i := fun h => hi ⟨r, h⟩
      simp [polySlice, polySliceVar_of_not_mem j x hi, pderiv_X, Ne.symm hne]
  induction q using MvPolynomial.induction_on with
  | C c => simp [polySlice]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, pderiv_mul, hq, hX]

/-- **The coordinates of a block-harmonic polynomial are harmonic in the block `j`**: if
`∂_{x_j}² F = 0` and `E_j F = d F`, every coordinate `q` of `F` has
`q(x_1, …, ·, …, x_N) ∈ H_d(ℝ^{m_j})` for all `x`. -/
theorem polySlice_coordinate_mem_scalarHarmonicSubmodule (j : Fin N)
    {F : CliffordPolynomial (polyDim m)} {d : ℕ}
    (hD : blockDirac (polyBlock m j) (blockDirac (polyBlock m j) F) = 0)
    (hE : blockEuler (polyBlock m j) F = (d : ℝ) • F) (s : Finset (Fin (polyDim m)))
    (x : EuclideanPoint (polyDim m)) :
    polySlice m j x (cliffordPolynomialCoordinate (polyDim m) F s) ∈
      scalarHarmonicSubmodule (m j) d := by
  rw [mem_scalarHarmonicSubmodule]
  refine ⟨isHomogeneous_of_sum_X_mul_pderiv_eq ?_, ?_⟩
  · simpa only [cliffordPolynomialCoordinate_blockEuler, map_smul, Pi.smul_apply, polyBlock,
      Finset.sum_map, map_sum, map_mul, polySlice_pderiv, Function.Embedding.coeFn_mk,
      polySlice_X_polyIndex] using
      congrArg (fun G => polySlice m j x (cliffordPolynomialCoordinate (polyDim m) G s)) hE
  · have h := congrArg (fun G => polySlice m j x (cliffordPolynomialCoordinate (polyDim m) G s))
      hD
    simp only [blockDirac_blockDirac, map_neg, map_sum, Pi.neg_apply, Finset.sum_apply,
      cliffordPolynomialCoordinate_polynomialPartialDerivative, polyBlock, Finset.sum_map,
      Function.Embedding.coeFn_mk, polySlice_pderiv, map_zero, Pi.zero_apply, neg_eq_zero] at h
    rw [ScalarHarmonic, scalarLaplacian_apply, h]

end Slice

/-! ## The pieces `x^σ M⁺_{(k)}` -/

section Pieces

variable {N : ℕ} {m : Fin N → ℕ}

/-- `ω ↦ q(ω)` is continuous on `S`. -/
theorem continuous_eval_polySpherePoint (q : MvPolynomial (Fin (polyDim m)) ℝ) :
    Continuous fun p : PolySphere m => eval (polySpherePoint m p) q :=
  (MvPolynomial.continuous_eval q).comp (continuous_polySpherePoint m)

/-- Changing one block of `ω ∈ S`. -/
theorem polySpherePoint_update (p : PolySphere m) (j : Fin N) (η : unitSphere (m j)) :
    polySpherePoint m (Function.update p j η) =
      polyFlattenEquiv m (Function.update (fun j' => euclideanSpaceEquiv (m j') (p j')) j
        (euclideanSpaceEquiv (m j) η)) := by
  rw [polySpherePoint]
  congr 1
  funext j'
  rcases eq_or_ne j' j with rfl | h <;> simp [*]

/-- **The pointwise bound for the coordinates of a piece** on `S = ∏_j S^{m_j−1}`: for
`P ∈ M⁺_{(k)}` and every coordinate `q` of `x^σ P`,
`q(ω)² ≤ ∏_j (dim H_{k_j+σ_j}(m_j)/σ_{m_j}) ∫_S q² dΣ`. -/
theorem sq_eval_polySpherePoint_coordinate_piece_le {k : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)} (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k)
    (σ : Fin N → Bool) (s : Finset (Fin (polyDim m))) (p : PolySphere m) :
    eval (polySpherePoint m p) (cliffordPolynomialCoordinate (polyDim m)
        (blockPositionMonomial (polyBlock m) σ P) s) ^ 2 ≤
      (∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat) ^ 2) *
        ∫ p', eval (polySpherePoint m p') (cliffordPolynomialCoordinate (polyDim m)
          (blockPositionMonomial (polyBlock m) σ P) s) ^ 2 ∂polySphereMeasure m := by
  have hD : ∀ j, blockDirac (polyBlock m j) P = 0 := fun j => (hP j).1
  have hE : ∀ j, blockEuler (polyBlock m j) P = (k j : ℝ) • P := fun j => (hP j).2
  have hd := polyBlock_disjoint m
  obtain ⟨q, hq⟩ : ∃ q, q = cliffordPolynomialCoordinate (polyDim m)
      (blockPositionMonomial (polyBlock m) σ P) s := ⟨_, rfl⟩
  rw [← hq]
  refine sq_le_prod_mul_integral_polySphere m _ (fun _ => sq_nonneg _)
    (fun p => eval (polySpherePoint m p) q) (continuous_eval_polySpherePoint q) (fun j p => ?_) p
  have hh := polySlice_coordinate_mem_scalarHarmonicSubmodule j
    (blockDirac_blockDirac_blockPositionMonomial _ hd k hD hE σ j)
    (blockEuler_blockPositionMonomial _ hd k hE σ j) s (polySpherePoint m p)
  rw [← hq] at hh
  have h := sq_scalarSphereRestrict_le hh (p j)
  have hr : ∀ η : unitSphere (m j),
      scalarSphereRestrict (m j) (polySlice m j (polySpherePoint m p) q) η =
        eval (polySpherePoint m (Function.update p j η)) q := fun η => by
    change eval (euclideanSpaceEquiv (m j) η) (polySlice m j
      (polyFlattenEquiv m fun j => euclideanSpaceEquiv (m j) (p j)) q) = _
    rw [eval_polySlice, polySpherePoint_update]
  simpa only [hr, Function.update_eq_self] using h

/-- **The `L₂(S; V)` norm of a restricted polynomial** is the integral of the sum of the squares
of its coordinates: `‖P|_S‖² = ∫_S ∑_s q_s(ω)² dΣ(ω)`. -/
theorem norm_polySphereRestrictL2_sq (P : CliffordPolynomial (polyDim m)) :
    ‖polySphereRestrictL2 m P‖ ^ 2 =
      ∫ p, ∑ s, eval (polySpherePoint m p) (cliffordPolynomialCoordinate (polyDim m) P s) ^ 2
        ∂polySphereMeasure m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [polySphereContinuousL2_ae_eq (polySphereRestrictCoord m P)] with p hp
  change inner ℝ (polySphereContinuousL2 m (polySphereRestrictCoord m P) p)
    (polySphereContinuousL2 m (polySphereRestrictCoord m P) p) = _
  rw [hp, inner_cliffordCoordinatesEuclideanEquiv]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [polySphereRestrictCoord_apply, polySphereRestrict,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, sq]

/-- **The pointwise bound for a piece**: for `P ∈ M⁺_{(k)}`, the coordinates of `x^σ P` satisfy
`∑_s q_s(ω)² ≤ ∏_j (dim H_{k_j+σ_j}(m_j)/σ_{m_j}) ‖(x^σ P)|_S‖²` on `S = ∏_j S^{m_j−1}`
([DSS92, II.2.3, p. 237, the bound behind Lemma 2.3.1]). -/
theorem sum_sq_eval_polySpherePoint_piece_le {k : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)} (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k)
    (σ : Fin N → Bool) (p : PolySphere m) :
    ∑ s, eval (polySpherePoint m p) (cliffordPolynomialCoordinate (polyDim m)
        (blockPositionMonomial (polyBlock m) σ P) s) ^ 2 ≤
      (∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat) ^ 2) *
        ‖polySphereRestrictL2 m (blockPositionMonomial (polyBlock m) σ P)‖ ^ 2 := by
  have hint : ∀ q : MvPolynomial (Fin (polyDim m)) ℝ,
      Integrable (fun p' => eval (polySpherePoint m p') q ^ 2) (polySphereMeasure m) := fun q =>
    ((continuous_eval_polySpherePoint q).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [norm_polySphereRestrictL2_sq, integral_finsetSum _ fun s _ => hint _, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => sq_eval_polySpherePoint_coordinate_piece_le hP σ s p

end Pieces

/-! ## The pointwise bound for `Π_{(k)}` -/

section Projection

variable {N : ℕ} {m : Fin N → ℕ}

/-- The constant `∑_σ ∏_j √(dim H_{k_j+σ_j}(m_j)/σ_{m_j})` of the pointwise bound for `Π_{(k)}`
on `S = ∏_j S^{m_j−1}`. -/
def polySupConst (m : Fin N → ℕ) (k : Fin N → ℕ) : ℝ :=
  ∑ σ : Fin N → Bool, ∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat)

theorem polySupConst_nonneg (k : Fin N → ℕ) : 0 ≤ polySupConst m k :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Value of the continuous restriction, coordinatewise. -/
theorem polySphereRestrictCoord_apply_apply (P : CliffordPolynomial (polyDim m))
    (p : PolySphere m) (s : Finset (Fin (polyDim m))) :
    polySphereRestrictCoord m P p s =
      eval (polySpherePoint m p) (cliffordPolynomialCoordinate (polyDim m) P s) := by
  rw [polySphereRestrictCoord_apply, polySphereRestrict,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]

/-- `ω ↦ P(ρ_1 ω_1, …, ρ_N ω_N)` for `P` of degree `d_j` in the block `j` is
`∏_j ρ_j^{d_j} P(ω)`, as continuous coordinate functions. -/
theorem polySphereRadialRestrictCoord_of_blockEuler (ρ : Fin N → ℝ) {d : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)}
    (hE : ∀ j, blockEuler (polyBlock m j) P = (d j : ℝ) • P) :
    polySphereRadialRestrictCoord m ρ P = (∏ j, ρ j ^ d j) • polySphereRestrictCoord m P :=
  ContinuousMap.ext fun q => by
    simp only [polySphereRadialRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.coe_mk, ContinuousMap.smul_apply, polySphereRestrictCoord_apply,
      polySphereRestrict, cliffordPolynomialRealize_polySphereRadialPoint hE, map_smul]

/-- **At radii `ρ_j`, `Π_{(k)} f = ∑_σ ω^σ P_σ(ω)` on `S`** with `P_σ ∈ M⁺_{(k)}`: the pieces
`r^{2i} x^σ P` of `Π_{(k)} f` are homogeneous in each block, so their radial factors are
constants there. -/
theorem exists_polySphereRadialRestrictCoord_polyaxialProjection (hm : ∀ j, 0 < m j)
    (ρ : Fin N → ℝ) (k : Fin N → ℕ) (f : CliffordPolynomial (polyDim m)) :
    ∃ P : (Fin N → Bool) → CliffordPolynomial (polyDim m),
      (∀ σ, P σ ∈ blockMonogenicSubmodule (polyBlock m) k) ∧
      polySphereRadialRestrictCoord m ρ (polyaxialProjection (polyBlock m) k f) =
        ∑ σ, polySphereRestrictCoord m (blockPositionMonomial (polyBlock m) σ (P σ)) := by
  classical
  have hcongr : ∀ i σ Q, polySphereRestrictCoord m (polyaxialFischerPiece (polyBlock m) i σ Q) =
      polySphereRestrictCoord m (blockPositionMonomial (polyBlock m) σ Q) := fun i σ Q =>
    ContinuousMap.ext fun p => by
      rw [polySphereRestrictCoord_apply, polySphereRestrictCoord_apply,
        polySphereRestrict_polyaxialFischerPiece]
  have hmem := polyaxialProjection_mem (polyBlock_disjoint m) (polyBlock_nonempty hm) k f
  obtain ⟨P, hP, h⟩ : ∃ P : (Fin N → Bool) → CliffordPolynomial (polyDim m),
      (∀ σ, P σ ∈ blockMonogenicSubmodule (polyBlock m) k) ∧
      polySphereRadialRestrictCoord m ρ (polyaxialProjection (polyBlock m) k f) =
        ∑ σ, polySphereRestrictCoord m (polyaxialFischerPiece (polyBlock m) 0 σ (P σ)) := by
    refine Submodule.iSup_induction _ (motive := fun g => ∃ P : (Fin N → Bool) →
      CliffordPolynomial (polyDim m), (∀ σ, P σ ∈ blockMonogenicSubmodule (polyBlock m) k) ∧
      polySphereRadialRestrictCoord m ρ g =
        ∑ σ, polySphereRestrictCoord m (polyaxialFischerPiece (polyBlock m) 0 σ (P σ)))
      hmem (fun t g hg => ?_) ⟨0, fun _ => zero_mem _, by simp⟩ (fun g g' ⟨P, hP, h⟩
        ⟨P', hP', h'⟩ => ⟨P + P', fun σ => add_mem (hP σ) (hP' σ), by
          simp only [map_add, h, h', Pi.add_apply, Finset.sum_add_distrib]⟩)
    obtain ⟨Q, hQ, rfl⟩ := hg
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∏ j, ρ j ^ (2 * t.1 j + (t.2 j).toNat + k j) := ⟨_, rfl⟩
    refine ⟨fun σ => if σ = t.2 then c • Q else 0, fun σ => ?_, ?_⟩
    · dsimp only
      split_ifs <;> first | exact Submodule.smul_mem _ _ hQ | exact zero_mem _
    · rw [polySphereRadialRestrictCoord_of_blockEuler ρ
        (d := fun j => 2 * t.1 j + (t.2 j).toNat + k j)
        (blockEuler_polyaxialFischerPiece (polyBlock_disjoint m) k (fun j => (hQ j).2) t.1 t.2)]
      simp only [apply_ite, map_zero, map_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hcongr, hc]
  exact ⟨P, hP, h.trans (Finset.sum_congr rfl fun σ _ => hcongr 0 σ (P σ))⟩

/-- **The pointwise bound for `Π_{(k)}` at radii `ρ_1, …, ρ_N`** ([DSS92, II.2.3, p. 237, the
estimate behind Theorem 2.3.3]), `m_j ≥ 1`: for every polynomial `f` and `ω ∈ S`, the coordinate
vector of `(Π_{(k)} f)(ρ_1 ω_1, …, ρ_N ω_N)` has Euclidean norm at most
`∑_σ ∏_j √(dim H_{k_j+σ_j}(m_j)/σ_{m_j}) ‖f(ρ_1·, …, ρ_N·)|_S‖_{L₂(S; V)}`. The pieces `ω^σ P_σ`
are mutually orthogonal, so each has norm at most `‖Π_{(k)} f(ρ·)|_S‖ ≤ ‖f(ρ·)|_S‖`, and each is
bounded pointwise by `sum_sq_eval_polySpherePoint_piece_le`. -/
theorem norm_polySphereRadialRestrictCoord_polyaxialProjection_le (hm : ∀ j, 0 < m j)
    (ρ : Fin N → ℝ) (k : Fin N → ℕ) (f : CliffordPolynomial (polyDim m)) (p : PolySphere m) :
    ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
        (polySphereRadialRestrictCoord m ρ (polyaxialProjection (polyBlock m) k f) p)‖ ≤
      polySupConst m k * ‖polySphereRadialRestrictL2 m ρ f‖ := by
  classical
  obtain ⟨P, hP, hsum⟩ := exists_polySphereRadialRestrictCoord_polyaxialProjection hm ρ k f
  obtain ⟨u, hu_def⟩ : ∃ u : (Fin N → Bool) → PolySphereL2 m,
      u = fun σ => polySphereRestrictL2 m (blockPositionMonomial (polyBlock m) σ (P σ)) :=
    ⟨_, rfl⟩
  have hu : polySphereRadialRestrictL2 m ρ (polyaxialProjection (polyBlock m) k f) =
      ∑ σ, u σ := by
    simp only [hu_def, polySphereRadialRestrictL2, polySphereRestrictL2, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, hsum, map_sum]
  have hproj : ‖∑ σ, u σ‖ ≤ ‖polySphereRadialRestrictL2 m ρ f‖ := by
    rw [← hu, ← starProjection_polySphereRadialRestrictL2 hm]
    exact Submodule.norm_starProjection_apply_le _ _
  have hmemσ : ∀ σ, u σ ∈ polySpherePieceL2 m σ k := fun σ =>
    mem_polySpherePieceL2.2 ⟨P σ, hP σ, by rw [hu_def]⟩
  have hσ : ∀ σ, ‖u σ‖ ≤ ‖∑ τ, u τ‖ := fun σ => by
    have hin : inner ℝ (∑ τ, u τ) (u σ) = ‖u σ‖ ^ 2 := by
      rw [sum_inner, Finset.sum_eq_single σ (fun τ _ hτ =>
        Submodule.isOrtho_iff_inner_eq.1 (polySpherePieceL2_isOrtho hm (Or.inl hτ)) _ (hmemσ τ) _
          (hmemσ σ)) (by simp), real_inner_self_eq_norm_sq]
    have := real_inner_le_norm (∑ τ, u τ) (u σ)
    rw [hin] at this
    nlinarith [norm_nonneg (u σ), norm_nonneg (∑ τ, u τ)]
  have hC : ∀ σ : Fin N → Bool,
      0 ≤ ∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat) := fun σ =>
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hw : ∀ σ, ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
      (polySphereRestrictCoord m (blockPositionMonomial (polyBlock m) σ (P σ)) p)‖ ≤
      (∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat)) * ‖u σ‖ := fun σ => by
    have h := sum_sq_eval_polySpherePoint_piece_le (hP σ) σ p
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (hC σ) (norm_nonneg _)) two_ne_zero,
      ← real_inner_self_eq_norm_sq, inner_cliffordCoordinatesEuclideanEquiv]
    simp only [polySphereRestrictCoord_apply_apply, ← sq]
    rw [mul_pow, ← Finset.prod_pow, hu_def]
    exact h
  calc ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
        (polySphereRadialRestrictCoord m ρ (polyaxialProjection (polyBlock m) k f) p)‖
      = ‖∑ σ, cliffordCoordinatesEuclideanEquiv (polyDim m)
          (polySphereRestrictCoord m (blockPositionMonomial (polyBlock m) σ (P σ)) p)‖ := by
        rw [hsum, ContinuousMap.coe_sum, Finset.sum_apply, map_sum]
    _ ≤ ∑ σ, ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
          (polySphereRestrictCoord m (blockPositionMonomial (polyBlock m) σ (P σ)) p)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ σ : Fin N → Bool, (∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat)) *
          ‖polySphereRadialRestrictL2 m ρ f‖ :=
        Finset.sum_le_sum fun σ _ => (hw σ).trans
          (mul_le_mul_of_nonneg_left ((hσ σ).trans hproj) (hC σ))
    _ = polySupConst m k * ‖polySphereRadialRestrictL2 m ρ f‖ := by
        rw [polySupConst, Finset.sum_mul]

/-- **The pointwise bound for `Π_{(k)}` on `S`** ([DSS92, II.2.3, p. 237]): the radii `1` of
`norm_polySphereRadialRestrictCoord_polyaxialProjection_le`. -/
theorem norm_polySphereRestrictCoord_polyaxialProjection_le (hm : ∀ j, 0 < m j)
    (k : Fin N → ℕ) (f : CliffordPolynomial (polyDim m)) (p : PolySphere m) :
    ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
        (polySphereRestrictCoord m (polyaxialProjection (polyBlock m) k f) p)‖ ≤
      polySupConst m k * ‖polySphereRestrictL2 m f‖ := by
  have h1 : ∀ P : CliffordPolynomial (polyDim m),
      polySphereRadialRestrictCoord m (fun _ => 1) P = polySphereRestrictCoord m P := fun P =>
    ContinuousMap.ext fun q => by
      simp [polySphereRadialRestrictCoord, polySphereRadialPoint_one, polySphereRestrict]
  have h := norm_polySphereRadialRestrictCoord_polyaxialProjection_le hm (fun _ => 1) k f p
  rwa [h1, polySphereRadialRestrictL2_one] at h

end Projection

end CliffordAnalysis
