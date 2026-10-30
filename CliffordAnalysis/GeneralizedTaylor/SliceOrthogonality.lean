/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.BasisSlice
public import CliffordAnalysis.GeneralizedTaylor.AxisPolynomial
public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicBasis
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialHilbertSum

/-!
# `Π(k)` acts for `y` fixed, and its degrees are orthogonal on the spheres `{(ρω, y)}`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: [DSS92, II.5.2, Definition 5.2.1, p. 269] extends the
projection `D(k)` onto spherical degree `k` in `x` to functions on `Ω` by applying it on each sphere
`{(ρω, y)}`, `(ρ, y)` fixed. On polynomials (`Π(k) = blockProjection (twoBlocks a b) 0 k`) this
file proves the two facts behind that reading: `Π(k)` acts for `y` fixed, and the spherical degrees
are orthogonal on every such sphere.

* `blockProjection_freezeSecondPoly` — **`Π(k) σ_y = σ_y Π(k)`**, `σ_y` the substitution of the
  constants `y` for the second block (`GeneralizedTaylor/BasisSlice.lean`).
* `blockProjection_realize_append_eq` — **`(Π(k)P)(·, y)` depends only on `P(·, y)`**.
* `hermiteInner_polyaxialProjection_eq_zero`, `hermiteInner_blockProjection_eq_zero` — `Π_{(k)}` and
  `Π_{(l)}`, `(k) ≠ (l)`, and `Π(j)` and `Π(k)`, `j ≠ k` (on homogeneous polynomials), are
  orthogonal for the Gaussian pairing, from `hermiteInner_sepPiece_eq_zero`.
* `exists_sum_blockProjection_slice` — on the slice `y`, `Π(j) P` is a finite sum of polynomials of
  `T_j` free of `y` and homogeneous in `x`.
* `integral_conj_mul_blockProjection_eq_zero` — **orthogonality on the spheres `{(ρω, y)}`**: for
  `j ≠ k`, `∫_{S^{a−1}} (Π(j)P)(ρω, y)‾ (Π(k)Q)(ρω, y) dσ(ω) = 0`.
* helpers: `freezeSecondPoly_polynomialScalarMul`, `freezeSecond_blockRadiusSq_firstBlock`,
  `freezeSecondPoly_blockPosition_firstBlock`, `polyaxialFischerPiece_twoBlocks_eq_sepPiece`,
  `hermiteInner_finset_sum_left`, `hermiteInner_finset_sum_right`,
  `blockComponent_firstBlock_eq_zero_of_mem_homogeneous`, `blockEuler_secondBlock_freezeSecondPoly`,
  `cliffordPolynomialRealize_append_smul`.

## Deviations from the source

The source states neither fact; it applies the one-sphere decomposition of II.1.3.4 at each
`(ρ, y)`. Here the orthogonality on a sphere `{(ρω, y)}` with values in `Cl_{0,a+b}` is reduced, by
freezing `y`, to the pairing on `S^{a−1} × S^{b−1}` of polynomials free of `y`, and so to the
Gaussian pairing on `ℝ^{a+b}`. The integral is Clifford-valued, in coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

/-! ## `Π(k)` commutes with freezing `y` -/

/-- `σ_y (g F) = (σ_y g)(σ_y F)` for a scalar polynomial `g`. -/
theorem freezeSecondPoly_polynomialScalarMul (y : EuclideanPoint b)
    (g : MvPolynomial (Fin (a + b)) ℝ) (P : CliffordPolynomial (a + b)) :
    freezeSecondPoly y (polynomialScalarMul g P) =
      polynomialScalarMul (freezeSecond y g) (freezeSecondPoly y P) := by
  induction P using TensorProduct.inductionOn with
  | tmul A p =>
    change freezeSecondPoly y (polynomialScalarMul g (CliffordPolynomial.tmul A p)) =
      polynomialScalarMul (freezeSecond y g) (freezeSecondPoly y (CliffordPolynomial.tmul A p))
    rw [polynomialScalarMul_tmul, freezeSecondPoly_tmul, freezeSecondPoly_tmul,
      polynomialScalarMul_tmul, map_mul]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem freezeSecond_blockRadiusSq_firstBlock (y : EuclideanPoint b) :
    freezeSecond (a := a) y (blockRadiusSq (firstBlock a b)) = blockRadiusSq (firstBlock a b) := by
  simp only [blockRadiusSq, firstBlock, Finset.sum_map, Fin.castAddEmb_apply, map_sum, map_pow,
    freezeSecond_X_castAdd]

theorem freezeSecondPoly_blockPosition_firstBlock (y : EuclideanPoint b)
    (P : CliffordPolynomial (a + b)) :
    freezeSecondPoly y (blockPosition (firstBlock a b) P) =
      blockPosition (firstBlock a b) (freezeSecondPoly y P) := by
  simp only [blockPosition_apply, firstBlock, Finset.sum_map, Fin.castAddEmb_apply, map_sum,
    map_smul, polynomialCoordinateMultiplication_castAdd_freezeSecondPoly]

/-- **`Π(k) σ_y = σ_y Π(k)`**: freezing `y` commutes with the projection onto spherical degree `k`
in `x` ([DSS92, II.5.2, Definition 5.2.1, p. 269, `D(k)` applied for `(ρ, y)` fixed]). -/
theorem blockProjection_freezeSecondPoly (ha : 0 < a) (hb : 0 < b) (y : EuclideanPoint b)
    (k : ℕ) (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (freezeSecondPoly y P) =
      freezeSecondPoly y (blockProjection (twoBlocks a b) 0 k P) := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hne : ∀ _ : Fin 1, (twoBlocks a b 0).Nonempty := fun _ => twoBlocks_nonempty ha hb 0
  refine polyaxialFischer_induction hdisj hne (motive := fun P =>
    blockProjection (twoBlocks a b) 0 k (freezeSecondPoly y P) =
      freezeSecondPoly y (blockProjection (twoBlocks a b) 0 k P))
    (fun i s l F hF => ?_) (by simp) (fun P Q hP hQ => by simp only [map_add, hP, hQ]) P
  have hi : i = Finsupp.single 0 (i 0) := by
    refine Finsupp.ext fun j => ?_
    rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  have hs : s = fun _ => s 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have hpiece : ∀ G, polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s G =
      polynomialScalarMul (blockRadiusSq (twoBlocks a b 0) ^ i 0)
        ((blockPosition (twoBlocks a b 0))^[(s 0).toNat] G) := fun G => by
    rw [hi, hs, polyaxialFischerPiece_singleBlock, Finsupp.single_eq_same]
  have hfr : freezeSecondPoly y
      (polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s F) =
      polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s (freezeSecondPoly y F) := by
    rw [hpiece, hpiece, freezeSecondPoly_polynomialScalarMul, map_pow]
    change polynomialScalarMul (freezeSecond y (blockRadiusSq (firstBlock a b)) ^ i 0) _ =
      polynomialScalarMul (blockRadiusSq (firstBlock a b) ^ i 0) _
    rw [freezeSecond_blockRadiusSq_firstBlock]
    congr 1
    generalize (s 0).toNat = e
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change freezeSecondPoly y (blockPosition (firstBlock a b) _) =
        blockPosition (firstBlock a b) _
      rw [freezeSecondPoly_blockPosition_firstBlock, ih]
  have hl : l = fun _ => l 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have hF' : freezeSecondPoly y F ∈
      blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) l := by
    rw [hl] at hF ⊢; exact freezeSecondPoly_mem y hF
  rw [hfr]
  simp only [blockProjection]
  rw [polyaxialProjection_piece hdisj hne _ l i s hF',
    polyaxialProjection_piece hdisj hne _ l i s hF]
  split_ifs
  · exact hfr.symm
  · simp

/-- **`Π(k) P` on the slice `y` depends only on `P` on that slice** ([DSS92, II.5.2,
Definition 5.2.1, p. 269]): if `P(x, y) = Q(x, y)` for every `x`, then
`(Π(k) P)(x, y) = (Π(k) Q)(x, y)` for every `x`. -/
theorem blockProjection_realize_append_eq (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    {P Q : CliffordPolynomial (a + b)} {y : EuclideanPoint b}
    (hPQ : ∀ x : EuclideanPoint a, cliffordPolynomialRealize (a + b) P (Fin.append x y) =
      cliffordPolynomialRealize (a + b) Q (Fin.append x y))
    (x : EuclideanPoint a) :
    cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k P) (Fin.append x y) =
      cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
        (Fin.append x y) := by
  have hsl : blockSlice y P = blockSlice y Q := funext fun x => by
    rw [blockSlice_apply, blockSlice_apply, cliffordCoordinates_apply, cliffordCoordinates_apply,
      hPQ x]
  have hfr : freezeSecondPoly y P = freezeSecondPoly y Q := by
    refine cliffordPolynomialRealize_injective (a + b) (funext fun z => ?_)
    rw [← Fin.append_castAdd_natAdd (f := z)]
    have h := congrFun ((blockSlice_freezeSecondPoly y (fun j => z (Fin.natAdd a j)) P).trans
      (hsl.trans (blockSlice_freezeSecondPoly y (fun j => z (Fin.natAdd a j)) Q).symm))
      (fun i => z (Fin.castAdd b i))
    rw [blockSlice_apply, blockSlice_apply, cliffordCoordinates_apply,
      cliffordCoordinates_apply] at h
    exact (euclideanCliffordCoordinateEquiv (a + b)).injective h
  have key : ∀ R : CliffordPolynomial (a + b),
      blockSlice y (blockProjection (twoBlocks a b) 0 k R) =
      blockSlice y (blockProjection (twoBlocks a b) 0 k (freezeSecondPoly y R)) := fun R => by
    rw [blockProjection_freezeSecondPoly ha hb, blockSlice_freezeSecondPoly]
  have h := congrFun ((key P).trans (hfr ▸ (key Q).symm)) x
  rw [blockSlice_apply, blockSlice_apply, cliffordCoordinates_apply,
    cliffordCoordinates_apply] at h
  exact (euclideanCliffordCoordinateEquiv (a + b)).injective h

/-! ## Gaussian orthogonality of different spherical degrees in `x` -/

/-- A two-block Fischer piece in the notation of `sepPiece`. -/
theorem polyaxialFischerPiece_twoBlocks_eq_sepPiece (i : Fin 2 →₀ ℕ) (s : Fin 2 → Bool) :
    polyaxialFischerPiece (twoBlocks a b) i s = sepPiece a b (i 0) (i 1) (s 0) (s 1) := by
  have hi : i = Finsupp.single 0 (i 0) + Finsupp.single 1 (i 1) := by
    refine Finsupp.ext fun j => ?_
    fin_cases j <;> simp
  have hs : s = ![s 0, s 1] := funext fun j => by fin_cases j <;> rfl
  rw [sepPiece, ← hi, ← hs]

/-- **`Π_{(k)} ⊥ Π_{(l)}` for the Gaussian pairing**, `(k) ≠ (l)`, two blocks. -/
theorem hermiteInner_polyaxialProjection_eq_zero (ha : 0 < a) (hb : 0 < b) {κ μ : Fin 2 → ℕ}
    (h : κ ≠ μ) (A B : CliffordPolynomial (a + b)) :
    hermiteInner (polyaxialProjection (twoBlocks a b) κ A)
      (polyaxialProjection (twoBlocks a b) μ B) = 0 := by
  have hdisj := twoBlocks_disjoint a b
  have hne := twoBlocks_nonempty ha hb
  refine polyaxialFischer_induction hdisj hne (motive := fun A =>
    hermiteInner (polyaxialProjection (twoBlocks a b) κ A)
      (polyaxialProjection (twoBlocks a b) μ B) = 0) (fun i s l P hP => ?_)
    (by rw [map_zero, hermiteInner_zero_left])
    (fun A A' hA hA' => by rw [map_add, hermiteInner_add_left, hA, hA', add_zero]) A
  rw [polyaxialProjection_piece hdisj hne κ l i s hP]
  split_ifs with hl
  swap
  · exact hermiteInner_zero_left _
  subst hl
  refine polyaxialFischer_induction hdisj hne (motive := fun B =>
    hermiteInner (polyaxialFischerPiece (twoBlocks a b) i s P)
      (polyaxialProjection (twoBlocks a b) μ B) = 0) (fun i' s' l' Q hQ => ?_)
    (by rw [map_zero, hermiteInner_zero_right])
    (fun B B' hB hB' => by rw [map_add, hermiteInner_add_right, hB, hB', add_zero]) B
  rw [polyaxialProjection_piece hdisj hne μ l' i' s' hQ]
  split_ifs with hl'
  swap
  · exact hermiteInner_zero_right _
  subst hl'
  rw [polyaxialFischerPiece_twoBlocks_eq_sepPiece, polyaxialFischerPiece_twoBlocks_eq_sepPiece]
  refine hermiteInner_sepPiece_eq_zero ha hb (mem_separatelyMonogenicSubmodule_of_mem hP)
    (mem_separatelyMonogenicSubmodule_of_mem hQ) fun he => h ?_
  funext j
  fin_cases j
  · exact (Prod.mk.inj he).1
  · exact (Prod.mk.inj he).2

theorem hermiteInner_finset_sum_left {ι : Type*} (t : Finset ι)
    (A : ι → CliffordPolynomial (a + b)) (B : CliffordPolynomial (a + b)) :
    hermiteInner (∑ i ∈ t, A i) B = ∑ i ∈ t, hermiteInner (A i) B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hermiteInner_zero_left]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hermiteInner_add_left, ih]

theorem hermiteInner_finset_sum_right {ι : Type*} (t : Finset ι)
    (A : CliffordPolynomial (a + b)) (B : ι → CliffordPolynomial (a + b)) :
    hermiteInner A (∑ i ∈ t, B i) = ∑ i ∈ t, hermiteInner A (B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hermiteInner_zero_right]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hermiteInner_add_right, ih]

/-- **`Π(j) ⊥ Π(k)` for the Gaussian pairing**, `j ≠ k`, on homogeneous polynomials: each is the
finite sum of the `Π_{(j, k₂)}`, resp. `Π_{(k, l₂)}`. -/
theorem hermiteInner_blockProjection_eq_zero (ha : 0 < a) (hb : 0 < b) {j k : ℕ} (hjk : j ≠ k)
    {d e : ℕ} {A B : CliffordPolynomial (a + b)} (hA : A ∈ homogeneousCliffordSubmodule (a + b) d)
    (hB : B ∈ homogeneousCliffordSubmodule (a + b) e) :
    hermiteInner (blockProjection (twoBlocks a b) 0 j A)
      (blockProjection (twoBlocks a b) 0 k B) = 0 := by
  rw [blockProjection_twoBlocks_eq_sum_range ha hb j hA,
    blockProjection_twoBlocks_eq_sum_range ha hb k hB, hermiteInner_finset_sum_left]
  refine Finset.sum_eq_zero fun k₁ _ => ?_
  rw [hermiteInner_finset_sum_right]
  refine Finset.sum_eq_zero fun k₂ _ => ?_
  exact hermiteInner_polyaxialProjection_eq_zero ha hb (fun h => hjk (by simpa using congrFun h 0))
    _ _

/-! ## Orthogonality on the spheres `{(ρω, y)}` -/

/-- A homogeneous polynomial of degree `e` has no part of `x`-degree above `e`. -/
theorem blockComponent_firstBlock_eq_zero_of_mem_homogeneous {e k : ℕ}
    {f : CliffordPolynomial (a + b)} (hf : f ∈ homogeneousCliffordSubmodule (a + b) e)
    (hk : e < k) : blockComponent (firstBlock a b) k f = 0 := by
  have hE := polynomialEuler_eq_nsmul_of_mem_homogeneous hf
  rw [polynomialEuler_eq_blockEuler_add firstBlock_disjoint_secondBlock
    firstBlock_union_secondBlock,
    ← Nat.cast_smul_eq_nsmul ℝ] at hE
  have h1 := congrArg (blockComponent (firstBlock a b) k) hE
  rw [map_add, blockComponent_blockEuler, blockComponent_blockEuler, blockEuler_blockComponent,
    map_smul] at h1
  refine eq_zero_of_blockEuler_eq_smul_of_neg (S := secondBlock a b) (c := (e : ℝ) - k)
    (by have : (e : ℝ) < k := by exact_mod_cast hk
        linarith) ?_
  calc _ = (e : ℝ) • blockComponent (firstBlock a b) k f -
        (k : ℝ) • blockComponent (firstBlock a b) k f := by
        rw [← h1]; abel
    _ = _ := by module

/-- `E_y` vanishes on a polynomial free of `y`. -/
theorem blockEuler_secondBlock_freezeSecondPoly (y : EuclideanPoint b)
    (P : CliffordPolynomial (a + b)) :
    blockEuler (secondBlock a b) (freezeSecondPoly y P) = 0 := by
  rw [blockEuler_apply]
  simp only [secondBlock, Finset.sum_map, Fin.natAddEmb_apply,
    polynomialPartialDerivative_freezeSecondPoly, map_zero, Finset.sum_const_zero]

/-- **A polynomial of `T_j` on the slice `y`** is a finite sum of polynomials `H_m` of `T_j` free of
`y`, homogeneous of degree `m` in `x`: `(Π(j) P)(x, y) = ∑_m H_m(x, y')` for every `y'`. -/
theorem exists_sum_blockProjection_slice (ha : 0 < a) (hb : 0 < b) (j : ℕ)
    (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b) :
    ∃ (D : ℕ) (H : ℕ → CliffordPolynomial (a + b)),
      (∀ m, H m ∈ homogeneousCliffordSubmodule (a + b) m) ∧
      (∀ m, blockProjection (twoBlocks a b) 0 j (H m) = H m) ∧
      (∀ m, blockEuler (firstBlock a b) (H m) = (m : ℝ) • H m) ∧
      (∀ m, blockEuler (secondBlock a b) (H m) = ((0 : ℕ) : ℝ) • H m) ∧
      ∀ (x : EuclideanPoint a) (y' : EuclideanPoint b),
        cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 j P)
            (Fin.append x y) =
          ∑ m ∈ Finset.range (D + 1),
            cliffordPolynomialRealize (a + b) (H m) (Fin.append x y') := by
  set G := freezeSecondPoly y (blockProjection (twoBlocks a b) 0 j P) with hG
  have hGj : blockProjection (twoBlocks a b) 0 j G = G := by
    rw [hG, blockProjection_freezeSecondPoly ha hb, blockProjection_twoBlocks_blockProjection ha hb]
    simp only [↓reduceIte]
  have hGy : blockEuler (secondBlock a b) G = 0 := blockEuler_secondBlock_freezeSecondPoly y _
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent G
  refine ⟨N, fun m => blockComponent (firstBlock a b) m G, fun m => ?_, fun m => ?_, fun m => ?_,
    fun m => ?_, fun x y' => ?_⟩
  · refine mem_homogeneous_of_polynomialEuler_eq ?_
    rw [polynomialEuler_eq_blockEuler_add firstBlock_disjoint_secondBlock
      firstBlock_union_secondBlock, blockEuler_blockComponent, ← blockComponent_blockEuler, hGy,
      map_zero, add_zero]
  · rw [blockComponent_blockProjection_comm ha hb, hGj]
  · exact blockEuler_blockComponent _ _ _
  · rw [← blockComponent_blockEuler, hGy, map_zero, Nat.cast_zero, zero_smul]
  · have hsum : ∑ m ∈ Finset.range (N + 1), blockComponent (firstBlock a b) m G = G := by
      refine sum_blockComponent fun k hk => ?_
      conv_lhs => rw [← hN N le_rfl]
      rw [map_sum]
      exact Finset.sum_eq_zero fun e he => blockComponent_firstBlock_eq_zero_of_mem_homogeneous
        (cliffordHomogeneousComponent_mem e G) (by simp at he; omega)
    have hsl := congrFun (blockSlice_freezeSecondPoly y y'
      (blockProjection (twoBlocks a b) 0 j P)) x
    rw [blockSlice_apply, blockSlice_apply, cliffordCoordinates_apply,
      cliffordCoordinates_apply] at hsl
    rw [← (euclideanCliffordCoordinateEquiv (a + b)).injective hsl, ← hG]
    conv_lhs => rw [← hsum]
    rw [map_sum, Finset.sum_apply]

/-- A polynomial free of `y` and homogeneous of degree `m` in `x`, on `(ρ x, y')`. -/
theorem cliffordPolynomialRealize_append_smul {H : CliffordPolynomial (a + b)} {m : ℕ}
    (hx : blockEuler (firstBlock a b) H = (m : ℝ) • H)
    (hy : blockEuler (secondBlock a b) H = ((0 : ℕ) : ℝ) • H) (ρ : ℝ) (u : EuclideanPoint a)
    (y' : EuclideanPoint b) :
    cliffordPolynomialRealize (a + b) H (Fin.append (ρ • u) y') =
      ρ ^ m • cliffordPolynomialRealize (a + b) H (Fin.append u 0) := by
  have h1 := cliffordPolynomialRealize_blockScale_of_blockEuler _ hx ρ (Fin.append u y')
  have h2 := cliffordPolynomialRealize_blockScale_of_blockEuler _ hy 0 (Fin.append u y')
  rw [blockScale_firstBlock_append] at h1
  rw [blockScale_secondBlock_append, zero_smul, pow_zero, one_smul] at h2
  rw [h1, h2]

/-- **Different spherical degrees in `x` are orthogonal on every sphere `{(ρω, y)}`**
([DSS92, II.5.2, Definition 5.2.1, p. 269, with II.1.3.4]): for `j ≠ k`,
`∫_{S^{a−1}} (Π(j)P)(ρω, y)‾ (Π(k)Q)(ρω, y) dσ(ω) = 0`, in coordinates. Freezing `y` and splitting
by degree in `x` reduces it to polynomials free of `y`, for which the integral is a multiple of the
pairing on `S^{a−1} × S^{b−1}`, hence of the Gaussian pairing
(`hermiteInner_blockProjection_eq_zero`). -/
theorem integral_conj_mul_blockProjection_eq_zero (ha : 0 < a) (hb : 0 < b) {j k : ℕ}
    (hjk : j ≠ k) (P Q : CliffordPolynomial (a + b)) (ρ : ℝ) (y : EuclideanPoint b) :
    ∫ ω, euclideanCliffordCoordinateEquiv (a + b)
        (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 j P)
          (Fin.append (ρ • euclideanSpaceEquiv a ω) y)) *
        cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
          (Fin.append (ρ • euclideanSpaceEquiv a ω) y)) ∂sphereMeasure a = 0 := by
  obtain ⟨D, H, hH, hHj, hHx, hHy, hHs⟩ := exists_sum_blockProjection_slice ha hb j P y
  obtain ⟨D', K, hK, hKk, hKx, hKy, hKs⟩ := exists_sum_blockProjection_slice ha hb k Q y
  set F : ℕ → ℕ → unitSphere a → EuclideanCliffordCoordinates (a + b) := fun m n ω =>
    euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) (H m)
        (Fin.append (euclideanSpaceEquiv a ω) 0)) *
      cliffordPolynomialRealize (a + b) (K n) (Fin.append (euclideanSpaceEquiv a ω) 0)) with hF
  have hcont : ∀ m n, Continuous (F m n) := fun m n => by
    have hp : Continuous fun ω : unitSphere a =>
        (Fin.append (euclideanSpaceEquiv a ω) 0 : EuclideanPoint (a + b)) := by
      refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact (continuous_apply i).comp ((euclideanSpaceEquiv a).continuous.comp
          continuous_subtype_val)
      · simp only [Fin.append_right]
        exact continuous_const
    exact (continuous_coordinates_conj_mul_realize (H m) (K n)).comp hp
  -- each term vanishes
  have hterm : ∀ m n, ∫ ω, F m n ω ∂sphereMeasure a = 0 := by
    intro m n
    have hh := hermiteInner_blockProjection_eq_zero ha hb hjk (hH m) (hK n)
    rw [hHj, hKk] at hh
    have hbi := (hermiteInner_eq_zero_iff_biSphereInner_eq_zero ha hb (hHx m) (hHy m) (hKx n)
      (hKy n)).1 hh
    rw [biSphereInner, LinearEquiv.map_eq_zero_iff, biSphereMeasure] at hbi
    have hfst : ∀ p : unitSphere a × unitSphere b, euclideanCliffordCoordinateEquiv (a + b)
        (cliffordConj (biSphereRestrict (H m) p) * biSphereRestrict (K n) p) = F m n p.1 := by
      intro p
      have h1 := cliffordPolynomialRealize_append_smul (hHx m) (hHy m) 1
        (euclideanSpaceEquiv a p.1) (euclideanSpaceEquiv b p.2)
      have h2 := cliffordPolynomialRealize_append_smul (hKx n) (hKy n) 1
        (euclideanSpaceEquiv a p.1) (euclideanSpaceEquiv b p.2)
      rw [one_smul, one_pow, one_smul] at h1 h2
      simp only [biSphereRestrict, biSpherePoint, hF, h1, h2]
    simp only [hfst] at hbi
    rw [integral_fun_fst] at hbi
    have hpos : (sphereMeasure b).real Set.univ ≠ 0 := by
      have : 0 < sphereMeasure b Set.univ := by
        obtain ⟨p, hp⟩ := unitSphere_nonempty hb
        exact isOpen_univ.measure_pos _ ⟨⟨p, hp⟩, Set.mem_univ _⟩
      exact (ENNReal.toReal_pos this.ne' (measure_ne_top _ _)).ne'
    exact (smul_eq_zero.1 hbi).resolve_left hpos
  -- the integrand as a double sum
  have hpt : ∀ ω : unitSphere a, euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 j P)
        (Fin.append (ρ • euclideanSpaceEquiv a ω) y)) *
      cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
        (Fin.append (ρ • euclideanSpaceEquiv a ω) y)) =
      ∑ m ∈ Finset.range (D + 1), ∑ n ∈ Finset.range (D' + 1), (ρ ^ m * ρ ^ n) • F m n ω := by
    intro ω
    rw [hHs _ y, hKs _ y]
    simp only [cliffordPolynomialRealize_append_smul (hHx _) (hHy _),
      cliffordPolynomialRealize_append_smul (hKx _) (hKy _), map_sum, map_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_smul_comm, hF]
    exact Finset.sum_comm
  have hi : ∀ m n, Integrable (fun ω => (ρ ^ m * ρ ^ n) • F m n ω) (sphereMeasure a) :=
    fun m n => ((hcont m n).integrable_of_hasCompactSupport (μ := sphereMeasure a)
      (HasCompactSupport.of_compactSpace _)).smul (ρ ^ m * ρ ^ n)
  simp only [hpt]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hi m n]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [integral_finsetSum _ fun n _ => hi m n]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [integral_smul, hterm, smul_zero]

end CliffordAnalysis
