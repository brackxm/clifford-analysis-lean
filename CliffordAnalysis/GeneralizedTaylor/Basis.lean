/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Coefficient

/-!
# The generalized Taylor coefficient along a basis

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set containing `B(0, R)`,
the generalized Taylor coefficient `T_k(f)` (`GeneralizedTaylor/Coefficient.lean`) decomposes
uniquely as `T_k(f)(x, y) = ∑_α P_{k,α}(x) T_{k,α}(f)(y)` along a basis `(P_{k,α})` of a
finite-dimensional space of functions of `x` alone, the variable `y` playing the role of a
parameter — [DSS92, II.5.2, Theorem 5.2.4, p. 270] on a ball about the origin.

The space is `W_k`, the span of the slices `x ↦ P(x, y)` at every `y` of the polynomials `P`
monogenic and homogeneous of degree `k` in `x`; each coordinate of such a slice is a homogeneous
polynomial of degree `k` in `x`, so `W_k` is finite-dimensional, and `T_k(f)(·, y) ∈ W_k` by
`exists_generalizedTaylorCoefficient_eq`.

* `blockSlice` — the slice `P ↦ (x ↦ P(x, y))` at `y`, in coordinates, a real-linear map.
* `generalizedTaylorSpace`, `generalizedTaylorSpace_le_range` — **`W_k`**, the span of the slices at
  every `y` of the polynomials in `M⁺` of degree `k` in `x`; it lies in the homogeneous polynomial
  maps of degree `k` in `x`, hence is finite-dimensional (an instance).
* `generalizedTaylorCoefficient_mem` — `T_k(f)(·, y) ∈ W_k` for `(0, y) ∈ B(0, R)`.
* `generalizedTaylorBasisCoeff` — `T_{k,α}(f)(y)`, the coordinates of `T_k(f)(·, y)` in a basis of
  `W_k` (`0` off the axis ball).
* `generalizedTaylorCoefficient_eq_sum_basis` — **`T_k(f)(x, y) = ∑_α T_{k,α}(f)(y) P_{k,α}(x)`**.
* `generalizedTaylorBasisCoeff_unique`, `existsUnique_generalizedTaylorCoefficient_eq_sum` — the
  coefficients are unique: any real `c` with `T_k(f)(x, y) = ∑_α c_α P_{k,α}(x)` for every `x` is
  `T_{k,α}(f)(y)`.

## Deviations from the source

A ball about the origin. The basis is a real basis of the real span `W_k` of the slices, and the
coefficients `T_{k,α}(f)(y)` are real, rather than a basis of `M⁺(p, k; C)` as a right module with
Clifford-valued coefficients; `W_k` is identified with `M⁺(p, k; C)` in
`GeneralizedTaylor/BasisSlice.lean`, and the `T_{k,α}(f)` are real analytic in
`GeneralizedTaylor/BasisAnalytic.lean`. The closing expansion into generalized Taylor functions
`T_{k,α}` is `GeneralizedTaylor/PolynomialExpansion.lean` for monogenic polynomials and
`GeneralizedTaylor/BasisExpansion.lean` for a function, on a smaller ball.

Values are compared through their coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {a b : ℕ}

/-- **The slice at `y`**: a polynomial `P` on `ℝ^{a+b}` restricted to `x ↦ P(x, y)`, in coordinates,
a real-linear map. -/
def blockSlice (y : EuclideanPoint b) :
    CliffordPolynomial (a + b) →ₗ[ℝ] (EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) where
  toFun P x := cliffordCoordinates (cliffordPolynomialRealize (a + b) P) (Fin.append x y)
  map_add' P Q := by funext x; simp [cliffordCoordinates]
  map_smul' c P := by funext x; simp [cliffordCoordinates]

theorem blockSlice_apply (y : EuclideanPoint b) (P : CliffordPolynomial (a + b))
    (x : EuclideanPoint a) :
    blockSlice y P x = cliffordCoordinates (cliffordPolynomialRealize (a + b) P) (Fin.append x y) :=
  rfl

variable (a b) in
/-- **The space `W_k`** ([DSS92, II.5.2, Theorem 5.2.4, p. 270], in the role of `M⁺(p, k; C)`): the
real span of the slices `x ↦ P(x, y)`, at every `y`, of the polynomials `P` monogenic and
homogeneous of degree `k` in `x`, in coordinates. -/
def generalizedTaylorSpace (k : ℕ) :
    Submodule ℝ (EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) :=
  ⨆ y : EuclideanPoint b,
    (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k).map (blockSlice y)

variable (a b) in
/-- The homogeneous polynomial maps of degree `k` in `x`, coordinatewise, as the range of a linear
map from a finite-dimensional space. -/
def homogeneousSliceMap (k : ℕ) :
    (Finset (Fin (a + b)) → MvPolynomial.homogeneousSubmodule (Fin a) ℝ k) →ₗ[ℝ]
      (EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) where
  toFun q x s := MvPolynomial.eval x (q s : MvPolynomial (Fin a) ℝ)
  map_add' q q' := by funext x s; simp
  map_smul' c q := by funext x s; simp

/-- **`W_k` consists of homogeneous polynomial maps of degree `k` in `x`**: each coordinate of the
slice at `y` of a polynomial monogenic and homogeneous of degree `k` in `x` is a harmonic, hence
homogeneous, polynomial of degree `k` in `x`. -/
theorem generalizedTaylorSpace_le_range (k : ℕ) :
    generalizedTaylorSpace a b k ≤ LinearMap.range (homogeneousSliceMap a b k) := by
  refine iSup_le fun y => ?_
  rintro _ ⟨P, hP, rfl⟩
  have hD : blockDirac (firstBlock a b) (blockDirac (firstBlock a b) P) = 0 := by
    rw [show blockDirac (firstBlock a b) P = 0 from (hP 0).1, map_zero]
  have hE : blockEuler (firstBlock a b) P = (k : ℝ) • P := (hP 0).2
  refine ⟨fun s => ⟨sliceFirst y (cliffordPolynomialCoordinate (a + b) P s),
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 ((mem_scalarHarmonicSubmodule _).1
      (sliceFirst_coordinate_mem_scalarHarmonicSubmodule hD hE s y)).1⟩, ?_⟩
  funext x s
  simp only [homogeneousSliceMap, blockSlice, LinearMap.coe_mk, AddHom.coe_mk,
    cliffordCoordinates_apply, euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize,
    eval_sliceFirst]

/-- **`W_k` is finite-dimensional**: it lies in the range of a linear map from a finite-dimensional
space. -/
instance generalizedTaylorSpace.finiteDimensional (k : ℕ) :
    FiniteDimensional ℝ (generalizedTaylorSpace a b k) :=
  Submodule.finiteDimensional_of_le (generalizedTaylorSpace_le_range k)

section Coefficient

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- **`T_k(f)(·, y) ∈ W_k`** ([DSS92, II.5.2, Theorem 5.2.4, p. 270]): for `(0, y) ∈ B(0, R)`, the
generalized Taylor coefficient at `y` is the slice of a polynomial monogenic and homogeneous of
degree `k` in `x` (`exists_generalizedTaylorCoefficient_eq`). -/
theorem generalizedTaylorCoefficient_mem (k : ℕ) {y : EuclideanPoint b}
    (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R) :
    (fun x => generalizedTaylorCoefficient f k (Fin.append x y)) ∈
      generalizedTaylorSpace a b k := by
  obtain ⟨P, hP, hPeq⟩ := exists_generalizedTaylorCoefficient_eq ha hb hΩ hf hD hB k hy
  refine (le_iSup (fun y : EuclideanPoint b =>
    (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k).map (blockSlice y)) y)
      ⟨P, hP, ?_⟩
  funext x
  exact (hPeq x).symm

end Coefficient

/-- **The coefficients `T_{k,α}(f)(y)`** ([DSS92, II.5.2, Theorem 5.2.4, p. 270]): the coordinates
of `T_k(f)(·, y)` in a basis `(P_{k,α})` of `W_k`, set to `0` when `T_k(f)(·, y) ∉ W_k`. -/
def generalizedTaylorBasisCoeff {ι : Type*} {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (y : EuclideanPoint b) (i : ι) :
    ℝ := by
  classical
  exact if h : (fun x => generalizedTaylorCoefficient f k (Fin.append x y)) ∈
      generalizedTaylorSpace a b k then β.repr ⟨_, h⟩ i else 0

theorem generalizedTaylorBasisCoeff_of_mem {ι : Type*} {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) {y : EuclideanPoint b}
    (h : (fun x => generalizedTaylorCoefficient f k (Fin.append x y)) ∈
      generalizedTaylorSpace a b k) (i : ι) :
    generalizedTaylorBasisCoeff β f y i = β.repr ⟨_, h⟩ i := by
  classical
  unfold generalizedTaylorBasisCoeff
  simp only [h, ↓reduceDIte]

section Coefficient

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- **The generalized Taylor coefficient along a basis** ([DSS92, II.5.2, Theorem 5.2.4, p. 270]):
for a basis `(P_{k,α})` of `W_k`, independent of `y`, and `(0, y) ∈ B(0, R)`,
`T_k(f)(x, y) = ∑_α T_{k,α}(f)(y) P_{k,α}(x)` for every `x`, in coordinates. -/
theorem generalizedTaylorCoefficient_eq_sum_basis {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {y : EuclideanPoint b}
    (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R) (x : EuclideanPoint a) :
    generalizedTaylorCoefficient f k (Fin.append x y) =
      ∑ i, generalizedTaylorBasisCoeff β f y i • (β i : EuclideanPoint a → _) x := by
  have hmem := generalizedTaylorCoefficient_mem ha hb hΩ hf hD hB k hy
  have hsum := congrArg (fun v : generalizedTaylorSpace a b k =>
    (v : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x) (β.sum_repr ⟨_, hmem⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at hsum
  rw [← hsum]
  simp only [generalizedTaylorBasisCoeff_of_mem β f hmem]

/-- **The coefficients are unique** ([DSS92, II.5.2, Theorem 5.2.4, p. 270, "in a unique way"]): if
`T_k(f)(x, y) = ∑_α c_α P_{k,α}(x)` for every `x`, with `(0, y) ∈ B(0, R)`, then
`c_α = T_{k,α}(f)(y)`. -/
theorem generalizedTaylorBasisCoeff_unique {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {y : EuclideanPoint b}
    (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R) {c : ι → ℝ}
    (hc : ∀ x, generalizedTaylorCoefficient f k (Fin.append x y) =
      ∑ i, c i • (β i : EuclideanPoint a → _) x) :
    c = generalizedTaylorBasisCoeff β f y := by
  classical
  have hmem := generalizedTaylorCoefficient_mem ha hb hΩ hf hD hB k hy
  have hv : (⟨_, hmem⟩ : generalizedTaylorSpace a b k) = ∑ i, c i • β i := by
    ext x : 2
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
    exact hc x
  funext i
  rw [generalizedTaylorBasisCoeff_of_mem β f hmem, hv, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Theorem 5.2.4** ([DSS92, II.5.2, p. 270]): for a basis `(P_{k,α})` of `W_k` and
`(0, y) ∈ B(0, R)`, there are unique real coefficients `c_α` with
`T_k(f)(x, y) = ∑_α c_α P_{k,α}(x)` for every `x`; they are `T_{k,α}(f)(y)`. -/
theorem existsUnique_generalizedTaylorCoefficient_eq_sum {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {y : EuclideanPoint b}
    (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R) :
    ∃! c : ι → ℝ, ∀ x, generalizedTaylorCoefficient f k (Fin.append x y) =
      ∑ i, c i • (β i : EuclideanPoint a → _) x :=
  ⟨generalizedTaylorBasisCoeff β f y,
    generalizedTaylorCoefficient_eq_sum_basis ha hb hΩ hf hD hB k β hy,
    fun _ hc => generalizedTaylorBasisCoeff_unique ha hb hΩ hf hD hB k β hy hc⟩

end Coefficient

end CliffordAnalysis
