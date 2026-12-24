/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.MultivectorDirac
public import CliffordAnalysis.Polynomial.MonogenicEmbeddingFactor

/-!
# Hodge–de Rham systems on polynomials

[BDeSL12, §"Hodge–de Rham systems", pp. 306–307]. Here `m` is the dimension; in the branching
statements `m = n + 1`, the last coordinate `x_m` is `X (Fin.last n)` and `e_m` the generator
`Fin.last n`, and `ℝ^{m−1}` is spanned by the first `n` coordinates, whose index set is
`S = {Fin.last n}ᶜ`.

The operators act on the Clifford coefficients (`polyCoeffMap L`, the map `L ⊗ id` of
`Cl_m ⊗ ℝ[x]`) or on the polynomial factor (coordinate multiplication `polyCoordMul i`, derivative
`polyPartial i`); the two kinds commute. With `coeffOuter i = eᵢ ∧` and `coeffInner i = eᵢ ·` on
the coefficients, over a set `S` of indices:

* `positionOuterOn S = ∑_{i∈S} xᵢ eᵢ ∧` and `positionInnerOn S = ∑_{i∈S} xᵢ eᵢ ·`, the outer and
  inner multiplication `x ∧`, `x •` by the vector variable for `S = univ`, `x̲ ∧`, `x̲ •` for
  `S = {Fin.last n}ᶜ`; `x = (x ∧) + (x •)` (`positionOuterOn_add_positionInnerOn`);
* `diracOuterOn S = ∑_{i∈S} eᵢ ∧ ∂ᵢ` and `diracInnerOn S = ∑_{i∈S} eᵢ · ∂ᵢ`, with
  `∂ = (∂ ∧) + (∂ •)` (`diracOuterOn_add_diracInnerOn`, `diracOn_univ`);
* `eulerOn S = ∑_{i∈S} xᵢ∂ᵢ`.

The spaces (task 1 of the section):

* `gradePolynomials m s` — the `Cl^s_m`-valued polynomials, every coefficient an `s`-vector
  (`mem_gradePolynomials_iff`: in the range of `Cl^s_m ⊗ ℝ[x] → Cl_m ⊗ ℝ[x]`);
* `hodgeDeRhamSubmodule m s k = H^s_k(ℝ^m)`, the `k`-homogeneous monogenic `Cl^s_m`-valued
  polynomials;
* `lowerMonogenicSubmodule n j = M_j(ℝ^{m−1}, Cl_m)`, the `j`-homogeneous monogenic polynomials
  independent of `x_m`;
* `lowerHodgeDeRhamSubmodule n t j = H^t_j(ℝ^{m−1})`, those of them whose coefficients are
  `t`-vectors built from `e₁, …, e_{m−1}` only.

Results:

* `polynomialDirac_eq_zero_iff_of_mem_gradePolynomials`, `mem_hodgeDeRhamSubmodule_iff` — **the
  spaces `H^s_k(ℝ^m)` are the homogeneous solutions of the Hodge–de Rham system `∂ ∧ P = 0`,
  `∂ • P = 0`** [BDeSL12, p. 307]: `∂ ∧ P` and `∂ • P` are `(s + 1)`- and `(s − 1)`-vector valued;
* `diracInnerOn_positionOuterOn_of_mem_lower`, `diracOuterOn_positionInnerOn_of_mem_lower`,
  `diracOuterOn_positionOuterOn_of_mem_lower`, `diracInnerOn_positionInnerOn_of_mem_lower` — for
  `H ∈ H^t_j(ℝ^{m−1})`: `∂̲ • (x̲ ∧ H) = −(m − 1 − t + j) H`, `∂̲ ∧ (x̲ • H) = −(t + j) H`,
  `∂̲ ∧ (x̲ ∧ H) = 0`, `∂̲ • (x̲ • H) = 0`, from the operator identities
  `(∑ Aᵢ∂ᵢ)(∑ xⱼBⱼ) = ∑ AᵢBᵢ − (∑ xⱼBⱼ)(∑ Aᵢ∂ᵢ) + c E` (`sum_mul_sum_anticomm`) for the pairs
  `(eᵢ ·, eⱼ ∧)` etc. and `∑_{i<m} eᵢ · eᵢ ∧ = −(m − 1 − t)`, `∑_{i<m} eᵢ ∧ eᵢ · = −t` on
  `t`-vectors without `e_m`;
* `polynomialDirac_positionOuter_add_smul_positionInner`,
  `positionOuter_add_smul_positionInner_mem_lower_iff` — **`(x̲ ∧ + β x̲ •) H` is monogenic exactly
  for the paper's `β = −(j + m − 1 − t)/(j + t)`**;
* `embeddingSecondFactor_mem_lower` — with the printed factors,
  `(β^{t−s}(x̲ ∧) + β^{t−s+1}(x̲ •)) e_m^{s−t+1} H ∈ M_{j+1}(ℝ^{m−1}, Cl_m)` for `t ∈ {s − 1, s}`,
  reading the operator as applied to `e_m^{s−t+1} H`;
* `exists_eq_add_mul_gen_last_of_mem_hodgeDeRham`, `exists_eq_add_mulGenLast_of_mem_hodgeDeRham` —
  the kernel of `∂_{x_m}` on `H^s_k(ℝ^m)`: such a `P` is `A + B e_m` (and `A + e_m B'`),
  `A ∈ H^s_k(ℝ^{m−1})`, `B, B' ∈ H^{s−1}_k(ℝ^{m−1})`, from `a = a' + a'' e_m`
  (`lastFree_add_lastCoeff_mul`) and the commutation of both parts with `e₁, …, e_{m−1}`;
* `hdrEmbedding_mem_gradePolynomials_same`, `hdrEmbedding_mem_gradePolynomials_pred` — the grade
  bookkeeping of the printed `X^{s,t,m}_{k,j} H` for any scalar factors: the wrong-grade part is
  `−(c + α) F^{(k−j−1)}_{m,j+1} e_m (x̲ ∧ H)` for `t = s` and `−(c + α) F^{(k−j−1)}_{m,j+1} x̲ • H`
  for `t = s − 1`, `c = (j + 1)/(m + 2j − 1)`, so the paper's `α = −c` cancels it; for `α = 0` it
  vanishes for `t = s = m − 1` and `t = s − 1 = 0` only.

**The branching, over a family `X^{(r)}_{m,j}`** (`IsMonogenicEmbeddingFamily`: `X^{(0)} = id`,
`X^{(r)}_{m,j} M_j(ℝ^{m−1}, Cl_m) ⊆ M_{r+j}(ℝ^m, Cl_m)`, the Appell property of Theorem 1;
`IsEmbeddingFactorFormula`: the explicit form `F^{(r)}_{m,j} + (j+1)/(m+2j−1) F^{(r−1)}_{m,j+1} x̲ e_m`):
`hdrEmbeddingFactor X s t k j` is the printed `X^{s,t,m}_{k,j}` with `X^{(−1)} = 0`, the operator
`(β^{t−s}(x̲ ∧) + β^{t−s+1}(x̲ •)) e_m^{s−t+1}` applied to `e_m^{s−t+1} H` (the reading for which the
grades cancel; multiplying `(x̲ ∧ + β x̲ •) H` by `e_m` on the left flips the sign of the `α`-term for
`t = s`). Then `hdrEmbeddingFactor_self` (`X^{s,t,m}_{k,k} H = e_m^{s−t} H`),
`hdrEmbeddingFactor_mem_homogeneousMonogenic`, `polyPartial_last_hdrEmbeddingFactor` (the Appell
property `∂_{x_m} X^{s,t,m}_{k+1,j} = (k + 1) X^{s,t,m}_{k,j}`), `hdrEmbeddingFactor_mem_gradePolynomials`,
and **`hodgeDeRham_branching`** — for `1 ≤ s ≤ m − 1`, `X^{s,t,m}_{k,j} H^t_j(ℝ^{m−1}) ⊆ H^s_k(ℝ^m)`
and every `P ∈ H^s_k(ℝ^m)` is uniquely `∑_{j ≤ k} ∑_{t=s−1}^{s} X^{s,t,m}_{k,j} H_{j,t}`
(`exists_eq_sum_hdrEmbeddingFactor` by induction on `k` through `∂_{x_m}`,
`eq_zero_of_sum_hdrEmbeddingFactor_eq_zero` by applying `∂_{x_m}`).

* `hodgeDeRham_branching_zero_printed` — **the printed theorem fails for `s = 0`**: with `α = 0` at
  `t = 0`, `X^{0,0,m}_{1,0} 1 = F^{(1)}_{m,0} + (1/(m − 1)) x̲ e_m` has a bivector part, so it is not in
  `H^0_1(ℝ^m)`, `m ≥ 2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Coordinate filters on `Cl_m` -/

/-- The projection keeping the coefficients of the monomials `e_A` with `p A`. -/
def cliffordCoordFilter (p : Finset (Fin m) → Prop) [DecidablePred p] :
    EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun A => if p A then LinearMap.proj A else 0) ∘ₗ
      (euclideanCliffordCoordinateEquiv m).toLinearMap

theorem coord_cliffordCoordFilter (p : Finset (Fin m) → Prop) [DecidablePred p]
    (a : EuclideanCliffordAlgebra m) (A : Finset (Fin m)) :
    euclideanCliffordCoordinateEquiv m (cliffordCoordFilter p a) A =
      if p A then euclideanCliffordCoordinateEquiv m a A else 0 := by
  simp only [cliffordCoordFilter, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
  split_ifs <;> simp

theorem cliffordCoordFilter_monomial (p : Finset (Fin m) → Prop) [DecidablePred p]
    (B : Finset (Fin m)) :
    cliffordCoordFilter p (euclideanCliffordMonomial m B) =
      if p B then euclideanCliffordMonomial m B else 0 := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [coord_cliffordCoordFilter, coord_monomial]
  by_cases hBA : B = A
  · subst hBA
    by_cases hB : p B <;> simp [hB, coord_monomial]
  · by_cases hB : p B <;> simp [hB, coord_monomial, hBA]

/-- The grade projection is the filter `#A = r`. -/
theorem gradeProj_eq_cliffordCoordFilter (r : ℕ) :
    gradeProj m r = cliffordCoordFilter (fun A => A.card = r) :=
  rfl

/-- A map sending each `e_B`, `p B`, into the span of the `e_C`, `q C`, satisfies
`[·]_q ∘ L ∘ [·]_p = L ∘ [·]_p`. -/
theorem cliffordCoordFilter_comp_of_monomial {p q : Finset (Fin m) → Prop} [DecidablePred p]
    [DecidablePred q] (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (h : ∀ B, p B → cliffordCoordFilter q (L (euclideanCliffordMonomial m B)) =
      L (euclideanCliffordMonomial m B)) :
    cliffordCoordFilter q ∘ₗ L ∘ₗ cliffordCoordFilter p = L ∘ₗ cliffordCoordFilter p := by
  apply (euclideanCliffordBasis m).ext
  intro B
  simp only [LinearMap.coe_comp, Function.comp_apply, euclideanCliffordBasis_eq_monomial,
    cliffordCoordFilter_monomial]
  split_ifs with hB
  · exact h B hB
  · simp

/-- Filters with disjoint conditions annihilate each other. -/
private theorem cliffordCoordFilter_comp_of_disjoint {p q : Finset (Fin m) → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ A, p A → ¬ q A) :
    cliffordCoordFilter q ∘ₗ cliffordCoordFilter p = 0 := by
  apply (euclideanCliffordBasis m).ext
  intro B
  simp only [LinearMap.coe_comp, Function.comp_apply, euclideanCliffordBasis_eq_monomial,
    cliffordCoordFilter_monomial, LinearMap.zero_apply]
  by_cases hB : p B
  · simp [hB, cliffordCoordFilter_monomial, h B hB]
  · simp [hB]

/-! ## Operators on the coefficients and on the polynomial factor -/

/-- A real-linear map `L` of `Cl_m` applied to the Clifford coefficients of a polynomial. -/
def polyCoeffMap (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    Module.End ℝ (CliffordPolynomial m) :=
  LinearMap.rTensor (MvPolynomial (Fin m) ℝ) L

@[simp]
theorem polyCoeffMap_tmul (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    polyCoeffMap L (a ⊗ₜ p) = L a ⊗ₜ p :=
  rfl

/-- Realizing a polynomial after a map of the coefficients: `(L P)(x) = L(P(x))`. -/
theorem cliffordPolynomialRealize_polyCoeffMap_apply
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) (P : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (polyCoeffMap L P) x = L (cliffordPolynomialRealize m P x) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    rw [polyCoeffMap_tmul]
    change cliffordPolynomialRealize m (CliffordPolynomial.tmul _ p) x =
      L (cliffordPolynomialRealize m (CliffordPolynomial.tmul a p) x)
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_smul]
  | add P Q hP hQ => rw [map_add, map_add, Pi.add_apply, hP, hQ, map_add, Pi.add_apply, map_add]

theorem polyCoeffMap_mul (L L' : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    polyCoeffMap L * polyCoeffMap L' = polyCoeffMap (L * L') :=
  TensorProduct.ext' fun _ _ => rfl

theorem polyCoeffMap_add (L L' : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    polyCoeffMap (L + L') = polyCoeffMap L + polyCoeffMap L' :=
  LinearMap.rTensor_add _ _ _

theorem polyCoeffMap_one : polyCoeffMap (1 : Module.End ℝ (EuclideanCliffordAlgebra m)) = 1 :=
  LinearMap.rTensor_id _ _

theorem polyCoeffMap_zero : polyCoeffMap (0 : Module.End ℝ (EuclideanCliffordAlgebra m)) = 0 :=
  LinearMap.rTensor_zero _

theorem polyCoeffMap_smul (c : ℝ)
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    polyCoeffMap (c • L) = c • polyCoeffMap L :=
  LinearMap.rTensor_smul _ _ _

theorem polyCoeffMap_neg (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    polyCoeffMap (-L) = -polyCoeffMap L :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.neg_tmul]

theorem polyCoeffMap_sum {ι : Type*} (s : Finset ι)
    (L : ι → EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    polyCoeffMap (∑ i ∈ s, L i) = ∑ i ∈ s, polyCoeffMap (L i) :=
  map_sum (LinearMap.rTensorHom (MvPolynomial (Fin m) ℝ)) L s

/-- Left multiplication on the coefficients is the module action. -/
theorem polyCoeffMap_mulLeft (a : EuclideanCliffordAlgebra m) (P : CliffordPolynomial m) :
    polyCoeffMap (LinearMap.mulLeft ℝ a) P = a • P := by
  induction P using TensorProduct.inductionOn with
  | tmul b p => rw [polyCoeffMap_tmul, TensorProduct.smul_tmul']; rfl
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- Multiplication by the `i`th coordinate, as a real-linear map. -/
def polyCoordMul (i : Fin m) : Module.End ℝ (CliffordPolynomial m) :=
  (polynomialCoordinateMultiplication i).restrictScalars ℝ

/-- The `i`th partial derivative, as a real-linear map. -/
def polyPartial (i : Fin m) : Module.End ℝ (CliffordPolynomial m) :=
  (polynomialPartialDerivative i).restrictScalars ℝ

@[simp]
theorem polyCoordMul_tmul (i : Fin m) (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    polyCoordMul i (a ⊗ₜ p) = a ⊗ₜ (MvPolynomial.X i * p) :=
  rfl

@[simp]
theorem polyPartial_tmul (i : Fin m) (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    polyPartial i (a ⊗ₜ p) = a ⊗ₜ (MvPolynomial.pderiv i p) :=
  rfl

theorem polyCoeffMap_mul_polyCoordMul (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (i : Fin m) : polyCoeffMap L * polyCoordMul i = polyCoordMul i * polyCoeffMap L :=
  TensorProduct.ext' fun _ _ => rfl

theorem polyCoeffMap_mul_polyPartial (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (i : Fin m) : polyCoeffMap L * polyPartial i = polyPartial i * polyCoeffMap L :=
  TensorProduct.ext' fun _ _ => rfl

/-- The Leibniz rule `∂ᵢ xⱼ = xⱼ ∂ᵢ + δᵢⱼ`. -/
private theorem polyPartial_mul_polyCoordMul (i j : Fin m) :
    polyPartial i * polyCoordMul j = polyCoordMul j * polyPartial i + if i = j then 1 else 0 := by
  refine TensorProduct.ext' fun a p => ?_
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, polyCoordMul_tmul,
    polyPartial_tmul, polyPartial_tmul, polyCoordMul_tmul, Derivation.leibniz,
    MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, tmul_add, add_comm]
  split_ifs with h
  · subst h
    simp [add_comm]
  · simp [Ne.symm h]

private theorem polyPartial_mul_polyCoordMul_of_ne {i j : Fin m} (h : i ≠ j) :
    polyPartial i * polyCoordMul j = polyCoordMul j * polyPartial i := by
  rw [polyPartial_mul_polyCoordMul]; simp [h]

theorem polyCoeffMap_mem_homogeneous (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) :
    polyCoeffMap L P ∈ homogeneousCliffordSubmodule m k := by
  rcases hP with ⟨z, rfl⟩
  refine ⟨LinearMap.rTensor _ L z, ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul a p => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ## Inner and outer products with the generators -/

/-- `eᵢ ∧` on the coefficients. -/
def coeffOuter (i : Fin m) : Module.End ℝ (CliffordPolynomial m) :=
  polyCoeffMap (vectorOuterL (standardBasisVector i))

/-- `eᵢ ·` on the coefficients. -/
def coeffInner (i : Fin m) : Module.End ℝ (CliffordPolynomial m) :=
  polyCoeffMap (vectorInnerL (standardBasisVector i))

private theorem dotProduct_standardBasisVector (i j : Fin m) :
    dotProduct (standardBasisVector i) (standardBasisVector j) = if i = j then 1 else 0 := by
  simp [standardBasisVector, dotProduct, Pi.single_apply, eq_comm]

/-- `eᵢ · eⱼ ∧ = −eⱼ ∧ eᵢ · − δᵢⱼ` on the coefficients. -/
theorem coeffInner_mul_coeffOuter (i j : Fin m) :
    coeffInner i * coeffOuter j =
      -(coeffOuter j * coeffInner i) + (if i = j then (-1 : ℝ) else 0) • 1 := by
  rw [coeffInner, coeffOuter, polyCoeffMap_mul, polyCoeffMap_mul, ← polyCoeffMap_neg,
    ← polyCoeffMap_one, ← polyCoeffMap_smul, ← polyCoeffMap_add]
  congr 1
  ext a
  have h := vectorInner_vectorOuter_add (standardBasisVector i) (standardBasisVector j) a
  rw [dotProduct_standardBasisVector] at h
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, vectorInnerL, vectorOuterL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (if i = j then (-1 : ℝ) else 0) = -(if i = j then 1 else 0) by split_ifs <;> simp, ← h]
  abel

/-- `eᵢ ∧ eⱼ · = −eⱼ · eᵢ ∧ − δᵢⱼ` on the coefficients. -/
private theorem coeffOuter_mul_coeffInner (i j : Fin m) :
    coeffOuter i * coeffInner j =
      -(coeffInner j * coeffOuter i) + (if i = j then (-1 : ℝ) else 0) • 1 := by
  rw [coeffInner, coeffOuter, polyCoeffMap_mul, polyCoeffMap_mul, ← polyCoeffMap_neg,
    ← polyCoeffMap_one, ← polyCoeffMap_smul, ← polyCoeffMap_add]
  congr 1
  ext a
  have h := vectorInner_vectorOuter_add (standardBasisVector j) (standardBasisVector i) a
  rw [dotProduct_standardBasisVector] at h
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, vectorInnerL, vectorOuterL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show vectorOuter (standardBasisVector i) (vectorInner (standardBasisVector j) a) =
    -vectorInner (standardBasisVector j) (vectorOuter (standardBasisVector i) a) +
      (-if j = i then (1 : ℝ) else 0) • a from by rw [← h]; abel]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- `eᵢ ∧ eⱼ ∧ = −eⱼ ∧ eᵢ ∧` on the coefficients. -/
theorem coeffOuter_mul_coeffOuter (i j : Fin m) :
    coeffOuter i * coeffOuter j =
      -(coeffOuter j * coeffOuter i) + (if i = j then (0 : ℝ) else 0) • 1 := by
  rw [ite_self, zero_smul, add_zero, coeffOuter, coeffOuter, polyCoeffMap_mul, polyCoeffMap_mul,
    ← polyCoeffMap_neg]
  congr 1
  ext a
  exact eq_neg_of_add_eq_zero_left (vectorOuter_vectorOuter_add _ _ a)

/-- `eᵢ · eⱼ · = −eⱼ · eᵢ ·` on the coefficients. -/
theorem coeffInner_mul_coeffInner (i j : Fin m) :
    coeffInner i * coeffInner j =
      -(coeffInner j * coeffInner i) + (if i = j then (0 : ℝ) else 0) • 1 := by
  rw [ite_self, zero_smul, add_zero, coeffInner, coeffInner, polyCoeffMap_mul, polyCoeffMap_mul,
    ← polyCoeffMap_neg]
  congr 1
  ext a
  exact eq_neg_of_add_eq_zero_left (vectorInner_vectorInner_add _ _ a)

/-- **The anticommutator identity** `(∑ Aᵢ∂ᵢ)(∑ xⱼBⱼ) = ∑ AᵢBᵢ − (∑ xⱼBⱼ)(∑ Aᵢ∂ᵢ) + c ∑ xᵢ∂ᵢ`
for `AᵢBⱼ + BⱼAᵢ = c δᵢⱼ`, `[∂ᵢ, xⱼ] = δᵢⱼ`, `Aᵢ` commuting with the `xⱼ` and `Bⱼ` with the
`∂ᵢ`. -/
theorem sum_mul_sum_anticomm {R ι : Type*} [Ring R] [Algebra ℝ R] [DecidableEq ι] (S : Finset ι)
    (A B M D : ι → R) (c : ℝ) (hAM : ∀ i j, A i * M j = M j * A i)
    (hDB : ∀ i j, D i * B j = B j * D i)
    (hDM : ∀ i j, D i * M j = M j * D i + if i = j then 1 else 0)
    (hAB : ∀ i j, A i * B j = -(B j * A i) + (if i = j then c else 0) • (1 : R)) :
    (∑ i ∈ S, A i * D i) * (∑ j ∈ S, M j * B j) =
      ∑ i ∈ S, A i * B i - (∑ j ∈ S, M j * B j) * (∑ i ∈ S, A i * D i) +
        c • ∑ i ∈ S, M i * D i := by
  have term : ∀ i j, A i * D i * (M j * B j) =
      (if i = j then A i * B i + c • (M i * D i) else 0) - M j * B j * (A i * D i) := by
    intro i j
    calc A i * D i * (M j * B j) = A i * (D i * M j) * B j := by noncomm_ring
      _ = A i * M j * (D i * B j) + (if i = j then A i * B j else 0) := by
          rw [hDM]; split_ifs <;> noncomm_ring
      _ = M j * (A i * B j) * D i + (if i = j then A i * B j else 0) := by
          rw [hAM, hDB]; noncomm_ring
      _ = _ := by
          have e : M j * (A i * B j) * D i =
              -(M j * B j * (A i * D i)) + (if i = j then c else 0) • (M j * D i) := by
            rw [hAB]
            simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one]
            congr 1
            noncomm_ring
          rw [e]
          split_ifs with h
          · subst h
            abel
          · simp only [zero_smul, add_zero]
            abel
  rw [Finset.sum_mul_sum]
  simp_rw [term, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  rw [Finset.sum_mul_sum, Finset.sum_comm (s := S) (t := S)
    (f := fun i j => M j * B j * (A i * D i))]
  simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_add_distrib, Finset.smul_sum]
  abel

/-! ## The vector variable and the Dirac operator, split into outer and inner parts -/

/-- `x_S ∧ = ∑_{i∈S} xᵢ eᵢ ∧`: for `S = univ` the outer multiplication `x ∧` by the vector
variable [BDeSL12, p. 307]. -/
def positionOuterOn (S : Finset (Fin m)) : Module.End ℝ (CliffordPolynomial m) :=
  ∑ i ∈ S, polyCoordMul i * coeffOuter i

/-- `x_S • = ∑_{i∈S} xᵢ eᵢ ·`: for `S = univ` the inner multiplication `x •`. -/
def positionInnerOn (S : Finset (Fin m)) : Module.End ℝ (CliffordPolynomial m) :=
  ∑ i ∈ S, polyCoordMul i * coeffInner i

/-- `∂_S ∧ = ∑_{i∈S} eᵢ ∧ ∂ᵢ`. -/
def diracOuterOn (S : Finset (Fin m)) : Module.End ℝ (CliffordPolynomial m) :=
  ∑ i ∈ S, coeffOuter i * polyPartial i

/-- `∂_S • = ∑_{i∈S} eᵢ · ∂ᵢ`. -/
def diracInnerOn (S : Finset (Fin m)) : Module.End ℝ (CliffordPolynomial m) :=
  ∑ i ∈ S, coeffInner i * polyPartial i

/-- `∂_S = ∑_{i∈S} eᵢ ∂ᵢ`. -/
def diracOn (S : Finset (Fin m)) : Module.End ℝ (CliffordPolynomial m) :=
  ∑ i ∈ S, polyCoeffMap (LinearMap.mulLeft ℝ (euclideanCliffordGenerator i)) * polyPartial i

/-- `E_S = ∑_{i∈S} xᵢ ∂ᵢ`. -/
def eulerOn (S : Finset (Fin m)) : Module.End ℝ (CliffordPolynomial m) :=
  ∑ i ∈ S, polyCoordMul i * polyPartial i

/-- `eᵢ = eᵢ ∧ + eᵢ ·` on the coefficients. -/
private theorem coeffOuter_add_coeffInner (i : Fin m) :
    coeffOuter i + coeffInner i =
      polyCoeffMap (LinearMap.mulLeft ℝ (euclideanCliffordGenerator i)) := by
  rw [coeffOuter, coeffInner, ← polyCoeffMap_add]
  congr 1
  ext a
  rw [LinearMap.add_apply, add_comm]
  exact vectorInner_add_vectorOuter _ a

/-- **`∂ = (∂ ∧) + (∂ •)`** [BDeSL12, p. 307], over any set of indices. -/
theorem diracOuterOn_add_diracInnerOn (S : Finset (Fin m)) :
    diracOuterOn S + diracInnerOn S = diracOn S := by
  simp only [diracOuterOn, diracInnerOn, diracOn, ← sum_add_distrib, ← add_mul,
    coeffOuter_add_coeffInner]

theorem diracOn_univ (P : CliffordPolynomial m) : diracOn univ P = polynomialDirac P := by
  rw [polynomialDirac_eq_sum, diracOn, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, polyCoeffMap_mulLeft]
  rfl

/-- **`x = (x ∧) + (x •)`** [BDeSL12, p. 307]: left multiplication by the vector variable is the
sum of the outer and the inner multiplication. -/
theorem positionOuterOn_add_positionInnerOn (P : CliffordPolynomial m) :
    positionOuterOn univ P + positionInnerOn univ P = polynomialPosition P := by
  rw [polynomialPosition_eq_sum, positionOuterOn, positionInnerOn, ← LinearMap.add_apply,
    ← sum_add_distrib, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, coeffOuter_add_coeffInner, mul_apply_eq_comp, polyCoeffMap_mulLeft]
  exact (polynomialCoordinateMultiplication i).map_smul _ _

/-! ## Polynomials with prescribed Clifford coefficients -/

/-- The polynomials whose coefficients are combinations of the `e_A` with `p A`. -/
def coordFilterPolynomials (p : Finset (Fin m) → Prop) [DecidablePred p] :
    Submodule ℝ (CliffordPolynomial m) :=
  LinearMap.eqLocus (polyCoeffMap (cliffordCoordFilter p)) LinearMap.id

theorem mem_coordFilterPolynomials {p : Finset (Fin m) → Prop} [DecidablePred p]
    {P : CliffordPolynomial m} :
    P ∈ coordFilterPolynomials p ↔ polyCoeffMap (cliffordCoordFilter p) P = P :=
  Iff.rfl

/-- **The `Cl^s_m`-valued polynomials**: all coefficients are `s`-vectors. -/
def gradePolynomials (m s : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  coordFilterPolynomials (fun A : Finset (Fin m) => A.card = s)

/-- `P` is `Cl^s_m`-valued exactly when it comes from `Cl^s_m ⊗ ℝ[x]`. -/
theorem mem_gradePolynomials_iff {s : ℕ} {P : CliffordPolynomial m} :
    P ∈ gradePolynomials m s ↔
      P ∈ LinearMap.range (LinearMap.rTensor (MvPolynomial (Fin m) ℝ) (euclideanGrade m s).subtype) := by
  constructor
  · intro h
    refine ⟨LinearMap.rTensor _ ((gradeProj m s).codRestrict (euclideanGrade m s) (gradeProj_mem s)) P,
      ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.subtype_comp_codRestrict]
    exact h
  · rintro ⟨z, rfl⟩
    change LinearMap.rTensor _ (gradeProj m s) _ = _
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show gradeProj m s ∘ₗ (euclideanGrade m s).subtype = (euclideanGrade m s).subtype from
        LinearMap.ext fun a => gradeProj_of_mem a.2]
    rfl

theorem polyCoeffMap_mem_coordFilterPolynomials {p q : Finset (Fin m) → Prop} [DecidablePred p]
    [DecidablePred q] {L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m}
    (h : cliffordCoordFilter q ∘ₗ L ∘ₗ cliffordCoordFilter p = L ∘ₗ cliffordCoordFilter p)
    {P : CliffordPolynomial m} (hP : P ∈ coordFilterPolynomials p) :
    polyCoeffMap L P ∈ coordFilterPolynomials q := by
  rw [mem_coordFilterPolynomials] at hP ⊢
  have h' := congrArg (fun T => polyCoeffMap T P) h
  simp only [← Module.End.mul_eq_comp, ← polyCoeffMap_mul, mul_apply_eq_comp, hP] at h'
  exact h'

theorem polyCoeffMap_eq_zero_of_disjoint {p q : Finset (Fin m) → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ A, p A → ¬ q A) {P : CliffordPolynomial m}
    (hP : P ∈ coordFilterPolynomials p) : polyCoeffMap (cliffordCoordFilter q) P = 0 := by
  rw [mem_coordFilterPolynomials] at hP
  rw [← hP, ← mul_apply_eq_comp, polyCoeffMap_mul, Module.End.mul_eq_comp,
    cliffordCoordFilter_comp_of_disjoint h, polyCoeffMap_zero, LinearMap.zero_apply]

theorem polyPartial_mem_coordFilterPolynomials {p : Finset (Fin m) → Prop} [DecidablePred p]
    (i : Fin m) {P : CliffordPolynomial m} (hP : P ∈ coordFilterPolynomials p) :
    polyPartial i P ∈ coordFilterPolynomials p := by
  rw [mem_coordFilterPolynomials] at hP ⊢
  rw [← mul_apply_eq_comp, polyCoeffMap_mul_polyPartial, mul_apply_eq_comp, hP]

theorem polyCoordMul_mem_coordFilterPolynomials {p : Finset (Fin m) → Prop} [DecidablePred p]
    (i : Fin m) {P : CliffordPolynomial m} (hP : P ∈ coordFilterPolynomials p) :
    polyCoordMul i P ∈ coordFilterPolynomials p := by
  rw [mem_coordFilterPolynomials] at hP ⊢
  rw [← mul_apply_eq_comp, polyCoeffMap_mul_polyCoordMul, mul_apply_eq_comp, hP]

/-- A map sending `s`-vectors to `r`-vectors sends `Cl^s_m`-valued polynomials to
`Cl^r_m`-valued ones. -/
theorem polyCoeffMap_mem_gradePolynomials {r s : ℕ}
    {L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m}
    (h : ∀ a ∈ euclideanGrade m s, L a ∈ euclideanGrade m r) {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : polyCoeffMap L P ∈ gradePolynomials m r := by
  refine polyCoeffMap_mem_coordFilterPolynomials (p := fun A : Finset (Fin m) => A.card = s)
    (q := fun A : Finset (Fin m) => A.card = r) (LinearMap.ext fun a => ?_) hP
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    ← gradeProj_eq_cliffordCoordFilter, ← gradeProj_eq_cliffordCoordFilter]
  exact gradeProj_of_mem (h _ (gradeProj_mem s a))

theorem coeffOuter_mem_gradePolynomials {s : ℕ} (i : Fin m) {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : coeffOuter i P ∈ gradePolynomials m (s + 1) :=
  polyCoeffMap_mem_gradePolynomials (fun _ ha => vectorOuter_mem_euclideanGrade _ ha) hP

theorem coeffInner_mem_gradePolynomials {s : ℕ} (i : Fin m) {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : coeffInner i P ∈ gradePolynomials m (s - 1) :=
  polyCoeffMap_mem_gradePolynomials (fun _ ha => vectorInner_mem_euclideanGrade _ ha) hP

theorem diracOuterOn_mem_gradePolynomials {s : ℕ} (S : Finset (Fin m)) {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : diracOuterOn S P ∈ gradePolynomials m (s + 1) := by
  rw [diracOuterOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    coeffOuter_mem_gradePolynomials i (polyPartial_mem_coordFilterPolynomials i hP)

theorem diracInnerOn_mem_gradePolynomials {s : ℕ} (S : Finset (Fin m)) {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : diracInnerOn S P ∈ gradePolynomials m (s - 1) := by
  rw [diracInnerOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    coeffInner_mem_gradePolynomials i (polyPartial_mem_coordFilterPolynomials i hP)

/-- For a `Cl^s_m`-valued `P`, `∂_S P = 0` exactly when `∂_S ∧ P = 0` and `∂_S • P = 0`: the two
parts are `(s + 1)`- and `(s − 1)`-vector valued. -/
private theorem diracOn_eq_zero_iff_of_mem_gradePolynomials {s : ℕ} (S : Finset (Fin m))
    {P : CliffordPolynomial m} (hP : P ∈ gradePolynomials m s) :
    diracOn S P = 0 ↔ diracOuterOn S P = 0 ∧ diracInnerOn S P = 0 := by
  rw [← diracOuterOn_add_diracInnerOn, LinearMap.add_apply]
  constructor
  · intro h
    have h1 : diracOuterOn S P = 0 := by
      have h' := congrArg
        (polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) => A.card = s + 1)) h
      rwa [map_add, map_zero, mem_coordFilterPolynomials.mp (diracOuterOn_mem_gradePolynomials S hP),
        polyCoeffMap_eq_zero_of_disjoint (fun A (hA : A.card = s - 1) hA' => by omega)
          (diracInnerOn_mem_gradePolynomials S hP), add_zero] at h'
    exact ⟨h1, by rwa [h1, zero_add] at h⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, add_zero]

/-- **The Hodge–de Rham system**: a `Cl^s_m`-valued `P` is monogenic exactly when `∂ ∧ P = 0` and
`∂ • P = 0` [BDeSL12, p. 307]. -/
theorem polynomialDirac_eq_zero_iff_of_mem_gradePolynomials {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) :
    polynomialDirac P = 0 ↔ diracOuterOn univ P = 0 ∧ diracInnerOn univ P = 0 := by
  rw [← diracOn_univ]
  exact diracOn_eq_zero_iff_of_mem_gradePolynomials univ hP

/-- **`H^s_k(ℝ^m)`**: the `k`-homogeneous monogenic `Cl^s_m`-valued polynomials
[BDeSL12, p. 307]. -/
def hodgeDeRhamSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  homogeneousMonogenicSubmodule m k ⊓ gradePolynomials m s

/-- **`H^s_k(ℝ^m)` is the space of `k`-homogeneous solutions of the Hodge–de Rham system
`∂ ∧ P = 0`, `∂ • P = 0`** [BDeSL12, p. 307]. -/
theorem mem_hodgeDeRhamSubmodule_iff {s k : ℕ} {P : CliffordPolynomial m} :
    P ∈ hodgeDeRhamSubmodule m s k ↔
      P ∈ homogeneousCliffordSubmodule m k ∧ P ∈ gradePolynomials m s ∧
        diracOuterOn univ P = 0 ∧ diracInnerOn univ P = 0 := by
  rw [hodgeDeRhamSubmodule, Submodule.mem_inf, mem_homogeneousMonogenicSubmodule,
    PolynomialMonogenic]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3, (polynomialDirac_eq_zero_iff_of_mem_gradePolynomials h3).mp h2⟩
  · rintro ⟨h1, h3, h2⟩
    exact ⟨⟨h1, (polynomialDirac_eq_zero_iff_of_mem_gradePolynomials h3).mpr h2⟩, h3⟩

/-! ## Polynomials on `ℝ^{m−1}` -/

variable {n : ℕ}

/-- The indices `{1, …, m − 1}` of `ℝ^{m−1} ⊂ ℝ^m`, `m = n + 1`. -/
abbrev lowerIndices (n : ℕ) : Finset (Fin (n + 1)) := {Fin.last n}ᶜ

private theorem card_lowerIndices (n : ℕ) : (lowerIndices n).card = n := by
  simp [lowerIndices, Finset.card_compl]

/-- `mem_lowerMonogenicSubmodule` with `∂_{x_m}` written as `polyPartial`. -/
theorem mem_lowerMonogenicSubmodule_polyPartial {j : ℕ} {P : CliffordPolynomial (n + 1)} :
    P ∈ lowerMonogenicSubmodule n j ↔
      P ∈ homogeneousCliffordSubmodule (n + 1) j ∧ polynomialDirac P = 0 ∧
        polyPartial (Fin.last n) P = 0 :=
  mem_lowerMonogenicSubmodule

/-- The monomials `e_A` of `Cl^t_{m−1}`: `#A = t` and no factor `e_m`. -/
abbrev lowerFilter (n t : ℕ) (A : Finset (Fin (n + 1))) : Prop := A.card = t ∧ Fin.last n ∉ A

/-- **`H^t_j(ℝ^{m−1})`**: the `j`-homogeneous monogenic polynomials independent of `x_m` whose
coefficients are `t`-vectors built from `e₁, …, e_{m−1}`. -/
def lowerHodgeDeRhamSubmodule (n t j : ℕ) : Submodule ℝ (CliffordPolynomial (n + 1)) :=
  lowerMonogenicSubmodule n j ⊓ coordFilterPolynomials (lowerFilter n t)

theorem mem_gradePolynomials_of_mem_lowerFilter {t : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) : P ∈ gradePolynomials (n + 1) t := by
  have h := polyCoeffMap_mem_coordFilterPolynomials (L := LinearMap.id)
    (q := fun A : Finset (Fin (n + 1)) => A.card = t)
    (cliffordCoordFilter_comp_of_monomial _ fun B hB => by
      simp [cliffordCoordFilter_monomial, hB.1]) hP
  rwa [polyCoeffMap, LinearMap.rTensor_id, LinearMap.id_apply] at h

/-- `∂_m = ∂̲ + e_m ∂_{x_m}`: for `P` independent of `x_m`, `∂P = ∂̲P`. -/
private theorem polynomialDirac_eq_diracOn_lowerIndices {P : CliffordPolynomial (n + 1)}
    (h0 : polyPartial (Fin.last n) P = 0) : polynomialDirac P = diracOn (lowerIndices n) P := by
  rw [← diracOn_univ, diracOn, diracOn, ← sum_compl_add_sum {Fin.last n}, sum_singleton,
    LinearMap.add_apply, mul_apply_eq_comp, h0, map_zero, add_zero]

/-- Euler's identity in the first `n` variables, for `P` independent of `x_m`. -/
private theorem eulerOn_lowerIndices {j : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) j) (h0 : polyPartial (Fin.last n) P = 0) :
    eulerOn (lowerIndices n) P = (j : ℝ) • P := by
  have h := polynomialEuler_eq_nsmul_of_mem_homogeneous hP
  rw [polynomialEuler_eq_sum, ← sum_compl_add_sum {Fin.last n}, sum_singleton,
    show polynomialPartialDerivative (Fin.last n) P = 0 from h0, map_zero, add_zero] at h
  rw [eulerOn, LinearMap.sum_apply, Nat.cast_smul_eq_nsmul, ← h]
  rfl

theorem diracOn_lower_eq_zero {t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) :
    diracOuterOn (lowerIndices n) H = 0 ∧ diracInnerOn (lowerIndices n) H = 0 := by
  obtain ⟨hl, hf⟩ := hH
  obtain ⟨-, hD, h0⟩ := mem_lowerMonogenicSubmodule_polyPartial.mp hl
  rw [polynomialDirac_eq_diracOn_lowerIndices h0] at hD
  exact (diracOn_eq_zero_iff_of_mem_gradePolynomials _
    (mem_gradePolynomials_of_mem_lowerFilter hf)).mp hD

/-! ## The number operators on `t`-vectors without `e_m` -/

private theorem vectorInner_vectorOuter_gen_monomial (i : Fin m) (B : Finset (Fin m)) :
    vectorInner (standardBasisVector i) (vectorOuter (standardBasisVector i)
      (euclideanCliffordMonomial m B)) = if i ∈ B then 0 else -euclideanCliffordMonomial m B := by
  have h := vectorInner_vectorOuter_add (standardBasisVector i) (standardBasisVector i)
    (euclideanCliffordMonomial m B)
  simp only [dotProduct_standardBasisVector, ↓reduceIte] at h
  split_ifs with hi
  · simp [vectorOuter_gen_monomial, hi, vectorInner]
  · simp only [vectorInner_gen_monomial, hi, ↓reduceIte] at h
    simpa [vectorOuter] using h

private theorem vectorOuter_vectorInner_gen_monomial (i : Fin m) (B : Finset (Fin m)) :
    vectorOuter (standardBasisVector i) (vectorInner (standardBasisVector i)
      (euclideanCliffordMonomial m B)) = if i ∈ B then -euclideanCliffordMonomial m B else 0 := by
  have h := vectorInner_vectorOuter_add (standardBasisVector i) (standardBasisVector i)
    (euclideanCliffordMonomial m B)
  simp only [dotProduct_standardBasisVector, ↓reduceIte] at h
  split_ifs with hi
  · simp only [vectorOuter_gen_monomial, hi, ↓reduceIte] at h
    simpa [vectorInner] using h
  · simp [vectorInner_gen_monomial, hi, vectorOuter]

/-- `∑_{i∈S} eᵢ · (eᵢ ∧ e_B) = −(#S − #B) e_B` for `B ⊆ S`. -/
theorem sum_vectorInner_vectorOuter_monomial {S B : Finset (Fin m)} (hB : B ⊆ S) :
    ∑ i ∈ S, vectorInner (standardBasisVector i) (vectorOuter (standardBasisVector i)
      (euclideanCliffordMonomial m B)) =
      (-((S.card : ℝ) - B.card)) • euclideanCliffordMonomial m B := by
  simp_rw [vectorInner_vectorOuter_gen_monomial]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, ← sdiff_eq_filter, card_sdiff_of_subset hB,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (card_le_card hB), smul_neg, ← neg_smul]

/-- `∑_{i∈S} eᵢ ∧ (eᵢ · e_B) = −#B e_B` for `B ⊆ S`. -/
theorem sum_vectorOuter_vectorInner_monomial {S B : Finset (Fin m)} (hB : B ⊆ S) :
    ∑ i ∈ S, vectorOuter (standardBasisVector i) (vectorInner (standardBasisVector i)
      (euclideanCliffordMonomial m B)) = (-(B.card : ℝ)) • euclideanCliffordMonomial m B := by
  simp_rw [vectorOuter_vectorInner_gen_monomial]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, filter_mem_eq_inter, inter_eq_right.mpr hB,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, ← neg_smul]

private theorem lowerFilter_subset {t : ℕ} {B : Finset (Fin (n + 1))} (hB : lowerFilter n t B) :
    B ⊆ lowerIndices n := fun i hi => by
  simp only [lowerIndices, mem_compl, mem_singleton]
  rintro rfl
  exact hB.2 hi

/-- `∑_{i<m} eᵢ · eᵢ ∧ = −(m − 1 − t)` on `t`-vectors without `e_m`. -/
private theorem sum_coeffInner_mul_coeffOuter_of_mem_lowerFilter {t : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) :
    (∑ i ∈ lowerIndices n, coeffInner i * coeffOuter i) P = (-((n : ℝ) - t)) • P := by
  have hL : (∑ i ∈ lowerIndices n, vectorInnerL (standardBasisVector i) *
      vectorOuterL (standardBasisVector i)) * cliffordCoordFilter (lowerFilter n t) =
      (-((n : ℝ) - t)) • cliffordCoordFilter (lowerFilter n t) := by
    apply (euclideanCliffordBasis (n + 1)).ext
    intro B
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, euclideanCliffordBasis_eq_monomial,
      cliffordCoordFilter_monomial]
    split_ifs with hB
    · simp only [LinearMap.sum_apply, mul_apply_eq_comp, vectorInnerL, vectorOuterL,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_vectorInner_vectorOuter_monomial (lowerFilter_subset hB), card_lowerIndices, hB.1]
    · simp
  rw [mem_coordFilterPolynomials] at hP
  rw [show (∑ i ∈ lowerIndices n, coeffInner i * coeffOuter i) = polyCoeffMap (∑ i ∈ lowerIndices n,
      vectorInnerL (standardBasisVector i) * vectorOuterL (standardBasisVector i)) by
    simp only [coeffInner, coeffOuter, polyCoeffMap_mul, polyCoeffMap_sum]]
  conv_lhs => rw [← hP]
  rw [← mul_apply_eq_comp, polyCoeffMap_mul, hL, polyCoeffMap_smul, LinearMap.smul_apply, hP]

/-- `∑_{i<m} eᵢ ∧ eᵢ · = −t` on `t`-vectors without `e_m`. -/
private theorem sum_coeffOuter_mul_coeffInner_of_mem_lowerFilter {t : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) :
    (∑ i ∈ lowerIndices n, coeffOuter i * coeffInner i) P = (-(t : ℝ)) • P := by
  have hL : (∑ i ∈ lowerIndices n, vectorOuterL (standardBasisVector i) *
      vectorInnerL (standardBasisVector i)) * cliffordCoordFilter (lowerFilter n t) =
      (-(t : ℝ)) • cliffordCoordFilter (lowerFilter n t) := by
    apply (euclideanCliffordBasis (n + 1)).ext
    intro B
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, euclideanCliffordBasis_eq_monomial,
      cliffordCoordFilter_monomial]
    split_ifs with hB
    · simp only [LinearMap.sum_apply, mul_apply_eq_comp, vectorInnerL, vectorOuterL,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_vectorOuter_vectorInner_monomial (lowerFilter_subset hB), hB.1]
    · simp
  rw [mem_coordFilterPolynomials] at hP
  rw [show (∑ i ∈ lowerIndices n, coeffOuter i * coeffInner i) = polyCoeffMap (∑ i ∈ lowerIndices n,
      vectorOuterL (standardBasisVector i) * vectorInnerL (standardBasisVector i)) by
    simp only [coeffInner, coeffOuter, polyCoeffMap_mul, polyCoeffMap_sum]]
  conv_lhs => rw [← hP]
  rw [← mul_apply_eq_comp, polyCoeffMap_mul, hL, polyCoeffMap_smul, LinearMap.smul_apply, hP]

/-! ## `∂̲ • (x̲ ∧ H)`, `∂̲ ∧ (x̲ • H)`, `∂̲ ∧ (x̲ ∧ H)` and `∂̲ • (x̲ • H)` -/

/-- `(∂_S •)(x_S ∧) = ∑ eᵢ · eᵢ ∧ − (x_S ∧)(∂_S •) − E_S`. -/
theorem diracInnerOn_mul_positionOuterOn (S : Finset (Fin m)) :
    diracInnerOn S * positionOuterOn S = ∑ i ∈ S, coeffInner i * coeffOuter i -
      positionOuterOn S * diracInnerOn S + (-1 : ℝ) • eulerOn S :=
  sum_mul_sum_anticomm (R := Module.End ℝ (CliffordPolynomial m)) S coeffInner coeffOuter
    polyCoordMul polyPartial (-1) (fun _ j => polyCoeffMap_mul_polyCoordMul _ j)
    (fun i _ => (polyCoeffMap_mul_polyPartial _ i).symm) polyPartial_mul_polyCoordMul
    coeffInner_mul_coeffOuter

/-- `(∂_S ∧)(x_S •) = ∑ eᵢ ∧ eᵢ · − (x_S •)(∂_S ∧) − E_S`. -/
theorem diracOuterOn_mul_positionInnerOn (S : Finset (Fin m)) :
    diracOuterOn S * positionInnerOn S = ∑ i ∈ S, coeffOuter i * coeffInner i -
      positionInnerOn S * diracOuterOn S + (-1 : ℝ) • eulerOn S :=
  sum_mul_sum_anticomm (R := Module.End ℝ (CliffordPolynomial m)) S coeffOuter coeffInner
    polyCoordMul polyPartial (-1) (fun _ j => polyCoeffMap_mul_polyCoordMul _ j)
    (fun i _ => (polyCoeffMap_mul_polyPartial _ i).symm) polyPartial_mul_polyCoordMul
    coeffOuter_mul_coeffInner

/-- `(∂_S ∧)(x_S ∧) = ∑ eᵢ ∧ eᵢ ∧ − (x_S ∧)(∂_S ∧)`, and `eᵢ ∧ eᵢ ∧ = 0`. -/
theorem diracOuterOn_mul_positionOuterOn (S : Finset (Fin m)) :
    diracOuterOn S * positionOuterOn S = ∑ i ∈ S, coeffOuter i * coeffOuter i -
      positionOuterOn S * diracOuterOn S + (0 : ℝ) • eulerOn S :=
  sum_mul_sum_anticomm (R := Module.End ℝ (CliffordPolynomial m)) S coeffOuter coeffOuter
    polyCoordMul polyPartial 0 (fun _ j => polyCoeffMap_mul_polyCoordMul _ j)
    (fun i _ => (polyCoeffMap_mul_polyPartial _ i).symm) polyPartial_mul_polyCoordMul
    coeffOuter_mul_coeffOuter

/-- `(∂_S •)(x_S •) = ∑ eᵢ · eᵢ · − (x_S •)(∂_S •)`, and `eᵢ · eᵢ · = 0`. -/
theorem diracInnerOn_mul_positionInnerOn (S : Finset (Fin m)) :
    diracInnerOn S * positionInnerOn S = ∑ i ∈ S, coeffInner i * coeffInner i -
      positionInnerOn S * diracInnerOn S + (0 : ℝ) • eulerOn S :=
  sum_mul_sum_anticomm (R := Module.End ℝ (CliffordPolynomial m)) S coeffInner coeffInner
    polyCoordMul polyPartial 0 (fun _ j => polyCoeffMap_mul_polyCoordMul _ j)
    (fun i _ => (polyCoeffMap_mul_polyPartial _ i).symm) polyPartial_mul_polyCoordMul
    coeffInner_mul_coeffInner

theorem coeffOuter_mul_self (i : Fin m) : coeffOuter i * coeffOuter i = 0 := by
  rw [coeffOuter, polyCoeffMap_mul, ← polyCoeffMap_zero]
  congr 1
  exact LinearMap.ext fun a => vectorOuter_vectorOuter _ a

theorem coeffInner_mul_self (i : Fin m) : coeffInner i * coeffInner i = 0 := by
  rw [coeffInner, polyCoeffMap_mul, ← polyCoeffMap_zero]
  congr 1
  exact LinearMap.ext fun a => vectorInner_vectorInner _ a

/-- **`∂̲ • (x̲ ∧ H) = −(m − 1 − t + j) H`** for `H ∈ H^t_j(ℝ^{m−1})`. -/
theorem diracInnerOn_positionOuterOn_of_mem_lower {t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) :
    diracInnerOn (lowerIndices n) (positionOuterOn (lowerIndices n) H) =
      (-((n : ℝ) - t + j)) • H := by
  have h := congrArg (fun T => T H) (diracInnerOn_mul_positionOuterOn (lowerIndices n))
  obtain ⟨hhom, -, h0⟩ := mem_lowerMonogenicSubmodule_polyPartial.mp hH.1
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply] at h
  rw [h, sum_coeffInner_mul_coeffOuter_of_mem_lowerFilter hH.2, (diracOn_lower_eq_zero hH).2,
    map_zero, sub_zero, eulerOn_lowerIndices hhom h0, smul_smul]
  module

/-- **`∂̲ ∧ (x̲ • H) = −(t + j) H`** for `H ∈ H^t_j(ℝ^{m−1})`. -/
theorem diracOuterOn_positionInnerOn_of_mem_lower {t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) :
    diracOuterOn (lowerIndices n) (positionInnerOn (lowerIndices n) H) = (-((t : ℝ) + j)) • H := by
  have h := congrArg (fun T => T H) (diracOuterOn_mul_positionInnerOn (lowerIndices n))
  obtain ⟨hhom, -, h0⟩ := mem_lowerMonogenicSubmodule_polyPartial.mp hH.1
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply] at h
  rw [h, sum_coeffOuter_mul_coeffInner_of_mem_lowerFilter hH.2, (diracOn_lower_eq_zero hH).1,
    map_zero, sub_zero, eulerOn_lowerIndices hhom h0, smul_smul]
  module

/-- **`∂̲ ∧ (x̲ ∧ H) = 0`** for `H ∈ H^t_j(ℝ^{m−1})`. -/
theorem diracOuterOn_positionOuterOn_of_mem_lower {t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) :
    diracOuterOn (lowerIndices n) (positionOuterOn (lowerIndices n) H) = 0 := by
  rw [← mul_apply_eq_comp, diracOuterOn_mul_positionOuterOn]
  simp only [coeffOuter_mul_self, sum_const_zero, zero_smul, add_zero, LinearMap.sub_apply,
    mul_apply_eq_comp, (diracOn_lower_eq_zero hH).1, map_zero, sub_zero, LinearMap.zero_apply]

/-- **`∂̲ • (x̲ • H) = 0`** for `H ∈ H^t_j(ℝ^{m−1})`. -/
theorem diracInnerOn_positionInnerOn_of_mem_lower {t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) :
    diracInnerOn (lowerIndices n) (positionInnerOn (lowerIndices n) H) = 0 := by
  rw [← mul_apply_eq_comp, diracInnerOn_mul_positionInnerOn]
  simp only [coeffInner_mul_self, sum_const_zero, zero_smul, add_zero, LinearMap.sub_apply,
    mul_apply_eq_comp, (diracOn_lower_eq_zero hH).2, map_zero, sub_zero, LinearMap.zero_apply]

/-! ## `(x̲ ∧ + β x̲ •) H` -/

private theorem mem_lowerIndices_iff {i : Fin (n + 1)} : i ∈ lowerIndices n ↔ i ≠ Fin.last n := by
  simp [lowerIndices]

/-- `x̲ ∧`, `x̲ •` and every `∑_{i<m} xᵢ Lᵢ` commute with `∂_{x_m}`. -/
private theorem polyPartial_last_sum_polyCoordMul
    (L : Fin (n + 1) → EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1))
    (Q : CliffordPolynomial (n + 1)) :
    polyPartial (Fin.last n) ((∑ i ∈ lowerIndices n, polyCoordMul i * polyCoeffMap (L i)) Q) =
      (∑ i ∈ lowerIndices n, polyCoordMul i * polyCoeffMap (L i)) (polyPartial (Fin.last n) Q) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_apply_eq_comp, ← mul_assoc, polyPartial_mul_polyCoordMul_of_ne
      (Ne.symm (mem_lowerIndices_iff.mp hi)), mul_assoc, ← polyCoeffMap_mul_polyPartial, ← mul_assoc]
  rfl

private theorem sum_polyCoordMul_mem_homogeneous {j : ℕ}
    (L : Fin (n + 1) → EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1))
    {Q : CliffordPolynomial (n + 1)} (hQ : Q ∈ homogeneousCliffordSubmodule (n + 1) j) :
    (∑ i ∈ lowerIndices n, polyCoordMul i * polyCoeffMap (L i)) Q ∈
      homogeneousCliffordSubmodule (n + 1) (j + 1) := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    polynomialCoordinateMultiplication_mem_homogeneous i (polyCoeffMap_mem_homogeneous _ hQ)

/-- `∂(x̲ ∧ H + β x̲ • H) = −((m − 1 − t + j) + β (t + j)) H` for `H ∈ H^t_j(ℝ^{m−1})`. -/
theorem polynomialDirac_positionOuter_add_smul_positionInner {t j : ℕ}
    {H : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (β : ℝ) :
    polynomialDirac (positionOuterOn (lowerIndices n) H + β • positionInnerOn (lowerIndices n) H) =
      (-(((n : ℝ) - t + j) + β * (t + j))) • H := by
  obtain ⟨-, -, h0⟩ := mem_lowerMonogenicSubmodule_polyPartial.mp hH.1
  have hl : polyPartial (Fin.last n)
      (positionOuterOn (lowerIndices n) H + β • positionInnerOn (lowerIndices n) H) = 0 := by
    rw [map_add, map_smul, positionOuterOn, positionInnerOn]
    simp only [coeffOuter, coeffInner]
    rw [polyPartial_last_sum_polyCoordMul, polyPartial_last_sum_polyCoordMul, h0]
    simp
  rw [polynomialDirac_eq_diracOn_lowerIndices hl, ← diracOuterOn_add_diracInnerOn,
    LinearMap.add_apply, map_add, map_add, map_smul, map_smul,
    diracOuterOn_positionOuterOn_of_mem_lower hH, diracOuterOn_positionInnerOn_of_mem_lower hH,
    diracInnerOn_positionOuterOn_of_mem_lower hH, diracInnerOn_positionInnerOn_of_mem_lower hH,
    smul_smul]
  module

/-- `x̲ ∧ H + β x̲ • H` is `(j + 1)`-homogeneous and independent of `x_m`. -/
private theorem positionOuter_add_smul_positionInner_mem_aux {j : ℕ} {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ homogeneousCliffordSubmodule (n + 1) j) (h0 : polyPartial (Fin.last n) Q = 0)
    (a b : ℝ) :
    a • positionOuterOn (lowerIndices n) Q + b • positionInnerOn (lowerIndices n) Q ∈
        homogeneousCliffordSubmodule (n + 1) (j + 1) ∧
      polyPartial (Fin.last n)
        (a • positionOuterOn (lowerIndices n) Q + b • positionInnerOn (lowerIndices n) Q) = 0 := by
  simp only [positionOuterOn, positionInnerOn, coeffOuter, coeffInner]
  refine ⟨Submodule.add_mem _ (Submodule.smul_of_tower_mem _ _ (sum_polyCoordMul_mem_homogeneous _ hQ))
    (Submodule.smul_of_tower_mem _ _ (sum_polyCoordMul_mem_homogeneous _ hQ)), ?_⟩
  rw [map_add, map_smul, map_smul, polyPartial_last_sum_polyCoordMul,
    polyPartial_last_sum_polyCoordMul, h0]
  simp

/-- **For the paper's `β = −(j + m − 1 − t)/(j + t)`, `(x̲ ∧ + β x̲ •) H ∈ M_{j+1}(ℝ^{m−1}, Cl_m)`**
for `H ∈ H^t_j(ℝ^{m−1})`, `j + t ≠ 0` [BDeSL12, Theorem 3, p. 307]. -/
private theorem positionOuter_add_smul_positionInner_mem_lower {t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hjt : (j : ℝ) + t ≠ 0) :
    positionOuterOn (lowerIndices n) H +
        (-((j : ℝ) + n - t) / (j + t)) • positionInnerOn (lowerIndices n) H ∈
      lowerMonogenicSubmodule n (j + 1) := by
  obtain ⟨hhom, -, h0⟩ := mem_lowerMonogenicSubmodule_polyPartial.mp hH.1
  obtain ⟨h1, h2⟩ := positionOuter_add_smul_positionInner_mem_aux hhom h0 1
    (-((j : ℝ) + n - t) / (j + t))
  rw [one_smul] at h1 h2
  refine mem_lowerMonogenicSubmodule_polyPartial.mpr ⟨h1, ?_, h2⟩
  rw [polynomialDirac_positionOuter_add_smul_positionInner hH]
  field_simp
  ring_nf
  simp

/-- **`(x̲ ∧ + β x̲ •) H` is monogenic exactly for `β = −(j + m − 1 − t)/(j + t)`** for
`0 ≠ H ∈ H^t_j(ℝ^{m−1})`, `j + t ≠ 0` [BDeSL12, Theorem 3, p. 307]. -/
theorem positionOuter_add_smul_positionInner_mem_lower_iff {t j : ℕ}
    {H : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hH0 : H ≠ 0)
    (hjt : (j : ℝ) + t ≠ 0) (β : ℝ) :
    positionOuterOn (lowerIndices n) H + β • positionInnerOn (lowerIndices n) H ∈
        lowerMonogenicSubmodule n (j + 1) ↔ β = -((j : ℝ) + n - t) / (j + t) := by
  obtain ⟨hhom, -, h0⟩ := mem_lowerMonogenicSubmodule_polyPartial.mp hH.1
  obtain ⟨h1, h2⟩ := positionOuter_add_smul_positionInner_mem_aux hhom h0 1 β
  rw [one_smul] at h1 h2
  rw [mem_lowerMonogenicSubmodule_polyPartial, polynomialDirac_positionOuter_add_smul_positionInner hH,
    smul_eq_zero, or_iff_left hH0, eq_div_iff hjt]
  constructor
  · rintro ⟨-, h, -⟩
    linarith
  · intro h
    exact ⟨h1, by linarith, h2⟩

/-! ## Left multiplication by `e_m` -/

/-- Left multiplication by `e_m` on the coefficients. -/
def mulGenLast (n : ℕ) : Module.End ℝ (CliffordPolynomial (n + 1)) :=
  polyCoeffMap (LinearMap.mulLeft ℝ (euclideanCliffordGenerator (Fin.last n)))

private theorem vectorOuter_ι_mul {i l : Fin m} (h : i ≠ l) (a : EuclideanCliffordAlgebra m) :
    vectorOuter (standardBasisVector i) (ιₘ (standardBasisVector l) * a) =
      -(ιₘ (standardBasisVector l) * vectorOuter (standardBasisVector i) a) := by
  rw [vectorOuter, vectorOuter, map_mul, CliffordAlgebra.involute_ι, ← mul_assoc,
    ι_standardBasisVector_mul_comm h]
  simp only [neg_mul, mul_assoc, mul_add, mul_smul_comm]
  module

private theorem vectorInner_ι_mul {i l : Fin m} (h : i ≠ l) (a : EuclideanCliffordAlgebra m) :
    vectorInner (standardBasisVector i) (ιₘ (standardBasisVector l) * a) =
      -(ιₘ (standardBasisVector l) * vectorInner (standardBasisVector i) a) := by
  rw [vectorInner, vectorInner, map_mul, CliffordAlgebra.involute_ι, ← mul_assoc,
    ι_standardBasisVector_mul_comm h]
  simp only [neg_mul, mul_assoc, mul_sub, mul_smul_comm]
  module

private theorem coeffOuter_mul_mulGenLast {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    coeffOuter i * mulGenLast n = -(mulGenLast n * coeffOuter i) := by
  rw [coeffOuter, mulGenLast, polyCoeffMap_mul, polyCoeffMap_mul, ← polyCoeffMap_neg]
  congr 1
  exact LinearMap.ext fun a => vectorOuter_ι_mul hi a

private theorem coeffInner_mul_mulGenLast {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    coeffInner i * mulGenLast n = -(mulGenLast n * coeffInner i) := by
  rw [coeffInner, mulGenLast, polyCoeffMap_mul, polyCoeffMap_mul, ← polyCoeffMap_neg]
  congr 1
  exact LinearMap.ext fun a => vectorInner_ι_mul hi a

private theorem mulGenLast_mul_self : mulGenLast n * mulGenLast n = -1 := by
  rw [mulGenLast, polyCoeffMap_mul, ← polyCoeffMap_one, ← polyCoeffMap_neg]
  congr 1
  refine LinearMap.ext fun a => ?_
  simp [← mul_assoc]

theorem coeffOuter_mulGenLast_apply {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    (Q : CliffordPolynomial (n + 1)) : coeffOuter i (mulGenLast n Q) = -mulGenLast n (coeffOuter i Q) :=
  congrArg (fun T => T Q) (coeffOuter_mul_mulGenLast hi)

theorem coeffInner_mulGenLast_apply {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    (Q : CliffordPolynomial (n + 1)) : coeffInner i (mulGenLast n Q) = -mulGenLast n (coeffInner i Q) :=
  congrArg (fun T => T Q) (coeffInner_mul_mulGenLast hi)

private theorem polyCoordMul_mulGenLast_apply (i : Fin (n + 1)) (Q : CliffordPolynomial (n + 1)) :
    polyCoordMul i (mulGenLast n Q) = mulGenLast n (polyCoordMul i Q) :=
  (congrArg (fun T => T Q) (polyCoeffMap_mul_polyCoordMul _ i)).symm

theorem polyPartial_mulGenLast_apply (i : Fin (n + 1)) (Q : CliffordPolynomial (n + 1)) :
    polyPartial i (mulGenLast n Q) = mulGenLast n (polyPartial i Q) :=
  (congrArg (fun T => T Q) (polyCoeffMap_mul_polyPartial _ i)).symm

/-- `x̲ ∧ (e_m Q) = −e_m (x̲ ∧ Q)`. -/
theorem positionOuterOn_mulGenLast (Q : CliffordPolynomial (n + 1)) :
    positionOuterOn (lowerIndices n) (mulGenLast n Q) =
      -mulGenLast n (positionOuterOn (lowerIndices n) Q) := by
  simp only [positionOuterOn, LinearMap.sum_apply, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coeffOuter_mulGenLast_apply (mem_lowerIndices_iff.mp hi),
    map_neg, polyCoordMul_mulGenLast_apply]

/-- `x̲ • (e_m Q) = −e_m (x̲ • Q)`. -/
theorem positionInnerOn_mulGenLast (Q : CliffordPolynomial (n + 1)) :
    positionInnerOn (lowerIndices n) (mulGenLast n Q) =
      -mulGenLast n (positionInnerOn (lowerIndices n) Q) := by
  simp only [positionInnerOn, LinearMap.sum_apply, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coeffInner_mulGenLast_apply (mem_lowerIndices_iff.mp hi),
    map_neg, polyCoordMul_mulGenLast_apply]

/-- `∂̲ (e_m Q) = −e_m ∂̲ Q`. -/
private theorem diracOn_mulGenLast (Q : CliffordPolynomial (n + 1)) :
    diracOn (lowerIndices n) (mulGenLast n Q) = -mulGenLast n (diracOn (lowerIndices n) Q) := by
  rw [← diracOuterOn_add_diracInnerOn]
  simp only [diracOuterOn, diracInnerOn, LinearMap.add_apply, LinearMap.sum_apply, map_add,
    map_sum, neg_add, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun i hi => ?_
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, polyPartial_mulGenLast_apply,
      coeffOuter_mulGenLast_apply (mem_lowerIndices_iff.mp hi)]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, polyPartial_mulGenLast_apply,
      coeffInner_mulGenLast_apply (mem_lowerIndices_iff.mp hi)]

/-- `e_m M_j(ℝ^{m−1}, Cl_m) ⊆ M_j(ℝ^{m−1}, Cl_m)`. -/
theorem mulGenLast_mem_lowerMonogenic {j : ℕ} {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ lowerMonogenicSubmodule n j) : mulGenLast n Q ∈ lowerMonogenicSubmodule n j := by
  obtain ⟨hhom, hD, h0⟩ := mem_lowerMonogenicSubmodule_polyPartial.mp hQ
  have h0' : polyPartial (Fin.last n) (mulGenLast n Q) = 0 := by
    rw [mulGenLast, ← mul_apply_eq_comp, ← polyCoeffMap_mul_polyPartial, mul_apply_eq_comp, h0,
      map_zero]
  refine mem_lowerMonogenicSubmodule_polyPartial.mpr ⟨polyCoeffMap_mem_homogeneous _ hhom, ?_, h0'⟩
  rw [polynomialDirac_eq_diracOn_lowerIndices h0', diracOn_mulGenLast,
    ← polynomialDirac_eq_diracOn_lowerIndices h0, hD, map_zero, neg_zero]

/-- **The second factor of the embedding factor `X^{s,t,m}_{k,j}`** [BDeSL12, Theorem 3, p. 307]:
for `H ∈ H^t_j(ℝ^{m−1})`, `t ∈ {s − 1, s}`, and the paper's `β = −(j + m − 1 − t)/(j + t)`
(`j + t ≠ 0`, `β ≠ 0`),
`(β^{t−s}(x̲ ∧) + β^{t−s+1}(x̲ •)) e_m^{s−t+1} H ∈ M_{j+1}(ℝ^{m−1}, Cl_m)`, the operators applied
to `e_m^{s−t+1} H`. -/
theorem embeddingSecondFactor_mem_lower {s t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hst : t = s ∨ t + 1 = s)
    (hjt : (j : ℝ) + t ≠ 0) (hβ : (j : ℝ) + n - t ≠ 0) :
    ((-((j : ℝ) + n - t) / (j + t)) ^ ((t : ℤ) - s) • positionOuterOn (lowerIndices n) +
        (-((j : ℝ) + n - t) / (j + t)) ^ ((t : ℤ) - s + 1) • positionInnerOn (lowerIndices n))
      ((mulGenLast n ^ (s - t + 1)) H) ∈ lowerMonogenicSubmodule n (j + 1) := by
  have hK := positionOuter_add_smul_positionInner_mem_lower hH hjt
  set β : ℝ := -((j : ℝ) + n - t) / (j + t) with hβdef
  rcases hst with rfl | rfl
  · simp only [sub_self, zpow_zero, zero_add, zpow_one, one_smul, Nat.sub_self, pow_one,
      LinearMap.add_apply, LinearMap.smul_apply]
    rw [positionOuterOn_mulGenLast, positionInnerOn_mulGenLast,
      show -mulGenLast n (positionOuterOn (lowerIndices n) H) +
          β • -mulGenLast n (positionInnerOn (lowerIndices n) H) =
        -mulGenLast n (positionOuterOn (lowerIndices n) H + β • positionInnerOn (lowerIndices n) H)
        by rw [map_add, map_smul, smul_neg, neg_add]]
    exact Submodule.neg_mem _ (mulGenLast_mem_lowerMonogenic hK)
  · have hβ0 : β ≠ 0 := div_ne_zero (neg_ne_zero.mpr hβ) hjt
    have e1 : ((t : ℤ) - (t + 1 : ℕ)) = -1 := by push_cast; ring
    rw [e1, show (-1 : ℤ) + 1 = 0 by norm_num, show t + 1 - t + 1 = 2 by omega, pow_two, mulGenLast_mul_self, zpow_neg_one,
      zpow_zero, one_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      one_apply_eq_self, map_neg]
    rw [show -(β⁻¹ • positionOuterOn (lowerIndices n) H + positionInnerOn (lowerIndices n) H) =
      (-β⁻¹) • (positionOuterOn (lowerIndices n) H + β • positionInnerOn (lowerIndices n) H) by
        rw [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hβ0]; module]
    exact Submodule.smul_mem _ _ hK

/-! ## The kernel of `∂_{x_m}` on `H^s_k(ℝ^m)` -/

/-- `e_B e_m = −e_{B∖{m}}` for `m ∈ B` and `e_{B∪{m}}` for `m ∉ B`. -/
private theorem monomial_mul_gen_last (B : Finset (Fin (n + 1))) :
    euclideanCliffordMonomial (n + 1) B * euclideanCliffordGenerator (Fin.last n) =
      if Fin.last n ∈ B then -euclideanCliffordMonomial (n + 1) (B.erase (Fin.last n))
      else euclideanCliffordMonomial (n + 1) (insert (Fin.last n) B) := by
  rw [euclideanCliffordGenerator, euclideanCliffordMonomial_mul_gen,
    Finset.filter_eq_empty_iff.mpr fun x _ => not_lt.mpr (Fin.le_last x), card_empty, add_zero,
    symmDiff_singleton_eq]
  split_ifs <;> simp

/-- The filter "no factor `e_m`". -/
abbrev lastFreeFilter (n : ℕ) (A : Finset (Fin (n + 1))) : Prop := Fin.last n ∉ A

/-- The coefficient of `e_m` on the right: `a ↦ a''` for `a = a' + a'' e_m`, `a', a''` free of `e_m`. -/
def lastCoeff (n : ℕ) : EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  cliffordCoordFilter (lastFreeFilter n) ∘ₗ
    LinearMap.mulRight ℝ (-euclideanCliffordGenerator (Fin.last n))

private theorem lastCoeff_monomial (B : Finset (Fin (n + 1))) :
    lastCoeff n (euclideanCliffordMonomial (n + 1) B) =
      if Fin.last n ∈ B then euclideanCliffordMonomial (n + 1) (B.erase (Fin.last n)) else 0 := by
  rw [lastCoeff, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_neg, monomial_mul_gen_last]
  split_ifs with h
  · rw [neg_neg, cliffordCoordFilter_monomial]
    simp
  · rw [map_neg, cliffordCoordFilter_monomial]
    simp

/-- `a = a' + a'' e_m`. -/
theorem lastFree_add_lastCoeff_mul :
    cliffordCoordFilter (lastFreeFilter n) +
        LinearMap.mulRight ℝ (euclideanCliffordGenerator (Fin.last n)) ∘ₗ lastCoeff n = 1 := by
  apply (euclideanCliffordBasis (n + 1)).ext
  intro B
  simp only [LinearMap.add_apply, LinearMap.comp_apply, euclideanCliffordBasis_eq_monomial,
    cliffordCoordFilter_monomial, lastCoeff_monomial, LinearMap.mulRight_apply, one_apply_eq_self]
  by_cases h : Fin.last n ∈ B
  · simp only [lastFreeFilter, h, not_true_eq_false, ↓reduceIte, zero_add]
    rw [monomial_mul_gen_last]
    simp [h, insert_erase h]
  · simp [h]

private theorem gen_mul_monomial_lastFree {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    (B : Finset (Fin (n + 1))) :
    cliffordCoordFilter (lastFreeFilter n)
        (euclideanCliffordGenerator i * euclideanCliffordMonomial (n + 1) B) =
      euclideanCliffordGenerator i *
        cliffordCoordFilter (lastFreeFilter n) (euclideanCliffordMonomial (n + 1) B) := by
  rw [cliffordCoordFilter_monomial (lastFreeFilter n) B, euclideanCliffordGenerator]
  by_cases hiB : i ∈ B
  · rw [gen_mul_monomial_of_mem hiB, map_smul, cliffordCoordFilter_monomial]
    by_cases hl : Fin.last n ∈ B
    · simp [hl, mem_erase, Ne.symm hi]
    · simp [hl, mem_erase, gen_mul_monomial_of_mem hiB]
  · rw [gen_mul_monomial_of_notMem hiB, map_smul, cliffordCoordFilter_monomial]
    by_cases hl : Fin.last n ∈ B
    · simp [hl, mem_insert]
    · simp [hl, mem_insert, Ne.symm hi, gen_mul_monomial_of_notMem hiB]

/-- Dropping the monomials with a factor `e_m` commutes with `eᵢ`, `i < m`. -/
private theorem lastFreeFilter_mul_mulLeft {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    cliffordCoordFilter (lastFreeFilter n) * LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) =
      LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) * cliffordCoordFilter (lastFreeFilter n) := by
  apply (euclideanCliffordBasis (n + 1)).ext
  intro B
  simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, euclideanCliffordBasis_eq_monomial]
  exact gen_mul_monomial_lastFree hi B

private theorem lastCoeff_mul_mulLeft {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    lastCoeff n * LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) =
      LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) * lastCoeff n := by
  have h := lastFreeFilter_mul_mulLeft hi
  refine LinearMap.ext fun a => ?_
  have h' := congrArg (fun T => T (a * -euclideanCliffordGenerator (Fin.last n))) h
  simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply] at h'
  simp only [lastCoeff, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_assoc]
  exact h'

/-- A coefficient map commuting with the `eᵢ`, `i ∈ S`, commutes with `∂_S`. -/
private theorem diracOn_polyCoeffMap {S : Finset (Fin m)}
    {L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m}
    (hL : ∀ i ∈ S, L * LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) =
      LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) * L) (Q : CliffordPolynomial m) :
    diracOn S (polyCoeffMap L Q) = polyCoeffMap L (diracOn S Q) := by
  rw [diracOn, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (polyPartial i),
    ← polyCoeffMap_mul_polyPartial, mul_apply_eq_comp, ← mul_apply_eq_comp, polyCoeffMap_mul,
    ← hL i hi, ← polyCoeffMap_mul, mul_apply_eq_comp]

private theorem polyCoeffMap_mem_lowerMonogenic {j : ℕ}
    {L : EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1)}
    (hL : ∀ i ∈ lowerIndices n, L * LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) =
      LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) * L) {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) j) (hD : polynomialDirac P = 0)
    (h0 : polyPartial (Fin.last n) P = 0) : polyCoeffMap L P ∈ lowerMonogenicSubmodule n j := by
  have h0' : polyPartial (Fin.last n) (polyCoeffMap L P) = 0 := by
    rw [← mul_apply_eq_comp, ← polyCoeffMap_mul_polyPartial, mul_apply_eq_comp, h0, map_zero]
  refine mem_lowerMonogenicSubmodule_polyPartial.mpr ⟨polyCoeffMap_mem_homogeneous _ hP, ?_, h0'⟩
  rw [polynomialDirac_eq_diracOn_lowerIndices h0', diracOn_polyCoeffMap hL,
    ← polynomialDirac_eq_diracOn_lowerIndices h0, hD, map_zero]

/-- Right multiplication by `e_m` on the coefficients is the product with the constant `e_m`. -/
private theorem mul_ofClifford_gen_last (B : CliffordPolynomial (n + 1)) :
    B * CliffordPolynomial.ofClifford (euclideanCliffordGenerator (Fin.last n)) =
      polyCoeffMap (LinearMap.mulRight ℝ (euclideanCliffordGenerator (Fin.last n))) B := by
  induction B using TensorProduct.inductionOn with
  | tmul b q =>
      change (b ⊗ₜ[ℝ] q) * (_ ⊗ₜ[ℝ] 1) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rfl
  | add x y hx hy => rw [add_mul, hx, hy, map_add]

/-- **The kernel of `∂_{x_m}` on `H^s_k(ℝ^m)`**: a `P ∈ H^s_k(ℝ^m)` independent of `x_m` is
`A + B e_m` with `A ∈ H^s_k(ℝ^{m−1})` and `B ∈ H^{s−1}_k(ℝ^{m−1})` (for `s = 0`, `B = 0`). -/
theorem exists_eq_add_mul_gen_last_of_mem_hodgeDeRham {s k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ hodgeDeRhamSubmodule (n + 1) s k) (h0 : polyPartial (Fin.last n) P = 0) :
    ∃ A ∈ lowerHodgeDeRhamSubmodule n s k, ∃ B ∈ lowerHodgeDeRhamSubmodule n (s - 1) k,
      P = A + B * CliffordPolynomial.ofClifford (euclideanCliffordGenerator (Fin.last n)) := by
  obtain ⟨hPm, hPg⟩ := hP
  obtain ⟨hhom, hD⟩ := (mem_homogeneousMonogenicSubmodule P).mp hPm
  refine ⟨polyCoeffMap (cliffordCoordFilter (lastFreeFilter n)) P, ⟨?_, ?_⟩,
    polyCoeffMap (lastCoeff n) P, ⟨?_, ?_⟩, ?_⟩
  · exact polyCoeffMap_mem_lowerMonogenic
      (fun i hi => lastFreeFilter_mul_mulLeft (mem_lowerIndices_iff.mp hi)) hhom hD h0
  · refine polyCoeffMap_mem_coordFilterPolynomials
      (cliffordCoordFilter_comp_of_monomial _ fun B hB => ?_) hPg
    rw [cliffordCoordFilter_monomial (lastFreeFilter n)]
    split_ifs with h
    · rw [cliffordCoordFilter_monomial]
      simp [hB, h]
    · rw [map_zero]
  · exact polyCoeffMap_mem_lowerMonogenic
      (fun i hi => lastCoeff_mul_mulLeft (mem_lowerIndices_iff.mp hi)) hhom hD h0
  · refine polyCoeffMap_mem_coordFilterPolynomials
      (cliffordCoordFilter_comp_of_monomial _ fun B hB => ?_) hPg
    rw [lastCoeff_monomial]
    split_ifs with h
    · rw [cliffordCoordFilter_monomial]
      simp [card_erase_of_mem h, hB]
    · rw [map_zero]
  · rw [mul_ofClifford_gen_last, ← mul_apply_eq_comp, polyCoeffMap_mul, ← LinearMap.add_apply,
      ← polyCoeffMap_add, Module.End.mul_eq_comp, lastFree_add_lastCoeff_mul, polyCoeffMap_one,
      one_apply_eq_self]

/-- `B e_m = (−1)^t e_m B` for `B` with `t`-vector coefficients free of `e_m`. -/
private theorem mul_ofClifford_gen_last_of_mem_lowerFilter {t : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ coordFilterPolynomials (lowerFilter n t)) :
    B * CliffordPolynomial.ofClifford (euclideanCliffordGenerator (Fin.last n)) =
      ((-1 : ℝ) ^ t) • mulGenLast n B := by
  have hL : LinearMap.mulRight ℝ (euclideanCliffordGenerator (Fin.last n)) ∘ₗ
      cliffordCoordFilter (lowerFilter n t) = ((-1 : ℝ) ^ t) •
        (LinearMap.mulLeft ℝ (euclideanCliffordGenerator (Fin.last n)) ∘ₗ
          cliffordCoordFilter (lowerFilter n t)) := by
    apply (euclideanCliffordBasis (n + 1)).ext
    intro C
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, euclideanCliffordBasis_eq_monomial,
      cliffordCoordFilter_monomial, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    split_ifs with hC
    · rw [euclideanCliffordGenerator, gen_mul_euclideanCliffordMonomial_eq, smul_smul,
        erase_eq_of_notMem hC.2, hC.1, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_smul]
    · simp
  rw [mul_ofClifford_gen_last, mulGenLast]
  rw [mem_coordFilterPolynomials] at hB
  conv_lhs => rw [← hB]
  conv_rhs => rw [← hB]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, polyCoeffMap_mul, polyCoeffMap_mul,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, hL, polyCoeffMap_smul, LinearMap.smul_apply]

/-- The kernel of `∂_{x_m}` on `H^s_k(ℝ^m)`, with `e_m` on the left: `P = A + e_m B`. -/
theorem exists_eq_add_mulGenLast_of_mem_hodgeDeRham {s k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ hodgeDeRhamSubmodule (n + 1) s k) (h0 : polyPartial (Fin.last n) P = 0) :
    ∃ A ∈ lowerHodgeDeRhamSubmodule n s k, ∃ B ∈ lowerHodgeDeRhamSubmodule n (s - 1) k,
      P = A + mulGenLast n B := by
  obtain ⟨A, hA, B, hB, rfl⟩ := exists_eq_add_mul_gen_last_of_mem_hodgeDeRham hP h0
  refine ⟨A, hA, ((-1 : ℝ) ^ (s - 1)) • B, Submodule.smul_mem _ _ hB, ?_⟩
  rw [mul_ofClifford_gen_last_of_mem_lowerFilter hB.2, map_smul]

/-! ## Grades of the terms of `X^{s,t,m}_{k,j} H` -/

private theorem cliffordPolynomial_mul_zero (a : CliffordPolynomial m) : a * 0 = 0 :=
  mul_zero a

private theorem cliffordPolynomial_zero_mul (a : CliffordPolynomial m) : 0 * a = 0 :=
  zero_mul a

/-- The vector variable `x̲ = ∑_{i<m} xᵢeᵢ` of `ℝ^{m−1}`, as left multiplication. -/
def lowerPositionOp (n : ℕ) : Module.End ℝ (CliffordPolynomial (n + 1)) :=
  positionOuterOn (lowerIndices n) + positionInnerOn (lowerIndices n)

/-- `x̲ Q = ∑_{i<m} xᵢ eᵢ Q`. -/
theorem lowerPositionOp_apply (Q : CliffordPolynomial (n + 1)) :
    lowerPositionOp n Q =
      ∑ i ∈ lowerIndices n, euclideanCliffordGenerator i • polyCoordMul i Q := by
  rw [lowerPositionOp, positionOuterOn, positionInnerOn, ← sum_add_distrib, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, coeffOuter_add_coeffInner, mul_apply_eq_comp, polyCoeffMap_mulLeft]
  exact (polynomialCoordinateMultiplication i).map_smul _ _

theorem polyCoeffMap_ofMvPolynomial_mul
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) (f : MvPolynomial (Fin m) ℝ)
    (Q : CliffordPolynomial m) :
    polyCoeffMap L (CliffordPolynomial.ofMvPolynomial f * Q) =
      CliffordPolynomial.ofMvPolynomial f * polyCoeffMap L Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul b q =>
      change polyCoeffMap L ((1 ⊗ₜ[ℝ] f) * (b ⊗ₜ[ℝ] q)) = (1 ⊗ₜ[ℝ] f) * (L b ⊗ₜ[ℝ] q)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        one_mul]
      rfl
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

private theorem ofMvPolynomial_mul_mem_coordFilterPolynomials {p : Finset (Fin m) → Prop} [DecidablePred p]
    (f : MvPolynomial (Fin m) ℝ) {Q : CliffordPolynomial m} (hQ : Q ∈ coordFilterPolynomials p) :
    CliffordPolynomial.ofMvPolynomial f * Q ∈ coordFilterPolynomials p := by
  rw [mem_coordFilterPolynomials] at hQ ⊢
  rw [polyCoeffMap_ofMvPolynomial_mul, hQ]

private theorem coeffOuter_mem_lowerFilter {t : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) :
    coeffOuter i P ∈ coordFilterPolynomials (lowerFilter n (t + 1)) := by
  refine polyCoeffMap_mem_coordFilterPolynomials
    (cliffordCoordFilter_comp_of_monomial _ fun B hB => ?_) hP
  change cliffordCoordFilter _ (vectorOuter _ _) = vectorOuter _ _
  rw [vectorOuter_gen_monomial_eq]
  split_ifs with h
  · simp
  · rw [map_smul, cliffordCoordFilter_monomial]
    simp [card_insert_of_notMem h, hB.1, hB.2, Ne.symm hi]

private theorem coeffInner_mem_lowerFilter {t : ℕ} (i : Fin (n + 1)) {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) :
    coeffInner i P ∈ coordFilterPolynomials (lowerFilter n (t - 1)) := by
  refine polyCoeffMap_mem_coordFilterPolynomials
    (cliffordCoordFilter_comp_of_monomial _ fun B hB => ?_) hP
  change cliffordCoordFilter _ (vectorInner _ _) = vectorInner _ _
  rw [vectorInner_gen_monomial_eq]
  split_ifs with h
  · rw [map_smul, cliffordCoordFilter_monomial]
    simp [card_erase_of_mem h, hB.1, hB.2]
  · simp

/-- `eᵢ ·` kills the scalars. -/
private theorem coeffInner_eq_zero_of_mem_lowerFilter_zero (i : Fin (n + 1))
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ coordFilterPolynomials (lowerFilter n 0)) :
    coeffInner i P = 0 := by
  have hL : vectorInnerL (standardBasisVector i) ∘ₗ cliffordCoordFilter (lowerFilter n 0) = 0 := by
    apply (euclideanCliffordBasis (n + 1)).ext
    intro B
    simp only [LinearMap.comp_apply, euclideanCliffordBasis_eq_monomial,
      cliffordCoordFilter_monomial, LinearMap.zero_apply]
    split_ifs with hB
    · rw [card_eq_zero.mp hB.1]
      change vectorInner _ _ = 0
      rw [vectorInner_gen_monomial_eq]
      simp
    · exact map_zero _
  rw [mem_coordFilterPolynomials] at hP
  rw [← hP, coeffInner, ← mul_apply_eq_comp, polyCoeffMap_mul, Module.End.mul_eq_comp, hL,
    polyCoeffMap_zero, LinearMap.zero_apply]

/-- There are no `t`-vectors in `e₁, …, e_{m−1}` for `t > m − 1`. -/
theorem eq_zero_of_mem_lowerFilter_of_lt {t : ℕ} (ht : n < t) {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) : P = 0 := by
  have hF : cliffordCoordFilter (lowerFilter n t) = 0 := by
    apply (euclideanCliffordBasis (n + 1)).ext
    intro B
    rw [euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial, LinearMap.zero_apply,
      ite_eq_right_iff]
    intro hB
    have := card_le_card (lowerFilter_subset hB)
    rw [card_lowerIndices, hB.1] at this
    omega
  rw [mem_coordFilterPolynomials, hF, polyCoeffMap_zero] at hP
  exact hP.symm

theorem positionOuterOn_mem_lowerFilter {t : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) :
    positionOuterOn (lowerIndices n) P ∈ coordFilterPolynomials (lowerFilter n (t + 1)) := by
  rw [positionOuterOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi => polyCoordMul_mem_coordFilterPolynomials i
    (coeffOuter_mem_lowerFilter (mem_lowerIndices_iff.mp hi) hP)

theorem positionInnerOn_mem_lowerFilter {t : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) :
    positionInnerOn (lowerIndices n) P ∈ coordFilterPolynomials (lowerFilter n (t - 1)) := by
  rw [positionInnerOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => polyCoordMul_mem_coordFilterPolynomials i
    (coeffInner_mem_lowerFilter i hP)

private theorem positionInnerOn_eq_zero_of_mem_lowerFilter_zero {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n 0)) : positionInnerOn (lowerIndices n) P = 0 := by
  rw [positionInnerOn, LinearMap.sum_apply]
  exact sum_eq_zero fun i _ => by
    rw [mul_apply_eq_comp, coeffInner_eq_zero_of_mem_lowerFilter_zero i hP, map_zero]

/-- `e_m Cl^t_{m−1} ⊆ Cl^{t+1}_m`. -/
theorem mulGenLast_mem_gradePolynomials {t : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) :
    mulGenLast n P ∈ gradePolynomials (n + 1) (t + 1) := by
  refine polyCoeffMap_mem_coordFilterPolynomials
    (cliffordCoordFilter_comp_of_monomial _ fun B hB => ?_) hP
  rw [LinearMap.mulLeft_apply, euclideanCliffordGenerator, gen_mul_monomial_of_notMem hB.2, map_smul,
    cliffordCoordFilter_monomial]
  simp [card_insert_of_notMem hB.2, hB.1]

theorem mulGenLast_mulGenLast_apply (Q : CliffordPolynomial (n + 1)) :
    mulGenLast n (mulGenLast n Q) = -Q := by
  rw [← mul_apply_eq_comp, mulGenLast_mul_self, LinearMap.neg_apply, one_apply_eq_self]

private theorem polyCoordMul_comm_apply (i j : Fin m) (Q : CliffordPolynomial m) :
    polyCoordMul i (polyCoordMul j Q) = polyCoordMul j (polyCoordMul i Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul a p => simp only [polyCoordMul_tmul, mul_left_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `x_S ∧ (x_S ∧ Q) = 0`. -/
theorem positionOuterOn_positionOuterOn_apply (S : Finset (Fin m)) (Q : CliffordPolynomial m) :
    positionOuterOn S (positionOuterOn S Q) = 0 := by
  simp only [positionOuterOn, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  have hc : ∀ i j, coeffOuter i (polyCoordMul j (coeffOuter j Q)) =
      polyCoordMul j (coeffOuter i (coeffOuter j Q)) := fun i j =>
    congrArg (fun T => T (coeffOuter j Q)) (polyCoeffMap_mul_polyCoordMul _ j)
  simp only [hc]
  refine sum_sum_eq_zero_of_antisymm_on ℝ S _ fun j _ i _ => ?_
  have h := congrArg (fun T => T Q) (coeffOuter_mul_coeffOuter j i)
  simp only [mul_apply_eq_comp, ite_self, zero_smul, add_zero, LinearMap.neg_apply] at h
  rw [h, map_neg, map_neg, polyCoordMul_comm_apply, neg_neg]

/-- `x_S • (x_S • Q) = 0`. -/
theorem positionInnerOn_positionInnerOn_apply (S : Finset (Fin m)) (Q : CliffordPolynomial m) :
    positionInnerOn S (positionInnerOn S Q) = 0 := by
  simp only [positionInnerOn, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  have hc : ∀ i j, coeffInner i (polyCoordMul j (coeffInner j Q)) =
      polyCoordMul j (coeffInner i (coeffInner j Q)) := fun i j =>
    congrArg (fun T => T (coeffInner j Q)) (polyCoeffMap_mul_polyCoordMul _ j)
  simp only [hc]
  refine sum_sum_eq_zero_of_antisymm_on ℝ S _ fun j _ i _ => ?_
  have h := congrArg (fun T => T Q) (coeffInner_mul_coeffInner j i)
  simp only [mul_apply_eq_comp, ite_self, zero_smul, add_zero, LinearMap.neg_apply] at h
  rw [h, map_neg, map_neg, polyCoordMul_comm_apply, neg_neg]

/-- **Grade bookkeeping for `t = s`** [BDeSL12, Theorem 3, p. 307]: for `H` with `s`-vector
coefficients free of `e_m`, any scalar polynomials `f₁, f₂, f₄` and reals `c, c', β`, the polynomial
`f₁ H + c f₂ x̲ e_m H + α (f₂ G + c' f₄ x̲ e_m G)`, `G = (x̲ ∧ + β x̲ •)(e_m H)` — the printed
`X^{(k−j)}_{m,j} H + α X^{(k−1−j)}_{m,j+1} G` for `f₁ = F^{(k−j)}_{m,j}`,
`f₂ = F^{(k−j−1)}_{m,j+1}`, `f₄ = F^{(k−j−2)}_{m,j+2}` — is `Cl^s_m`-valued when `c + α = 0` or
`s = m − 1`. Its `(s + 2)`-vector part is `−(c + α) f₂ e_m (x̲ ∧ H)`. -/
theorem hdrEmbedding_mem_gradePolynomials_same {s : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ coordFilterPolynomials (lowerFilter n s)) (f₁ f₂ f₄ : MvPolynomial (Fin (n + 1)) ℝ)
    (c c' α β : ℝ) (hα : c + α = 0 ∨ s = n) :
    CliffordPolynomial.ofMvPolynomial f₁ * H +
        c • (CliffordPolynomial.ofMvPolynomial f₂ * lowerPositionOp n (mulGenLast n H)) +
      α • (CliffordPolynomial.ofMvPolynomial f₂ *
          (positionOuterOn (lowerIndices n) + β • positionInnerOn (lowerIndices n))
            (mulGenLast n H) +
        c' • (CliffordPolynomial.ofMvPolynomial f₄ * lowerPositionOp n (mulGenLast n
          ((positionOuterOn (lowerIndices n) + β • positionInnerOn (lowerIndices n))
            (mulGenLast n H))))) ∈ gradePolynomials (n + 1) s := by
  set xo := positionOuterOn (lowerIndices n)
  set xi := positionInnerOn (lowerIndices n)
  set g₂ := CliffordPolynomial.ofMvPolynomial (n := n + 1) f₂
  set g₄ := CliffordPolynomial.ofMvPolynomial (n := n + 1) f₄
  have expand : CliffordPolynomial.ofMvPolynomial f₁ * H +
        c • (g₂ * lowerPositionOp n (mulGenLast n H)) +
      α • (g₂ * (xo + β • xi) (mulGenLast n H) +
        c' • (g₄ * lowerPositionOp n (mulGenLast n ((xo + β • xi) (mulGenLast n H))))) =
      (CliffordPolynomial.ofMvPolynomial f₁ * H + (-(c + α * β)) • (g₂ * mulGenLast n (xi H)) +
        (α * c' * β) • (g₄ * xo (xi H)) + (α * c') • (g₄ * xi (xo H))) +
      (-(c + α)) • (g₂ * mulGenLast n (xo H)) := by
    simp only [lowerPositionOp, LinearMap.add_apply, LinearMap.smul_apply, xo, xi,
      positionOuterOn_mulGenLast, positionInnerOn_mulGenLast, map_add, map_smul, map_neg,
      mulGenLast_mulGenLast_apply, neg_neg, positionOuterOn_positionOuterOn_apply,
      positionInnerOn_positionInnerOn_apply, mul_add, cliffordPolynomial_mul_neg, mul_smul_comm,
      add_zero, zero_add]
    module
  rw [expand]
  have hxo := positionOuterOn_mem_lowerFilter hH
  have hxi := positionInnerOn_mem_lowerFilter hH
  have hgood : CliffordPolynomial.ofMvPolynomial f₁ * H +
      (-(c + α * β)) • (g₂ * mulGenLast n (xi H)) + (α * c' * β) • (g₄ * xo (xi H)) +
        (α * c') • (g₄ * xi (xo H)) ∈ gradePolynomials (n + 1) s := by
    have h1 := ofMvPolynomial_mul_mem_coordFilterPolynomials f₁
      (mem_gradePolynomials_of_mem_lowerFilter hH)
    have h4 : g₄ * xi (xo H) ∈ gradePolynomials (n + 1) s :=
      ofMvPolynomial_mul_mem_coordFilterPolynomials f₄ (mem_gradePolynomials_of_mem_lowerFilter
        (by simpa using positionInnerOn_mem_lowerFilter hxo))
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have h0 : xi H = 0 := positionInnerOn_eq_zero_of_mem_lowerFilter_zero hH
      simp only [h0, map_zero, mul_zero, smul_zero, add_zero]
      exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h4)
    · have hs' : s - 1 + 1 = s := by omega
      have h2 : g₂ * mulGenLast n (xi H) ∈ gradePolynomials (n + 1) s :=
        ofMvPolynomial_mul_mem_coordFilterPolynomials f₂ (hs' ▸ mulGenLast_mem_gradePolynomials hxi)
      have h3 : g₄ * xo (xi H) ∈ gradePolynomials (n + 1) s :=
        ofMvPolynomial_mul_mem_coordFilterPolynomials f₄ (mem_gradePolynomials_of_mem_lowerFilter
          (hs' ▸ positionOuterOn_mem_lowerFilter hxi))
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1
        (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h4)
  rcases hα with hα | hs
  · rw [hα, neg_zero, zero_smul, add_zero]
    exact hgood
  · have hz : xo H = 0 := eq_zero_of_mem_lowerFilter_of_lt (by omega) hxo
    have hz' : (-(c + α)) • (g₂ * mulGenLast n (xo H)) = 0 := by
      rw [hz, map_zero, mul_zero, smul_zero]
    rw [hz', add_zero]
    exact hgood

/-- **Grade bookkeeping for `t = s − 1`** [BDeSL12, Theorem 3, p. 307]: for `H` with `t`-vector
coefficients free of `e_m`, the polynomial
`f₁ e_m H + c f₂ x̲ e_m e_m H + α (f₂ G + c' f₄ x̲ e_m G)`,
`G = (β⁻¹ x̲ ∧ + x̲ •)(e_m² H)`, is `Cl^{t+1}_m`-valued when `c + α = 0` or `t = 0`. Its
`(t − 1)`-vector part is `−(c + α) f₂ x̲ • H`. -/
theorem hdrEmbedding_mem_gradePolynomials_pred {t : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ coordFilterPolynomials (lowerFilter n t)) (f₁ f₂ f₄ : MvPolynomial (Fin (n + 1)) ℝ)
    (c c' α β : ℝ) (hα : c + α = 0 ∨ t = 0) :
    CliffordPolynomial.ofMvPolynomial f₁ * mulGenLast n H +
        c • (CliffordPolynomial.ofMvPolynomial f₂ * lowerPositionOp n (mulGenLast n (mulGenLast n H))) +
      α • (CliffordPolynomial.ofMvPolynomial f₂ *
          (β⁻¹ • positionOuterOn (lowerIndices n) + positionInnerOn (lowerIndices n))
            (mulGenLast n (mulGenLast n H)) +
        c' • (CliffordPolynomial.ofMvPolynomial f₄ * lowerPositionOp n (mulGenLast n
          ((β⁻¹ • positionOuterOn (lowerIndices n) + positionInnerOn (lowerIndices n))
            (mulGenLast n (mulGenLast n H)))))) ∈ gradePolynomials (n + 1) (t + 1) := by
  set xo := positionOuterOn (lowerIndices n)
  set xi := positionInnerOn (lowerIndices n)
  set g₂ := CliffordPolynomial.ofMvPolynomial (n := n + 1) f₂
  set g₄ := CliffordPolynomial.ofMvPolynomial (n := n + 1) f₄
  have expand : CliffordPolynomial.ofMvPolynomial f₁ * mulGenLast n H +
        c • (g₂ * lowerPositionOp n (mulGenLast n (mulGenLast n H))) +
      α • (g₂ * (β⁻¹ • xo + xi) (mulGenLast n (mulGenLast n H)) +
        c' • (g₄ * lowerPositionOp n (mulGenLast n ((β⁻¹ • xo + xi)
          (mulGenLast n (mulGenLast n H)))))) =
      (CliffordPolynomial.ofMvPolynomial f₁ * mulGenLast n H + (-(c + α * β⁻¹)) • (g₂ * xo H) +
        (α * c' * β⁻¹) • (g₄ * mulGenLast n (xi (xo H))) +
        (α * c') • (g₄ * mulGenLast n (xo (xi H)))) +
      (-(c + α)) • (g₂ * xi H) := by
    simp only [lowerPositionOp, LinearMap.add_apply, LinearMap.smul_apply, xo, xi,
      positionOuterOn_mulGenLast, positionInnerOn_mulGenLast, map_add, map_smul, map_neg,
      mulGenLast_mulGenLast_apply, neg_neg, positionOuterOn_positionOuterOn_apply,
      positionInnerOn_positionInnerOn_apply, mul_add, cliffordPolynomial_mul_neg, mul_smul_comm,
      map_zero, cliffordPolynomial_mul_zero, add_zero, neg_add]
    module
  rw [expand]
  have hxo := positionOuterOn_mem_lowerFilter hH
  have hxi := positionInnerOn_mem_lowerFilter hH
  have hgood : CliffordPolynomial.ofMvPolynomial f₁ * mulGenLast n H +
      (-(c + α * β⁻¹)) • (g₂ * xo H) + (α * c' * β⁻¹) • (g₄ * mulGenLast n (xi (xo H))) +
        (α * c') • (g₄ * mulGenLast n (xo (xi H))) ∈ gradePolynomials (n + 1) (t + 1) := by
    have h1 := ofMvPolynomial_mul_mem_coordFilterPolynomials f₁ (mulGenLast_mem_gradePolynomials hH)
    have h2 : g₂ * xo H ∈ gradePolynomials (n + 1) (t + 1) :=
      ofMvPolynomial_mul_mem_coordFilterPolynomials f₂ (mem_gradePolynomials_of_mem_lowerFilter hxo)
    have h3 : g₄ * mulGenLast n (xi (xo H)) ∈ gradePolynomials (n + 1) (t + 1) :=
      ofMvPolynomial_mul_mem_coordFilterPolynomials f₄ (mulGenLast_mem_gradePolynomials
        (by simpa using positionInnerOn_mem_lowerFilter hxo))
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h0 : xi H = 0 := positionInnerOn_eq_zero_of_mem_lowerFilter_zero hH
      simp only [h0, map_zero, mul_zero, smul_zero, add_zero]
      exact Submodule.add_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
        (Submodule.smul_mem _ _ h3)
    · have ht' : t - 1 + 1 = t := by omega
      have h4 : g₄ * mulGenLast n (xo (xi H)) ∈ gradePolynomials (n + 1) (t + 1) :=
        ofMvPolynomial_mul_mem_coordFilterPolynomials f₄ (mulGenLast_mem_gradePolynomials
          (ht' ▸ positionOuterOn_mem_lowerFilter hxi))
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1
        (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h4)
  rcases hα with hα | ht
  · rw [hα, neg_zero, zero_smul, add_zero]
    exact hgood
  · subst ht
    have hz : xi H = 0 := positionInnerOn_eq_zero_of_mem_lowerFilter_zero hH
    have hz' : (-(c + α)) • (g₂ * xi H) = 0 := by rw [hz, mul_zero, smul_zero]
    rw [hz', add_zero]
    exact hgood

/-! ## The embedding factors `X^{s,t,m}_{k,j}` over a family `X^{(s)}_{m,j}` -/

/-- The properties of the embedding factors `X^{(s)}_{m,j}` of [BDeSL12, Theorem 1, p. 305] that
the branching of `H^s_k(ℝ^m)` uses: on `Q ∈ M_j(ℝ^{m−1}, Cl_m)`, `X^{(0)}_{m,j} Q = Q`,
`X^{(s)}_{m,j} Q ∈ M_{s+j}(ℝ^m, Cl_m)`, and the Appell property
`∂_{x_m} X^{(s+1)}_{m,j} Q = (s + 1 + j) X^{(s)}_{m,j} Q`. -/
structure IsMonogenicEmbeddingFamily (n : ℕ) (X : ℕ → ℕ → Module.End ℝ (CliffordPolynomial (n + 1))) :
    Prop where
  zero : ∀ j Q, Q ∈ lowerMonogenicSubmodule n j → X 0 j Q = Q
  mem : ∀ s j Q, Q ∈ lowerMonogenicSubmodule n j → X s j Q ∈ homogeneousMonogenicSubmodule (n + 1) (s + j)
  appell : ∀ s j Q, Q ∈ lowerMonogenicSubmodule n j →
    polyPartial (Fin.last n) (X (s + 1) j Q) = ((s + 1 + j : ℕ) : ℝ) • X s j Q

/-- The paper's `β = −(j + m − 1 − t)/(j + t)`, `m = n + 1`. -/
def hdrBeta (n t j : ℕ) : ℝ := -((j : ℝ) + n - t) / (j + t)

/-- The paper's `α = −(j + 1)/(m + 2j − 1)`, and `0` for `t ∈ {0, m − 1}`, `m = n + 1`. -/
def hdrAlpha (n t j : ℕ) : ℝ := if t = 0 ∨ t = n then 0 else -((j : ℝ) + 1) / (n + 2 * j)

/-- The operator `(β^{t−s}(x̲ ∧) + β^{t−s+1}(x̲ •)) e_m^{s−t+1}`. -/
def hdrSecondFactor (n s t j : ℕ) : Module.End ℝ (CliffordPolynomial (n + 1)) :=
  (hdrBeta n t j ^ ((t : ℤ) - s) • positionOuterOn (lowerIndices n) +
    hdrBeta n t j ^ ((t : ℤ) - s + 1) • positionInnerOn (lowerIndices n)) * mulGenLast n ^ (s - t + 1)

/-- **The embedding factor** `X^{s,t,m}_{k,j} = X^{(k−j)}_{m,j} e_m^{s−t} +
α X^{(k−1−j)}_{m,j+1} (β^{t−s}(x̲ ∧) + β^{t−s+1}(x̲ •)) e_m^{s−t+1}` [BDeSL12, Theorem 3, p. 307]
over a family `X s j = X^{(s)}_{m,j}`, with `X^{(−1)}_{m,k+1} = 0`, acting on `H` on the right. -/
def hdrEmbeddingFactor (X : ℕ → ℕ → Module.End ℝ (CliffordPolynomial (n + 1))) (s t k j : ℕ) :
    Module.End ℝ (CliffordPolynomial (n + 1)) :=
  X (k - j) j * mulGenLast n ^ (s - t) +
    if j < k then hdrAlpha n t j • (X (k - 1 - j) (j + 1) * hdrSecondFactor n s t j) else 0

theorem mulGenLast_pow_mem_lowerMonogenic {j : ℕ} (r : ℕ) {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ lowerMonogenicSubmodule n j) : (mulGenLast n ^ r) Q ∈ lowerMonogenicSubmodule n j := by
  induction r with
  | zero => simpa using hQ
  | succ r ih => rw [pow_succ', mul_apply_eq_comp]; exact mulGenLast_mem_lowerMonogenic ih

/-- For `α ≠ 0` the second factor maps `H^t_j(ℝ^{m−1})` into `M_{j+1}(ℝ^{m−1}, Cl_m)`. -/
theorem hdrSecondFactor_mem_lower {s t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hst : t = s ∨ t + 1 = s) (hα : hdrAlpha n t j ≠ 0) :
    hdrSecondFactor n s t j H ∈ lowerMonogenicSubmodule n (j + 1) := by
  have ht : ¬ (t = 0 ∨ t = n) := fun h => hα (by simp [hdrAlpha, h])
  rw [not_or] at ht
  rcases lt_or_gt_of_ne ht.2 with htn | htn
  · rw [hdrSecondFactor, mul_apply_eq_comp]
    have h1 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht.1
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h3 : (t : ℝ) < n := by exact_mod_cast htn
    exact embeddingSecondFactor_mem_lower hH hst (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
  · rw [eq_zero_of_mem_lowerFilter_of_lt htn hH.2, map_zero]
    exact Submodule.zero_mem _

variable {X : ℕ → ℕ → Module.End ℝ (CliffordPolynomial (n + 1))}

/-- `X^{s,t,m}_{k,k} H = e_m^{s−t} H`. -/
theorem hdrEmbeddingFactor_self (hX : IsMonogenicEmbeddingFamily n X) {s t k : ℕ}
    {H : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t k) :
    hdrEmbeddingFactor X s t k k H = (mulGenLast n ^ (s - t)) H := by
  simp only [hdrEmbeddingFactor, lt_irrefl, ↓reduceIte, add_zero, Nat.sub_self, mul_apply_eq_comp]
  exact hX.zero _ _ (mulGenLast_pow_mem_lowerMonogenic _ hH.1)

/-- **`X^{s,t,m}_{k,j} H` is a `k`-homogeneous monogenic polynomial** for
`H ∈ H^t_j(ℝ^{m−1})`, `j ≤ k`, `t ∈ {s − 1, s}`. -/
theorem hdrEmbeddingFactor_mem_homogeneousMonogenic (hX : IsMonogenicEmbeddingFamily n X)
    {s t k j : ℕ} {H : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t j)
    (hst : t = s ∨ t + 1 = s) (hjk : j ≤ k) :
    hdrEmbeddingFactor X s t k j H ∈ homogeneousMonogenicSubmodule (n + 1) k := by
  rw [hdrEmbeddingFactor, LinearMap.add_apply, mul_apply_eq_comp]
  refine Submodule.add_mem _ ?_ ?_
  · have h := hX.mem (k - j) j _ (mulGenLast_pow_mem_lowerMonogenic (s - t) hH.1)
    rwa [Nat.sub_add_cancel hjk] at h
  · split_ifs with hj
    · by_cases hα : hdrAlpha n t j = 0
      · rw [hα, zero_smul, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      · rw [LinearMap.smul_apply, mul_apply_eq_comp]
        refine Submodule.smul_mem _ _ ?_
        have h := hX.mem (k - 1 - j) (j + 1) _ (hdrSecondFactor_mem_lower hH hst hα)
        rwa [show k - 1 - j + (j + 1) = k by omega] at h
    · exact Submodule.zero_mem _

/-- **The Appell property** `∂_{x_m} X^{s,t,m}_{k+1,j} H = (k + 1) X^{s,t,m}_{k,j} H`, `j ≤ k`. -/
theorem polyPartial_last_hdrEmbeddingFactor (hX : IsMonogenicEmbeddingFamily n X) {s t k j : ℕ}
    {H : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t j)
    (hst : t = s ∨ t + 1 = s) (hjk : j ≤ k) :
    polyPartial (Fin.last n) (hdrEmbeddingFactor X s t (k + 1) j H) =
      ((k + 1 : ℕ) : ℝ) • hdrEmbeddingFactor X s t k j H := by
  rw [hdrEmbeddingFactor, hdrEmbeddingFactor, LinearMap.add_apply, LinearMap.add_apply, map_add,
    smul_add]
  congr 1
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, show k + 1 - j = k - j + 1 by omega,
      hX.appell _ _ _ (mulGenLast_pow_mem_lowerMonogenic (s - t) hH.1),
      show k - j + 1 + j = k + 1 by omega]
  · simp only [show j < k + 1 by omega, ↓reduceIte]
    by_cases hα : hdrAlpha n t j = 0
    · simp [hα]
    have hG := hdrSecondFactor_mem_lower hH hst hα
    rcases Nat.lt_or_ge j k with hj | hj
    · simp only [hj, ↓reduceIte, LinearMap.smul_apply, mul_apply_eq_comp, map_smul]
      rw [show k + 1 - 1 - j = k - 1 - j + 1 by omega, hX.appell _ _ _ hG,
        show k - 1 - j + 1 + (j + 1) = k + 1 by omega, smul_comm]
    · obtain rfl : j = k := le_antisymm hjk hj
      simp only [lt_irrefl, ↓reduceIte, LinearMap.zero_apply, smul_zero, LinearMap.smul_apply,
        mul_apply_eq_comp, map_smul, show j + 1 - 1 - j = 0 by omega]
      rw [hX.zero _ _ hG, (mem_lowerMonogenicSubmodule_polyPartial.mp hG).2.2, smul_zero]

/-- Two pieces, one free of `e_m` and one in `e_m (Cl_{m−1})`, vanish when their sum does. -/
private theorem eq_zero_of_add_mulGenLast_eq_zero {s t : ℕ} {A B : CliffordPolynomial (n + 1)}
    (hA : A ∈ coordFilterPolynomials (lowerFilter n s))
    (hB : B ∈ coordFilterPolynomials (lowerFilter n t)) (h : A + mulGenLast n B = 0) :
    A = 0 ∧ B = 0 := by
  have hF : cliffordCoordFilter (lastFreeFilter n) ∘ₗ
      LinearMap.mulLeft ℝ (euclideanCliffordGenerator (Fin.last n)) ∘ₗ
        cliffordCoordFilter (lowerFilter n t) = 0 := by
    apply (euclideanCliffordBasis (n + 1)).ext
    intro C
    simp only [LinearMap.comp_apply, euclideanCliffordBasis_eq_monomial,
      cliffordCoordFilter_monomial, LinearMap.zero_apply]
    split_ifs with hC
    · rw [LinearMap.mulLeft_apply, euclideanCliffordGenerator, gen_mul_monomial_of_notMem hC.2,
        map_smul, cliffordCoordFilter_monomial]
      simp
    · simp
  have hA' : polyCoeffMap (cliffordCoordFilter (lastFreeFilter n)) A = A := by
    have hF0 : cliffordCoordFilter (lastFreeFilter n) ∘ₗ cliffordCoordFilter (lowerFilter n s) =
        cliffordCoordFilter (lowerFilter n s) := by
      apply (euclideanCliffordBasis (n + 1)).ext
      intro C
      simp only [LinearMap.comp_apply, euclideanCliffordBasis_eq_monomial,
        cliffordCoordFilter_monomial]
      split_ifs with hC
      · simp [cliffordCoordFilter_monomial, hC.2]
      · simp
    rw [mem_coordFilterPolynomials] at hA
    rw [← hA, ← mul_apply_eq_comp, polyCoeffMap_mul, Module.End.mul_eq_comp, hF0]
  have hB' : polyCoeffMap (cliffordCoordFilter (lastFreeFilter n)) (mulGenLast n B) = 0 := by
    rw [mem_coordFilterPolynomials] at hB
    rw [← hB, mulGenLast, ← mul_apply_eq_comp, ← mul_apply_eq_comp, polyCoeffMap_mul,
      polyCoeffMap_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, hF,
      polyCoeffMap_zero, LinearMap.zero_apply]
  have h1 := congrArg (polyCoeffMap (cliffordCoordFilter (lastFreeFilter n))) h
  rw [map_add, hA', hB', add_zero, map_zero] at h1
  refine ⟨h1, ?_⟩
  rw [h1, zero_add] at h
  have h2 := congrArg (mulGenLast n) h
  rwa [mulGenLast_mulGenLast_apply, map_zero, neg_eq_zero] at h2

private theorem polyPartial_polynomialDirac (i : Fin m) (P : CliffordPolynomial m) :
    polyPartial i (polynomialDirac P) = polynomialDirac (polyPartial i P) := by
  rw [polynomialDirac_eq_sum, polynomialDirac_eq_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  change polynomialPartialDerivative i (_ • _) = _ • polynomialPartialDerivative j
    (polynomialPartialDerivative i P)
  rw [map_smul, polynomialPartialDerivative_comm_apply]

theorem polyPartial_eq_zero_of_mem_homogeneous_zero (i : Fin m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m 0) : polyPartial i P = 0 := by
  rcases hP with ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
      change a ⊗ₜ[ℝ] MvPolynomial.pderiv i p.1 = 0
      obtain ⟨c, hc⟩ : ∃ c, p.1 = MvPolynomial.C c := by
        by_cases hp : p.1 = 0
        · exact ⟨0, by simp [hp]⟩
        · exact ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            (by have := p.2.totalDegree hp; omega)⟩
      rw [hc, MvPolynomial.pderiv_C, tmul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- `∂_{x_m} H^s_{k+1}(ℝ^m) ⊆ H^s_k(ℝ^m)`. -/
private theorem polyPartial_last_mem_hodgeDeRham {s k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ hodgeDeRhamSubmodule (n + 1) s (k + 1)) :
    polyPartial (Fin.last n) P ∈ hodgeDeRhamSubmodule (n + 1) s k := by
  obtain ⟨hPm, hPg⟩ := hP
  obtain ⟨hhom, hD⟩ := (mem_homogeneousMonogenicSubmodule P).mp hPm
  refine ⟨(mem_homogeneousMonogenicSubmodule _).mpr ⟨?_, ?_⟩,
    polyPartial_mem_coordFilterPolynomials _ hPg⟩
  · have h := polynomialPartialDerivative_mem_homogeneous (Fin.last n) hhom
    rw [Nat.add_sub_cancel] at h
    exact h
  · rw [PolynomialMonogenic, ← polyPartial_polynomialDirac, show polynomialDirac P = 0 from hD,
      map_zero]

/-- **The branching of `H^s_k(ℝ^m)`, spanning** [BDeSL12, Theorem 3, p. 307], for a family `X`
with the properties of Theorem 1 and grade hypothesis `hgrade` (supplied by
`hdrEmbeddingFactor_mem_gradePolynomials` from the explicit formula of `X^{(s)}_{m,j}`): every
`P ∈ H^s_k(ℝ^m)`, `s ≥ 1`, is `∑_{j ≤ k} ∑_{t = s−1}^{s} X^{s,t,m}_{k,j} H_{j,t}` with
`H_{j,t} ∈ H^t_j(ℝ^{m−1})`. -/
theorem exists_eq_sum_hdrEmbeddingFactor (hX : IsMonogenicEmbeddingFamily n X) {s : ℕ}
    (hs : 1 ≤ s)
    (hgrade : ∀ t k j (H : CliffordPolynomial (n + 1)), H ∈ lowerHodgeDeRhamSubmodule n t j →
      (t = s ∨ t + 1 = s) → j ≤ k → hdrEmbeddingFactor X s t k j H ∈ gradePolynomials (n + 1) s)
    (k : ℕ) {P : CliffordPolynomial (n + 1)} (hP : P ∈ hodgeDeRhamSubmodule (n + 1) s k) :
    ∃ H : ℕ → ℕ → CliffordPolynomial (n + 1), (∀ j t, H j t ∈ lowerHodgeDeRhamSubmodule n t j) ∧
      P = ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ), hdrEmbeddingFactor X s t k j (H j t) := by
  have hne : s - 1 ≠ s := by omega
  have hst1 : s - 1 = s ∨ s - 1 + 1 = s := Or.inr (by omega)
  have hst0 : s = s ∨ s + 1 = s := Or.inl rfl
  -- the last step: `P` independent of `x_m` is `A + e_m B`
  have last : ∀ k (R : CliffordPolynomial (n + 1)), R ∈ hodgeDeRhamSubmodule (n + 1) s k →
      polyPartial (Fin.last n) R = 0 → ∃ A ∈ lowerHodgeDeRhamSubmodule n s k,
        ∃ B ∈ lowerHodgeDeRhamSubmodule n (s - 1) k,
          R = hdrEmbeddingFactor X s s k k A + hdrEmbeddingFactor X s (s - 1) k k B := by
    intro k R hR h0
    obtain ⟨A, hA, B, hB, rfl⟩ := exists_eq_add_mulGenLast_of_mem_hodgeDeRham hR h0
    refine ⟨A, hA, B, hB, ?_⟩
    rw [hdrEmbeddingFactor_self hX hA, hdrEmbeddingFactor_self hX hB, Nat.sub_self,
      show s - (s - 1) = 1 by omega, pow_zero, pow_one, one_apply_eq_self]
  -- assembling the coefficient function
  let assemble : ℕ → (ℕ → ℕ → CliffordPolynomial (n + 1)) → CliffordPolynomial (n + 1) →
      CliffordPolynomial (n + 1) → ℕ → ℕ → CliffordPolynomial (n + 1) :=
    fun k H' A B j t => if j = k then (if t = s then A else if t = s - 1 then B else 0) else H' j t
  have hassemble : ∀ k H' A B, (∀ j t, H' j t ∈ lowerHodgeDeRhamSubmodule n t j) →
      A ∈ lowerHodgeDeRhamSubmodule n s k → B ∈ lowerHodgeDeRhamSubmodule n (s - 1) k →
      ∀ j t, assemble k H' A B j t ∈ lowerHodgeDeRhamSubmodule n t j := by
    intro k H' A B hH' hA hB j t
    simp only [assemble]
    split_ifs with h1 h2 h3
    · subst h1 h2; exact hA
    · subst h1 h3; exact hB
    · exact Submodule.zero_mem _
    · exact hH' j t
  have hsum_t : ∀ (f : ℕ → CliffordPolynomial (n + 1)),
      ∑ t ∈ ({s - 1, s} : Finset ℕ), f t = f (s - 1) + f s := fun f => sum_pair hne
  induction k generalizing P with
  | zero =>
    obtain ⟨A, hA, B, hB, hAB⟩ := last 0 P hP
      (polyPartial_eq_zero_of_mem_homogeneous_zero _ ((mem_homogeneousMonogenicSubmodule P).mp hP.1).1)
    refine ⟨assemble 0 (fun _ _ => 0) A B, hassemble 0 _ A B (fun _ _ => Submodule.zero_mem _) hA hB,
      hAB.trans ?_⟩
    rw [range_one, sum_singleton, hsum_t]
    simp only [assemble, ↓reduceIte, hne]
    exact add_comm _ _
  | succ k ih =>
    obtain ⟨H', hH', hP'⟩ := ih (polyPartial_last_mem_hodgeDeRham hP)
    set Q := ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
      ((k + 1 : ℕ) : ℝ)⁻¹ • hdrEmbeddingFactor X s t (k + 1) j (H' j t) with hQ
    have hQmem : Q ∈ hodgeDeRhamSubmodule (n + 1) s (k + 1) := by
      refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
      have hst : t = s ∨ t + 1 = s := by
        rcases mem_insert.mp ht with rfl | ht'
        · exact hst1
        · rw [mem_singleton.mp ht']; exact hst0
      have hjk : j ≤ k + 1 := by rw [mem_range] at hj; omega
      exact ⟨hdrEmbeddingFactor_mem_homogeneousMonogenic hX (hH' j t) hst hjk,
        hgrade t (k + 1) j _ (hH' j t) hst hjk⟩
    have hQ' : polyPartial (Fin.last n) Q = polyPartial (Fin.last n) P := by
      rw [hP', hQ, map_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [map_sum]
      refine sum_congr rfl fun t ht => ?_
      have hst : t = s ∨ t + 1 = s := by
        rcases mem_insert.mp ht with rfl | ht'
        · exact hst1
        · rw [mem_singleton.mp ht']; exact hst0
      rw [map_smul, polyPartial_last_hdrEmbeddingFactor hX (hH' j t) hst
        (by rw [mem_range] at hj; omega), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    obtain ⟨A, hA, B, hB, hAB⟩ := last (k + 1) (P - Q) (Submodule.sub_mem _ hP hQmem)
      (by rw [map_sub, hQ', sub_self])
    refine ⟨assemble (k + 1) (fun j t => ((k + 1 : ℕ) : ℝ)⁻¹ • H' j t) A B,
      hassemble (k + 1) _ A B (fun j t => Submodule.smul_mem _ _ (hH' j t)) hA hB, ?_⟩
    rw [sum_range_succ]
    have hlow : ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
        hdrEmbeddingFactor X s t (k + 1) j
          (assemble (k + 1) (fun j t => ((k + 1 : ℕ) : ℝ)⁻¹ • H' j t) A B j t) = Q := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun t _ => ?_
      have : j ≠ k + 1 := by rw [mem_range] at hj; omega
      simp only [assemble, this, ↓reduceIte, map_smul]
    rw [hlow, hsum_t]
    simp only [assemble, ↓reduceIte, hne]
    rw [sub_eq_iff_eq_add] at hAB
    rw [hAB]
    abel

/-- **The branching of `H^s_k(ℝ^m)`, directness**: the decomposition
`∑_{j ≤ k} ∑_{t = s−1}^{s} X^{s,t,m}_{k,j} H_{j,t}` is unique. -/
theorem eq_zero_of_sum_hdrEmbeddingFactor_eq_zero (hX : IsMonogenicEmbeddingFamily n X) {s : ℕ}
    (hs : 1 ≤ s) (k : ℕ) {H : ℕ → ℕ → CliffordPolynomial (n + 1)}
    (hH : ∀ j t, H j t ∈ lowerHodgeDeRhamSubmodule n t j)
    (h : ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ), hdrEmbeddingFactor X s t k j (H j t) = 0) :
    ∀ j ≤ k, ∀ t ∈ ({s - 1, s} : Finset ℕ), H j t = 0 := by
  have hne : s - 1 ≠ s := by omega
  have hst1 : s - 1 = s ∨ s - 1 + 1 = s := Or.inr (by omega)
  have hst0 : s = s ∨ s + 1 = s := Or.inl rfl
  have top : ∀ k, hdrEmbeddingFactor X s (s - 1) k k (H k (s - 1)) +
      hdrEmbeddingFactor X s s k k (H k s) = 0 → H k (s - 1) = 0 ∧ H k s = 0 := by
    intro k hk
    rw [hdrEmbeddingFactor_self hX (hH k _), hdrEmbeddingFactor_self hX (hH k _), Nat.sub_self,
      show s - (s - 1) = 1 by omega, pow_zero, pow_one, one_apply_eq_self] at hk
    exact (eq_zero_of_add_mulGenLast_eq_zero (hH k s).2 (hH k (s - 1)).2
      ((add_comm _ _).trans hk)).symm
  have finish : ∀ j t, t ∈ ({s - 1, s} : Finset ℕ) → H j (s - 1) = 0 ∧ H j s = 0 → H j t = 0 := by
    intro j t ht h2
    rcases mem_insert.mp ht with rfl | ht'
    · exact h2.1
    · rw [mem_singleton.mp ht']; exact h2.2
  induction k generalizing H with
  | zero =>
    intro j hj t ht
    obtain rfl : j = 0 := by omega
    rw [zero_add, range_one, sum_singleton, sum_pair hne] at h
    exact finish 0 t ht (top 0 h)
  | succ k ih =>
    have hlow : ∀ j ≤ k, ∀ t ∈ ({s - 1, s} : Finset ℕ), H j t = 0 := by
      refine ih hH ?_ top finish
      have h' := congrArg (polyPartial (Fin.last n)) h
      rw [map_zero, map_sum, sum_range_succ] at h'
      have htop : polyPartial (Fin.last n) (∑ t ∈ ({s - 1, s} : Finset ℕ),
          hdrEmbeddingFactor X s t (k + 1) (k + 1) (H (k + 1) t)) = 0 := by
        rw [map_sum]
        refine sum_eq_zero fun t _ => ?_
        rw [hdrEmbeddingFactor_self hX (hH _ _)]
        exact (mem_lowerMonogenicSubmodule_polyPartial.mp
          (mulGenLast_pow_mem_lowerMonogenic _ (hH (k + 1) t).1)).2.2
      rw [htop, add_zero] at h'
      have h'' : ((k + 1 : ℕ) : ℝ) • ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
          hdrEmbeddingFactor X s t k j (H j t) = 0 := by
        rw [← h', smul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [map_sum, smul_sum]
        refine sum_congr rfl fun t ht => ?_
        have hst : t = s ∨ t + 1 = s := by
          rcases mem_insert.mp ht with rfl | ht'
          · exact hst1
          · rw [mem_singleton.mp ht']; exact hst0
        rw [polyPartial_last_hdrEmbeddingFactor hX (hH j t) hst (by rw [mem_range] at hj; omega)]
      exact (smul_eq_zero.mp h'').resolve_left (by positivity)
    intro j hj t ht
    rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
    · exact hlow j (by omega) t ht
    · obtain rfl : j = k + 1 := by omega
      rw [sum_range_succ] at h
      have hz : ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
          hdrEmbeddingFactor X s t (k + 1) j (H j t) = 0 :=
        sum_eq_zero fun j hj => sum_eq_zero fun t ht => by
          rw [hlow j (by rw [mem_range] at hj; omega) t ht, map_zero]
      rw [hz, zero_add, sum_pair hne] at h
      exact finish (k + 1) t ht (top (k + 1) h)

/-- The explicit form `X^{(r)}_{m,j} Q = F^{(r)}_{m,j} Q + (j + 1)/(m + 2j − 1) F^{(r−1)}_{m,j+1} x̲ e_m Q`
of [BDeSL12, (3), p. 305], `F^{(−1)} = 0`, for a family `F r j` of scalar polynomials. -/
def IsEmbeddingFactorFormula (n : ℕ) (X : ℕ → ℕ → Module.End ℝ (CliffordPolynomial (n + 1)))
    (F : ℕ → ℕ → MvPolynomial (Fin (n + 1)) ℝ) : Prop :=
  ∀ r j Q, X r j Q = CliffordPolynomial.ofMvPolynomial (F r j) * Q +
    (((j : ℝ) + 1) / (n + 2 * j)) • (CliffordPolynomial.ofMvPolynomial (if r = 0 then 0 else F (r - 1) (j + 1)) *
      lowerPositionOp n (mulGenLast n Q))

/-- **`X^{s,t,m}_{k,j} H` is `Cl^s_m`-valued** [BDeSL12, Theorem 3, p. 307] for
`H ∈ H^t_j(ℝ^{m−1})`, `t ∈ {s − 1, s}`, `j ≤ k`, `1 ≤ s ≤ m − 1`, when `X^{(r)}_{m,j}` has the
explicit form of Theorem 1: the `α`-term cancels the wrong-grade part `−(j+1)/(m+2j−1) F e_m(x̲ ∧ H)`
(`t = s`) or `−(j+1)/(m+2j−1) F x̲ • H` (`t = s − 1`) of the first term. -/
theorem hdrEmbeddingFactor_mem_gradePolynomials {F : ℕ → ℕ → MvPolynomial (Fin (n + 1)) ℝ}
    (hF : IsEmbeddingFactorFormula n X F) {s t k j : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {H : CliffordPolynomial (n + 1)} (hH : H ∈ coordFilterPolynomials (lowerFilter n t))
    (hst : t = s ∨ t + 1 = s) (hjk : j ≤ k) :
    hdrEmbeddingFactor X s t k j H ∈ gradePolynomials (n + 1) s := by
  rcases eq_or_lt_of_le hjk with rfl | hjk'
  · -- `X^{s,t,m}_{j,j} H = e_m^{s−t} H`
    simp only [hdrEmbeddingFactor, lt_irrefl, ↓reduceIte, add_zero, Nat.sub_self, mul_apply_eq_comp]
    rw [hF]
    simp only [↓reduceIte, show CliffordPolynomial.ofMvPolynomial (0 : MvPolynomial (Fin (n + 1)) ℝ) =
      (0 : CliffordPolynomial (n + 1)) from CliffordPolynomial.tmul_zero 1, cliffordPolynomial_zero_mul,
      smul_zero, add_zero]
    refine ofMvPolynomial_mul_mem_coordFilterPolynomials _ ?_
    rcases hst with rfl | rfl
    · rw [Nat.sub_self, pow_zero, one_apply_eq_self]
      exact mem_gradePolynomials_of_mem_lowerFilter hH
    · rw [show t + 1 - t = 1 by omega, pow_one]
      exact mulGenLast_mem_gradePolynomials hH
  have hk0 : k - j ≠ 0 := by omega
  have hkj : k - j - 1 = k - 1 - j := by omega
  have hα : ((j : ℝ) + 1) / (n + 2 * j) + hdrAlpha n t j = 0 ∨ t = 0 ∨ t = n := by
    by_cases ht : t = 0 ∨ t = n
    · exact Or.inr ht
    · left
      simp only [hdrAlpha, ht, ↓reduceIte]
      rw [neg_div, add_neg_cancel]
  simp only [hdrEmbeddingFactor, hjk', ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, hdrSecondFactor]
  rw [hF, hF (k - 1 - j)]
  simp only [hk0, ↓reduceIte, hkj]
  rcases hst with rfl | rfl
  · simp only [sub_self, zpow_zero, one_smul, zero_add, zpow_one, Nat.sub_self, pow_zero,
      one_apply_eq_self, pow_one]
    exact hdrEmbedding_mem_gradePolynomials_same hH _ _ _ _ _ _ _ (by
      rcases hα with h | h | h
      · exact Or.inl h
      · omega
      · exact Or.inr h)
  · have e1 : ((t : ℤ) - (t + 1 : ℕ)) = -1 := by push_cast; ring
    simp only [e1, show (-1 : ℤ) + 1 = 0 by norm_num, zpow_zero, one_smul, zpow_neg_one,
      show t + 1 - t = 1 by omega, show 1 + 1 = 2 by rfl, pow_one, pow_two, mul_apply_eq_comp]
    exact hdrEmbedding_mem_gradePolynomials_pred hH _ _ _ _ _ _ _ (by
      rcases hα with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · omega)

/-- **The branching of the Hodge–de Rham spaces** [BDeSL12, Theorem 3, p. 307], for
`1 ≤ s ≤ m − 1`, over a family `X^{(r)}_{m,j}` with the properties and the explicit form of
Theorem 1: `X^{s,t,m}_{k,j}` maps `H^t_j(ℝ^{m−1})` into `H^s_k(ℝ^m)` for `t ∈ {s − 1, s}`,
`j ≤ k`, and every `P ∈ H^s_k(ℝ^m)` is uniquely `∑_{j ≤ k} ∑_{t = s−1}^{s} X^{s,t,m}_{k,j} H_{j,t}`
with `H_{j,t} ∈ H^t_j(ℝ^{m−1})`. -/
theorem hodgeDeRham_branching (hX : IsMonogenicEmbeddingFamily n X)
    {F : ℕ → ℕ → MvPolynomial (Fin (n + 1)) ℝ} (hF : IsEmbeddingFactorFormula n X F) {s : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (k : ℕ) :
    (∀ t j (H : CliffordPolynomial (n + 1)), H ∈ lowerHodgeDeRhamSubmodule n t j →
        (t = s ∨ t + 1 = s) → j ≤ k →
          hdrEmbeddingFactor X s t k j H ∈ hodgeDeRhamSubmodule (n + 1) s k) ∧
      (∀ P ∈ hodgeDeRhamSubmodule (n + 1) s k, ∃ H : ℕ → ℕ → CliffordPolynomial (n + 1),
        (∀ j t, H j t ∈ lowerHodgeDeRhamSubmodule n t j) ∧
          P = ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
            hdrEmbeddingFactor X s t k j (H j t)) ∧
      (∀ H : ℕ → ℕ → CliffordPolynomial (n + 1), (∀ j t, H j t ∈ lowerHodgeDeRhamSubmodule n t j) →
        ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
            hdrEmbeddingFactor X s t k j (H j t) = 0 →
          ∀ j ≤ k, ∀ t ∈ ({s - 1, s} : Finset ℕ), H j t = 0) := by
  have hgrade : ∀ t k j (H : CliffordPolynomial (n + 1)), H ∈ lowerHodgeDeRhamSubmodule n t j →
      (t = s ∨ t + 1 = s) → j ≤ k → hdrEmbeddingFactor X s t k j H ∈ gradePolynomials (n + 1) s :=
    fun t k j H hH hst hjk => hdrEmbeddingFactor_mem_gradePolynomials hF hs hsn hH.2 hst hjk
  exact ⟨fun t j H hH hst hjk => ⟨hdrEmbeddingFactor_mem_homogeneousMonogenic hX hH hst hjk,
      hgrade t k j H hH hst hjk⟩,
    fun P hP => exists_eq_sum_hdrEmbeddingFactor hX hs hgrade k hP,
    fun H hH h => eq_zero_of_sum_hdrEmbeddingFactor_eq_zero hX hs k hH h⟩

/-! ## The printed statement for `s = 0` -/

private theorem one_mem_lowerHodgeDeRhamSubmodule : (1 : CliffordPolynomial (n + 1)) ∈
    lowerHodgeDeRhamSubmodule n 0 0 := by
  have h1 : (1 : CliffordPolynomial (n + 1)) = CliffordPolynomial.ofClifford 1 := rfl
  refine ⟨mem_lowerMonogenicSubmodule_polyPartial.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h1]; exact CliffordPolynomial.ofClifford_mem_degree_zero 1
  · rw [polynomialDirac_eq_sum]
    exact sum_eq_zero fun i _ => by
      change _ • ((1 : EuclideanCliffordAlgebra (n + 1)) ⊗ₜ[ℝ] MvPolynomial.pderiv i 1) = 0
      rw [MvPolynomial.pderiv_one, tmul_zero, smul_zero]
  · change (1 : EuclideanCliffordAlgebra (n + 1)) ⊗ₜ[ℝ] MvPolynomial.pderiv _ 1 = 0
    rw [MvPolynomial.pderiv_one, tmul_zero]
  · change polyCoeffMap _ ((1 : EuclideanCliffordAlgebra (n + 1)) ⊗ₜ[ℝ] (1 : MvPolynomial _ ℝ)) = _
    rw [polyCoeffMap_tmul, ← euclideanCliffordMonomial_empty, cliffordCoordFilter_monomial]
    simp [lowerFilter]
    rfl

private theorem cliffordPolynomial_one_mul (a : CliffordPolynomial m) : 1 * a = a :=
  one_mul a

/-- `x̲ a ≠ 0` for a constant `a ≠ 0`, `m ≥ 2`. -/
theorem lowerPositionOp_ofClifford_ne_zero (hn : 1 ≤ n) {a : EuclideanCliffordAlgebra (n + 1)}
    (ha : a ≠ 0) : lowerPositionOp n (CliffordPolynomial.ofClifford a) ≠ 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set i₀ : Fin (n' + 1 + 1) := Fin.castSucc 0
  have hi₀ : i₀ ∈ lowerIndices (n' + 1) := by
    simp [lowerIndices, i₀]
  let φ : CliffordPolynomial (n' + 1 + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (n' + 1 + 1) :=
    (TensorProduct.rid ℝ _).toLinearMap ∘ₗ
      LinearMap.lTensor _ (MvPolynomial.lcoeff ℝ (Finsupp.single i₀ 1))
  have hφ : φ (lowerPositionOp (n' + 1) (CliffordPolynomial.ofClifford a)) =
      euclideanCliffordGenerator i₀ * a := by
    rw [lowerPositionOp_apply, map_sum, sum_eq_single i₀]
    · change φ (_ • (a ⊗ₜ[ℝ] (MvPolynomial.X i₀ * 1))) = _
      rw [TensorProduct.smul_tmul']
      simp [φ, MvPolynomial.coeff_X]
    · intro i _ hi
      change φ (_ • (a ⊗ₜ[ℝ] (MvPolynomial.X i * 1))) = 0
      rw [TensorProduct.smul_tmul']
      simp [φ, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hi]
    · exact fun h => absurd hi₀ h
  intro h
  rw [h, map_zero] at hφ
  apply ha
  have : euclideanCliffordGenerator i₀ * (euclideanCliffordGenerator i₀ * a) = 0 := by
    rw [← hφ, mul_zero]
  rwa [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul, neg_eq_zero] at this

/-- `x̲ e_m ≠ 0` for `m ≥ 2`. -/
private theorem lowerPosition_mulGenLast_one_ne_zero (hn : 1 ≤ n) :
    lowerPositionOp n (mulGenLast n 1) ≠ 0 := by
  have h1 : mulGenLast n 1 = CliffordPolynomial.ofClifford (euclideanCliffordGenerator (Fin.last n)) := by
    change polyCoeffMap _ ((1 : EuclideanCliffordAlgebra (n + 1)) ⊗ₜ[ℝ] (1 : MvPolynomial _ ℝ)) = _
    rw [polyCoeffMap_tmul, LinearMap.mulLeft_apply, mul_one]
    rfl
  rw [h1]
  refine lowerPositionOp_ofClifford_ne_zero hn fun h0 =>
    euclideanClifford_one_ne_zero (n := n + 1) ?_
  have := euclideanCliffordGenerator_sq (Fin.last n)
  rw [h0, zero_mul] at this
  exact (neg_eq_zero.mp this.symm)

/-- **The printed branching fails for `s = 0`** [BDeSL12, Theorem 3, p. 307]: with `α = 0` for
`t = 0`, `X^{0,0,m}_{1,0} = X^{(1)}_{m,0} = F^{(1)}_{m,0} + (1/(m − 1)) x̲ e_m` sends
`1 ∈ H^0_0(ℝ^{m−1})` to a polynomial with the bivector part `(1/(m − 1)) x̲ e_m ≠ 0`, so not into
`H^0_1(ℝ^m)` (which is `0`), for every `m ≥ 2` and every family `X^{(r)}_{m,j}` of the explicit form
of Theorem 1 (with `F^{(0)}_{m,1} = 1`). -/
theorem hodgeDeRham_branching_zero_printed (hn : 1 ≤ n)
    {F : ℕ → ℕ → MvPolynomial (Fin (n + 1)) ℝ} (hF : IsEmbeddingFactorFormula n X F)
    (hF0 : F 0 1 = 1) :
    (1 : CliffordPolynomial (n + 1)) ∈ lowerHodgeDeRhamSubmodule n 0 0 ∧
      hdrEmbeddingFactor X 0 0 1 0 1 ∉ hodgeDeRhamSubmodule (n + 1) 0 1 := by
  refine ⟨one_mem_lowerHodgeDeRhamSubmodule, fun hmem => ?_⟩
  have hg := hmem.2
  have hX : hdrEmbeddingFactor X 0 0 1 0 1 =
      CliffordPolynomial.ofMvPolynomial (F 1 0) * 1 +
        ((1 : ℝ) / n) • lowerPositionOp n (mulGenLast n 1) := by
    simp only [hdrEmbeddingFactor, hdrAlpha, Nat.sub_self, pow_zero, zero_lt_one,
      true_or, ↓reduceIte, zero_smul, add_zero, Nat.sub_zero]
    rw [mul_apply_eq_comp, one_apply_eq_self, hF]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, zero_add, hF0, Nat.cast_zero, mul_zero,
      add_zero]
    rw [show CliffordPolynomial.ofMvPolynomial (1 : MvPolynomial (Fin (n + 1)) ℝ) = 1 from rfl,
      cliffordPolynomial_one_mul]
  rw [hX] at hg
  have h2 := polyCoeffMap_eq_zero_of_disjoint (q := fun A : Finset (Fin (n + 1)) => A.card = 2)
    (fun A (hA : A.card = 0) hA' => by omega) hg
  have hgr : lowerPositionOp n (mulGenLast n 1) ∈ gradePolynomials (n + 1) 2 := by
    have h1 := one_mem_lowerHodgeDeRhamSubmodule (n := n)
    rw [lowerPositionOp, LinearMap.add_apply, positionOuterOn_mulGenLast, positionInnerOn_mulGenLast,
      positionInnerOn_eq_zero_of_mem_lowerFilter_zero h1.2, map_zero, neg_zero, add_zero]
    exact Submodule.neg_mem _ (mulGenLast_mem_gradePolynomials (positionOuterOn_mem_lowerFilter h1.2))
  have h1' : polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (n + 1)) => A.card = 2)
      (1 : CliffordPolynomial (n + 1)) = 0 := by
    change polyCoeffMap _ ((1 : EuclideanCliffordAlgebra (n + 1)) ⊗ₜ[ℝ] (1 : MvPolynomial _ ℝ)) = 0
    rw [polyCoeffMap_tmul, ← euclideanCliffordMonomial_empty, cliffordCoordFilter_monomial]
    simp
  rw [map_add, polyCoeffMap_ofMvPolynomial_mul, h1', cliffordPolynomial_mul_zero, zero_add, map_smul,
    mem_coordFilterPolynomials.mp hgr, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [this] at h2
  · exact lowerPosition_mulGenLast_one_ne_zero hn h2

end CliffordAnalysis
