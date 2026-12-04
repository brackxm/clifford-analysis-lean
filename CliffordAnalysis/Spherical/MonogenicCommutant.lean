/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MonogenicEquivariant
public import CliffordAnalysis.Spherical.Spin.SpinGenerator

/-!
# The commutant of `Spin(n)` on the spherical monogenics

[BDS10, §4] decomposes the spherical monogenics `M_k` under `Spin(n)` by highest weights. In the
`Cl_{0,n}`-valued setting of this library, `Spherical/MonogenicEquivariant.lean` builds the
equivariant maps `Ψ_{a + b e_N} p = ((k + n − 2) − Γ) p · (a + b e_N)` from the real harmonics `H_k`
to `M_k` and shows that every equivariant map agrees with one of them in the scalar and `e_N`
coordinates. This file proves, `n ≥ 3`, without highest-weight theory:

* `exists_eq_scalarMonogenicPartMul_of_spin_equivariant` — **the `Ψ_{a + b e_N}` are all the
  equivariant maps `H_k → M_k`**: a real-linear `T` with `s T(p)(s̄ x s) s̄ = T(p ∘ A_s)` for every
  `s ∈ Spin(n)` is `Ψ_{a + b e_N}` on `H_k` for some real `a`, `b`.
* `exists_eq_smul_of_commute_spinActionLinear` — **the commutant of the action on `M_k`**: a
  real-linear map of `M_k` commuting with every `L(s) f(x) = s f(s̄ x s)` and with right
  multiplication is left multiplication by some `a + b e_N`.

The proof. For an equivariant `D` with vanishing scalar and `e_N` coordinates (`T − Ψ_{a + b e_N}`),
the set where `D` vanishes is an invariant subspace of `H_k`, so by irreducibility
(`mem_of_spin_invariant`, `eq_top_of_specialOrthogonal_invariant` on polynomials) it is enough that
`D` kill one nonzero harmonic, the zonal harmonic with pole `e_a` (`axisZonal`,
`Z = ∑_j z_j x_a^{k−2j} (|x|² − x_a²)^j`, harmonic by `scalarLaplacian_axisZonal`).
`F = D Z` is then a monogenic of degree `k` fixed by the stabilizer of `e_a` in `Spin(n)`, of parity
`(−1)^k` under the rotation by `π` in the `(e_a, e_b)`-plane, with zero scalar and `e_N` coordinates;
`eq_zero_of_spinConj_stabilizer` shows such an `F` vanishes:

* invariance under the rotors `cos(t/2) + sin(t/2) eᵢ eⱼ`, `i, j ≠ a`, differentiated at `t = 0`,
  gives `L_{ij} F = ½[eᵢ eⱼ, F]` (`polynomialAngularMomentum_eq_of_spinConj_spinRotor`);
* the Clifford coefficients `G_m` of `x_a^{k−m} x_b^m` (`planeCoeff`) then satisfy, from `D F = 0`
  at `x_a^{k−m−1} x_b^m`, `(m + 1) G_{m+1} + ½ ∑_{j ≠ a, b} (G_{m+1} + B_j G_{m+1} B_j) =
  (k − m) e_b e_a G_m`, `B_j = e_b e_j`, a diagonal operator with entries at least `m + 1` on the
  monomials `e_S` (`repr_bivector_mul_mul_bivector`), so `G_m = 0` gives `G_{m+1} = 0`
  (`planeCoeff_succ_eq_zero`);
* `G_0 = F(e_a)` commutes with every `eᵢ eⱼ`, `i, j ≠ a`, and with `e_a e_b` by the parity, so with
  all bivectors, and is `α + β e_N`; the coordinates kill it (`planeCoeff_zero_eq_zero`);
* so `F` vanishes on the `(e_a, e_b)`-plane (`cliffordPolynomialRealize_eq_sum_planeCoeff`), and the
  stabilizer, which moves `e_b` to every unit vector orthogonal to `e_a`
  (`exists_spinGroup_star_mul_ι_mul_of_fix`), carries the plane to all of `ℝⁿ`.

The parity is what separates `H_k` from `H_{k+1}`, whose image `D_x Z_{k+1}` under the Dirac
operator has the same invariance and coordinates but the opposite parity.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## Coefficients of Clifford polynomials -/

/-- The Clifford coefficient `∑_A φ(P_A) e_A` of a real functional `φ` of the coordinates. -/
def cliffordCoeffMap (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    CliffordPolynomial n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun a p => φ p • a)
    (fun a b p => by rw [smul_add])
    (fun c a p => by rw [smul_comm])
    (fun a p q => by rw [map_add, add_smul])
    (fun c a p => by rw [map_smul, smul_eq_mul, mul_smul]))

theorem cliffordCoeffMap_tmul (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    cliffordCoeffMap φ (CliffordPolynomial.tmul a p) = φ p • a :=
  rfl

theorem cliffordCoeffMap_smul (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (a : EuclideanCliffordAlgebra n) (P : CliffordPolynomial n) :
    cliffordCoeffMap φ (a • P) = a * cliffordCoeffMap φ P := by
  induction P using TensorProduct.inductionOn with
  | tmul b p =>
    rw [TensorProduct.smul_tmul']
    change cliffordCoeffMap φ (CliffordPolynomial.tmul (a • b) p) =
      a * cliffordCoeffMap φ (CliffordPolynomial.tmul b p)
    rw [cliffordCoeffMap_tmul, cliffordCoeffMap_tmul, smul_eq_mul, mul_smul_comm]
  | add P Q hP hQ => rw [smul_add, map_add, map_add, hP, hQ, mul_add]

theorem cliffordCoeffMap_polynomialRightMul (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (a : EuclideanCliffordAlgebra n) (P : CliffordPolynomial n) :
    cliffordCoeffMap φ (polynomialRightMul a P) = cliffordCoeffMap φ P * a := by
  induction P using TensorProduct.inductionOn with
  | tmul b p =>
    change cliffordCoeffMap φ (polynomialRightMul a (CliffordPolynomial.tmul b p)) =
      cliffordCoeffMap φ (CliffordPolynomial.tmul b p) * a
    rw [polynomialRightMul_tmul, cliffordCoeffMap_tmul, cliffordCoeffMap_tmul, smul_mul_assoc]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, add_mul]

theorem cliffordCoeffMap_polynomialPartialDerivative (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (i : Fin n) (P : CliffordPolynomial n) :
    cliffordCoeffMap φ (polynomialPartialDerivative i P) =
      cliffordCoeffMap (φ ∘ₗ (pderiv i).toLinearMap) P := by
  induction P using TensorProduct.inductionOn with
  | tmul b p =>
    change cliffordCoeffMap φ (polynomialPartialDerivative i (CliffordPolynomial.tmul b p)) =
      cliffordCoeffMap _ (CliffordPolynomial.tmul b p)
    rw [polynomialPartialDerivative_tmul, cliffordCoeffMap_tmul, cliffordCoeffMap_tmul]
    rfl
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]

theorem cliffordCoeffMap_polynomialAngularMomentum (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (i j : Fin n) (P : CliffordPolynomial n) :
    cliffordCoeffMap φ (polynomialAngularMomentum i j P) =
      cliffordCoeffMap (φ ∘ₗ scalarAngularMomentum i j) P := by
  induction P using TensorProduct.inductionOn with
  | tmul b p =>
    change cliffordCoeffMap φ (polynomialAngularMomentum i j (CliffordPolynomial.tmul b p)) =
      cliffordCoeffMap _ (CliffordPolynomial.tmul b p)
    rw [polynomialAngularMomentum_tmul, cliffordCoeffMap_tmul, cliffordCoeffMap_tmul]
    rfl
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]

theorem cliffordCoeffMap_congr {φ ψ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (h : φ = ψ)
    (P : CliffordPolynomial n) : cliffordCoeffMap φ P = cliffordCoeffMap ψ P := by
  rw [h]

theorem cliffordCoeffMap_smul_left (c : ℝ) (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (P : CliffordPolynomial n) : cliffordCoeffMap (c • φ) P = c • cliffordCoeffMap φ P := by
  induction P using TensorProduct.inductionOn with
  | tmul b p =>
    change cliffordCoeffMap _ (CliffordPolynomial.tmul b p) =
      c • cliffordCoeffMap _ (CliffordPolynomial.tmul b p)
    rw [cliffordCoeffMap_tmul, cliffordCoeffMap_tmul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, smul_add]

theorem cliffordCoeffMap_zero_left (P : CliffordPolynomial n) :
    cliffordCoeffMap (0 : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) P = 0 := by
  have := cliffordCoeffMap_smul_left 0 0 P
  rwa [zero_smul, zero_smul] at this

/-! ## The monomials of the `(x₀, x₁)`-plane -/

/-- The exponent of `x_a^{k−m} x_b^m`. -/
def planeExponent (a b : Fin n) (k m : ℕ) : Fin n →₀ ℕ :=
  Finsupp.single a (k - m) + Finsupp.single b m


/-- The Clifford coefficient of `x_a^{k−m} x_b^m`. -/
def planeCoeff (a b : Fin n) (k m : ℕ) (F : CliffordPolynomial n) : EuclideanCliffordAlgebra n :=
  cliffordCoeffMap (lcoeff ℝ (planeExponent a b k m)) F

/-- `[∂ᵢ p]_μ = (μᵢ + 1) [p]_{μ + eᵢ}`. -/
theorem lcoeff_comp_pderiv (μ : Fin n →₀ ℕ) (i : Fin n) :
    lcoeff ℝ μ ∘ₗ (pderiv i).toLinearMap =
      ((μ i + 1 : ℕ) : ℝ) • lcoeff ℝ (μ + Finsupp.single i 1) := by
  ext p
  simp [coeff_pderiv, mul_comm]

/-- `[L_{ij} p]_μ = 0` if `μᵢ = μⱼ = 0`. -/
theorem lcoeff_comp_scalarAngularMomentum_of_eq_zero {μ : Fin n →₀ ℕ} {i j : Fin n}
    (hi : μ i = 0) (hj : μ j = 0) :
    lcoeff ℝ μ ∘ₗ scalarAngularMomentum i j = 0 := by
  classical
  ext p
  simp [scalarAngularMomentum_apply, coeff_X_mul', hi, hj]

/-- `[L_{ij} p]_μ = [p]_{μ − eᵢ + eⱼ}` if `μᵢ ≥ 1`, `μⱼ = 0`, `i ≠ j`. -/
theorem lcoeff_comp_scalarAngularMomentum {μ : Fin n →₀ ℕ} {i j : Fin n}
    (hi : μ i ≠ 0) (hj : μ j = 0) :
    lcoeff ℝ μ ∘ₗ scalarAngularMomentum i j =
      lcoeff ℝ (μ - Finsupp.single i 1 + Finsupp.single j 1) := by
  classical
  ext p
  have hj' : (μ - Finsupp.single i 1 : Fin n →₀ ℕ) j = 0 := by
    simp [Finsupp.tsub_apply, hj]
  simp [scalarAngularMomentum_apply, coeff_X_mul', hi, hj, coeff_pderiv, hj']


local notation "𝔢" => euclideanCliffordGenerator

/-- Conjugation by a bivector, coefficientwise: `[eᵢeⱼ y eᵢeⱼ]_S = −(−1)^{|S∖i| + |S∖j|} y_S`. -/
theorem repr_bivector_mul_mul_bivector {i j : Fin n} (hij : i ≠ j) (y : EuclideanCliffordAlgebra n)
    (S : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr (𝔢 i * 𝔢 j * y * (𝔢 i * 𝔢 j)) S =
      -((-1 : ℝ) ^ ((S.erase i).card + (S.erase j).card) *
        (euclideanCliffordBasis n).repr y S) := by
  have hij' : 𝔢 i * 𝔢 j = -(𝔢 j * 𝔢 i) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hij)
  have h : 𝔢 i * 𝔢 j * y * (𝔢 i * 𝔢 j) = -(𝔢 i * (𝔢 j * y * 𝔢 j) * 𝔢 i) := by
    conv_lhs => rw [show 𝔢 i * 𝔢 j * y * (𝔢 i * 𝔢 j) = 𝔢 i * 𝔢 j * y * (-(𝔢 j * 𝔢 i)) by
      rw [← hij']]
    noncomm_ring
  rw [h, map_neg, Finsupp.neg_apply]
  erw [repr_gen_mul_mul_gen, repr_gen_mul_mul_gen]
  rw [pow_add]
  ring

/-- **The recursion along the plane**: if `F` is monogenic and `L_{bj} F = ½[e_b e_j, F]` for
`j ∉ {a, b}`, the coefficient of `x_a^{k−m−1} x_b^{m+1}` vanishes with that of `x_a^{k−m} x_b^m`. -/
theorem planeCoeff_succ_eq_zero {a b : Fin n} (hab : a ≠ b) {k m : ℕ} (hm : m + 1 ≤ k)
    {F : CliffordPolynomial n} (hD : polynomialDirac F = 0)
    (hL : ∀ j, j ≠ a → j ≠ b → polynomialAngularMomentum b j F =
      (1 / 2 : ℝ) • ((𝔢 b * 𝔢 j) • F - polynomialRightMul (𝔢 b * 𝔢 j) F))
    (hG : planeCoeff a b k m F = 0) : planeCoeff a b k (m + 1) F = 0 := by
  classical
  set ν : Fin n →₀ ℕ := Finsupp.single a (k - (m + 1)) + Finsupp.single b m with hνdef
  set G := planeCoeff a b k (m + 1) F with hGdef
  have hterm : ∀ i, cliffordCoeffMap (lcoeff ℝ ν) (polynomialPartialDerivative i F) =
      if i = a then 0 else if i = b then ((m + 1 : ℕ) : ℝ) • G
        else (1 / 2 : ℝ) • (𝔢 b * 𝔢 i * G - G * (𝔢 b * 𝔢 i)) := by
    intro i
    rw [cliffordCoeffMap_polynomialPartialDerivative, lcoeff_comp_pderiv,
      cliffordCoeffMap_smul_left]
    split_ifs with hia hib
    · subst hia
      have e : ν + Finsupp.single i 1 = planeExponent i b k m := by
        ext l
        simp only [ν, planeExponent, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [e]
      change _ • planeCoeff i b k m F = 0
      rw [hG, smul_zero]
    · subst hib
      have hν : ν i = m := by simp [ν, hab]
      have e : ν + Finsupp.single i 1 = planeExponent a i k (m + 1) := by
        ext l
        simp only [ν, planeExponent, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hν, e]
      rfl
    · have hν : ν i = 0 := by simp [ν, Ne.symm hia, Ne.symm hib]
      have hμb : planeExponent a b k (m + 1) b ≠ 0 := by
        simp [planeExponent, hab]
      have hμi : planeExponent a b k (m + 1) i = 0 := by
        simp [planeExponent, Ne.symm hia, Ne.symm hib]
      have key :=
        congrArg (cliffordCoeffMap (lcoeff ℝ (planeExponent a b k (m + 1)))) (hL i hia hib)
      rw [cliffordCoeffMap_polynomialAngularMomentum, lcoeff_comp_scalarAngularMomentum hμb hμi,
        map_smul, map_sub, cliffordCoeffMap_smul, cliffordCoeffMap_polynomialRightMul] at key
      have e : ν + Finsupp.single i 1 =
          planeExponent a b k (m + 1) - Finsupp.single b 1 + Finsupp.single i 1 := by
        ext l
        simp only [ν, planeExponent, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hν, e, key]
      simp [G, planeCoeff]
  have hDc := congrArg (cliffordCoeffMap (lcoeff ℝ ν)) hD
  rw [polynomialDirac_eq_sum_generator, map_sum, map_zero] at hDc
  simp only [cliffordCoeffMap_smul, hterm] at hDc
  apply (euclideanCliffordBasis n).repr.injective
  ext S
  rw [map_zero, Finsupp.zero_apply]
  have hc := congrArg (fun y => (euclideanCliffordBasis n).repr (-(𝔢 b) * y) S) hDc
  simp only [mul_zero, map_zero, Finsupp.zero_apply, Finset.mul_sum, map_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply] at hc
  set w : Fin n → ℝ := fun i => if i = a then 0 else if i = b then ((m + 1 : ℕ) : ℝ)
    else (1 / 2) * (1 - (-1 : ℝ) ^ ((S.erase b).card + (S.erase i).card)) with hwdef
  have hbb : 𝔢 b * 𝔢 b = -1 := euclideanCliffordGenerator_sq b
  have hw : ∀ i, (euclideanCliffordBasis n).repr (-(𝔢 b) * (𝔢 i *
      (if i = a then 0 else if i = b then ((m + 1 : ℕ) : ℝ) • G
        else (1 / 2 : ℝ) • (𝔢 b * 𝔢 i * G - G * (𝔢 b * 𝔢 i))))) S =
      w i * (euclideanCliffordBasis n).repr G S := by
    intro i
    by_cases hia : i = a
    · simp [w, hia]
    by_cases hib : i = b
    · subst hib
      have e : -(𝔢 i) * (𝔢 i * (((m + 1 : ℕ) : ℝ) • G)) = ((m + 1 : ℕ) : ℝ) • G := by
        rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, neg_mul, hbb, neg_neg, one_mul]
      simp only [hia, ↓reduceIte, e, map_smul, Finsupp.smul_apply, smul_eq_mul, w]
    · have hbi : b ≠ i := Ne.symm hib
      have e : -(𝔢 b) * (𝔢 i * ((1 / 2 : ℝ) • (𝔢 b * 𝔢 i * G - G * (𝔢 b * 𝔢 i)))) =
          (1 / 2 : ℝ) • (G + 𝔢 b * 𝔢 i * G * (𝔢 b * 𝔢 i)) := by
        have hsq : 𝔢 b * 𝔢 i * (𝔢 b * 𝔢 i) = -1 := by
          have hib' : 𝔢 i * 𝔢 b = -(𝔢 b * 𝔢 i) :=
            eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hib)
          calc 𝔢 b * 𝔢 i * (𝔢 b * 𝔢 i) = 𝔢 b * (𝔢 i * 𝔢 b) * 𝔢 i := by noncomm_ring
            _ = -(𝔢 b * 𝔢 b * (𝔢 i * 𝔢 i)) := by rw [hib']; noncomm_ring
            _ = -1 := by rw [hbb, euclideanCliffordGenerator_sq]; noncomm_ring
        rw [mul_smul_comm, mul_smul_comm]
        congr 1
        calc -(𝔢 b) * (𝔢 i * (𝔢 b * 𝔢 i * G - G * (𝔢 b * 𝔢 i)))
            = -(𝔢 b * 𝔢 i * (𝔢 b * 𝔢 i)) * G + 𝔢 b * 𝔢 i * G * (𝔢 b * 𝔢 i) := by noncomm_ring
          _ = G + 𝔢 b * 𝔢 i * G * (𝔢 b * 𝔢 i) := by rw [hsq, neg_neg, one_mul]
      simp only [hia, hib, ↓reduceIte, e, map_smul, map_add, Finsupp.smul_apply, Finsupp.add_apply,
        smul_eq_mul, repr_bivector_mul_mul_bivector hbi, w]
      ring
  rw [Finset.sum_congr rfl (fun i _ => hw i), ← Finset.sum_mul] at hc
  have hnonneg : ∀ i, 0 ≤ w i := by
    intro i
    simp only [w]
    split_ifs
    · exact le_refl _
    · positivity
    · have : (-1 : ℝ) ^ ((S.erase b).card + (S.erase i).card) ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ ((S.erase b).card + (S.erase i).card) with h | h <;>
          norm_num [h]
      linarith
  have hpos : 0 < ∑ i, w i := by
    have hwb : 0 < w b := by simp only [w, Ne.symm hab, ↓reduceIte]; positivity
    exact hwb.trans_le (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ b))
  exact (mul_eq_zero.1 hc).resolve_left hpos.ne'


/-- The coordinates of a Clifford coefficient are the functional of the coordinates. -/
theorem repr_cliffordCoeffMap (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (F : CliffordPolynomial n)
    (S : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr (cliffordCoeffMap φ F) S =
      φ (cliffordPolynomialCoordinate n F S) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
    change (euclideanCliffordBasis n).repr (cliffordCoeffMap φ (CliffordPolynomial.tmul a p)) S =
      φ (cliffordPolynomialCoordinate n (a ⊗ₜ[ℝ] p) S)
    rw [cliffordCoeffMap_tmul, cliffordPolynomialCoordinate_tmul, map_smul, map_smul,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  | add F G hF hG =>
    rw [map_add, map_add, Finsupp.add_apply, hF, hG, map_add, Pi.add_apply, map_add]

/-- **The base of the recursion**: the coefficient of `x_a^k` commutes with every `eᵢ eⱼ`,
`i, j ≠ a`, by `L_{ij} F = ½[eᵢ eⱼ, F]`; if it also commutes with `e_a e_b`, it is `α + β e_N`, and
it vanishes when the scalar and `e_N` coordinates of `F` do. -/
theorem planeCoeff_zero_eq_zero (hn : n ≠ 0) {a b : Fin n} (hab : a ≠ b) {k : ℕ}
    {F : CliffordPolynomial n}
    (hL : ∀ i j, i ≠ a → j ≠ a → i ≠ j → polynomialAngularMomentum i j F =
      (1 / 2 : ℝ) • ((𝔢 i * 𝔢 j) • F - polynomialRightMul (𝔢 i * 𝔢 j) F))
    (hc : Commute (𝔢 a * 𝔢 b) (planeCoeff a b k 0 F))
    (h0 : cliffordPolynomialCoordinate n F ∅ = 0)
    (hN : cliffordPolynomialCoordinate n F Finset.univ = 0) :
    planeCoeff a b k 0 F = 0 := by
  classical
  set G := planeCoeff a b k 0 F with hGdef
  have hμ : ∀ i, i ≠ a → planeExponent a b k 0 i = 0 := fun i hi => by
    simp [planeExponent, Ne.symm hi]
  have hcomm : ∀ i j, i ≠ a → j ≠ a → Commute (𝔢 i * 𝔢 j) G := by
    intro i j hi hj
    by_cases hij : i = j
    · subst hij
      rw [euclideanCliffordGenerator_sq]
      exact (Commute.one_left G).neg_left
    have key := congrArg (cliffordCoeffMap (lcoeff ℝ (planeExponent a b k 0))) (hL i j hi hj hij)
    rw [cliffordCoeffMap_polynomialAngularMomentum,
      lcoeff_comp_scalarAngularMomentum_of_eq_zero (hμ i hi) (hμ j hj), cliffordCoeffMap_zero_left,
      map_smul, map_sub, cliffordCoeffMap_smul, cliffordCoeffMap_polynomialRightMul] at key
    have : 𝔢 i * 𝔢 j * G - G * (𝔢 i * 𝔢 j) = 0 := by
      have := key.symm
      rw [smul_eq_zero] at this
      exact this.resolve_left (by norm_num)
    exact sub_eq_zero.1 this
  have hneg : ∀ i j : Fin n, i ≠ j → 𝔢 i * 𝔢 j = -(𝔢 j * 𝔢 i) := fun i j hij =>
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hij)
  have hcommA : ∀ j, j ≠ a → Commute (𝔢 a * 𝔢 j) G := by
    intro j hj
    by_cases hjb : j = b
    · subst hjb; exact hc
    have e : 𝔢 a * 𝔢 j = -((𝔢 a * 𝔢 b) * (𝔢 b * 𝔢 j)) := by
      rw [show 𝔢 a * 𝔢 b * (𝔢 b * 𝔢 j) = 𝔢 a * (𝔢 b * 𝔢 b) * 𝔢 j by noncomm_ring,
        euclideanCliffordGenerator_sq]
      noncomm_ring
    rw [e]
    exact (hc.mul_left (hcomm b j (Ne.symm hab) hj)).neg_left
  have hall : ∀ i j, Commute (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) G := by
    intro i j
    change Commute (𝔢 i * 𝔢 j) G
    by_cases hia : i = a
    · subst hia
      by_cases hja : j = i
      · subst hja; rw [euclideanCliffordGenerator_sq]; exact (Commute.one_left G).neg_left
      · exact hcommA j hja
    · by_cases hja : j = a
      · subst hja; rw [hneg i j (by tauto)]; exact (hcommA i hia).neg_left
      · exact hcomm i j hia hja
  obtain ⟨α, β, hαβ⟩ := exists_eq_of_forall_commute_gen_mul_gen hn hall
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h =>
    (Finset.notMem_empty (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)) (h ▸ Finset.mem_univ _)
  have hr0 : (euclideanCliffordBasis n).repr G ∅ = 0 := by
    rw [hGdef, planeCoeff, repr_cliffordCoeffMap, h0, map_zero]
  have hrN : (euclideanCliffordBasis n).repr G Finset.univ = 0 := by
    rw [hGdef, planeCoeff, repr_cliffordCoeffMap, hN, map_zero]
  have hpN : euclideanPseudoscalar n = euclideanCliffordBasis n Finset.univ := by
    rw [euclideanCliffordBasis_eq_monomial]
  rw [hαβ, hpN, Algebra.algebraMap_eq_smul_one, ← euclideanCliffordBasis_empty] at hr0 hrN
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, hne, Ne.symm hne, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add] at hr0 hrN
  rw [hαβ, hr0, hrN, map_zero, zero_smul, add_zero]

/-- **All plane coefficients vanish.** -/
theorem planeCoeff_eq_zero (hn : n ≠ 0) {a b : Fin n} (hab : a ≠ b) {k : ℕ}
    {F : CliffordPolynomial n} (hD : polynomialDirac F = 0)
    (hL : ∀ i j, i ≠ a → j ≠ a → i ≠ j → polynomialAngularMomentum i j F =
      (1 / 2 : ℝ) • ((𝔢 i * 𝔢 j) • F - polynomialRightMul (𝔢 i * 𝔢 j) F))
    (hc : Commute (𝔢 a * 𝔢 b) (planeCoeff a b k 0 F))
    (h0 : cliffordPolynomialCoordinate n F ∅ = 0)
    (hN : cliffordPolynomialCoordinate n F Finset.univ = 0) :
    ∀ m ≤ k, planeCoeff a b k m F = 0 := by
  intro m hm
  induction m with
  | zero => exact planeCoeff_zero_eq_zero hn hab hL hc h0 hN
  | succ m ih =>
    exact planeCoeff_succ_eq_zero hab hm hD
      (fun j hja hjb => hL b j (Ne.symm hab) hja (Ne.symm hjb))
      (ih (by omega))


/-- **A homogeneous polynomial on the `(x_a, x_b)`-plane**: for `x` vanishing off `a`, `b`,
`p(x) = ∑_m [p]_{x_a^{k−m} x_b^m} x_a^{k−m} x_b^m`. -/
theorem eval_eq_sum_planeExponent {a b : Fin n} (hab : a ≠ b) {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) {x : Fin n → ℝ}
    (hx : ∀ j, j ≠ a → j ≠ b → x j = 0) :
    eval x p = ∑ m ∈ Finset.range (k + 1),
      p.coeff (planeExponent a b k m) * (x a ^ (k - m) * x b ^ m) := by
  classical
  have hc : ∀ m, p.coeff (planeExponent a b k m) = ∑ d ∈ p.support,
      (monomial d (p.coeff d)).coeff (planeExponent a b k m) := fun m => by
    conv_lhs => rw [p.as_sum]
    rw [coeff_sum]
  conv_lhs => rw [p.as_sum, map_sum]
  simp_rw [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = k := by
    have h := hp (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [eval_monomial]
  simp only [coeff_monomial]
  by_cases hplane : ∀ j, j ≠ a → j ≠ b → d j = 0
  · have hsplit : ∑ i, d i = d a + d b := by
      rw [Fintype.sum_eq_add a b hab fun j hj => hplane j hj.1 hj.2]
    have hdb : d b ≤ k := by omega
    have hd_eq : d = planeExponent a b k (d b) := by
      ext j
      simp only [planeExponent, Finsupp.add_apply, Finsupp.single_apply]
      by_cases hja : a = j
      · subst hja; simp [Ne.symm hab]; omega
      · by_cases hjb : b = j
        · subst hjb; simp [hja]
        · simp [hja, hjb, hplane j (Ne.symm hja) (Ne.symm hjb)]
    rw [Finset.sum_eq_single (d b)]
    · rw [← hd_eq, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      congr 1
      rw [Finsupp.prod_of_support_subset d (s := {a, b})]
      · rw [Finset.prod_pair hab]
        congr 2
        omega
      · intro j hj
        by_contra hjn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjn
        exact (Finsupp.mem_support_iff.1 hj) (hplane j hjn.1 hjn.2)
      · intro i _; simp
    · intro m _ hm
      have hne : d ≠ planeExponent a b k m := by
        intro h
        apply hm
        have := congrArg (fun f => f b) h
        simp [planeExponent, hab] at this
        omega
      simp [hne]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · obtain ⟨j, hja, hjb, hdj⟩ : ∃ j, j ≠ a ∧ j ≠ b ∧ d j ≠ 0 := by
      by_contra hcon
      exact hplane fun j h1 h2 => by_contra fun h3 => hcon ⟨j, h1, h2, h3⟩
    have hprod : d.prod (fun i e => x i ^ e) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hdj) (by simp [hx j hja hjb, hdj])
    rw [hprod, mul_zero]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    have hne : d ≠ planeExponent a b k m := by
      intro h
      apply hdj
      rw [h]
      simp [planeExponent, Ne.symm hja, Ne.symm hjb]
    simp [hne]


/-- Realizing a Clifford coefficient: evaluation is the functional `eval x`. -/
theorem cliffordPolynomialRealize_eq_cliffordCoeffMap (F : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n F x = cliffordCoeffMap (MvPolynomial.aeval x).toLinearMap F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
    change cliffordPolynomialRealize n (CliffordPolynomial.tmul a p) x =
      cliffordCoeffMap _ (CliffordPolynomial.tmul a p)
    rw [cliffordPolynomialRealize_tmul, cliffordCoeffMap_tmul]
    rfl
  | add F G hF hG => rw [map_add, Pi.add_apply, hF, hG, map_add]

/-- **A homogeneous Clifford polynomial on the `(x_a, x_b)`-plane** is
`∑_m x_a^{k−m} x_b^m G_m`, `G_m` its plane coefficients. -/
theorem cliffordPolynomialRealize_eq_sum_planeCoeff {a b : Fin n} (hab : a ≠ b) {k : ℕ}
    {F : CliffordPolynomial n} (hF : F ∈ homogeneousCliffordSubmodule n k) {x : EuclideanPoint n}
    (hx : ∀ j, j ≠ a → j ≠ b → x j = 0) :
    cliffordPolynomialRealize n F x =
      ∑ m ∈ Finset.range (k + 1), (x a ^ (k - m) * x b ^ m) • planeCoeff a b k m F := by
  apply (euclideanCliffordBasis n).repr.injective
  ext S
  rw [cliffordPolynomialRealize_eq_cliffordCoeffMap, repr_cliffordCoeffMap, map_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply, AlgHom.toLinearMap_apply]
  change MvPolynomial.eval x _ = _
  rw [eval_eq_sum_planeExponent hab (isHomogeneous_cliffordPolynomialCoordinate hF S) hx]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, planeCoeff, repr_cliffordCoeffMap, lcoeff_apply,
    mul_comm]

/-- The conjugation action realized: `(s · F)(x) = s F(s̄ x s) s̄`. -/
theorem cliffordPolynomialRealize_spinConj (s : spinGroup (euclideanQuadraticForm n))
    (F : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (spinConj s F) x =
      (s : EuclideanCliffordAlgebra n) *
        cliffordPolynomialRealize n F (linearSubstMap (spinMatrix s) x) *
          star (s : EuclideanCliffordAlgebra n) := by
  rw [spinConj, LinearMap.comp_apply, cliffordPolynomialRealize_polynomialRightMul,
    spinActionLinear_apply, cliffordPolynomialRealize_clifford_smul,
    cliffordPolynomialRealize_cliffordLinearSubst]
  rfl


/-- **Infinitesimal invariance**: if `F` is fixed by the conjugation action of the rotors
`s(t) = cos(t/2) + sin(t/2) eᵢ eⱼ`, then `L_{ij} F = ½ [eᵢ eⱼ, F]`, the derivative at `t = 0`
being `−L_{ij} F + ½ eᵢ eⱼ F − ½ F eᵢ eⱼ`. -/
theorem polynomialAngularMomentum_eq_of_spinConj_spinRotor {i j : Fin n} (hij : i ≠ j)
    {F : CliffordPolynomial n} (h : ∀ t, spinConj (spinRotor hij t) F = F) :
    polynomialAngularMomentum i j F =
      (1 / 2 : ℝ) • ((𝔢 i * 𝔢 j) • F - polynomialRightMul (𝔢 i * 𝔢 j) F) := by
  apply cliffordPolynomialRealize_injective n
  funext x
  set B := 𝔢 i * 𝔢 j with hB
  set MR := cliffordCoordinateMap (LinearMap.mulRight ℝ B)
  set A : ℝ → EuclideanCliffordCoordinates n := fun t =>
    cliffordCoordinates (cliffordPolynomialRealize n (spinActionLinear (spinRotor hij t) F)) x
  have hA := hasDerivAt_spinAction_spinRotor hij F x
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).cos.congr_deriv (by simp)
  have hS : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin.congr_deriv (by simp)
  have hf := (hc.smul hA).sub (hS.smul (MR.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA))
  have hfun : (fun t => Real.cos (t / 2) • A t - Real.sin (t / 2) • MR (A t)) =
      fun _ => cliffordCoordinates (cliffordPolynomialRealize n F) x := by
    funext t
    conv_rhs => rw [← h t]
    simp only [A, MR, spinConj, LinearMap.comp_apply, cliffordPolynomialRealize_polynomialRightMul,
      star_coe_spinRotor, cliffordCoordinates_apply]
    rw [cliffordCoordinateMap_apply, LinearMap.mulRight_apply, mul_sub, mul_smul_comm, mul_one,
      mul_smul_comm, map_sub, map_smul, map_smul]
  have hf' : HasDerivAt (fun t => Real.cos (t / 2) • A t - Real.sin (t / 2) • MR (A t)) _ 0 := hf
  rw [hfun] at hf'
  have h0 := hf'.unique (hasDerivAt_const (0 : ℝ) _)
  have hA0 : A 0 = cliffordCoordinates (cliffordPolynomialRealize n F) x := by
    simp only [A, spinActionLinear_apply, cliffordPolynomialRealize_clifford_smul,
      cliffordPolynomialRealize_cliffordLinearSubst, linearSubstMap_spinMatrix_spinRotor,
      planeRotation_zero, coe_spinRotor, zero_div, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero]
  have hcomp : (⇑MR ∘ fun t => cliffordCoordinates (cliffordPolynomialRealize n
      (spinActionLinear (spinRotor hij t) F)) x) 0 = MR (A 0) := rfl
  rw [hcomp, hA0] at h0
  simp only [zero_div, Real.cos_zero, Real.sin_zero, zero_smul, one_smul, add_zero, zero_add] at h0
  have h1 := sub_eq_zero.1 h0
  simp only [MR, cliffordCoordinates_apply, cliffordCoordinateMap_apply, LinearMap.mulRight_apply,
    ← map_smul] at h1
  have h2 := (euclideanCliffordCoordinateEquiv n).injective h1
  rw [polynomialSpinGenerator, map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul] at h2
  rw [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, cliffordPolynomialRealize_clifford_smul,
    Pi.smul_apply, smul_eq_mul, cliffordPolynomialRealize_polynomialRightMul]
  linear_combination (norm := module) -h2


local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The stabilizer of `e_a` in `Spin(n)` moves `e_b` to every unit `w ⊥ e_a`**: `s = e_b v` with
`v ⊥ e_a` the unit normal of the reflection taking `e_b` to `−w`; a third index `c` serves when
`w = −e_b`. -/
theorem exists_spinGroup_star_mul_ι_mul_of_fix {a b c : Fin n} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) (hwa : w a = 0) :
    ∃ s : spinGroup (euclideanQuadraticForm n),
      star (s : EuclideanCliffordAlgebra n) * ιₙ (standardBasisVector b) * s = ιₙ w ∧
      star (s : EuclideanCliffordAlgebra n) * ιₙ (standardBasisVector a) * s =
        ιₙ (standardBasisVector a) := by
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e = standardBasisVector b := ⟨_, rfl⟩
  rw [← he]
  have he1 : ∑ k, e k ^ 2 = 1 := he ▸ sum_standardBasisVector_sq b
  have hea : e a = 0 := by simp [he, standardBasisVector, hab]
  obtain ⟨v, hv, hve, hva⟩ : ∃ v : Fin n → ℝ, ∑ k, v k ^ 2 = 1 ∧
      e - (2 * ∑ k, v k * e k) • v = -w ∧ v a = 0 := by
    have hew : ∑ k, w k * e k = w b := by
      rw [he, Fintype.sum_eq_single b fun k hk => by simp [standardBasisVector, hk]]
      simp [standardBasisVector]
    have hw0 : w b ^ 2 ≤ 1 := by
      rw [← hw]
      exact Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ _)
    by_cases hm : w b = -1
    · refine ⟨standardBasisVector c, sum_standardBasisVector_sq c, ?_, ?_⟩
      · have hrest : ∀ k, k ≠ b → w k = 0 := fun k hk => by
          have h1 := Finset.add_sum_erase Finset.univ (fun k => w k ^ 2) (Finset.mem_univ b)
          rw [hw, hm] at h1
          have h2 : ∑ j ∈ Finset.univ.erase b, w j ^ 2 = 0 := by
            have : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
            linarith
          have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).mp h2 k
            (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
        have hz : ∑ k, standardBasisVector (n := n) c k * e k = 0 := by
          rw [he]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [standardBasisVector, Pi.single_apply]
          split_ifs with h1 h2 <;> simp_all
        rw [hz, mul_zero, zero_smul, sub_zero]
        funext k
        by_cases hk : k = b
        · subst hk; simp [he, standardBasisVector, hm]
        · simp [he, standardBasisVector, hk, hrest k hk]
      · simp [standardBasisVector, hca]
    · obtain ⟨d, hd⟩ : ∃ d, d = e + w := ⟨_, rfl⟩
      have hw0' : -1 < w b := by
        rcases lt_or_eq_of_le (show -1 ≤ w b by nlinarith) with h | h
        · exact h
        · exact absurd h.symm hm
      have hN : ∑ k, d k ^ 2 = 2 + 2 * w b := by
        simp only [hd, Pi.add_apply, add_sq, Finset.sum_add_distrib, he1, hw]
        rw [show ∑ x, 2 * e x * w x = 2 * ∑ k, w k * e k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, hew]
        ring
      have hNpos : 0 < ∑ k, d k ^ 2 := by rw [hN]; linarith
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (∑ k, d k ^ 2) := ⟨_, rfl⟩
      have hr0 : 0 < r := hr ▸ Real.sqrt_pos.mpr hNpos
      have hrr : r ^ 2 = ∑ k, d k ^ 2 := hr ▸ Real.sq_sqrt hNpos.le
      refine ⟨r⁻¹ • d, ?_, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hrr]
        field_simp
      · have hde : ∑ k, d k * e k = 1 + w b := by
          simp only [hd, Pi.add_apply, add_mul, Finset.sum_add_distrib, hew]
          rw [show ∑ k, e k * e k = 1 by
            rw [← he1]; exact Finset.sum_congr rfl fun k _ => by ring]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hde, smul_smul]
        have hcoef : 2 * (r⁻¹ * ((1 + w b) * r⁻¹)) = 1 := by
          rw [show 2 * (r⁻¹ * ((1 + w b) * r⁻¹)) = (2 + 2 * w b) / r ^ 2 by
            field_simp, hrr, hN, div_self (by linarith)]
        rw [hcoef, one_smul, hd]
        abel
      · simp [hd, hea, hwa]
  refine ⟨⟨ιₙ e * ιₙ v, ι_mul_ι_mem_spinGroup he1 hv⟩, ?_, ?_⟩
  · change star (ιₙ e * ιₙ v) * ιₙ e * (ιₙ e * ιₙ v) = ιₙ w
    rw [star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]
    calc ιₙ v * ιₙ e * ιₙ e * (ιₙ e * ιₙ v)
        = ιₙ v * (ιₙ e * ιₙ e) * ιₙ e * ιₙ v := by simp only [mul_assoc]
      _ = -(ιₙ v * ιₙ e * ιₙ v) := by
          rw [ι_mul_ι_self_of_unit he1]; simp only [mul_neg, mul_one, neg_mul]
      _ = ιₙ w := by rw [ι_mul_ι_mul_ι_of_unit hv, hve, map_neg, neg_neg]
  · change star (ιₙ e * ιₙ v) * ιₙ (standardBasisVector a) * (ιₙ e * ιₙ v) =
      ιₙ (standardBasisVector a)
    rw [star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]
    have hea' : ∑ k, e k * standardBasisVector a k = 0 := by
      rw [Fintype.sum_eq_single a fun k hk => by simp [standardBasisVector, hk]]
      simp [hea]
    have hva' : ∑ k, v k * standardBasisVector a k = 0 := by
      rw [Fintype.sum_eq_single a fun k hk => by simp [standardBasisVector, hk]]
      simp [hva]
    calc ιₙ v * ιₙ e * ιₙ (standardBasisVector a) * (ιₙ e * ιₙ v)
        = ιₙ v * (ιₙ e * ιₙ (standardBasisVector a) * ιₙ e) * ιₙ v := by simp only [mul_assoc]
      _ = ιₙ (standardBasisVector a) := by
          rw [ι_mul_ι_mul_ι_of_unit he1, hea', mul_zero, zero_smul, sub_zero,
            ι_mul_ι_mul_ι_of_unit hv, hva', mul_zero, zero_smul, sub_zero]


/-- `e_a` on the line `t e_a`: `F(t e_a) = t^k G₀`. -/
theorem cliffordPolynomialRealize_smul_standardBasisVector {a b : Fin n} (hab : a ≠ b) {k : ℕ}
    {F : CliffordPolynomial n} (hF : F ∈ homogeneousCliffordSubmodule n k) (t : ℝ) :
    cliffordPolynomialRealize n F (t • standardBasisVector a) = t ^ k • planeCoeff a b k 0 F := by
  rw [cliffordPolynomialRealize_eq_sum_planeCoeff hab hF (fun j hja _ => by
    simp [standardBasisVector, hja])]
  rw [Finset.sum_eq_single 0]
  · simp [standardBasisVector]
  · intro m _ hm
    simp [standardBasisVector, Ne.symm hab, hm]
  · simp

/-- **The core of the exhaustion**, `n ≥ 3`: a homogeneous monogenic `F` of degree `k` fixed by the
stabilizer of `e_a` in `Spin(n)` under `s F(s̄ x s) s̄`, with parity `(−1)^k` under the rotation by
`π` in the `(e_a, e_b)`-plane, and with vanishing scalar and `e_N` coordinates, is zero. -/
theorem eq_zero_of_spinConj_stabilizer (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) {k : ℕ}
    {F : CliffordPolynomial n} (hF : F ∈ homogeneousMonogenicSubmodule n k)
    (hK : ∀ s : spinGroup (euclideanQuadraticForm n),
      linearSubstMap (spinMatrix s) (standardBasisVector a) = standardBasisVector a →
        spinConj s F = F)
    (hpar : spinConj (spinRotor hab Real.pi) F = ((-1 : ℝ) ^ k) • F)
    (h0 : cliffordPolynomialCoordinate n F ∅ = 0)
    (hN : cliffordPolynomialCoordinate n F Finset.univ = 0) : F = 0 := by
  classical
  obtain ⟨hhom, hD⟩ := (mem_homogeneousMonogenicSubmodule F).1 hF
  obtain ⟨c, hca, hcb⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := fun c _ => by
      by_cases h : c = a
      · simp [h]
      · simp [hcon c h]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hab] at this
    omega
  have hfixrot : ∀ i j (hij : i ≠ j), i ≠ a → j ≠ a → ∀ t,
      linearSubstMap (spinMatrix (spinRotor hij t)) (standardBasisVector a) =
        standardBasisVector a := by
    intro i j hij hi hj t
    rw [linearSubstMap_spinMatrix_spinRotor]
    simp [planeRotation, standardBasisVector, Ne.symm hi, Ne.symm hj]
  have hL : ∀ i j, i ≠ a → j ≠ a → i ≠ j → polynomialAngularMomentum i j F =
      (1 / 2 : ℝ) • ((𝔢 i * 𝔢 j) • F - polynomialRightMul (𝔢 i * 𝔢 j) F) :=
    fun i j hi hj hij => polynomialAngularMomentum_eq_of_spinConj_spinRotor hij fun t =>
      hK _ (hfixrot i j hij hi hj t)
  have hc : Commute (𝔢 a * 𝔢 b) (planeCoeff a b k 0 F) := by
    set G := planeCoeff a b k 0 F
    set B := 𝔢 a * 𝔢 b
    have hR : linearSubstMap (spinMatrix (spinRotor hab Real.pi)) (standardBasisVector a) =
        (-1 : ℝ) • standardBasisVector a := by
      rw [linearSubstMap_spinMatrix_spinRotor]
      funext l
      by_cases hl : l = a
      · subst hl; simp [planeRotation, standardBasisVector, hab]
      · by_cases hlb : l = b
        · subst hlb; simp [planeRotation, standardBasisVector, Ne.symm hab]
        · simp [planeRotation, standardBasisVector, hl, hlb]
    have h := congrArg (fun P => cliffordPolynomialRealize n P (standardBasisVector a)) hpar
    rw [cliffordPolynomialRealize_spinConj, hR, map_smul, Pi.smul_apply,
      cliffordPolynomialRealize_smul_standardBasisVector hab hhom,
      show standardBasisVector a = (1 : ℝ) • standardBasisVector (n := n) a from
        (one_smul _ _).symm,
      cliffordPolynomialRealize_smul_standardBasisVector hab hhom, one_pow, one_smul,
      star_coe_spinRotor, coe_spinRotor, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
      zero_add, zero_sub, one_smul] at h
    have hk : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h' : B * G * -B = G := by
      have := congrArg (fun y => ((-1 : ℝ) ^ k)⁻¹ • y) h
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hk, one_smul] at this
      exact this
    have hBB : B * B = -1 := by
      simp only [B]
      have hba : 𝔢 b * 𝔢 a = -(𝔢 a * 𝔢 b) :=
        eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (Ne.symm hab))
      calc 𝔢 a * 𝔢 b * (𝔢 a * 𝔢 b) = 𝔢 a * (𝔢 b * 𝔢 a) * 𝔢 b := by noncomm_ring
        _ = -(𝔢 a * 𝔢 a * (𝔢 b * 𝔢 b)) := by rw [hba]; noncomm_ring
        _ = -1 := by rw [euclideanCliffordGenerator_sq, euclideanCliffordGenerator_sq]; noncomm_ring
    show B * G = G * B
    calc B * G = B * G * -B * B := by rw [mul_assoc (B * G), neg_mul, hBB, neg_neg, mul_one]
      _ = G * B := by rw [h']
  have hG := planeCoeff_eq_zero (by omega) hab hD hL hc h0 hN
  have hzero : ∀ x : EuclideanPoint n, (∀ j, j ≠ a → j ≠ b → x j = 0) →
      cliffordPolynomialRealize n F x = 0 := fun x hx => by
    rw [cliffordPolynomialRealize_eq_sum_planeCoeff hab hhom hx]
    exact Finset.sum_eq_zero fun m hm => by
      rw [hG m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)), smul_zero]
  apply cliffordPolynomialRealize_injective n
  funext x
  rw [map_zero, Pi.zero_apply]
  set x' : Fin n → ℝ := Function.update x a 0 with hx'
  set r := Real.sqrt (∑ k, x' k ^ 2) with hr
  by_cases hr0 : r = 0
  · have hx'0 : ∀ j, x' j = 0 := by
      have hs : ∑ k, x' k ^ 2 = 0 := by
        rw [hr] at hr0
        exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun k _ => sq_nonneg _)).1 hr0
      intro j
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x' k)).1 hs j (Finset.mem_univ j))
    exact hzero x fun j hja _ => by
      have := hx'0 j
      rwa [hx', Function.update_of_ne hja] at this
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    set w : Fin n → ℝ := r⁻¹ • x' with hwdef
    have hw : ∑ k, w k ^ 2 = 1 := by
      have hrr : r ^ 2 = ∑ k, x' k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
      simp only [hwdef, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hrr]
      field_simp
    have hwa : w a = 0 := by simp [hwdef, hx']
    obtain ⟨s, hs1, hs2⟩ := exists_spinGroup_star_mul_ι_mul_of_fix hab hca hcb hw hwa
    set y : EuclideanPoint n := x a • standardBasisVector a + r • standardBasisVector b with hydef
    have hxy : x = x a • standardBasisVector a + r • w := by
      funext l
      by_cases hl : l = a
      · subst hl; simp [hwdef, hx', standardBasisVector]
      · simp [hwdef, hx', standardBasisVector, hl, mul_inv_cancel_left₀ hr0]
    have hy : star (s : EuclideanCliffordAlgebra n) * ιₙ y * s = ιₙ x := by
      rw [hydef, map_add, map_smul, map_smul, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, hs1, hs2, ← map_smul, ← map_smul, ← map_add, ← hxy]
    have hLy := linearSubstMap_spinMatrix_eq hy
    have hfix := linearSubstMap_spinMatrix_eq hs2
    have h := congrArg (fun P => cliffordPolynomialRealize n P y) (hK s hfix)
    simp only [cliffordPolynomialRealize_spinConj, hLy] at h
    rw [hzero y fun j hja hjb => by
      simp [hydef, standardBasisVector, Ne.symm hja, Ne.symm hjb]] at h
    have hss : star (s : EuclideanCliffordAlgebra n) * s = 1 := spinGroup.coe_star_mul_self s
    calc cliffordPolynomialRealize n F x
        = star (s : EuclideanCliffordAlgebra n) * ((s : EuclideanCliffordAlgebra n) *
            cliffordPolynomialRealize n F x * star (s : EuclideanCliffordAlgebra n)) * s := by
          rw [show star (s : EuclideanCliffordAlgebra n) * ((s : EuclideanCliffordAlgebra n) *
            cliffordPolynomialRealize n F x * star (s : EuclideanCliffordAlgebra n)) * s =
            (star (s : EuclideanCliffordAlgebra n) * s) * cliffordPolynomialRealize n F x *
              (star (s : EuclideanCliffordAlgebra n) * s) by noncomm_ring, hss, one_mul, mul_one]
      _ = 0 := by rw [h, mul_zero, zero_mul]


/-! ## The zonal harmonic with pole `e_a` -/

/-- The coefficients of the zonal harmonic: `z₀ = 1`,
`z_{j+1} = −z_j (k − 2j)(k − 2j − 1)/(2(j + 1)(2j + n − 1))`. -/
def axisZonalCoeff (n k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => -axisZonalCoeff n k j * (((k - 2 * j : ℕ) : ℝ) * ((k - 2 * j - 1 : ℕ) : ℝ)) /
      (2 * ((j : ℝ) + 1) * (2 * (j : ℝ) + n - 1))

/-- **The zonal harmonic with pole `e_a`**, `Z = ∑_j z_j x_a^{k−2j} (|x|² − x_a²)^j`, the solid
Gegenbauer polynomial `C_k^{(n−2)/2}(x_a/|x|) |x|^k` up to a constant. -/
def axisZonal (n k : ℕ) (a : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    C (axisZonalCoeff n k j) * X a ^ (k - 2 * j) * axialRadiusSq a ^ j

theorem axisZonalCoeff_eq_zero {n k j : ℕ} (hj : k < 2 * j) : axisZonalCoeff n k j = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [axisZonalCoeff]
    by_cases h : k < 2 * j
    · rw [ih h]; simp
    · rcases (by omega : k - 2 * j = 0 ∨ k - 2 * j - 1 = 0) with h' | h' <;> rw [h'] <;> simp

/-- **The zonal harmonic is harmonic**, `n ≥ 2`. -/
theorem scalarLaplacian_axisZonal (hn : 2 ≤ n) (k : ℕ) (a : Fin n) :
    scalarLaplacian (axisZonal n k a) = 0 := by
  have hterm : ∀ j ∈ Finset.range (k + 1), scalarLaplacian (C (axisZonalCoeff n k j) *
      X a ^ (k - 2 * j) * axialRadiusSq a ^ j) =
      C (axisZonalCoeff n k j * (((k - 2 * j : ℕ) : ℝ) * ((k - 2 * j - 1 : ℕ) : ℝ))) *
          X a ^ (k - 2 * j - 2) * axialRadiusSq a ^ j +
        C (axisZonalCoeff n k j * (2 * (j : ℝ) * (2 * (j : ℝ) + n - 3))) * X a ^ (k - 2 * j) *
          axialRadiusSq a ^ (j - 1) := fun j _ => by
    rw [show C (axisZonalCoeff n k j) * X a ^ (k - 2 * j) * axialRadiusSq a ^ j =
      axisZonalCoeff n k j • (X a ^ (k - 2 * j) * axialRadiusSq a ^ j) by
        rw [smul_eq_C_mul]; ring, map_smul, scalarLaplacian_X_pow_mul_axialRadiusSq_pow,
      smul_eq_C_mul]
    have hnat : (((k - 2 * j : ℕ) : MvPolynomial (Fin n) ℝ) *
        (((k - 2 * j : ℕ) : MvPolynomial (Fin n) ℝ) - 1)) =
        ((k - 2 * j : ℕ) : MvPolynomial (Fin n) ℝ) *
          ((k - 2 * j - 1 : ℕ) : MvPolynomial (Fin n) ℝ) := by
      rcases Nat.eq_zero_or_pos (k - 2 * j) with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub (by omega : 1 ≤ k - 2 * j)]; simp
    rw [hnat]
    simp only [map_mul, map_natCast, map_sub, map_add, map_ofNat]
    ring
  rw [axisZonal, map_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ,
    Finset.sum_range_succ' (fun j =>
      C (axisZonalCoeff n k j * (2 * (j : ℝ) * (2 * (j : ℝ) + n - 3))) *
        X a ^ (k - 2 * j) * axialRadiusSq a ^ (j - 1))]
  rw [show k - 2 * k = 0 by omega]
  simp only [CharP.cast_eq_zero, mul_zero, zero_mul, map_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [show k - 2 * (j + 1) = k - 2 * j - 2 by omega, show j + 1 - 1 = j by omega, ← add_mul,
    ← add_mul, ← map_add]
  have hrec : axisZonalCoeff n k j * (((k - 2 * j : ℕ) : ℝ) * ((k - 2 * j - 1 : ℕ) : ℝ)) +
      axisZonalCoeff n k (j + 1) * (2 * ((j + 1 : ℕ) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) + n - 3)) =
        0 := by
    simp only [axisZonalCoeff]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hd1 : 2 * (j : ℝ) + n - 1 ≠ 0 := by linarith
    have hd2 : (j : ℝ) + 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  rw [hrec, map_zero, zero_mul, zero_mul]

theorem isHomogeneous_axisZonal (k : ℕ) (a : Fin n) : (axisZonal n k a).IsHomogeneous k := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  by_cases h : k < 2 * j
  · rw [axisZonalCoeff_eq_zero h, map_zero, zero_mul, zero_mul]; exact isHomogeneous_zero _ _ _
  · have hW : (axialRadiusSq a : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 :=
      (ClassicalAnalysis.isHomogeneous_polyRadiusSq (𝕜 := ℝ) (n := n)).sub (isHomogeneous_X_pow a 2)
    have := ((isHomogeneous_C (Fin n) (axisZonalCoeff n k j)).mul
      ((isHomogeneous_X ℝ a).pow (k - 2 * j))).mul (hW.pow j)
    convert this using 1; omega

theorem axisZonal_mem (hn : 2 ≤ n) (k : ℕ) (a : Fin n) :
    axisZonal n k a ∈ scalarHarmonicSubmodule n k :=
  (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_axisZonal k a, scalarLaplacian_axisZonal hn k a⟩

theorem axisZonal_ne_zero (k : ℕ) (a : Fin n) : axisZonal n k a ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (standardBasisVector a)) h
  rw [axisZonal, map_sum, Finset.sum_eq_single 0, map_zero] at he
  · simp [axisZonalCoeff, axialRadiusSq, scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, standardBasisVector] at he
  · intro j _ hj
    have hW : MvPolynomial.eval (standardBasisVector a) (axialRadiusSq a) = 0 := by
      simp only [axialRadiusSq, scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, map_sub, map_sum, map_pow, eval_X]
      rw [Fintype.sum_eq_single a fun l hl => by simp [standardBasisVector, hl]]
      simp [standardBasisVector]
    simp [hW, zero_pow hj]
  · simp

/-- **The action on the zonal harmonic** of an `s ∈ Spin(n)` sending `x_a` to `ε x_a`,
`ε = ±1`: `Z ∘ A_s = ε^k Z`. -/
theorem scalarLinearSubst_spinMatrix_axisZonal (s : spinGroup (euclideanQuadraticForm n))
    {a : Fin n} {ε : ℝ} (hε : ε ^ 2 = 1)
    (hs : ∀ y : EuclideanPoint n, linearSubstMap (spinMatrix s) y a = ε * y a) (k : ℕ) :
    scalarLinearSubst (spinMatrix s) (axisZonal n k a) = C (ε ^ k) * axisZonal n k a := by
  classical
  have hrow : ∀ l, spinMatrix s a l = if l = a then ε else 0 := fun l => by
    have h := hs (standardBasisVector l)
    rw [linearSubstMap_apply, Fintype.sum_eq_single l fun m hm => by
      simp [standardBasisVector, hm]] at h
    by_cases hl : l = a
    · subst hl; simpa [standardBasisVector] using h
    · simpa [standardBasisVector, hl, Ne.symm hl] using h
  have hX : scalarLinearSubst (spinMatrix s) (X a) = C ε * X a := by
    rw [scalarLinearSubst_X, Fintype.sum_eq_single a fun l hl => by simp [hrow l, hl]]
    simp [hrow a]
  have hR : scalarLinearSubst (spinMatrix s) (scalarRadiusSq n) = scalarRadiusSq n :=
    scalarLinearSubst_scalarRadiusSq (spinOrthogonal s)
  have hW : scalarLinearSubst (spinMatrix s) (axialRadiusSq a) = axialRadiusSq a := by
    rw [axialRadiusSq, map_sub, hR, map_pow, hX, mul_pow, ← map_pow, hε, map_one, one_mul]
  rw [axisZonal, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, scalarLinearSubst_C, hX, hW, mul_pow, ← map_pow]
  by_cases h : k < 2 * j
  · rw [axisZonalCoeff_eq_zero h]; simp
  · have hpow : ε ^ (k - 2 * j) = ε ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * j + m := ⟨k - 2 * j, by omega⟩
      rw [show 2 * j + m - 2 * j = m by omega, pow_add, pow_mul, hε, one_pow, one_mul]
    rw [hpow]
    ring


/-! ## Irreducibility on polynomials and the exhaustion -/

/-- **`H_k` is irreducible under `Spin(n)` on polynomials**, `n ≥ 3`: a subspace of the real
harmonics of degree `k` invariant under `p ↦ p ∘ A_s` and containing a nonzero element contains all
of them; `eq_top_of_specialOrthogonal_invariant` transported through restriction to the sphere. -/
theorem mem_of_spin_invariant (hn : 3 ≤ n) {k : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hVk : V ≤ scalarHarmonicSubmodule n k)
    (hV : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ p ∈ V,
      scalarOrthogonalAction (spinOrthogonal s)⁻¹ p ∈ V)
    {p₀ : MvPolynomial (Fin n) ℝ} (hp₀ : p₀ ∈ V) (hp₀0 : p₀ ≠ 0)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) : p ∈ V := by
  have hn0 : 0 < n := by omega
  obtain ⟨e, he⟩ : ∃ e, e = scalarHarmonicLpEquiv hn0 k := ⟨_, rfl⟩
  set W : Submodule ℝ (sphericalHarmonicLp n k) :=
    (V.comap (scalarHarmonicSubmodule n k).subtype).map e.toLinearMap with hWdef
  have hmem : ∀ (q : scalarHarmonicSubmodule n k), e q ∈ W ↔ (q : MvPolynomial (Fin n) ℝ) ∈ V := by
    intro q
    constructor
    · rintro ⟨q', hq', hqq'⟩
      have : q' = q := e.injective hqq'
      rw [← this]
      exact hq'
    · intro hq
      exact ⟨q, hq, rfl⟩
  have hact : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) (q : scalarHarmonicSubmodule n k),
      sphericalHarmonicOrthogonal k A (e q) =
        e ⟨scalarOrthogonalAction A q, scalarOrthogonalAction_mem_scalarHarmonicSubmodule A q.2⟩ :=
    fun A q => by rw [he]; exact Subtype.ext (sphereOrthogonalLp_sphereRestrictLp A q)
  have hWinv : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ f ∈ W, sphericalHarmonicOrthogonal k A f ∈ W := by
    intro A hA f hf
    obtain ⟨q, hq, rfl⟩ := hf
    obtain ⟨s, hs⟩ := exists_spinOrthogonal_eq A⁻¹ (det_inv_orthogonal_eq_one hA)
    have hAs : A = (spinOrthogonal s)⁻¹ := by rw [hs, inv_inv]
    change sphericalHarmonicOrthogonal k A (e q) ∈ W
    rw [hact, hmem]
    rw [hAs]
    exact hV s q hq
  have hW0 : W ≠ ⊥ := by
    intro h
    have : e ⟨p₀, hVk hp₀⟩ ∈ W := (hmem _).2 hp₀
    rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
    exact hp₀0 (congrArg Subtype.val this)
  have htop := eq_top_of_specialOrthogonal_invariant hn W hWinv hW0
  have : e ⟨p, hp⟩ ∈ W := by rw [htop]; exact Submodule.mem_top
  exact (hmem ⟨p, hp⟩).1 this

/-- **The equivariant maps `H_k → M_k` are the `Ψ_{a + b e_N}`** [BDS10, §4], `n ≥ 3`: a real-linear
`T` from the real harmonics of degree `k` into the spherical monogenics of degree `k` with
`s T(p)(s̄ x s) s̄ = T(p ∘ A_s)` for every `s ∈ Spin(n)` is `p ↦ ((k + n − 2) − Γ) p · (a + b e_N)`
on `H_k` for some real `a`, `b`. -/
theorem exists_eq_scalarMonogenicPartMul_of_spin_equivariant (hn : 3 ≤ n) {k : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n)
    (hT : ∀ p ∈ scalarHarmonicSubmodule n k, T p ∈ homogeneousMonogenicSubmodule n k)
    (hTs : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ p ∈ scalarHarmonicSubmodule n k,
      spinConj s (T p) = T (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p)) :
    ∃ a b : ℝ, ∀ p ∈ scalarHarmonicSubmodule n k, T p = scalarMonogenicPartMul n k
      (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) p := by
  classical
  obtain ⟨α, β, hαβ⟩ := exists_coordinate_eq_of_spin_equivariant hn T
    (fun p hp => mem_homogeneousHarmonicSubmodule_of_mem_homogeneousMonogenic (hT p hp)) hTs
  refine ⟨α, β, fun p hp => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c,
      c = algebraMap ℝ (EuclideanCliffordAlgebra n) α + β • euclideanPseudoscalar n := ⟨_, rfl⟩
  rw [← hc] at hαβ ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = T - scalarMonogenicPartMul n k c := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  have hDM : ∀ q ∈ scalarHarmonicSubmodule n k, D q ∈ homogeneousMonogenicSubmodule n k :=
    fun q hq => by
      rw [hD, LinearMap.sub_apply]
      exact Submodule.sub_mem _ (hT q hq) (scalarMonogenicPartMul_mem hn0 c hq)
  have hDs : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ q ∈ scalarHarmonicSubmodule n k,
      spinConj s (D q) = D (scalarOrthogonalAction (spinOrthogonal s)⁻¹ q) := fun s q hq => by
    rw [hD, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hTs s q hq,
      spinConj_scalarMonogenicPartMul k s
        (hc ▸ commute_spinGroup_add_smul_euclideanPseudoscalar s α β)]
  have hDc : ∀ q ∈ scalarHarmonicSubmodule n k, cliffordPolynomialCoordinate n (D q) ∅ = 0 ∧
      cliffordPolynomialCoordinate n (D q) Finset.univ = 0 := fun q hq => by
    simp only [hD, LinearMap.sub_apply, map_sub, Pi.sub_apply, (hαβ q hq).1, (hαβ q hq).2,
      sub_self, and_self]
  -- the subspace on which `T = Ψ_c`
  set V : Submodule ℝ (MvPolynomial (Fin n) ℝ) := scalarHarmonicSubmodule n k ⊓ LinearMap.ker D
  have hVk : V ≤ scalarHarmonicSubmodule n k := inf_le_left
  have hVmem : ∀ q, q ∈ V ↔ q ∈ scalarHarmonicSubmodule n k ∧ D q = 0 := fun q => by
    rw [Submodule.mem_inf, LinearMap.mem_ker]
  have hV : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ q ∈ V,
      scalarOrthogonalAction (spinOrthogonal s)⁻¹ q ∈ V := by
    intro s q hqV
    obtain ⟨hq, hq0⟩ := (hVmem q).1 hqV
    refine (hVmem _).2 ⟨scalarOrthogonalAction_mem_scalarHarmonicSubmodule _ hq, ?_⟩
    rw [← hDs s q hq, hq0, map_zero]
  -- the zonal harmonic lies in `V`
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b = ⟨1, by omega⟩ := ⟨_, rfl⟩
  have hab : a ≠ b := by rw [ha, hb]; exact fun h => by simp [Fin.ext_iff] at h
  have hZ := axisZonal_mem (by omega) k a
  have hact : ∀ s : spinGroup (euclideanQuadraticForm n),
      scalarOrthogonalAction (spinOrthogonal s)⁻¹ (axisZonal n k a) =
        scalarLinearSubst (spinMatrix s) (axisZonal n k a) := fun s => by
    rw [scalarOrthogonalAction_apply, inv_inv, orthogonalMatrix_spinOrthogonal]
  have hZV : axisZonal n k a ∈ V := by
    refine (hVmem _).2 ⟨hZ, ?_⟩
    refine eq_zero_of_spinConj_stabilizer hn hab (hDM _ hZ) (fun s hs => ?_) ?_ (hDc _ hZ).1
      (hDc _ hZ).2
    · -- the stabilizer fixes `Z`
      have hcol : ∀ i, spinMatrix s i a = if i = a then 1 else 0 := fun i => by
        have := congrFun hs i
        rw [linearSubstMap_apply, Fintype.sum_eq_single a fun l hl => by
          simp [standardBasisVector, hl]] at this
        simpa [standardBasisVector, Pi.single_apply, eq_comm] using this
      have hrow : ∀ y : EuclideanPoint n, linearSubstMap (spinMatrix s) y a = 1 * y a := fun y => by
        have hrw : ∀ l, spinMatrix s a l = if l = a then 1 else 0 := fun l => by
          have h := sum_mul_of_of_mem_orthogonalGroup (of_spinMatrix_mem_orthogonalGroup s) a l
          rw [Fintype.sum_eq_single a fun i hi => by simp [hcol i, hi]] at h
          simpa [hcol a, eq_comm] using h
        rw [linearSubstMap_apply, Fintype.sum_eq_single a fun l hl => by simp [hrw l, hl]]
        simp [hrw a]
      rw [hDs s _ hZ, hact, scalarLinearSubst_spinMatrix_axisZonal s (by norm_num) hrow, one_pow,
        map_one, one_mul]
    · -- the parity under the rotation by `π`
      have hrow : ∀ y : EuclideanPoint n,
          linearSubstMap (spinMatrix (spinRotor hab Real.pi)) y a = -1 * y a := fun y => by
        rw [linearSubstMap_spinMatrix_spinRotor]
        simp [planeRotation, standardBasisVector, hab]
        ring
      rw [hDs _ _ hZ, hact, scalarLinearSubst_spinMatrix_axisZonal _ (by norm_num) hrow,
        ← smul_eq_C_mul, map_smul]
  have hpV := mem_of_spin_invariant hn V hVk hV hZV (axisZonal_ne_zero k a) hp
  have h0 := ((hVmem p).1 hpV).2
  rw [hD, LinearMap.sub_apply, sub_eq_zero] at h0
  exact h0


/-- **The commutant of the action on `M_k`** [BDS10, §4], `n ≥ 3`: a real-linear `C` mapping `M_k`
into itself and commuting there with every `L(s) f(x) = s f(s̄ x s)`, `s ∈ Spin(n)`, and with right
multiplication is left multiplication by some `a + b e_N`. -/
theorem exists_eq_smul_of_commute_spinActionLinear (hn : 3 ≤ n) {k : ℕ}
    (C : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n)
    (hCM : ∀ f ∈ homogeneousMonogenicSubmodule n k, C f ∈ homogeneousMonogenicSubmodule n k)
    (hCL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ homogeneousMonogenicSubmodule n k,
      C (spinActionLinear s f) = spinActionLinear s (C f))
    (hCR : ∀ (a : EuclideanCliffordAlgebra n), ∀ f ∈ homogeneousMonogenicSubmodule n k,
      C (polynomialRightMul a f) = polynomialRightMul a (C f)) :
    ∃ a b : ℝ, ∀ f ∈ homogeneousMonogenicSubmodule n k,
      C f = (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) • f := by
  have hn0 : 0 < n := by omega
  have hmem : ∀ p ∈ scalarHarmonicSubmodule n k,
      scalarMonogenicPart n k p ∈ homogeneousMonogenicSubmodule n k := fun p hp => by
    simpa only [scalarMonogenicPartMul_apply, polynomialRightMul_one] using
      scalarMonogenicPartMul_mem hn0 1 hp
  obtain ⟨a, b, hab⟩ := exists_eq_scalarMonogenicPartMul_of_spin_equivariant hn
    (C ∘ₗ scalarMonogenicPart n k) (fun p hp => hCM _ (hmem p hp))
    (fun s p hp => by
      have h1 := spinConj_scalarMonogenicPartMul k s (Commute.one_right _) p
      rw [scalarMonogenicPartMul_apply, scalarMonogenicPartMul_apply, polynomialRightMul_one,
        polynomialRightMul_one] at h1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, spinConj_apply, ← hCL s _ (hmem p hp),
        ← hCR _ _ (spinActionLinear_mem_homogeneousMonogenicSubmodule s (hmem p hp)),
        ← spinConj_apply, h1])
  refine ⟨a, b, fun f hf => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c,
      c = algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n := ⟨_, rfl⟩
  rw [← hc] at hab ⊢
  have hlr : ∀ p, c • scalarMonogenicPart n k p = scalarMonogenicPartMul n k c p := fun p => by
    rw [hc, scalarMonogenicPartMul_apply, polynomialRightMul_add_smul_euclideanPseudoscalar,
      add_smul, smul_assoc, algebraMap_smul, euclideanPseudoscalar_smul_scalarMonogenicPart]
  refine eq_of_eq_on_scalarMonogenicPart hn C (DistribSMul.toLinearMap ℝ _ c) hCR
    (fun d g _ => by
      rw [DistribSMul.toLinearMap_apply, DistribSMul.toLinearMap_apply, hc]
      exact (add_smul_euclideanPseudoscalar_commute a b 1 d g).2.symm) (fun p hp => ?_) hf
  rw [DistribSMul.toLinearMap_apply, hlr, ← hab p hp, LinearMap.comp_apply]

end CliffordAnalysis
