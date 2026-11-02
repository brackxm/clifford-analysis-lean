/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.HarmonicOrthonormal
public import CliffordAnalysis.CK.RieszSystem
public import CliffordAnalysis.Spherical.Harmonics

/-!
# Orthonormal bases of solid harmonics and of vector- and paravector-valued monogenics

[Del07, Remark 7, pp. 1059–1060] in `ℝⁿ` with `Cl_{0,n}`, `n = m + 1`, the source's
`e₀, e₁, …, e_m` being the generators of index `0, 1, …, m`. Its data are an orthonormal basis
`S⁽ʲ⁾`, `j = 1, …, N(m + 1; k + 1)`, of the real spherical harmonics of degree `k + 1` and the
solid harmonics `H⁽ʲ⁾ = r^{k+1} S⁽ʲ⁾`. Here they are real harmonics `sⱼ` homogeneous of degree
`k + 1` (so `sⱼ = r^{k+1} (sⱼ restricted to the sphere)`), orthonormal in `L²(S^{n−1})`, indexed by
a type of cardinality `N(n; k + 1) = dim` of the spherical harmonics of degree `k + 1`; the
restrictions are then an orthonormal basis of the spherical harmonics, and every such basis is
of this form, by `sphericalHarmonicEquiv`.
`Ball/HarmonicOrthonormal.lean` proves the orthonormality in (i)–(ii) with the corrected factors;
this file adds the basis property and (iii).

* **(i)** `ballHarmonicBasis`: `√(n + 2d) sⱼ` is a basis of `H(ℝⁿ; d)`, `d = k + 1`, orthonormal
  for the real part of `(·, ·)_B` (`cliffordScalarCoord_gegenbauerInner_ballHarmonicBasis`).
  Orthonormal families are independent (`linearIndependent_of_sphereScalarInner_orthonormal`)
  and the count is the dimension (`sphereOrthonormalHarmonicBasis`).
* **(ii)** `ballVectorMonogenicBasis`: `D sⱼ/√(k + 1)` is a basis of `M⁺(ℝⁿ; ℝ^{0,n}; k)`
  (`vectorMonogenicSubmodule`: the `∑ᵢ eᵢ Fᵢ`, `Fᵢ` real and homogeneous of degree `k`, with
  `D(∑ᵢ eᵢ Fᵢ) = 0`), orthonormal likewise
  (`cliffordScalarCoord_gegenbauerInner_ballVectorMonogenicBasis`). The basis property is
  transported along **`D : H(ℝⁿ; k + 1) ≅ M⁺(ℝⁿ; ℝ^{0,n}; k)`** [Del07, p. 1050]
  (`scalarHarmonicEquivVectorMonogenic`), the `ℝⁿ` counterpart of `CK/RieszSystem.lean`'s
  `solidHarmonicEquivParavectorMonogenic` and proved the same way: a monogenic vector field is
  divergence- and curl-free (its `e_∅` and `e_{{a,b}}` coordinates), so it is the gradient of its
  potential `(k + 1)⁻¹ ∑ᵢ xᵢ Fᵢ` [Del07, (2.2), p. 1051], which is harmonic; and `D h = 0` kills
  the gradient of `h`, so `h = 0` by Euler's identity.
* **(iii)** `ballParavectorMonogenicBasis`: on `ℝ^{m+1}`, `P*ⱼ = (D sⱼ/√(k + 1)) ē₀` is a basis
  of `M⁺(ℝ^{m+1}; ℝ ⊕ ē₀ℝ^{0,m}; k)`, orthonormal likewise
  (`cliffordScalarCoord_gegenbauerInner_ballParavectorMonogenicBasis`). The space
  (`euclideanParavectorMonogenicSubmodule`) is read literally in `Cl_{0,m+1}`: the
  `f₀ + ē₀ ∑ⱼ eⱼ fⱼ` (`cliffordParavectorField`), `ē₀ = −e₀` the conjugate of `e₀`, `fᵥ` real
  and homogeneous of degree `k`, annihilated by `D = ∑ᵢ eᵢ ∂ᵢ` (the source's `∂ₓ`, equivalently
  its `Dₓ = ē₀ ∂ₓ`). No translation to the CK model is involved: `P ↦ P ē₀` is a linear
  isomorphism from the vector-valued onto the paravector-valued monogenics, with inverse
  `P ↦ P e₀` (`vectorEquivParavectorMonogenic`), and `[(P a, Q a)_B]₀ = [(P, Q)_B]₀` whenever
  `a ā = 1` (`cliffordScalarCoord_gegenbauerInner_polynomialMulRight`), the source's
  `Re(v̄ w) = Re(e₀ v̄ w ē₀)`.

The dimensions follow: `dim M⁺(ℝⁿ; ℝ^{0,n}; k) = dim M⁺(ℝ^{m+1}; ℝ ⊕ ē₀ℝ^{0,m}; k) =
N(n; k + 1)` (`finrank_vectorMonogenicSubmodule`,
`finrank_euclideanParavectorMonogenicSubmodule`).

The normalizing factors are the corrected ones of `Ball/HarmonicOrthonormal.lean`: the source
prints `√(2k + m + 1)` in (i) and `√((2k + m + 1)/(k + 1))` in (ii), whence in its `P⁽ʲ⁾_k` and
(iii); the printed ones are refuted there. The source takes (i)–(ii) from its reference [15];
the proofs here are independent of it. "Orthonormal basis" is read as a `Module.Basis` of the
real vector space together with orthonormality for the real part `[·]₀` of the ball pairing
`(f, g)_B = ∫_B f̄ g` (`gegenbauerInner 0`); no inner-product-space structure is built.
-/

@[expose] public section

noncomputable section

open MvPolynomial MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Vector-valued polynomials -/

/-- The vector-valued polynomial `∑ᵢ eᵢ Fᵢ` with real components `F`. -/
def cliffordVectorField (F : Fin n → MvPolynomial (Fin n) ℝ) : CliffordPolynomial n :=
  ∑ i, CliffordPolynomial.tmul (euclideanCliffordGenerator i) (F i)

/-- `D (∑ⱼ eⱼ Fⱼ) = ∑ᵢⱼ eᵢ eⱼ ∂ᵢ Fⱼ`. -/
theorem polynomialDirac_cliffordVectorField (F : Fin n → MvPolynomial (Fin n) ℝ) :
    polynomialDirac (cliffordVectorField F) =
      ∑ i, ∑ j, CliffordPolynomial.tmul
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j) (pderiv i (F j)) := by
  rw [polynomialDirac_eq_sum_generator]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordVectorField, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polynomialPartialDerivative_tmul, CliffordPolynomial.tmul, TensorProduct.smul_tmul',
    smul_eq_mul]

/-- `D (1 ⊗ h) = ∑ᵢ eᵢ ∂ᵢ h`. -/
theorem polynomialDirac_ofMvPolynomial_eq_cliffordVectorField (h : MvPolynomial (Fin n) ℝ) :
    polynomialDirac (CliffordPolynomial.ofMvPolynomial h) =
      cliffordVectorField fun i => pderiv i h :=
  polynomialDirac_ofMvPolynomial h

theorem cliffordCoordinate_singleton_cliffordVectorField (F : Fin n → MvPolynomial (Fin n) ℝ)
    (k : Fin n) : cliffordCoordinate n {k} (cliffordVectorField F) = F k := by
  simp [cliffordVectorField, cliffordCoordinate_tmul, euclideanCliffordBasis_repr_generator,
    Finsupp.single_apply]

theorem cliffordCoordinate_empty_polynomialDirac_cliffordVectorField
    (F : Fin n → MvPolynomial (Fin n) ℝ) :
    cliffordCoordinate n ∅ (polynomialDirac (cliffordVectorField F)) = -∑ i, pderiv i (F i) := by
  simp only [polynomialDirac_cliffordVectorField, map_sum, cliffordCoordinate_tmul,
    euclideanCliffordBasis_repr_generator_mul_empty, ite_smul, neg_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]

theorem cliffordCoordinate_pair_polynomialDirac_cliffordVectorField
    (F : Fin n → MvPolynomial (Fin n) ℝ) {a b : Fin n} (hab : a < b) :
    cliffordCoordinate n {a, b} (polynomialDirac (cliffordVectorField F)) =
      pderiv a (F b) - pderiv b (F a) := by
  simp only [polynomialDirac_cliffordVectorField, map_sum, cliffordCoordinate_tmul,
    euclideanCliffordBasis_repr_generator_mul_pair _ _ hab, sub_smul, Finset.sum_sub_distrib,
    ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A monogenic vector field is divergence-free and curl-free (the Riesz system [Del07, (1.3),
p. 1049] in the `ℝⁿ` model). -/
theorem div_curl_of_polynomialDirac_cliffordVectorField_eq_zero
    {F : Fin n → MvPolynomial (Fin n) ℝ} (hD : polynomialDirac (cliffordVectorField F) = 0) :
    ∑ i, pderiv i (F i) = 0 ∧ ∀ i j, pderiv i (F j) = pderiv j (F i) := by
  have h0 := cliffordCoordinate_empty_polynomialDirac_cliffordVectorField F
  have h2 := fun a b (hab : a < b) =>
    cliffordCoordinate_pair_polynomialDirac_cliffordVectorField F hab
  simp only [hD, map_zero] at h0 h2
  refine ⟨neg_eq_zero.mp h0.symm, fun i j => ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact sub_eq_zero.mp (h2 i j h).symm
  · rfl
  · exact (sub_eq_zero.mp (h2 j i h).symm).symm

/-- **The Riesz system** [Del07, (1.3), p. 1049], in the `ℝⁿ` model: a polynomial vector field
`∑ᵢ eᵢ Fᵢ` is monogenic iff it is divergence-free and curl-free. -/
theorem polynomialDirac_cliffordVectorField_eq_zero_iff (F : Fin n → MvPolynomial (Fin n) ℝ) :
    polynomialDirac (cliffordVectorField F) = 0 ↔
      ∑ i, pderiv i (F i) = 0 ∧ ∀ i j, pderiv i (F j) = pderiv j (F i) := by
  refine ⟨div_curl_of_polynomialDirac_cliffordVectorField_eq_zero, fun ⟨hdiv, hcurl⟩ => ?_⟩
  set S := polynomialDirac (cliffordVectorField F) with hS
  have hswap : S = ∑ i, ∑ j, CliffordPolynomial.tmul
      (euclideanCliffordGenerator j * euclideanCliffordGenerator i) (pderiv i (F j)) := by
    rw [hS, polynomialDirac_cliffordVectorField, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hcurl]
  have h2 : S + S = 0 := by
    nth_rewrite 1 [hS, polynomialDirac_cliffordVectorField]
    rw [hswap, ← Finset.sum_add_distrib]
    have hi : ∀ i, ∑ j, CliffordPolynomial.tmul
          (euclideanCliffordGenerator i * euclideanCliffordGenerator j) (pderiv i (F j)) +
        ∑ j, CliffordPolynomial.tmul
          (euclideanCliffordGenerator j * euclideanCliffordGenerator i) (pderiv i (F j)) =
        CliffordPolynomial.tmul (-2) (pderiv i (F i)) := by
      intro i
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
      · simp only [CliffordPolynomial.tmul]
        rw [← TensorProduct.add_tmul, euclideanCliffordGenerator_anticommutator]
        simp
      · intro j _ hj
        simp only [CliffordPolynomial.tmul]
        rw [← TensorProduct.add_tmul, euclideanCliffordGenerator_anticommutator]
        simp [Ne.symm hj]
      · intro h
        exact absurd (Finset.mem_univ i) h
    simp only [hi, CliffordPolynomial.tmul]
    rw [← TensorProduct.tmul_sum, hdiv, TensorProduct.tmul_zero]
  have : (2 : ℝ) • S = 0 := by rw [two_smul, h2]
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- The potential `(k + 1)⁻¹ ∑ᵢ xᵢ Fᵢ` of a field `F` homogeneous of degree `k`
[Del07, (2.2), p. 1051], in the `ℝⁿ` model. -/
def vectorFieldPotential (k : ℕ) (F : Fin n → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ((k : ℝ) + 1)⁻¹ • ∑ i, X i * F i

theorem pderiv_vectorFieldPotential {k : ℕ} {F : Fin n → MvPolynomial (Fin n) ℝ}
    (hcurl : ∀ i j, pderiv i (F j) = pderiv j (F i)) (hk : ∀ i, (F i).IsHomogeneous k)
    (w : Fin n) : pderiv w (vectorFieldPotential k F) = F w := by
  have hE := (hk w).sum_X_mul_pderiv
  have hsum : ∑ v, pderiv w (X v * F v) = F w + ∑ v, X v * pderiv v (F w) := by
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl fun v _ => by rw [hcurl w v]
  have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [vectorFieldPotential, Derivation.map_smul, map_sum, hsum, hE,
    ← Nat.cast_smul_eq_nsmul ℝ, show F w + (k : ℝ) • F w = ((k : ℝ) + 1) • F w by
      rw [add_smul, one_smul, add_comm], inv_smul_smul₀ hpos]

theorem isHomogeneous_vectorFieldPotential {k : ℕ} {F : Fin n → MvPolynomial (Fin n) ℝ}
    (hk : ∀ i, (F i).IsHomogeneous k) : (vectorFieldPotential k F).IsHomogeneous (k + 1) := by
  have hsum : (∑ v, X v * F v).IsHomogeneous (k + 1) :=
    IsHomogeneous.sum _ _ _ fun v _ => by simpa [add_comm] using (isHomogeneous_X ℝ v).mul (hk v)
  exact (mem_homogeneousSubmodule _ _).mp
    (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr hsum))

/-- **[Del07, Lemma 2.1] in the `ℝⁿ` model, uniqueness**: a real polynomial homogeneous of degree
`k + 1` with `D h = 0` is zero. -/
theorem eq_zero_of_polynomialDirac_ofMvPolynomial_eq_zero {k : ℕ} {h : MvPolynomial (Fin n) ℝ}
    (hh : h.IsHomogeneous (k + 1))
    (hD : polynomialDirac (CliffordPolynomial.ofMvPolynomial h) = 0) : h = 0 := by
  rw [polynomialDirac_ofMvPolynomial_eq_cliffordVectorField] at hD
  have hgrad : ∀ v, pderiv v h = 0 := fun v => by
    simpa [cliffordCoordinate_singleton_cliffordVectorField] using
      congrArg (cliffordCoordinate n {v}) hD
  have hE := hh.sum_X_mul_pderiv
  simp only [hgrad, mul_zero, Finset.sum_const_zero] at hE
  exact (smul_eq_zero.mp hE.symm).resolve_left (Nat.succ_ne_zero k)

/-- **[Del07, (2.2), p. 1051] in the `ℝⁿ` model**: for a vector-valued monogenic polynomial
`∑ᵢ eᵢ Fᵢ`, homogeneous of degree `k`, the potential `h = (k + 1)⁻¹ ∑ᵢ xᵢ Fᵢ` is a real solid
harmonic of degree `k + 1` with `D h = ∑ᵢ eᵢ Fᵢ`. -/
theorem vectorFieldPotential_mem_and_polynomialDirac {k : ℕ}
    {F : Fin n → MvPolynomial (Fin n) ℝ} (hk : ∀ i, (F i).IsHomogeneous k)
    (hD : polynomialDirac (cliffordVectorField F) = 0) :
    vectorFieldPotential k F ∈ scalarHarmonicSubmodule n (k + 1) ∧
      polynomialDirac (CliffordPolynomial.ofMvPolynomial (vectorFieldPotential k F)) =
        cliffordVectorField F := by
  obtain ⟨hdiv, hcurl⟩ := div_curl_of_polynomialDirac_cliffordVectorField_eq_zero hD
  have hG := pderiv_vectorFieldPotential hcurl hk
  refine ⟨(mem_scalarHarmonicSubmodule _).mpr
    ⟨isHomogeneous_vectorFieldPotential hk, ?_⟩, ?_⟩
  · change scalarLaplacian _ = 0
    simp only [scalarLaplacian_apply, hG, hdiv]
  · rw [polynomialDirac_ofMvPolynomial_eq_cliffordVectorField]
    simp only [hG]

/-- **[Del07, Lemma 2.1] in the `ℝⁿ` model, existence**: a vector-valued monogenic polynomial
`∑ᵢ eᵢ Fᵢ`, homogeneous of degree `k`, is `D h` for the real harmonic
`h = (k + 1)⁻¹ ∑ᵢ xᵢ Fᵢ`, homogeneous of degree `k + 1` [Del07, (2.2), p. 1051]. -/
theorem exists_polynomialDirac_ofMvPolynomial_eq_cliffordVectorField {k : ℕ}
    {F : Fin n → MvPolynomial (Fin n) ℝ} (hk : ∀ i, (F i).IsHomogeneous k)
    (hD : polynomialDirac (cliffordVectorField F) = 0) :
    ∃ h ∈ scalarHarmonicSubmodule n (k + 1),
      polynomialDirac (CliffordPolynomial.ofMvPolynomial h) = cliffordVectorField F :=
  ⟨_, vectorFieldPotential_mem_and_polynomialDirac hk hD⟩

/-- `F ↦ ∑ᵢ eᵢ Fᵢ`, bundled as a real-linear map. -/
def cliffordVectorLinearMap (n : ℕ) :
    (Fin n → MvPolynomial (Fin n) ℝ) →ₗ[ℝ] CliffordPolynomial n where
  toFun := cliffordVectorField
  map_add' F G := by
    simp only [cliffordVectorField, Pi.add_apply, CliffordPolynomial.tmul, TensorProduct.tmul_add,
      Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [cliffordVectorField, Pi.smul_apply, CliffordPolynomial.tmul,
      TensorProduct.tmul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The vector-valued homogeneous monogenic polynomials of degree `k` in `ℝⁿ`,
`M⁺(ℝ^{m+1}; ℝ^{0,m+1}; k)` of [Del07, p. 1050] with `n = m + 1`: the `∑ᵢ eᵢ Fᵢ` with every
`Fᵢ` homogeneous of degree `k` and `D (∑ᵢ eᵢ Fᵢ) = 0`. -/
def vectorMonogenicSubmodule (n k : ℕ) : Submodule ℝ (CliffordPolynomial n) :=
  (Submodule.pi Set.univ fun _ => homogeneousSubmodule (Fin n) ℝ k).map
      (cliffordVectorLinearMap n) ⊓
    LinearMap.ker polynomialDiracLinearMap

theorem mem_vectorMonogenicSubmodule {k : ℕ} {P : CliffordPolynomial n} :
    P ∈ vectorMonogenicSubmodule n k ↔
      (∃ F : Fin n → MvPolynomial (Fin n) ℝ,
        (∀ i, (F i).IsHomogeneous k) ∧ cliffordVectorField F = P) ∧ polynomialDirac P = 0 := by
  simp [vectorMonogenicSubmodule, Submodule.mem_pi, cliffordVectorLinearMap,
    polynomialDiracLinearMap_apply]

/-- `h ↦ D h` on real polynomials, as a real-linear map. -/
def scalarDiracLinearMap (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
  polynomialDiracLinearMap ∘ₗ ofMvPolynomialLinearMap n

theorem scalarDiracLinearMap_apply (h : MvPolynomial (Fin n) ℝ) :
    scalarDiracLinearMap n h = polynomialDirac (CliffordPolynomial.ofMvPolynomial h) := by
  simp [scalarDiracLinearMap, polynomialDiracLinearMap_apply]

theorem scalarDiracLinearMap_mem {k : ℕ} {h : MvPolynomial (Fin n) ℝ}
    (hh : h ∈ scalarHarmonicSubmodule n (k + 1)) :
    scalarDiracLinearMap n h ∈ vectorMonogenicSubmodule n k := by
  obtain ⟨hhom, hΔ⟩ := (mem_scalarHarmonicSubmodule h).mp hh
  rw [scalarDiracLinearMap_apply, mem_vectorMonogenicSubmodule]
  refine ⟨⟨fun i => pderiv i h, fun i => by simpa using hhom.pderiv (i := i),
    (polynomialDirac_ofMvPolynomial_eq_cliffordVectorField h).symm⟩, ?_⟩
  rw [polynomialDirac_sq, polynomialLaplacian_ofMvPolynomial, show scalarLaplacian h = 0 from hΔ]
  simp [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul]

theorem bijective_scalarDiracLinearMap_restrict (k : ℕ) :
    Function.Bijective ((scalarDiracLinearMap n).restrict fun _ hh =>
      scalarDiracLinearMap_mem (k := k) hh) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · rintro ⟨h, hh⟩ h0
    have h0' := congrArg Subtype.val h0
    simp only [LinearMap.restrict_apply, scalarDiracLinearMap_apply,
      Submodule.coe_zero] at h0'
    exact Subtype.ext (eq_zero_of_polynomialDirac_ofMvPolynomial_eq_zero
      ((mem_scalarHarmonicSubmodule h).mp hh).1 h0')
  · rintro ⟨P, hP⟩
    obtain ⟨⟨F, hF, rfl⟩, hD⟩ := mem_vectorMonogenicSubmodule.mp hP
    obtain ⟨h, hh, hDh⟩ := exists_polynomialDirac_ofMvPolynomial_eq_cliffordVectorField hF hD
    exact ⟨⟨h, hh⟩, Subtype.ext (by simpa [scalarDiracLinearMap_apply] using hDh)⟩

/-- **[Del07, p. 1050 and Lemma 2.1] in the `ℝⁿ` model: `D` is a linear isomorphism from the
real solid harmonics of degree `k + 1` onto the vector-valued homogeneous monogenic polynomials
of degree `k`.** -/
def scalarHarmonicEquivVectorMonogenic (n k : ℕ) :
    scalarHarmonicSubmodule n (k + 1) ≃ₗ[ℝ] vectorMonogenicSubmodule n k :=
  LinearEquiv.ofBijective _ (bijective_scalarDiracLinearMap_restrict k)

theorem scalarHarmonicEquivVectorMonogenic_apply (k : ℕ) (h : scalarHarmonicSubmodule n (k + 1)) :
    (scalarHarmonicEquivVectorMonogenic n k h : CliffordPolynomial n) =
      polynomialDirac (CliffordPolynomial.ofMvPolynomial h) := by
  rw [scalarHarmonicEquivVectorMonogenic, LinearEquiv.ofBijective_apply,
    LinearMap.restrict_apply]
  exact scalarDiracLinearMap_apply _

/-- **[Del07, Lemma 2.1], p. 1052, in the `ℝⁿ` model**: every vector-valued homogeneous monogenic
polynomial `P` of degree `k` is `D h` for a unique real solid harmonic `h` of degree `k + 1`. -/
theorem existsUnique_polynomialDirac_ofMvPolynomial_eq {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ vectorMonogenicSubmodule n k) :
    ∃! h, h ∈ scalarHarmonicSubmodule n (k + 1) ∧
      polynomialDirac (CliffordPolynomial.ofMvPolynomial h) = P := by
  refine ⟨((scalarHarmonicEquivVectorMonogenic n k).symm ⟨P, hP⟩ : MvPolynomial (Fin n) ℝ),
    ⟨Submodule.coe_mem _, ?_⟩, ?_⟩
  · rw [← scalarHarmonicEquivVectorMonogenic_apply, LinearEquiv.apply_symm_apply]
  · rintro h ⟨hh, hD⟩
    refine congrArg Subtype.val ((scalarHarmonicEquivVectorMonogenic n k).injective
      (a₁ := ⟨h, hh⟩) (Subtype.ext ?_))
    rw [LinearEquiv.apply_symm_apply, scalarHarmonicEquivVectorMonogenic_apply]
    exact hD

/-! ### Right multiplication by a constant -/

/-- Right multiplication `P ↦ P a` of a Clifford-valued polynomial by a constant `a`. -/
def polynomialMulRight (a : EuclideanCliffordAlgebra n) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  LinearMap.rTensor _ (LinearMap.mulRight ℝ a)

theorem polynomialMulRight_tmul (a b : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialMulRight a (CliffordPolynomial.tmul b p) = CliffordPolynomial.tmul (b * a) p :=
  rfl

theorem polynomialMulRight_mul (a b : EuclideanCliffordAlgebra n) (P : CliffordPolynomial n) :
    polynomialMulRight b (polynomialMulRight a P) = polynomialMulRight (a * b) P := by
  induction P using TensorProduct.inductionOn with
  | tmul c p => exact congrArg (fun c => CliffordPolynomial.tmul c p) (mul_assoc c a b)
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem polynomialMulRight_one (P : CliffordPolynomial n) : polynomialMulRight 1 P = P := by
  induction P using TensorProduct.inductionOn with
  | tmul c p => exact congrArg (fun c => CliffordPolynomial.tmul c p) (mul_one c)
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- `D (P a) = (D P) a`: the Dirac operator acts from the left. -/
theorem polynomialDirac_polynomialMulRight (a : EuclideanCliffordAlgebra n)
    (P : CliffordPolynomial n) :
    polynomialDirac (polynomialMulRight a P) = polynomialMulRight a (polynomialDirac P) := by
  induction P using TensorProduct.inductionOn with
  | tmul c p =>
    change polynomialDirac (CliffordPolynomial.tmul (c * a) p) =
      polynomialMulRight a (polynomialDirac (CliffordPolynomial.tmul c p))
    simp only [polynomialDirac_eq_sum_generator, map_sum, polynomialPartialDerivative_tmul,
      CliffordPolynomial.tmul, TensorProduct.smul_tmul', smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← CliffordPolynomial.tmul, polynomialMulRight_tmul, mul_assoc]
  | add P Q hP hQ =>
    have hadd : ∀ X Y : CliffordPolynomial n,
        polynomialDirac (X + Y) = polynomialDirac X + polynomialDirac Y := fun X Y => by
      simpa [polynomialDiracLinearMap_apply] using map_add polynomialDiracLinearMap X Y
    rw [map_add, hadd, hP, hQ, hadd, map_add]

theorem cliffordPolynomialRealize_polynomialMulRight (a : EuclideanCliffordAlgebra n)
    (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialMulRight a P) x =
      cliffordPolynomialRealize n P x * a := by
  induction P using TensorProduct.inductionOn with
  | tmul c p =>
    change cliffordPolynomialRealize n (CliffordPolynomial.tmul (c * a) p) x =
      cliffordPolynomialRealize n (CliffordPolynomial.tmul c p) x * a
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, smul_mul_assoc]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ, add_mul]

/-- A real-linear map of the Clifford algebra commutes with the coordinatewise integral of an
integrable function. -/
theorem linearMap_cliffordIntegral (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : Integrable fun x => euclideanCliffordCoordinateEquiv n (F x)) :
    L (cliffordIntegral F) = cliffordIntegral fun x => L (F x) := by
  set L' : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ L ∘ₗ
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)
  have hL : ∀ a, L' (euclideanCliffordCoordinateEquiv n a) =
      euclideanCliffordCoordinateEquiv n (L a) := fun a => by
    simp [L']
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [cliffordIntegral, LinearEquiv.apply_symm_apply, ← hL]
  rw [L'.integral_comp_comm hF]

/-- **The ball pairing under right multiplication**: `(P a, Q a)_B = ā (P, Q)_B a`. -/
theorem gegenbauerInner_polynomialMulRight (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (a : EuclideanCliffordAlgebra n) (P Q : CliffordPolynomial n) :
    gegenbauerInner α (polynomialMulRight a P) (polynomialMulRight a Q) =
      cliffordConj a * gegenbauerInner α P Q * a := by
  have h := linearMap_cliffordIntegral
    (LinearMap.mulRight ℝ a ∘ₗ LinearMap.mulLeft ℝ (cliffordConj a))
    (integrable_ballTerm hn hα P Q)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h
  rw [gegenbauerInner, ballInner, gegenbauerInner, ballInner, h]
  congr 1
  funext x
  rw [cliffordPolynomialRealize_polynomialMulRight, cliffordPolynomialRealize_polynomialMulRight,
    cliffordConj_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, mul_assoc]

/-- **The real part of the ball pairing is invariant under right multiplication by a unit
vector**: `[(P a, Q a)_B]₀ = [(P, Q)_B]₀` when `a ā = 1` ([Del07, Remark 7, p. 1060]:
`Re(v̄ w) = Re(e₀ v̄ w ē₀)`). -/
theorem cliffordScalarCoord_gegenbauerInner_polynomialMulRight (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) {a : EuclideanCliffordAlgebra n} (ha : a * cliffordConj a = 1)
    (P Q : CliffordPolynomial n) :
    cliffordScalarCoord n
        (gegenbauerInner α (polynomialMulRight a P) (polynomialMulRight a Q)) =
      cliffordScalarCoord n (gegenbauerInner α P Q) := by
  rw [gegenbauerInner_polynomialMulRight hn hα, mul_assoc, cliffordScalarCoord_mul_comm,
    mul_assoc, ha, mul_one]

/-! ### Paravector-valued polynomials in `ℝ^{m+1}` -/

section Paravector

variable {m : ℕ}

theorem euclideanCliffordGenerator_zero_mul_cliffordConj :
    euclideanCliffordGenerator (0 : Fin (m + 1)) * cliffordConj (euclideanCliffordGenerator 0) =
      1 := by
  rw [cliffordConj_generator, mul_neg, euclideanCliffordGenerator_sq, neg_neg]

theorem cliffordConj_mul_euclideanCliffordGenerator_zero :
    cliffordConj (euclideanCliffordGenerator (0 : Fin (m + 1))) * euclideanCliffordGenerator 0 =
      1 := by
  rw [cliffordConj_generator, neg_mul, euclideanCliffordGenerator_sq, neg_neg]

/-- `eⱼ ē₀ = −ē₀ eⱼ` for `j ≠ 0`. -/
theorem euclideanCliffordGenerator_succ_mul_cliffordConj (j : Fin m) :
    euclideanCliffordGenerator j.succ * cliffordConj (euclideanCliffordGenerator 0) =
      -(cliffordConj (euclideanCliffordGenerator 0) * euclideanCliffordGenerator j.succ) := by
  have h := euclideanCliffordGenerator_anticommute (Fin.succ_ne_zero j)
  rw [cliffordConj_generator, mul_neg, neg_mul, neg_neg, eq_neg_of_add_eq_zero_left h, neg_neg]

/-- `ē₀ eⱼ e₀ = −eⱼ` for `j ≠ 0`. -/
theorem cliffordConj_mul_euclideanCliffordGenerator_succ_mul (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator 0) * euclideanCliffordGenerator j.succ *
      euclideanCliffordGenerator (0 : Fin (m + 1)) = -euclideanCliffordGenerator j.succ := by
  have h := euclideanCliffordGenerator_anticommute (Fin.succ_ne_zero j)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc,
    cliffordConj_mul_euclideanCliffordGenerator_zero, one_mul]

/-- The paravector-valued polynomial `f₀ + ē₀ ∑ⱼ eⱼ fⱼ` on `ℝ^{m+1}` with real components `f`,
the `ℝ ⊕ ē₀ℝ^{0,m}`-valued functions of [Del07, p. 1049 and Remark 7 (iii), p. 1060], `ē₀ = −e₀`
the conjugate of the generator `e₀` (index `0`), and `e₁, …, e_m` the generators of index
`1, …, m`. -/
def cliffordParavectorField (f : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ) :
    CliffordPolynomial (m + 1) :=
  CliffordPolynomial.ofMvPolynomial (f 0) +
    ∑ j : Fin m, CliffordPolynomial.tmul
      (cliffordConj (euclideanCliffordGenerator 0) * euclideanCliffordGenerator j.succ) (f j.succ)

/-- `f ↦ f₀ + ē₀ ∑ⱼ eⱼ fⱼ`, bundled as a real-linear map. -/
def cliffordParavectorLinearMap (m : ℕ) :
    (Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ) →ₗ[ℝ] CliffordPolynomial (m + 1) where
  toFun := cliffordParavectorField
  map_add' f g := by
    simp only [cliffordParavectorField, Pi.add_apply, CliffordPolynomial.ofMvPolynomial,
      CliffordPolynomial.tmul, TensorProduct.tmul_add, Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    simp only [cliffordParavectorField, Pi.smul_apply, CliffordPolynomial.ofMvPolynomial,
      CliffordPolynomial.tmul, TensorProduct.tmul_smul, Finset.smul_sum, smul_add,
      RingHom.id_apply]

/-- The paravector-valued homogeneous monogenic polynomials of degree `k` on `ℝ^{m+1}`,
`M⁺(ℝ^{m+1}; ℝ ⊕ ē₀ℝ^{0,m}; k)` of [Del07, p. 1050 and Remark 7 (iii), p. 1060], in the `ℝⁿ`
model with `Cl_{0,m+1}`: the `f₀ + ē₀ ∑ⱼ eⱼ fⱼ` with every `fᵥ` homogeneous of degree `k` and
`D (f₀ + ē₀ ∑ⱼ eⱼ fⱼ) = 0`. -/
def euclideanParavectorMonogenicSubmodule (m k : ℕ) :
    Submodule ℝ (CliffordPolynomial (m + 1)) :=
  (Submodule.pi Set.univ fun _ => homogeneousSubmodule (Fin (m + 1)) ℝ k).map
      (cliffordParavectorLinearMap m) ⊓
    LinearMap.ker polynomialDiracLinearMap

theorem mem_euclideanParavectorMonogenicSubmodule {k : ℕ} {P : CliffordPolynomial (m + 1)} :
    P ∈ euclideanParavectorMonogenicSubmodule m k ↔
      (∃ f : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ,
        (∀ v, (f v).IsHomogeneous k) ∧ cliffordParavectorField f = P) ∧
        polynomialDirac P = 0 := by
  simp [euclideanParavectorMonogenicSubmodule, Submodule.mem_pi, cliffordParavectorLinearMap,
    polynomialDiracLinearMap_apply]

/-- `(∑ᵢ eᵢ Fᵢ) ē₀ = F₀ + ē₀ ∑ⱼ eⱼ (−Fⱼ)`. -/
theorem polynomialMulRight_cliffordVectorField (F : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ) :
    polynomialMulRight (cliffordConj (euclideanCliffordGenerator 0)) (cliffordVectorField F) =
      cliffordParavectorField (Fin.cons (F 0) fun j => -F j.succ) := by
  rw [cliffordVectorField, map_sum, Fin.sum_univ_succ, cliffordParavectorField]
  simp only [polynomialMulRight_tmul, euclideanCliffordGenerator_zero_mul_cliffordConj,
    euclideanCliffordGenerator_succ_mul_cliffordConj, Fin.cons_zero, Fin.cons_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [CliffordPolynomial.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

/-- `(f₀ + ē₀ ∑ⱼ eⱼ fⱼ) e₀ = e₀ f₀ + ∑ⱼ eⱼ (−fⱼ)`. -/
theorem polynomialMulRight_cliffordParavectorField
    (f : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ) :
    polynomialMulRight (euclideanCliffordGenerator 0) (cliffordParavectorField f) =
      cliffordVectorField (Fin.cons (f 0) fun j => -f j.succ) := by
  rw [cliffordParavectorField, map_add, map_sum, cliffordVectorField, Fin.sum_univ_succ]
  simp only [CliffordPolynomial.ofMvPolynomial, polynomialMulRight_tmul, one_mul,
    cliffordConj_mul_euclideanCliffordGenerator_succ_mul, Fin.cons_zero, Fin.cons_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [CliffordPolynomial.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

theorem isHomogeneous_cons_neg {k : ℕ} {F : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ}
    (hF : ∀ v, (F v).IsHomogeneous k) (v : Fin (m + 1)) :
    ((Fin.cons (F 0) fun j => -F j.succ : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ) v
      ).IsHomogeneous k := by
  refine Fin.cases ?_ (fun j => ?_) v
  · simpa using hF 0
  · simpa using (hF j.succ).neg

theorem polynomialMulRight_mem_euclideanParavectorMonogenicSubmodule {k : ℕ}
    {P : CliffordPolynomial (m + 1)} (hP : P ∈ vectorMonogenicSubmodule (m + 1) k) :
    polynomialMulRight (cliffordConj (euclideanCliffordGenerator 0)) P ∈
      euclideanParavectorMonogenicSubmodule m k := by
  obtain ⟨⟨F, hF, rfl⟩, hD⟩ := mem_vectorMonogenicSubmodule.mp hP
  refine mem_euclideanParavectorMonogenicSubmodule.mpr ⟨⟨_, isHomogeneous_cons_neg hF,
    (polynomialMulRight_cliffordVectorField F).symm⟩, ?_⟩
  rw [polynomialDirac_polynomialMulRight, hD, map_zero]

theorem polynomialMulRight_mem_vectorMonogenicSubmodule {k : ℕ}
    {P : CliffordPolynomial (m + 1)} (hP : P ∈ euclideanParavectorMonogenicSubmodule m k) :
    polynomialMulRight (euclideanCliffordGenerator 0) P ∈ vectorMonogenicSubmodule (m + 1) k := by
  obtain ⟨⟨f, hf, rfl⟩, hD⟩ := mem_euclideanParavectorMonogenicSubmodule.mp hP
  refine mem_vectorMonogenicSubmodule.mpr ⟨⟨_, isHomogeneous_cons_neg hf,
    (polynomialMulRight_cliffordParavectorField f).symm⟩, ?_⟩
  rw [polynomialDirac_polynomialMulRight, hD, map_zero]

/-- **[Del07, p. 1050] in the `ℝⁿ` model: `P ↦ P ē₀` is a linear isomorphism from the
vector-valued onto the paravector-valued homogeneous monogenic polynomials of degree `k`**, with
inverse `P ↦ P e₀`. -/
def vectorEquivParavectorMonogenic (m k : ℕ) :
    vectorMonogenicSubmodule (m + 1) k ≃ₗ[ℝ] euclideanParavectorMonogenicSubmodule m k :=
  LinearEquiv.ofLinearMap
    ((polynomialMulRight (cliffordConj (euclideanCliffordGenerator 0))).restrict fun _ hP =>
      polynomialMulRight_mem_euclideanParavectorMonogenicSubmodule hP)
    ((polynomialMulRight (euclideanCliffordGenerator 0)).restrict fun _ hP =>
      polynomialMulRight_mem_vectorMonogenicSubmodule hP)
    (LinearMap.ext fun P => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.id_apply]
      rw [polynomialMulRight_mul, euclideanCliffordGenerator_zero_mul_cliffordConj,
        polynomialMulRight_one])
    (LinearMap.ext fun P => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.id_apply]
      rw [polynomialMulRight_mul, cliffordConj_mul_euclideanCliffordGenerator_zero,
        polynomialMulRight_one])

theorem vectorEquivParavectorMonogenic_apply (k : ℕ) (P : vectorMonogenicSubmodule (m + 1) k) :
    (vectorEquivParavectorMonogenic m k P : CliffordPolynomial (m + 1)) =
      polynomialMulRight (cliffordConj (euclideanCliffordGenerator 0)) P :=
  rfl

end Paravector

/-! ### The bases of [Del07, Remark 7] -/

/-- Real polynomials homogeneous of degree `d`, orthonormal in `L²(S^{n−1})`, are linearly
independent: pair a vanishing combination with each member through the ball pairing. -/
theorem linearIndependent_of_sphereScalarInner_orthonormal (hn : 0 < n) {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {s : ι → MvPolynomial (Fin n) ℝ} (hs : ∀ i, (s i).IsHomogeneous d)
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0) :
    LinearIndependent ℝ s := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun p => cliffordScalarCoord n
    (gegenbauerInner 0 (CliffordPolynomial.ofMvPolynomial (s j))
      (CliffordPolynomial.ofMvPolynomial p))) hc
  simp only [← ofMvPolynomialLinearMap_apply, map_sum, map_smul, map_zero] at h
  simp only [ofMvPolynomialLinearMap_apply] at h
  rw [gegenbauerInner_sum_right hn (by norm_num), map_sum, gegenbauerInner_zero_right,
    map_zero] at h
  simp only [gegenbauerInner_smul_right, map_smul, smul_eq_mul,
    cliffordScalarCoord_gegenbauerInner_zero_of_homogeneous hn
      (CliffordPolynomial.ofMvPolynomial_mem_homogeneous (hs j))
      (CliffordPolynomial.ofMvPolynomial_mem_homogeneous (hs _)), hON, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  have hne : ((n : ℝ) + 2 * d)⁻¹ ≠ 0 := by positivity
  exact (mul_eq_zero.mp h).resolve_right hne

/-- **A basis of the solid harmonics from an orthonormal basis of the spherical harmonics**
[Del07, Remark 7, pp. 1059–1060]: real harmonics `sᵢ` homogeneous of degree `d`, orthonormal in
`L²(S^{n−1})` and as many as the dimension `N(n; d)` of the spherical harmonics of degree `d`
(so their restrictions `S⁽ⁱ⁾` form an orthonormal basis of the spherical harmonics and
`sᵢ = r^d S⁽ⁱ⁾`), are a basis of `H(ℝⁿ; d)`. -/
def sphereOrthonormalHarmonicBasis (hn : 0 < n) {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin n) ℝ} (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n d)
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n d)) :
    Module.Basis ι ℝ (scalarHarmonicSubmodule n d) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i => ⟨s i, hs i⟩)
    (LinearIndependent.of_comp (scalarHarmonicSubmodule n d).subtype
      (linearIndependent_of_sphereScalarInner_orthonormal hn (fun i => (hs i).1) hON))
    (hcard.trans (sphericalHarmonicEquiv hn).finrank_eq.symm)

@[simp]
theorem sphereOrthonormalHarmonicBasis_apply (hn : 0 < n) {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {s : ι → MvPolynomial (Fin n) ℝ}
    (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n d)
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n d)) (i : ι) :
    (sphereOrthonormalHarmonicBasis hn hs hON hcard i : MvPolynomial (Fin n) ℝ) = s i := by
  simp [sphereOrthonormalHarmonicBasis]

/-- **[Del07, Remark 7 (i)], corrected: the basis.** The solid harmonics `√(n + 2d) sᵢ` form a
basis of `H(ℝⁿ; d)`, orthonormal for the real part of the `L²(B)` pairing
(`ballHarmonicBasis_apply`, `cliffordScalarCoord_gegenbauerInner_ballHarmonicBasis`); the source
prints `√(2k + m + 1)` for `n = m + 1`, `d = k + 1`. -/
def ballHarmonicBasis (hn : 0 < n) {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin n) ℝ} (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n d)
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n d)) :
    Module.Basis ι ℝ (scalarHarmonicSubmodule n d) :=
  (sphereOrthonormalHarmonicBasis hn hs hON hcard).isUnitSMul (w := fun _ => √((n : ℝ) + 2 * d))
    fun _ => (Real.sqrt_pos.mpr (by positivity)).ne'.isUnit

theorem ballHarmonicBasis_apply (hn : 0 < n) {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin n) ℝ} (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n d)
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n d)) (i : ι) :
    (ballHarmonicBasis hn hs hON hcard i : MvPolynomial (Fin n) ℝ) = √((n : ℝ) + 2 * d) • s i := by
  rw [ballHarmonicBasis, Module.Basis.isUnitSMul_apply, Submodule.coe_smul,
    sphereOrthonormalHarmonicBasis_apply]

/-- **[Del07, Remark 7 (i)], corrected: orthonormality of the basis** `√(n + 2d) sᵢ` for the real
part of the `L²(B)` pairing. -/
theorem cliffordScalarCoord_gegenbauerInner_ballHarmonicBasis (hn : 0 < n) {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {s : ι → MvPolynomial (Fin n) ℝ}
    (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n d)
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n d)) (i j : ι) :
    cliffordScalarCoord n (gegenbauerInner 0
      (CliffordPolynomial.ofMvPolynomial (ballHarmonicBasis hn hs hON hcard i))
      (CliffordPolynomial.ofMvPolynomial (ballHarmonicBasis hn hs hON hcard j))) =
      if i = j then 1 else 0 := by
  simp only [ballHarmonicBasis_apply, ← ofMvPolynomialLinearMap_apply, map_smul]
  simp only [ofMvPolynomialLinearMap_apply]
  exact cliffordScalarCoord_gegenbauerInner_zero_sqrt_smul hn (fun i => (hs i).1) hON i j

/-- **[Del07, Remark 7 (ii)], corrected: the basis.** For real harmonics `sᵢ` of degree `k + 1` as
in `sphereOrthonormalHarmonicBasis`, the vector-valued monogenics `D sᵢ/√(k + 1)` form a basis of
`M⁺(ℝⁿ; ℝ^{0,n}; k)`, orthonormal for the real part of the `L²(B)` pairing
(`ballVectorMonogenicBasis_apply`, `cliffordScalarCoord_gegenbauerInner_ballVectorMonogenicBasis`);
the source prints `√((2k + m + 1)/(k + 1))` for `n = m + 1`. -/
def ballVectorMonogenicBasis (hn : 0 < n) {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin n) ℝ} (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n (k + 1))
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n (k + 1))) :
    Module.Basis ι ℝ (vectorMonogenicSubmodule n k) :=
  ((sphereOrthonormalHarmonicBasis hn hs hON hcard).isUnitSMul
    (w := fun _ => (√((k : ℝ) + 1))⁻¹)
    fun _ => (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'.isUnit).map
    (scalarHarmonicEquivVectorMonogenic n k)

theorem ballVectorMonogenicBasis_apply (hn : 0 < n) {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {s : ι → MvPolynomial (Fin n) ℝ}
    (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n (k + 1))
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n (k + 1))) (i : ι) :
    (ballVectorMonogenicBasis hn hs hON hcard i : CliffordPolynomial n) =
      (√((k : ℝ) + 1))⁻¹ • polynomialDirac (CliffordPolynomial.ofMvPolynomial (s i)) := by
  rw [ballVectorMonogenicBasis, Module.Basis.map_apply, scalarHarmonicEquivVectorMonogenic_apply,
    Module.Basis.isUnitSMul_apply, Submodule.coe_smul, sphereOrthonormalHarmonicBasis_apply,
    polynomialDirac_ofMvPolynomial_smul]

/-- **[Del07, Remark 7 (ii)], corrected: orthonormality of the basis** `D sᵢ/√(k + 1)` for the
real part of the `L²(B)` pairing. -/
theorem cliffordScalarCoord_gegenbauerInner_ballVectorMonogenicBasis (hn : 0 < n) {k : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → MvPolynomial (Fin n) ℝ}
    (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n (k + 1))
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n (k + 1)))
    (i j : ι) :
    cliffordScalarCoord n (gegenbauerInner 0 (ballVectorMonogenicBasis hn hs hON hcard i)
      (ballVectorMonogenicBasis hn hs hON hcard j)) = if i = j then 1 else 0 := by
  rw [ballVectorMonogenicBasis_apply, ballVectorMonogenicBasis_apply]
  have h := cliffordScalarCoord_gegenbauerInner_zero_inv_sqrt_smul_polynomialDirac hn
    (Nat.le_add_left 1 k) hs hON i j
  push_cast at h
  exact h

/-- **[Del07, Remark 7 (iii)], corrected: the basis.** On `ℝ^{m+1}`, for real harmonics `sᵢ` of
degree `k + 1` as in `sphereOrthonormalHarmonicBasis`, the paravector-valued monogenics
`P*ᵢ = (D sᵢ/√(k + 1)) ē₀` form a basis of `M⁺(ℝ^{m+1}; ℝ ⊕ ē₀ℝ^{0,m}; k)`, orthonormal for the
real part of the `L²(B)` pairing (`ballParavectorMonogenicBasis_apply`,
`cliffordScalarCoord_gegenbauerInner_ballParavectorMonogenicBasis`); the source's `P⁽ʲ⁾_k` carry
the printed factor `√((2k + m + 1)/(k + 1))` of (ii). -/
def ballParavectorMonogenicBasis {m k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin (m + 1)) ℝ}
    (hs : ∀ i, s i ∈ scalarHarmonicSubmodule (m + 1) (k + 1))
    (hON : ∀ i j, sphereScalarInner
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule (m + 1) (k + 1))) :
    Module.Basis ι ℝ (euclideanParavectorMonogenicSubmodule m k) :=
  (ballVectorMonogenicBasis (Nat.succ_pos m) hs hON hcard).map (vectorEquivParavectorMonogenic m k)

theorem ballParavectorMonogenicBasis_apply {m k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin (m + 1)) ℝ}
    (hs : ∀ i, s i ∈ scalarHarmonicSubmodule (m + 1) (k + 1))
    (hON : ∀ i j, sphereScalarInner
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule (m + 1) (k + 1)))
    (i : ι) :
    (ballParavectorMonogenicBasis hs hON hcard i : CliffordPolynomial (m + 1)) =
      polynomialMulRight (cliffordConj (euclideanCliffordGenerator 0))
        ((√((k : ℝ) + 1))⁻¹ • polynomialDirac (CliffordPolynomial.ofMvPolynomial (s i))) := by
  rw [ballParavectorMonogenicBasis, Module.Basis.map_apply, vectorEquivParavectorMonogenic_apply,
    ballVectorMonogenicBasis_apply]

/-- **[Del07, Remark 7 (iii)], corrected: orthonormality of the basis**
`P*ᵢ = (D sᵢ/√(k + 1)) ē₀` for the real part of the `L²(B)` pairing, from (ii) and
`[(P ē₀, Q ē₀)_B]₀ = [(P, Q)_B]₀`. -/
theorem cliffordScalarCoord_gegenbauerInner_ballParavectorMonogenicBasis {m k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {s : ι → MvPolynomial (Fin (m + 1)) ℝ}
    (hs : ∀ i, s i ∈ scalarHarmonicSubmodule (m + 1) (k + 1))
    (hON : ∀ i j, sphereScalarInner
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule (m + 1) (k + 1)))
    (i j : ι) :
    cliffordScalarCoord (m + 1) (gegenbauerInner 0 (ballParavectorMonogenicBasis hs hON hcard i)
      (ballParavectorMonogenicBasis hs hON hcard j)) = if i = j then 1 else 0 := by
  have hu : cliffordConj (euclideanCliffordGenerator (0 : Fin (m + 1))) *
      cliffordConj (cliffordConj (euclideanCliffordGenerator 0)) = 1 := by
    rw [cliffordConj_cliffordConj, cliffordConj_mul_euclideanCliffordGenerator_zero]
  rw [ballParavectorMonogenicBasis_apply, ballParavectorMonogenicBasis_apply,
    cliffordScalarCoord_gegenbauerInner_polynomialMulRight (Nat.succ_pos m) (by norm_num) hu,
    ← ballVectorMonogenicBasis_apply (Nat.succ_pos m) hs hON hcard,
    ← ballVectorMonogenicBasis_apply (Nat.succ_pos m) hs hON hcard]
  exact cliffordScalarCoord_gegenbauerInner_ballVectorMonogenicBasis (Nat.succ_pos m) hs hON hcard
    i j

/-- `dim M⁺(ℝⁿ; ℝ^{0,n}; k) = N(n; k + 1)`, the dimension of the spherical harmonics of degree
`k + 1`, through `D` [Del07, p. 1050]. -/
theorem finrank_vectorMonogenicSubmodule (hn : 0 < n) (k : ℕ) :
    Module.finrank ℝ (vectorMonogenicSubmodule n k) =
      Module.finrank ℝ (sphericalHarmonicSubmodule n (k + 1)) := by
  rw [← (scalarHarmonicEquivVectorMonogenic n k).finrank_eq,
    (sphericalHarmonicEquiv hn).finrank_eq]

/-- `dim M⁺(ℝ^{m+1}; ℝ ⊕ ē₀ℝ^{0,m}; k) = N(m + 1; k + 1)` [Del07, p. 1050]. -/
theorem finrank_euclideanParavectorMonogenicSubmodule (m k : ℕ) :
    Module.finrank ℝ (euclideanParavectorMonogenicSubmodule m k) =
      Module.finrank ℝ (sphericalHarmonicSubmodule (m + 1) (k + 1)) := by
  rw [← (vectorEquivParavectorMonogenic m k).finrank_eq,
    finrank_vectorMonogenicSubmodule (Nat.succ_pos m)]

end CliffordAnalysis
