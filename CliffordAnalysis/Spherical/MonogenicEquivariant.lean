/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.MonogenicInvariantSubmodule
import CliffordAnalysis.Spherical.SpinInvariantPolynomial
import CliffordAnalysis.Spherical.Casimir

/-!
# `Spin(n)`-equivariant maps `H_k → M_k`

[BDS10, §4, eq. (7)] realizes `M_k` inside the harmonics by the projection
`H_k ↦ (1 + X∂/(m + 2k − 2)) H_k` of the Fischer splitting `H_k = M_k ⊕ X M_{k−1}`, which commutes
with the action `L(s) P(X) = s P(ŝ⁻¹ X s)`; [DSS92, II.1.3, Corollary 1.3.3, p. 164] writes the
same projection as `P(k) = (k + m − 1 − Γ)/(2k + m − 1)` on `ℝ^{m+1}`, and Remark (1) there notes
that on a scalar harmonic its values are scalar plus bivector.  This file (plan item 17) proves:

* `harmonicMonogenicProjection` — **the projection of the Clifford-valued `H_k` onto `M_k`**,
  `P_k = ((k + n − 2) − Γ)/(2k + n − 2)`, in the source's form `f + X D f/(2k + n − 2)`
  (`harmonicMonogenicProjection_eq_add`); it maps `H_k` onto `M_k`, fixes `M_k`, kills `X M_{k−1}`
  and only it, and commutes with every `L(s)`, `s ∈ Spin(n)` [DSS92, II.1.11.1, p. 208], and with
  right multiplication by `Cl_{0,n}` (`harmonicMonogenicProjection_spinActionLinear`).
* `spinConj_scalarMonogenicPartMul` — **a two-parameter family of `Spin`-equivariant maps from the
  real `H_k` to `M_k`**: `Ψ_c h = ((k + n − 2) − Γ) h · c` intertwines `h ↦ h ∘ A_s⁻¹` with the
  conjugation action `f ↦ s f(s̄ x s) s̄` whenever `c` commutes with `Spin(n)`, in particular for
  `c = a + b e_N` (`commute_spinGroup_add_smul_euclideanPseudoscalar`); for `n ≥ 3` its scalar and
  `e_N` coordinates are `a (k + n − 2) h` and `b (k + n − 2) h`
  (`cliffordPolynomialCoordinate_scalarMonogenicPartMul_empty`, `…_univ`), so `Ψ_{a + b e_N}` is
  injective for `(a, b) ≠ 0` and the family is two-dimensional
  (`eq_zero_of_scalarMonogenicPartMul_eq_zero`).
* `exists_coordinate_eq_of_spin_equivariant` — **every equivariant map agrees with one of them in
  the scalar and `e_N` coordinates**, `n ≥ 3`: for `T : H_k → H_k(Cl_{0,n})` with
  `T(h ∘ A_s⁻¹) = s T(h)(s̄ x s) s̄`, there are `a`, `b` with `[T h]_∅ = [Ψ_{a + b e_N} h]_∅` and
  `[T h]_N = [Ψ_{a + b e_N} h]_N` for every `h`; the two coordinates are `SO(n)`-equivariant maps
  `H_k → H_k`, scalar by Schur's lemma (`exists_eq_smul_of_scalarOrthogonal_commute`, the
  polynomial form of `exists_eq_smul_of_specialOrthogonal_commute`).
* `exists_coordinate_eq_of_commute_spinActionLinear` — **the commutant of the action on `M_k`**:
  left multiplication by `a + b e_N` maps `M_k` into itself and commutes with every `L(s)` and
  with right multiplication (`add_smul_euclideanPseudoscalar_smul_mem`); a right
  `Cl_{0,n}`-linear map `C` of `M_k` commuting with every `L(s)` is determined by `h ↦ C(Ψ h)`
  on the real `H_k` (`eq_of_eq_on_scalarMonogenicPart`), which is equivariant, so for `n ≥ 3`
  some `a + b e_N` matches `C` in the scalar and `e_N` coordinates of every `C(Ψ h)`.

## What is not here

That the family `Ψ_{a + b e_N}` exhausts the equivariant maps `H_k → M_k`, and so that the
commutant of the action on `M_k` is `{f ↦ (a + b e_N) f}`, `k ≥ 1`: the step from the scalar and
`e_N` coordinates to all coordinates.  The other coordinates mix under the conjugation action
(as `Λ(ℝⁿ)` under `SO(n)`), so Schur's lemma for `H_k` alone does not reach them; a multiplicity
count of `H_k` in `M_k` would, and that needs the highest-weight theory of `Spin(n)`, which the
library does not have.  Nor the spinor-valued `M_k(S)`, the reflections of `Pin(m)`, or `n ≤ 2`
in the coordinate statements.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The projection of `H_k` onto `M_k` -/

/-- `M_k ⊆ H_k`: a homogeneous monogenic polynomial is harmonic. -/
theorem mem_homogeneousHarmonicSubmodule_of_mem_homogeneousMonogenic {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    f ∈ homogeneousHarmonicSubmodule n k := by
  obtain ⟨h₁, h₂⟩ := (mem_homogeneousMonogenicSubmodule f).1 hf
  exact (mem_homogeneousHarmonicSubmodule f).2 ⟨h₁, PolynomialMonogenic.polynomialHarmonic f h₂⟩

/-- **The projection of the Clifford-valued harmonics of degree `k` onto `M_k`**
[DSS92, II.1.3, Corollary 1.3.3, p. 164]: `P_k = ((k + n − 2) − Γ)/(2k + n − 2)`, `Γ` the
angular Dirac operator (`polynomialAngular`); the source's `(k + m − 1 − Γ)/(2k + m − 1)` with
`m = n − 1`. -/
def harmonicMonogenicProjection (n k : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ((2 * k + n - 2 : ℝ))⁻¹ • polynomialAngularShift n ((k + n - 2 : ℝ))

/-- Unfolding `harmonicMonogenicProjection`. -/
theorem harmonicMonogenicProjection_apply (k : ℕ) (f : CliffordPolynomial n) :
    harmonicMonogenicProjection n k f =
      ((2 * k + n - 2 : ℝ))⁻¹ • polynomialAngularShift n ((k + n - 2 : ℝ)) f :=
  rfl

/-- **`(k + n − 2) − Γ = (2k + n − 2) + X D`** on homogeneous polynomials of degree `k`, since
`Γ = −X D − E`. -/
theorem polynomialAngularShift_eq_add_of_mem_homogeneous {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialAngularShift n ((k + n - 2 : ℝ)) f =
      ((2 * k + n - 2 : ℝ)) • f + polynomialPosition (polynomialDirac f) := by
  rw [polynomialAngularShift_apply, polynomialAngular_of_mem_homogeneous hf]
  module

/-- **The source's form of the projection** [BDS10, §4, the display after eq. (7)]:
`P_k f = (1 + X D/(2k + n − 2)) f` for `f` homogeneous of degree `k` and `2k + n − 2 ≠ 0` — the
source's `(1 + X∂/(m + 2k − 2)) H_k` on `ℝ^m`, `m = n`. -/
theorem harmonicMonogenicProjection_eq_add {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) (hc : (2 * k + n - 2 : ℝ) ≠ 0) :
    harmonicMonogenicProjection n k f =
      f + ((2 * k + n - 2 : ℝ))⁻¹ • polynomialPosition (polynomialDirac f) := by
  rw [harmonicMonogenicProjection_apply, polynomialAngularShift_eq_add_of_mem_homogeneous hf,
    smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `P_k` maps `H_k` into `M_k`, `n ≥ 1`. -/
theorem harmonicMonogenicProjection_mem (hn : 0 < n) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousHarmonicSubmodule n k) :
    harmonicMonogenicProjection n k f ∈ homogeneousMonogenicSubmodule n k :=
  Submodule.smul_mem _ _ (polynomialAngularShift_mem_homogeneousMonogenic hn hf)

/-- `(k + n − 2) − Γ` is `2k + n − 2` on `M_k`, since `Γ = −k` there. -/
theorem polynomialAngularShift_of_mem_homogeneousMonogenic {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    polynomialAngularShift n ((k + n - 2 : ℝ)) f = ((2 * k + n - 2 : ℝ)) • f := by
  obtain ⟨h₁, h₂⟩ := (mem_homogeneousMonogenicSubmodule f).1 hf
  rw [polynomialAngularShift_apply, polynomialAngular_of_homogeneous_monogenic h₁ h₂]
  module

/-- `P_k` fixes `M_k` when `2k + n − 2 ≠ 0`. -/
theorem harmonicMonogenicProjection_of_mem_homogeneousMonogenic {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousMonogenicSubmodule n k)
    (hc : (2 * k + n - 2 : ℝ) ≠ 0) :
    harmonicMonogenicProjection n k f = f := by
  rw [harmonicMonogenicProjection_apply, polynomialAngularShift_of_mem_homogeneousMonogenic hf,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `(k + n − 1) − Γ` kills `X M_k`, since `Γ = k + n − 1` there. -/
theorem polynomialAngularShift_polynomialPosition {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    polynomialAngularShift n (((k + 1 : ℕ) : ℝ) + n - 2) (polynomialPosition f) = 0 := by
  obtain ⟨h₁, h₂⟩ := (mem_homogeneousMonogenicSubmodule f).1 hf
  have hΓ := polynomialAngular_polynomialPositionPower_odd h₁ h₂ 0
  change polynomialAngular (polynomialPosition f) = _ • polynomialPosition f at hΓ
  rw [polynomialAngularShift_apply, hΓ]
  push_cast
  module

/-- **`P_k` is the projection of `H_k = M_k ⊕ X M_{k−1}` onto `M_k`** [BDS10, §4, eq. (7)]
[DSS92, II.1.3, Corollary 1.3.3, p. 164]: on `A + X B`, `A ∈ M_{k+1}`, `B ∈ M_k`, it is `A`,
`n ≥ 1`. -/
theorem harmonicMonogenicProjection_add_polynomialPosition (hn : 0 < n) {k : ℕ}
    {A B : CliffordPolynomial n} (hA : A ∈ homogeneousMonogenicSubmodule n (k + 1))
    (hB : B ∈ homogeneousMonogenicSubmodule n k) :
    harmonicMonogenicProjection n (k + 1) (A + polynomialPosition B) = A := by
  have hc : (2 * ((k + 1 : ℕ) : ℝ) + n - 2) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [map_add, harmonicMonogenicProjection_of_mem_homogeneousMonogenic hA hc,
    harmonicMonogenicProjection_apply, polynomialAngularShift_polynomialPosition hB, smul_zero,
    add_zero]

/-- **The kernel of `P_{k+1}` on `H_{k+1}` is `X M_k`**, `n ≥ 1`. -/
theorem harmonicMonogenicProjection_eq_zero_iff (hn : 0 < n) {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousHarmonicSubmodule n (k + 1)) :
    harmonicMonogenicProjection n (k + 1) f = 0 ↔
      ∃ B ∈ homogeneousMonogenicSubmodule n k, f = polynomialPosition B := by
  obtain ⟨A, hA, B, hB, rfl⟩ := exists_homogeneousMonogenic_add_polynomialPosition hn hf
  rw [harmonicMonogenicProjection_add_polynomialPosition hn hA hB]
  constructor
  · rintro rfl
    exact ⟨B, hB, zero_add _⟩
  · rintro ⟨B', hB', hAB⟩
    have h := congrArg (harmonicMonogenicProjection n (k + 1)) hAB
    rwa [harmonicMonogenicProjection_add_polynomialPosition hn hA hB, ← zero_add
      (polynomialPosition B'), harmonicMonogenicProjection_add_polynomialPosition hn
      (Submodule.zero_mem _) hB'] at h

/-- **`P_k` maps `H_k` onto `M_k`**: every `M ∈ M_k` is `P_k M`, `2k + n − 2 ≠ 0`. -/
theorem exists_harmonicMonogenicProjection_eq {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) (hc : (2 * k + n - 2 : ℝ) ≠ 0) :
    ∃ g ∈ homogeneousHarmonicSubmodule n k, harmonicMonogenicProjection n k g = f :=
  ⟨f, mem_homogeneousHarmonicSubmodule_of_mem_homogeneousMonogenic hf,
    harmonicMonogenicProjection_of_mem_homogeneousMonogenic hf hc⟩

/-- **`P_k` is `Spin(n)`-equivariant and right `Cl_{0,n}`-linear** [BDS10, §4, eq. (7)]:
it commutes with `L(s) f(x) = s f(s̄ x s)` [DSS92, II.1.11.1, p. 208] and with right
multiplication, `Γ` commuting with both. -/
theorem harmonicMonogenicProjection_spinActionLinear (k : ℕ)
    (s : spinGroup (euclideanQuadraticForm n)) (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    harmonicMonogenicProjection n k (spinActionLinear s f) =
        spinActionLinear s (harmonicMonogenicProjection n k f) ∧
      harmonicMonogenicProjection n k (polynomialRightMul a f) =
        polynomialRightMul a (harmonicMonogenicProjection n k f) := by
  refine ⟨?_, ?_⟩
  · rw [harmonicMonogenicProjection_apply, harmonicMonogenicProjection_apply,
      polynomialAngularShift_spinActionLinear, map_smul]
  · rw [harmonicMonogenicProjection_apply, harmonicMonogenicProjection_apply,
      polynomialAngularShift_polynomialRightMul, map_smul]

/-! ## Equivariant maps from the real harmonics -/

/-- **The conjugation action** `f ↦ s f(s̄ x s) s̄` of `Spin(n)` on Clifford polynomials, `L(s)`
followed by right multiplication by `s̄`. -/
def spinConj (s : spinGroup (euclideanQuadraticForm n)) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polynomialRightMul (star (s : EuclideanCliffordAlgebra n)) ∘ₗ spinActionLinear s

/-- Unfolding `spinConj`. -/
theorem spinConj_apply (s : spinGroup (euclideanQuadraticForm n)) (f : CliffordPolynomial n) :
    spinConj s f =
      polynomialRightMul (star (s : EuclideanCliffordAlgebra n)) (spinActionLinear s f) :=
  rfl

/-- **`L(s) Ψ(p) = Ψ(p ∘ A_s) s`** for the monogenic part `Ψ p = ((k + n − 2) − Γ) p` of a real
polynomial. -/
theorem spinActionLinear_scalarMonogenicPart (k : ℕ) (s : spinGroup (euclideanQuadraticForm n))
    (p : MvPolynomial (Fin n) ℝ) :
    spinActionLinear s (scalarMonogenicPart n k p) =
      polynomialRightMul (s : EuclideanCliffordAlgebra n)
        (scalarMonogenicPart n k (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p)) := by
  rw [scalarMonogenicPart_apply, scalarMonogenicPart_apply,
    ← polynomialAngularShift_spinActionLinear, spinActionLinear_ofMvPolynomial,
    polynomialAngularShift_polynomialRightMul]

/-- The monogenic part followed by right multiplication by `c`: `Ψ_c p = ((k + n − 2) − Γ) p · c`.
-/
def scalarMonogenicPartMul (n k : ℕ) (c : EuclideanCliffordAlgebra n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
  polynomialRightMul c ∘ₗ scalarMonogenicPart n k

/-- Unfolding `scalarMonogenicPartMul`. -/
theorem scalarMonogenicPartMul_apply (k : ℕ) (c : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarMonogenicPartMul n k c p = polynomialRightMul c (scalarMonogenicPart n k p) :=
  rfl

/-- **`Ψ_c` is `Spin(n)`-equivariant** when `c` commutes with `s`:
`s Ψ_c(p)(s̄ x s) s̄ = Ψ_c(p ∘ A_s)`, the conjugation action on the values against the rotation
`A_s = spinOrthogonal s` on the arguments. -/
theorem spinConj_scalarMonogenicPartMul (k : ℕ) (s : spinGroup (euclideanQuadraticForm n))
    {c : EuclideanCliffordAlgebra n} (hc : Commute (s : EuclideanCliffordAlgebra n) c)
    (p : MvPolynomial (Fin n) ℝ) :
    spinConj s (scalarMonogenicPartMul n k c p) =
      scalarMonogenicPartMul n k c (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p) := by
  have key : (s : EuclideanCliffordAlgebra n) * c * star (s : EuclideanCliffordAlgebra n) = c := by
    rw [hc.eq, mul_assoc, spinGroup.mul_star_self_of_mem s.2, mul_one]
  rw [spinConj_apply, scalarMonogenicPartMul_apply, spinActionLinear_polynomialRightMul,
    spinActionLinear_scalarMonogenicPart, ← polynomialRightMul_mul, ← polynomialRightMul_mul,
    scalarMonogenicPartMul_apply]
  congr 2
  first
    | exact key
    | rw [← mul_assoc]; exact key

/-- **`a + b e_N` commutes with `Spin(n)`**, for every `n`: `e_N` commutes with the even
subalgebra (`commute_euclideanPseudoscalar_of_mem_even'`). -/
theorem commute_spinGroup_add_smul_euclideanPseudoscalar
    (s : spinGroup (euclideanQuadraticForm n)) (a b : ℝ) :
    Commute (s : EuclideanCliffordAlgebra n)
      (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) :=
  (Algebra.commute_algebraMap_right a _).add_right
    ((commute_euclideanPseudoscalar_of_mem_even' (spinGroup.mem_even s.2)).symm.smul_right b)

/-- `Ψ_c` maps the real harmonics of degree `k` into `M_k`, `n ≥ 1`. -/
theorem scalarMonogenicPartMul_mem (hn : 0 < n) {k : ℕ} (c : EuclideanCliffordAlgebra n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) :
    scalarMonogenicPartMul n k c p ∈ homogeneousMonogenicSubmodule n k := by
  have hP : CliffordPolynomial.ofMvPolynomial p ∈ homogeneousHarmonicSubmodule n k := by
    obtain ⟨h₁, h₂⟩ := (mem_scalarHarmonicSubmodule _).1 hp
    exact (mem_homogeneousHarmonicSubmodule _).2
      ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous h₁,
        (polynomialHarmonic_ofMvPolynomial_iff _).2 h₂⟩
  exact (homogeneousMonogenicRightSubmodule n k).smul_mem (MulOpposite.op c)
    (polynomialAngularShift_mem_homogeneousMonogenic hn hP)

private theorem scalarMonogenicPart_mem (hn : 0 < n) {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) :
    scalarMonogenicPart n k p ∈ homogeneousMonogenicSubmodule n k := by
  simpa only [scalarMonogenicPartMul_apply, polynomialRightMul_one] using
    scalarMonogenicPartMul_mem hn 1 hp

/-! ### Coordinates -/

/-- The coordinates of a basis element. -/
theorem euclideanCliffordCoordinateEquiv_basis_apply (S T : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n S) T =
      if S = T then 1 else 0 := by
  simp [euclideanCliffordCoordinateEquiv, Finsupp.single_apply]

/-- `eᵢ eⱼ = e_{{i,j}}` for `i < j`. -/
theorem euclideanCliffordGenerator_mul_eq_basis {i j : Fin n} (h : i < j) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j =
      euclideanCliffordBasis n {i, j} := by
  rw [euclideanCliffordBasis_eq_monomial,
    euclideanCliffordMonomial_insert_of_lt (by simpa using h) (by simpa using h.ne),
    euclideanCliffordMonomial_singleton]
  rfl

/-- **`Ψ p` is scalar plus bivector** ([DSS92, II.1.3, Remark (1) after Corollary 1.3.3,
p. 164]): `((k + n − 2) − Γ) p = (k + n − 2) p + ∑_{i<j} eᵢ eⱼ L_{ij} p`. -/
theorem scalarMonogenicPart_eq_sum (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    scalarMonogenicPart n k p =
      ((k + n - 2 : ℝ)) • CliffordPolynomial.ofMvPolynomial p +
        ∑ i, ∑ j ∈ Finset.Ioi i, CliffordPolynomial.tmul
          (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
          (scalarAngularMomentum i j p) := by
  rw [scalarMonogenicPart_apply, polynomialAngularShift_apply, polynomialAngular_eq_sum,
    sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [CliffordPolynomial.ofMvPolynomial, polynomialAngularMomentum_tmul]
  change _ • ((1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] _) = _ ⊗ₜ[ℝ] _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The coordinates of `Ψ p`: `(k + n − 2) p` at `T = ∅`, and `0` at every `T` with `#T ∉ {0, 2}`.
-/
theorem cliffordPolynomialCoordinate_scalarMonogenicPart (k : ℕ) (p : MvPolynomial (Fin n) ℝ)
    {T : Finset (Fin n)} (hT : T.card ≠ 2) :
    cliffordPolynomialCoordinate n (scalarMonogenicPart n k p) T =
      if T = ∅ then ((k + n - 2 : ℝ)) • p else 0 := by
  rw [scalarMonogenicPart_eq_sum, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  have hsum : cliffordPolynomialCoordinate n (∑ i, ∑ j ∈ Finset.Ioi i, CliffordPolynomial.tmul
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      (scalarAngularMomentum i j p)) T = 0 := by
    simp only [map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.1 hj
    change cliffordPolynomialCoordinate n (_ ⊗ₜ[ℝ] _) T = 0
    rw [cliffordPolynomialCoordinate_tmul, euclideanCliffordGenerator_mul_eq_basis hij,
      euclideanCliffordCoordinateEquiv_basis_apply, ite_eq_right, zero_smul]
    rintro rfl
    exact hT (Finset.card_pair hij.ne)
  rw [hsum, add_zero, show CliffordPolynomial.ofMvPolynomial p =
      (1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] p from rfl, cliffordPolynomialCoordinate_tmul,
    ← euclideanCliffordBasis_empty, euclideanCliffordCoordinateEquiv_basis_apply]
  rcases eq_or_ne T ∅ with rfl | h
  · simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_smul, smul_zero]

/-- The sign `ē_N = ε e_N`, `ε = ±1`. -/
theorem cliffordConj_euclideanPseudoscalar :
    cliffordConj (euclideanPseudoscalar n) =
      ((-1 : ℝ) ^ (n + n.choose 2)) • euclideanPseudoscalar n := by
  rw [euclideanPseudoscalar, cliffordConj_euclideanCliffordMonomial, Finset.card_univ,
    Fintype.card_fin]

/-- Right multiplication by `t a`, `t` real, is `t` times right multiplication by `a`. -/
theorem polynomialRightMul_smul_left (t : ℝ) (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    polynomialRightMul (t • a) f = t • polynomialRightMul a f := by
  rw [← polynomialRightMul_algebraMap, ← polynomialRightMul_mul, Algebra.smul_def,
    ← Algebra.commutes]

/-- `[f e_N]_∅ = ε [f]_N`. -/
theorem cliffordPolynomialCoordinate_polynomialRightMul_euclideanPseudoscalar_empty
    (f : CliffordPolynomial n) :
    cliffordPolynomialCoordinate n (polynomialRightMul (euclideanPseudoscalar n) f) ∅ =
      ((-1 : ℝ) ^ (n + n.choose 2)) • cliffordPolynomialCoordinate n f Finset.univ := by
  have hε : euclideanPseudoscalar n =
      ((-1 : ℝ) ^ (n + n.choose 2)) • cliffordConj (euclideanPseudoscalar n) := by
    rw [cliffordConj_euclideanPseudoscalar, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_smul]
  rw [hε, polynomialRightMul_smul_left, map_smul, Pi.smul_apply,
    cliffordPolynomialCoordinate_polynomialRightMul_cliffordConj_empty]

/-- `[f e_N]_N = [f]_∅`. -/
theorem cliffordPolynomialCoordinate_polynomialRightMul_euclideanPseudoscalar_univ
    (f : CliffordPolynomial n) :
    cliffordPolynomialCoordinate n (polynomialRightMul (euclideanPseudoscalar n) f) Finset.univ =
      cliffordPolynomialCoordinate n f ∅ := by
  rw [← cliffordPolynomialCoordinate_polynomialRightMul_cliffordConj_empty, ←
    polynomialRightMul_mul, euclideanPseudoscalar, euclideanCliffordMonomial_mul_cliffordConj_self,
    polynomialRightMul_one]

/-- Right multiplication by `a + b e_N`. -/
theorem polynomialRightMul_add_smul_euclideanPseudoscalar (a b : ℝ) (f : CliffordPolynomial n) :
    polynomialRightMul (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n)
        f = a • f + b • polynomialRightMul (euclideanPseudoscalar n) f := by
  rw [polynomialRightMul_add_left, polynomialRightMul_algebraMap, polynomialRightMul_smul_left]

private theorem univ_card_ne_two_and_ne_empty (hn : 3 ≤ n) :
    (Finset.univ : Finset (Fin n)).card ≠ 2 ∧ (Finset.univ : Finset (Fin n)) ≠ ∅ :=
  ⟨by rw [Finset.card_univ, Fintype.card_fin]; omega,
    Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩ |>.ne_empty⟩

/-- **The scalar coordinate of `Ψ_{a + b e_N} p`** is `a (k + n − 2) p`, `n ≥ 3`. -/
theorem cliffordPolynomialCoordinate_scalarMonogenicPartMul_empty (hn : 3 ≤ n) (k : ℕ)
    (a b : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    cliffordPolynomialCoordinate n (scalarMonogenicPartMul n k
        (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) p) ∅ =
      (a * (k + n - 2)) • p := by
  obtain ⟨hN, hN0⟩ := univ_card_ne_two_and_ne_empty hn
  rw [scalarMonogenicPartMul_apply, polynomialRightMul_add_smul_euclideanPseudoscalar, map_add,
    map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    cliffordPolynomialCoordinate_polynomialRightMul_euclideanPseudoscalar_empty,
    cliffordPolynomialCoordinate_scalarMonogenicPart k p (T := ∅) (by simp),
    cliffordPolynomialCoordinate_scalarMonogenicPart k p hN, ite_eq_left rfl, ite_eq_right hN0, smul_zero,
    smul_zero, add_zero, smul_smul]

/-- **The `e_N` coordinate of `Ψ_{a + b e_N} p`** is `b (k + n − 2) p`, `n ≥ 3`. -/
theorem cliffordPolynomialCoordinate_scalarMonogenicPartMul_univ (hn : 3 ≤ n) (k : ℕ)
    (a b : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    cliffordPolynomialCoordinate n (scalarMonogenicPartMul n k
        (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) p)
        Finset.univ =
      (b * (k + n - 2)) • p := by
  obtain ⟨hN, hN0⟩ := univ_card_ne_two_and_ne_empty hn
  rw [scalarMonogenicPartMul_apply, polynomialRightMul_add_smul_euclideanPseudoscalar, map_add,
    map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    cliffordPolynomialCoordinate_polynomialRightMul_euclideanPseudoscalar_univ,
    cliffordPolynomialCoordinate_scalarMonogenicPart k p (T := ∅) (by simp),
    cliffordPolynomialCoordinate_scalarMonogenicPart k p hN, ite_eq_left rfl, ite_eq_right hN0, smul_zero,
    zero_add, smul_smul]

/-- `k + n − 2 > 0` for `n ≥ 3`. -/
theorem angularShift_pos (hn : 3 ≤ n) (k : ℕ) : (0 : ℝ) < k + n - 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- **The family `Ψ_{a + b e_N}` is two-dimensional and its nonzero members are injective**,
`n ≥ 3`: `Ψ_{a + b e_N} p = 0` forces `p = 0` or `a = b = 0`. -/
theorem eq_zero_of_scalarMonogenicPartMul_eq_zero (hn : 3 ≤ n) {k : ℕ} {a b : ℝ}
    {p : MvPolynomial (Fin n) ℝ}
    (h : scalarMonogenicPartMul n k
      (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) p = 0) :
    p = 0 ∨ (a = 0 ∧ b = 0) := by
  have h0 := cliffordPolynomialCoordinate_scalarMonogenicPartMul_empty hn k a b p
  have hN := cliffordPolynomialCoordinate_scalarMonogenicPartMul_univ hn k a b p
  rw [h, map_zero, Pi.zero_apply, eq_comm, smul_eq_zero, mul_eq_zero] at h0 hN
  have hc := (angularShift_pos hn k).ne'
  tauto

/-! ## Schur's lemma on the real harmonics, and the coordinates of an equivariant map -/

/-- The restriction to `L²(σ)` of the real harmonics of degree `k`, a linear equivalence onto
`sphericalHarmonicLp n k`, `n ≥ 1`. -/
def scalarHarmonicLpEquiv (hn : 0 < n) (k : ℕ) :
    scalarHarmonicSubmodule n k ≃ₗ[ℝ] sphericalHarmonicLp n k :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (sphericalHarmonicLp n k)
      (sphereRestrictLp n ∘ₗ (scalarHarmonicSubmodule n k).subtype) fun p => ⟨p, p.2, rfl⟩)
    ⟨fun p q hpq => Subtype.ext (eq_of_sphereRestrictLp_eq hn p.2 q.2
        (congrArg Subtype.val hpq)),
      fun f => by
        obtain ⟨f, p, hp, rfl⟩ := f
        exact ⟨⟨p, hp⟩, rfl⟩⟩

/-- Unfolding `scalarHarmonicLpEquiv`. -/
theorem scalarHarmonicLpEquiv_apply (hn : 0 < n) (k : ℕ) (p : scalarHarmonicSubmodule n k) :
    ((scalarHarmonicLpEquiv hn k p : sphericalHarmonicLp n k) : Lp ℝ 2 (sphereMeasure n)) =
      sphereRestrictLp n p :=
  rfl

/-- **Schur's lemma for the real harmonics, on polynomials**, `n ≥ 3`: a linear map `q` of real
polynomials mapping `H_k` into itself and commuting there with `p ↦ p ∘ A_s` for every
`s ∈ Spin(n)` is a real multiple of the identity on `H_k`:
`exists_eq_smul_of_specialOrthogonal_commute` transported through restriction to the sphere,
`Spin(n)` reaching all of `SO(n)`. -/
theorem exists_eq_smul_of_scalarOrthogonal_commute (hn : 3 ≤ n) {k : ℕ}
    (q : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hq : ∀ p ∈ scalarHarmonicSubmodule n k, q p ∈ scalarHarmonicSubmodule n k)
    (hcomm : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ p ∈ scalarHarmonicSubmodule n k,
      q (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p) =
        scalarOrthogonalAction (spinOrthogonal s)⁻¹ (q p)) :
    ∃ t : ℝ, ∀ p ∈ scalarHarmonicSubmodule n k, q p = t • p := by
  have hn0 : 0 < n := by omega
  set e := scalarHarmonicLpEquiv hn0 k
  set q' : scalarHarmonicSubmodule n k →ₗ[ℝ] scalarHarmonicSubmodule n k := q.restrict hq
  set E : sphericalHarmonicLp n k →ₗ[ℝ] sphericalHarmonicLp n k :=
    e.toLinearMap ∘ₗ q' ∘ₗ e.symm.toLinearMap
  have he : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) (p : scalarHarmonicSubmodule n k),
      sphericalHarmonicOrthogonal k A (e p) =
        e ⟨scalarOrthogonalAction A p, scalarOrthogonalAction_mem_scalarHarmonicSubmodule A p.2⟩ :=
    fun A p => Subtype.ext (sphereOrthogonalLp_sphereRestrictLp A p)
  have hE : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ f, E (sphericalHarmonicOrthogonal k A f) = sphericalHarmonicOrthogonal k A (E f) := by
    intro A hA f
    obtain ⟨p, rfl⟩ := e.surjective f
    obtain ⟨s, hs⟩ := exists_spinOrthogonal_eq A⁻¹ (det_inv_orthogonal_eq_one hA)
    have hAs : A = (spinOrthogonal s)⁻¹ := by rw [hs, inv_inv]
    simp only [E, LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.symm_apply_apply]
    congr 1
    apply Subtype.ext
    simp only [q', LinearMap.restrict_apply]
    rw [hAs]
    exact hcomm s p p.2
  obtain ⟨t, ht⟩ := exists_eq_smul_of_specialOrthogonal_commute hn E hE
  refine ⟨t, fun p hp => ?_⟩
  have h := ht (e ⟨p, hp⟩)
  simp only [E, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    ← map_smul] at h
  exact congrArg Subtype.val (e.injective h)

/-- **The `e_N` coordinate of `s f(s̄ x s) s̄` is the rotated `e_N` coordinate of `f`**: `e_N`
commutes with `s`, so `[s g s̄ ē_N]_∅ = [s g ē_N s̄]_∅ = [g ē_N]_∅`. -/
theorem cliffordPolynomialCoordinate_spinConj_univ (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    cliffordPolynomialCoordinate n (spinConj s f) Finset.univ =
      scalarOrthogonalAction (spinOrthogonal s)⁻¹
        (cliffordPolynomialCoordinate n f Finset.univ) := by
  have hcomm : Commute (star (s : EuclideanCliffordAlgebra n))
      (cliffordConj (euclideanPseudoscalar n)) := by
    rw [cliffordConj_euclideanPseudoscalar]
    refine Commute.smul_right ?_ _
    rw [← spinGroup.coe_star]
    exact (commute_euclideanPseudoscalar_of_mem_even' (spinGroup.mem_even (star s).2)).symm
  rw [← cliffordPolynomialCoordinate_polynomialRightMul_cliffordConj_empty, spinConj_apply,
    ← polynomialRightMul_mul, hcomm.eq, polynomialRightMul_mul,
    ← spinActionLinear_polynomialRightMul, cliffordPolynomialCoordinate_spinConj_empty,
    cliffordPolynomialCoordinate_polynomialRightMul_cliffordConj_empty]

/-- The coordinates of a homogeneous harmonic Clifford polynomial are real harmonics. -/
theorem cliffordPolynomialCoordinate_mem_scalarHarmonicSubmodule {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousHarmonicSubmodule n k) (T : Finset (Fin n)) :
    cliffordPolynomialCoordinate n f T ∈ scalarHarmonicSubmodule n k := by
  obtain ⟨h₁, h₂⟩ := (mem_homogeneousHarmonicSubmodule f).1 hf
  exact (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate h₁ T,
    PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate h₂ T⟩

/-- A coordinate of an equivariant map is a scalar on `H_k`, `n ≥ 3`, for the coordinates `∅` and
`N` that the conjugation action rotates without mixing. -/
theorem exists_coordinate_eq_smul_of_spin_equivariant (hn : 3 ≤ n) {k : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n)
    (hT : ∀ p ∈ scalarHarmonicSubmodule n k, T p ∈ homogeneousHarmonicSubmodule n k)
    (hTs : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ p ∈ scalarHarmonicSubmodule n k,
      spinConj s (T p) = T (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p))
    {S : Finset (Fin n)} (hS : S = ∅ ∨ S = Finset.univ) :
    ∃ t : ℝ, ∀ p ∈ scalarHarmonicSubmodule n k, cliffordPolynomialCoordinate n (T p) S = t • p := by
  have hrot : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f : CliffordPolynomial n,
      cliffordPolynomialCoordinate n (spinConj s f) S =
        scalarOrthogonalAction (spinOrthogonal s)⁻¹ (cliffordPolynomialCoordinate n f S) := by
    rcases hS with rfl | rfl
    · exact fun s f => cliffordPolynomialCoordinate_spinConj_empty s f
    · exact cliffordPolynomialCoordinate_spinConj_univ
  exact exists_eq_smul_of_scalarOrthogonal_commute hn
    ((LinearMap.proj S).comp ((cliffordPolynomialCoordinate n).comp T))
    (fun p hp => cliffordPolynomialCoordinate_mem_scalarHarmonicSubmodule (hT p hp) S)
    (fun s p hp => by
      change cliffordPolynomialCoordinate n (T _) S = _
      rw [← hTs s p hp, hrot]
      rfl)

/-- **Every `Spin(n)`-equivariant map `H_k → H_k(Cl_{0,n})` matches some `Ψ_{a + b e_N}` in the
scalar and `e_N` coordinates**, `n ≥ 3`: if `T(p ∘ A_s) = s T(p)(s̄ x s) s̄` for every
`s ∈ Spin(n)` [DSS92, II.1.11.1, p. 208] and real harmonic `p` of degree `k`, there are `a`, `b`
with `[T p]_∅ = [Ψ_{a + b e_N} p]_∅` and `[T p]_N = [Ψ_{a + b e_N} p]_N` for every such `p`. -/
theorem exists_coordinate_eq_of_spin_equivariant (hn : 3 ≤ n) {k : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n)
    (hT : ∀ p ∈ scalarHarmonicSubmodule n k, T p ∈ homogeneousHarmonicSubmodule n k)
    (hTs : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ p ∈ scalarHarmonicSubmodule n k,
      spinConj s (T p) = T (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p)) :
    ∃ a b : ℝ, ∀ p ∈ scalarHarmonicSubmodule n k,
      cliffordPolynomialCoordinate n (T p) ∅ = cliffordPolynomialCoordinate n
        (scalarMonogenicPartMul n k
          (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) p) ∅ ∧
      cliffordPolynomialCoordinate n (T p) Finset.univ = cliffordPolynomialCoordinate n
        (scalarMonogenicPartMul n k
          (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) p)
          Finset.univ := by
  obtain ⟨t₀, ht₀⟩ := exists_coordinate_eq_smul_of_spin_equivariant hn T hT hTs (Or.inl rfl)
  obtain ⟨t₁, ht₁⟩ := exists_coordinate_eq_smul_of_spin_equivariant hn T hT hTs (Or.inr rfl)
  have hc := (angularShift_pos hn k).ne'
  refine ⟨t₀ / (k + n - 2), t₁ / (k + n - 2), fun p hp => ⟨?_, ?_⟩⟩
  · rw [ht₀ p hp, cliffordPolynomialCoordinate_scalarMonogenicPartMul_empty hn,
      div_mul_cancel₀ _ hc]
  · rw [ht₁ p hp, cliffordPolynomialCoordinate_scalarMonogenicPartMul_univ hn,
      div_mul_cancel₀ _ hc]

/-! ## The commutant of the action on `M_k` -/

private theorem neg_one_pow_mul_self (m : ℕ) : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- **`D(e_N f) = (−1)^{n−1} e_N D f`**: `eᵢ e_N = (−1)^{n−1} e_N eᵢ`. -/
theorem polynomialDirac_euclideanPseudoscalar_smul (f : CliffordPolynomial n) :
    polynomialDirac (euclideanPseudoscalar n • f) =
      ((-1 : ℝ) ^ (n - 1) • euclideanPseudoscalar n) • polynomialDirac f := by
  refine polynomialDirac_smul_of_gen_mul (fun i => ?_) f
  have h := euclideanPseudoscalar_mul_gen (n := n) i
  rw [smul_mul_assoc, h, smul_smul, neg_one_pow_mul_self, one_smul]

/-- `eᵢ (a + b e_N) = (a + (−1)^{n−1} b e_N) eᵢ`. -/
theorem gen_mul_add_smul_euclideanPseudoscalar (a b : ℝ) (i : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) =
      (algebraMap ℝ (EuclideanCliffordAlgebra n) a +
          b • ((-1 : ℝ) ^ (n - 1) • euclideanPseudoscalar n)) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  have h := euclideanPseudoscalar_mul_gen (n := n) i
  rw [mul_add, add_mul, Algebra.commutes, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h,
    smul_smul, smul_smul, mul_assoc, neg_one_pow_mul_self, mul_one]

/-- **Left multiplication by `a + b e_N` maps `M_k` into itself**, for every `n`. -/
theorem add_smul_euclideanPseudoscalar_smul_mem (a b : ℝ) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) • f ∈
      homogeneousMonogenicSubmodule n k := by
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule f).1 hf
  refine (mem_homogeneousMonogenicSubmodule _).2
    ⟨(homogeneousCliffordSubmodule n k).smul_mem _ hhom, ?_⟩
  unfold PolynomialMonogenic at hmono ⊢
  rw [polynomialDirac_smul_of_gen_mul (gen_mul_add_smul_euclideanPseudoscalar a b) f, hmono,
    smul_zero]

/-- **Left multiplication by `a + b e_N` commutes with the action and with right
multiplication**: an element of the commutant of `M_k`, for every `n`. -/
theorem add_smul_euclideanPseudoscalar_commute (a b : ℝ)
    (s : spinGroup (euclideanQuadraticForm n)) (c : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    spinActionLinear s
        ((algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) • f) =
      (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) •
        spinActionLinear s f ∧
    polynomialRightMul c
        ((algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) • f) =
      (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) •
        polynomialRightMul c f :=
  ⟨spinActionLinear_smul_of_commute s (commute_spinGroup_add_smul_euclideanPseudoscalar s a b) f,
    polynomialRightMul_smul c _ f⟩

/-- `e_N Ψ p = Ψ p e_N`: the values of `Ψ p` are scalar plus bivector, hence even. -/
theorem euclideanPseudoscalar_smul_scalarMonogenicPart (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    euclideanPseudoscalar n • scalarMonogenicPart n k p =
      polynomialRightMul (euclideanPseudoscalar n) (scalarMonogenicPart n k p) := by
  have htm : ∀ (x : EuclideanCliffordAlgebra n) (q : MvPolynomial (Fin n) ℝ),
      x ∈ CliffordAlgebra.even (euclideanQuadraticForm n) →
      euclideanPseudoscalar n • CliffordPolynomial.tmul x q =
        polynomialRightMul (euclideanPseudoscalar n) (CliffordPolynomial.tmul x q) := by
    intro x q hx
    rw [polynomialRightMul_tmul, ← (commute_euclideanPseudoscalar_of_mem_even' hx).eq]
    exact TensorProduct.smul_tmul' _ _ _
  rw [scalarMonogenicPart_eq_sum, smul_add, map_add, map_smul, Finset.smul_sum, map_sum]
  congr 1
  · rw [smul_comm, CliffordPolynomial.ofMvPolynomial, htm _ _ (Subalgebra.one_mem _)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => htm _ _ (gen_mul_gen_mem_even i j)

/-- **A right-linear map of `M_k` is determined by its values on the monogenic parts of the real
harmonics**, `n ≥ 3`: `(2k + n − 2) M = ∑_T Ψ(M_T) e_T`. -/
theorem eq_of_eq_on_scalarMonogenicPart (hn : 3 ≤ n) {k : ℕ}
    (C C' : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n)
    (hC : ∀ (a : EuclideanCliffordAlgebra n), ∀ f ∈ homogeneousMonogenicSubmodule n k,
      C (polynomialRightMul a f) = polynomialRightMul a (C f))
    (hC' : ∀ (a : EuclideanCliffordAlgebra n), ∀ f ∈ homogeneousMonogenicSubmodule n k,
      C' (polynomialRightMul a f) = polynomialRightMul a (C' f))
    (h : ∀ p ∈ scalarHarmonicSubmodule n k,
      C (scalarMonogenicPart n k p) = C' (scalarMonogenicPart n k p))
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousMonogenicSubmodule n k) : C f = C' f := by
  have hn0 : 0 < n := by omega
  have hc : (2 * k + n - 2 : ℝ) ≠ 0 := by
    have := angularShift_pos hn k
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hfH := mem_homogeneousHarmonicSubmodule_of_mem_homogeneousMonogenic hf
  have hdecomp : ((2 * k + n - 2 : ℝ)) • f =
      ∑ T, polynomialRightMul (euclideanCliffordBasis n T)
        (scalarMonogenicPart n k (cliffordPolynomialCoordinate n f T)) := by
    rw [← polynomialAngularShift_of_mem_homogeneousMonogenic hf]
    conv_lhs => rw [← sum_tmul_cliffordPolynomialCoordinate f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [scalarMonogenicPart_apply, ← polynomialAngularShift_polynomialRightMul,
      CliffordPolynomial.ofMvPolynomial, polynomialRightMul_tmul, one_mul]
  have hmem : ∀ T, scalarMonogenicPart n k (cliffordPolynomialCoordinate n f T) ∈
      homogeneousMonogenicSubmodule n k := fun T =>
    scalarMonogenicPart_mem hn0 (cliffordPolynomialCoordinate_mem_scalarHarmonicSubmodule hfH T)
  have key : C (((2 * k + n - 2 : ℝ)) • f) = C' (((2 * k + n - 2 : ℝ)) • f) := by
    rw [hdecomp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hC _ _ (hmem T), hC' _ _ (hmem T),
      h _ (cliffordPolynomialCoordinate_mem_scalarHarmonicSubmodule hfH T)]
  rw [map_smul, map_smul] at key
  exact smul_right_injective _ hc key

/-- **The commutant of the action on `M_k`, in the scalar and `e_N` coordinates**, `n ≥ 3`: if
`C` maps `M_k` into itself, commutes there with every `L(s)` [DSS92, II.1.11.1, p. 208] and with
right multiplication, then `p ↦ C(Ψ p)` is equivariant, and some `a + b e_N` has
`[C(Ψ p)]_∅ = [(a + b e_N) Ψ p]_∅` and `[C(Ψ p)]_N = [(a + b e_N) Ψ p]_N` for every real
harmonic `p` of degree `k`; by `eq_of_eq_on_scalarMonogenicPart` the values `C(Ψ p)` determine
`C` on `M_k`. -/
theorem exists_coordinate_eq_of_commute_spinActionLinear (hn : 3 ≤ n) {k : ℕ}
    (C : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n)
    (hCM : ∀ f ∈ homogeneousMonogenicSubmodule n k, C f ∈ homogeneousMonogenicSubmodule n k)
    (hCL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ homogeneousMonogenicSubmodule n k,
      C (spinActionLinear s f) = spinActionLinear s (C f))
    (hCR : ∀ (a : EuclideanCliffordAlgebra n), ∀ f ∈ homogeneousMonogenicSubmodule n k,
      C (polynomialRightMul a f) = polynomialRightMul a (C f)) :
    ∃ a b : ℝ, ∀ p ∈ scalarHarmonicSubmodule n k,
      cliffordPolynomialCoordinate n (C (scalarMonogenicPart n k p)) ∅ =
        cliffordPolynomialCoordinate n
          ((algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) •
            scalarMonogenicPart n k p) ∅ ∧
      cliffordPolynomialCoordinate n (C (scalarMonogenicPart n k p)) Finset.univ =
        cliffordPolynomialCoordinate n
          ((algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) •
            scalarMonogenicPart n k p) Finset.univ := by
  have hn0 : 0 < n := by omega
  have hmem : ∀ p ∈ scalarHarmonicSubmodule n k,
      scalarMonogenicPart n k p ∈ homogeneousMonogenicSubmodule n k := fun p hp =>
    scalarMonogenicPart_mem hn0 hp
  obtain ⟨a, b, hab⟩ := exists_coordinate_eq_of_spin_equivariant hn (C ∘ₗ scalarMonogenicPart n k)
    (fun p hp => mem_homogeneousHarmonicSubmodule_of_mem_homogeneousMonogenic (hCM _ (hmem p hp)))
    (fun s p hp => by
      have h1 := spinConj_scalarMonogenicPartMul k s (Commute.one_right _) p
      rw [scalarMonogenicPartMul_apply, scalarMonogenicPartMul_apply, polynomialRightMul_one,
        polynomialRightMul_one] at h1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, spinConj_apply, ← hCL s _ (hmem p hp),
        ← hCR _ _ (spinActionLinear_mem_homogeneousMonogenicSubmodule s (hmem p hp)),
        ← spinConj_apply, h1])
  refine ⟨a, b, fun p hp => ?_⟩
  have hlr : (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) •
      scalarMonogenicPart n k p = scalarMonogenicPartMul n k
        (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) p := by
    rw [scalarMonogenicPartMul_apply, polynomialRightMul_add_smul_euclideanPseudoscalar,
      add_smul, smul_assoc, algebraMap_smul, euclideanPseudoscalar_smul_scalarMonogenicPart]
  rw [hlr]
  exact hab p hp

end CliffordAnalysis
