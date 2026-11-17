/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.MonogenicProjectionExpansion
public import CliffordAnalysis.Spherical.Kelvin
public import CliffordAnalysis.Spherical.MonogenicKernel
public import CliffordAnalysis.Spherical.PolynomialCliffordHermiteMonogenic
public import ClassicalAnalysis.DiracWeylCasimir

/-!
# The monogenic projection through the inversion

With `ρ = |x|²` and the inversion `I f(x) = x/|x|ⁿ · f(x/|x|²)` (`smoothInversion`,
`I² = −1`), this file proves the inversion formula of [BDeSES08, Theorem 2]: for `f ∈ P_k`,

`C_k π_M(f) = |x|^{n+2k−2} x · f(∂)(x/|x|ⁿ)`, `C_k = (−1)^{k+1} (n + 2k − 2)(n + 2k − 4)⋯(n + 2)n`

(`inversionConstant_smul_realize_monogenicProjection`), `f(∂)` substituting `∂ᵢ` for `xᵢ` with the
Clifford coefficients on the right (`polynomialPartialSubstitution`).

* `smoothInversion_realize_of_mem` — `I f = x/|x|^{n+2d} · f` for `f` homogeneous of degree `d`.
* `smoothPartial_smoothInversion_realize_apply` — **(3)**:
  `∂ᵢ I(f) = −(n + 2d) xᵢ |x|^{−(n+2d+2)} x f + |x|^{−(n+2d)} (eᵢ f + x ∂ᵢ f)`;
  `smoothPartial_smoothInversion_realize` — hence `∂ᵢ I(f) = −I(Bᵢ f)` off the origin, with
  `Bᵢ f = (n + 2d) xᵢ f + x(x ∂ᵢ f + eᵢ f)` (`polynomialInversionStep`).
* `smoothInversion_smoothPartial_smoothInversion` — **(4)**, `I[∂ᵢ I(f)] = Bᵢ f`.
* `polynomialInversionStep_eq_smul_monogenicProjection` — **the Lemma**: for `f ∈ M_d`,
  `Bᵢ f = (n + 2d) π_M(xᵢ f)`, `Bᵢ f` being monogenic (`dirac_mul_inversionStep`).
* `monogenicProjection_coordinate_monogenicProjection` — `π_M(xᵢ π_M g) = π_M(xᵢ g)`.

The signs differ from the printed ones: (4) and the Lemma are printed with `−(m + 2k − 2)` and
`c_k` with `(−1)ᵏ`, because the printed proof uses `I I = 1` where `I² = −1`; the printed forms
fail (`not_smoothInversion_smoothPartial_printed`, …).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

open CliffordPolynomial (tmul_mem_homogeneous)

variable {n : ℕ}

/-! ## The operator `Bᵢ` -/

variable (n) in
/-- **`Bᵢ = xᵢ(2E + n) + x²∂ᵢ + x eᵢ`** on Clifford polynomials: for `f` homogeneous of degree
`d`, `Bᵢ f = (n + 2d) xᵢ f + x(x ∂ᵢ f + eᵢ f)`. -/
abbrev polynomialInversionStep (i : Fin n) : Module.End ℝ (CliffordPolynomial n) :=
  (polynomialDiracWeyl n).inversionStep i

/-- `Bᵢ f = (n + 2d) xᵢ f + x(x ∂ᵢ f) + x(eᵢ f)` for `f` homogeneous of degree `d`. -/
theorem polynomialInversionStep_apply_of_mem {d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) (i : Fin n) :
    polynomialInversionStep n i f =
      ((n : ℝ) + 2 * d) • polynomialCoordinateMultiplication i f +
        polynomialPosition (polynomialPosition (polynomialPartialDerivative i f)) +
        polynomialPosition (euclideanCliffordGenerator i • f) := by
  have hE : (polynomialDiracWeyl n).euler f = (d : ℝ) • f := by
    rw [polynomialDiracWeyl_euler]
    change polynomialEuler f = _
    rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hf, Nat.cast_smul_eq_nsmul]
  simp only [polynomialInversionStep, DiracWeylSystem.inversionStep, LinearMap.add_apply,
    Module.End.mul_apply, polynomialDiracWeyl_pos, polynomialDiracWeyl_G_apply,
    polynomialDiracWeyl_X_apply, polynomialDiracWeyl_D_apply]
  have h2 : (2 : Module.End ℝ (CliffordPolynomial n)) ((polynomialDiracWeyl n).euler f) +
      (n : Module.End ℝ (CliffordPolynomial n)) f = ((n : ℝ) + 2 * d) • f := by
    rw [hE, show (2 : Module.End ℝ (CliffordPolynomial n)) = ((2 : ℕ) : Module.End ℝ _) from rfl,
      Module.End.natCast_apply, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    module
  rw [h2, LinearMap.map_smul_of_tower]
  rfl

/-- `x ∂ᵢ f` has the degree of `f`. -/
theorem polynomialPosition_partialDerivative_mem {d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) (i : Fin n) :
    polynomialPosition (polynomialPartialDerivative i f) ∈ homogeneousCliffordSubmodule n d := by
  rcases d with _ | d
  · rw [polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i hf]
    simp only [show polynomialPosition (0 : CliffordPolynomial n) = 0 from map_zero _]
    exact zero_mem _
  · simpa using
      polynomialPosition_mem_homogeneous (polynomialPartialDerivative_mem_homogeneous i hf)

/-- `Bᵢ` raises the degree by one. -/
theorem polynomialInversionStep_mem {d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) (i : Fin n) :
    polynomialInversionStep n i f ∈ homogeneousCliffordSubmodule n (d + 1) := by
  rw [polynomialInversionStep_apply_of_mem hf]
  refine add_mem (add_mem (Submodule.smul_of_tower_mem _ _ ?_) ?_) ?_
  · exact polynomialCoordinateMultiplication_mem_homogeneous i hf
  · exact polynomialPosition_mem_homogeneous (polynomialPosition_partialDerivative_mem hf i)
  · exact polynomialPosition_mem_homogeneous (Submodule.smul_mem _ _ hf)

/-- **`Bᵢ` maps `M_d` to `M_{d+1}`**: `∂ Bᵢ = B'ᵢ ∂` (`dirac_mul_inversionStep`). -/
theorem polynomialInversionStep_mem_monogenic {d : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n d) (i : Fin n) :
    polynomialInversionStep n i M ∈ homogeneousMonogenicSubmodule n (d + 1) := by
  rw [mem_homogeneousMonogenicSubmodule] at hM ⊢
  refine ⟨polynomialInversionStep_mem hM.1 i, ?_⟩
  have h := congrArg (fun T : Module.End ℝ (CliffordPolynomial n) => T M)
    ((polynomialDiracWeyl n).dirac_mul_inversionStep i)
  simp only [Module.End.mul_apply, polynomialDiracWeyl_dirac, polynomialDiracLinearMap_apply] at h
  rw [PolynomialMonogenic, h, hM.2, map_zero]

/-- **[BDeSES08, Lemma], p. 4, corrected**: for `f ∈ M_d`,
`(n + 2d) π_M(xᵢ f) = (n + 2d) xᵢ f + x(x ∂ᵢ f + eᵢ f) = Bᵢ f`. -/
theorem polynomialInversionStep_eq_smul_monogenicProjection (hn : 0 < n) {d : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n d) (i : Fin n) :
    ((n : ℝ) + 2 * d) • (homogeneousMonogenicProjectionLinearMap hn (d + 1)
        ⟨polynomialCoordinateMultiplication i M,
          polynomialCoordinateMultiplication_mem_homogeneous i
            ((mem_homogeneousMonogenicSubmodule _).mp hM).1⟩).1 =
      polynomialInversionStep n i M := by
  have hMh := ((mem_homogeneousMonogenicSubmodule _).mp hM).1
  set F : HomogeneousCliffordPolynomial n (d + 1) :=
    ⟨((n : ℝ) + 2 * d) • polynomialCoordinateMultiplication i M, Submodule.smul_of_tower_mem _ _
      (polynomialCoordinateMultiplication_mem_homogeneous i hMh)⟩ with hF
  set g : HomogeneousCliffordPolynomial n d :=
    ⟨-(polynomialPosition (polynomialPartialDerivative i M) + euclideanCliffordGenerator i • M),
      neg_mem (add_mem (polynomialPosition_partialDerivative_mem hMh i)
        (Submodule.smul_mem _ _ hMh))⟩ with hg
  have hFg : F.1 = polynomialInversionStep n i M + polynomialPosition g.1 := by
    rw [polynomialInversionStep_apply_of_mem hMh, hF, hg]
    simp only [polynomialPosition_eq_linearMap, map_neg, map_add]
    abel
  have h := (fischerComponent_of_eq_add_position hn F g
    (polynomialInversionStep_mem_monogenic hM i) hFg).1
  rw [← homogeneousMonogenicProjection_eq_fischerComponent] at h
  rw [← h, hF, ← Submodule.coe_smul_of_tower, ← map_smul]
  rfl

/-! ## The inversion of a homogeneous polynomial -/

/-- **`I f = x/|x|^{n+2d} f`** for `f` homogeneous of degree `d` ([BDeSES08, p. 3]), with
`|x|^a = ρ^{a/2}`. -/
theorem smoothInversion_realize_of_mem {d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n P) x =
      euclideanNormSq x ^ (-((n : ℝ) + 2 * d) / 2) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x) := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  change cauchyKernel n x * cliffordPolynomialRealize n P (inversionMap x) = _
  rw [inversionMap_eq_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
    cauchyKernel_eq_smul_ι, smul_mul_smul_comm, ← Real.rpow_natCast, Real.inv_rpow hρ.le,
    ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
  congr 2
  ring

/-- **[BDeSES08, (3)], p. 4**: for `f` homogeneous of degree `d` and `x ≠ 0`,
`∂ᵢ I(f) = −(n + 2d) xᵢ |x|^{−(n+2d+2)} x f + |x|^{−(n+2d)} (eᵢ f + x ∂ᵢ f)`. -/
theorem smoothPartial_smoothInversion_realize_apply {d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) (i : Fin n) :
    smoothPartial i (smoothInversion (cliffordPolynomialRealize n P)) x =
      (-((n : ℝ) + 2 * d) * x i * euclideanNormSq x ^ (-((n : ℝ) + 2 * d) / 2 - 1)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x) +
        euclideanNormSq x ^ (-((n : ℝ) + 2 * d) / 2) •
          (euclideanCliffordGenerator i * cliffordPolynomialRealize n P x +
            CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) := by
  have heq : Set.EqOn (smoothInversion (cliffordPolynomialRealize n P))
      (fun y => euclideanNormSq y ^ (-((n : ℝ) + 2 * d) / 2) •
        smoothPosition (cliffordPolynomialRealize n P) y) {0}ᶜ := fun y hy => by
    rw [smoothInversion_realize_of_mem hP hy]
    rfl
  have hdiff : ∀ Q : CliffordPolynomial n, DifferentiableAt ℝ
      (cliffordCoordinates (cliffordPolynomialRealize n Q)) x :=
    fun Q => (cliffordPolynomialRealize_smooth Q).differentiable (by simp) x
  rw [smoothPartial_eqOn_of_eqOn isOpen_compl_singleton heq i hx]
  have hpos : smoothPosition (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (polynomialPosition P) :=
    (cliffordPolynomialRealize_polynomialPosition P).symm
  rw [hpos, smoothPartial_rpow_smul_apply hx (hdiff _), ← hpos,
    smoothPartial_smoothPosition i (hdiff P), smoothPartial_cliffordPolynomialRealize]
  congr 1
  congr 1
  ring

/-- **`∂ᵢ I(f) = −I(Bᵢ f)`** off the origin, for `f` homogeneous. -/
theorem smoothPartial_smoothInversion_realize {d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) (i : Fin n) :
    smoothPartial i (smoothInversion (cliffordPolynomialRealize n P)) x =
      -smoothInversion (cliffordPolynomialRealize n (polynomialInversionStep n i P)) x := by
  have hρ : euclideanNormSq x ≠ 0 := euclideanNormSq_ne_zero hx
  rw [smoothPartial_smoothInversion_realize_apply hP hx,
    smoothInversion_realize_of_mem (polynomialInversionStep_mem hP i) hx,
    polynomialInversionStep_apply_of_mem hP, map_add, map_add, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, cliffordPolynomialRealize_polynomialCoordinateMultiplication,
    cliffordPolynomialRealize_clifford_smul, smul_eq_mul]
  set e : ℝ := -((n : ℝ) + 2 * d) / 2 - 1 with he
  have h1 : -((n : ℝ) + 2 * ((d + 1 : ℕ) : ℝ)) / 2 = e := by rw [he]; push_cast; ring
  have h2 : -((n : ℝ) + 2 * d) / 2 = e + 1 := by rw [he]; ring
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x with hX
  have hXX : ∀ w : EuclideanCliffordAlgebra n, X * (X * w) = (-euclideanNormSq x) • w := by
    intro w; rw [← mul_assoc, hX, ι_mul_ι_self, smul_mul_assoc, one_mul]
  rw [h1, h2, Real.rpow_add_one hρ]
  simp only [mul_add, mul_smul_comm, hXX]
  module

/-- **[BDeSES08, (4)], p. 4, corrected**: `I[∂ᵢ I(f)] = (n + 2d) xᵢ f + x(x ∂ᵢ f + eᵢ f) = Bᵢ f`
for `f` homogeneous of degree `d`, off the origin. -/
theorem smoothInversion_smoothPartial_smoothInversion {d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) (i : Fin n) :
    smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n P))) x =
      cliffordPolynomialRealize n (polynomialInversionStep n i P) x := by
  change cauchyKernel n x * smoothPartial i (smoothInversion (cliffordPolynomialRealize n P))
    (inversionMap x) = _
  rw [smoothPartial_smoothInversion_realize hP (inversionMap_ne_zero hx), mul_neg]
  change -(smoothInversion (smoothInversion (cliffordPolynomialRealize n
    (polynomialInversionStep n i P))) x) = _
  rw [smoothInversion_smoothInversion hx, neg_neg]

/-- **[BDeSES08, (4)], p. 4, corrected, in coordinates**: for `f` homogeneous of degree `d`
(the paper's `k − 1`) and `x ≠ 0`, `I[∂ᵢ I(f)] = (n + 2d) xᵢ f + x(x ∂ᵢ f + eᵢ f)`. -/
theorem smoothInversion_smoothPartial_smoothInversion_eq {d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) (i : Fin n) :
    smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n P))) x =
      ((n : ℝ) + 2 * d) • (x i • cliffordPolynomialRealize n P x) +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              cliffordPolynomialRealize n (polynomialPartialDerivative i P) x +
            euclideanCliffordGenerator i * cliffordPolynomialRealize n P x) := by
  rw [smoothInversion_smoothPartial_smoothInversion hP hx, polynomialInversionStep_apply_of_mem hP,
    map_add, map_add, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, cliffordPolynomialRealize_polynomialCoordinateMultiplication,
    cliffordPolynomialRealize_clifford_smul, smul_eq_mul, mul_add, add_assoc]

/-- **[BDeSES08, Lemma], p. 4, corrected**: for `f ∈ M_d` (the paper's `M_{k−1}`, `d = k − 1`),
`(n + 2d) π_M(xᵢ f) = I[∂ᵢ I(f)]` off the origin. -/
theorem smul_monogenicProjection_eq_smoothInversion (hn : 0 < n) {d : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n d) (i : Fin n)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    ((n : ℝ) + 2 * d) • cliffordPolynomialRealize n (homogeneousMonogenicProjectionLinearMap hn
        (d + 1) ⟨polynomialCoordinateMultiplication i M,
          polynomialCoordinateMultiplication_mem_homogeneous i
            ((mem_homogeneousMonogenicSubmodule _).mp hM).1⟩).1 x =
      smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n M))) x := by
  rw [smoothInversion_smoothPartial_smoothInversion ((mem_homogeneousMonogenicSubmodule _).mp hM).1
    hx, ← polynomialInversionStep_eq_smul_monogenicProjection hn hM i, map_smul]
  rfl


/-! ## Right multiplication -/

/-- Right multiplication commutes with `Bᵢ`, built from `xⱼ`, `∂ⱼ` and the left
multiplications `eⱼ`. -/
theorem polynomialRightMul_polynomialInversionStep (i : Fin n) (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialInversionStep n i f) =
      polynomialInversionStep n i (polynomialRightMul a f) := by
  set R : Module.End ℝ (CliffordPolynomial n) := polynomialRightMul a
  have hX : ∀ j, Commute R ((polynomialDiracWeyl n).X j) := fun j => LinearMap.ext fun g =>
    polynomialRightMul_polynomialCoordinateMultiplication j a g
  have hD : ∀ j, Commute R ((polynomialDiracWeyl n).D j) := fun j => LinearMap.ext fun g =>
    polynomialRightMul_polynomialPartialDerivative j a g
  have hG : ∀ j, Commute R ((polynomialDiracWeyl n).G j) := fun j => LinearMap.ext fun g =>
    polynomialRightMul_smul a _ g
  have hE : Commute R (polynomialDiracWeyl n).euler :=
    Commute.sum_right _ _ _ fun j _ => (hX j).mul_right (hD j)
  have hP : Commute R (polynomialDiracWeyl n).pos :=
    Commute.sum_right _ _ _ fun j _ => (hG j).mul_right (hX j)
  have hB : Commute R (polynomialInversionStep n i) := by
    unfold polynomialInversionStep DiracWeylSystem.inversionStep
    exact (((hX i).mul_right (((Commute.ofNat_right R 2).mul_right hE).add_right
      (Nat.cast_commute n R).symm)).add_right ((hP.mul_right hP).mul_right (hD i))).add_right
      (hP.mul_right (hG i))
  exact congrArg (fun T : Module.End ℝ (CliffordPolynomial n) => T f) hB.eq

/-! ## `f(∂)` -/

/-- The bilinear map of `f(∂)`: `(a, p) ↦ p(∂) g · a`. -/
def polynomialPartialSubstitutionBilinear (g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n →ₗ[ℝ] MvPolynomial (Fin n) ℝ →ₗ[ℝ]
      (EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  LinearMap.mk₂ ℝ
    (fun a p => (MvPolynomial.basisMonomials (Fin n) ℝ).constr ℝ
      (fun α y => smoothPartialMulti α g y * a) p)
    (fun a b p => by
      rw [← LinearMap.add_apply, ← map_add]
      congr 2
      funext α y
      simp [mul_add])
    (fun c a p => by
      rw [← LinearMap.smul_apply, ← map_smul]
      congr 2
      funext α y
      simp)
    (fun a p q => map_add _ p q)
    (fun c a p => map_smul _ c p)

/-- **`f(∂) g`**: substitute `∂ᵢ` for `xᵢ` in `f = ∑_α xᵅ a_α`, the Clifford coefficients on the
right, `f(∂) g = ∑_α ∂^α g · a_α` ([BDeSES08, p. 3]), `∂^α = ∂₀^{α₀} ⋯ ∂_{n−1}^{α_{n−1}}`
(`smoothPartialMulti`). -/
def polynomialPartialSubstitution (f : CliffordPolynomial n)
    (g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  TensorProduct.lift (polynomialPartialSubstitutionBilinear g) f

/-- `(xᵅ a)(∂) g = ∂^α g · a`. -/
theorem polynomialPartialSubstitution_tmul_monomial (a : EuclideanCliffordAlgebra n)
    (α : Fin n →₀ ℕ) (g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    polynomialPartialSubstitution (CliffordPolynomial.tmul a (MvPolynomial.monomial α 1)) g =
      fun y => smoothPartialMulti α g y * a := by
  change polynomialPartialSubstitutionBilinear g a (MvPolynomial.monomial α 1) = _
  simp only [polynomialPartialSubstitutionBilinear, LinearMap.mk₂_apply]
  rw [show (MvPolynomial.monomial α 1 : MvPolynomial (Fin n) ℝ) =
    MvPolynomial.basisMonomials (Fin n) ℝ α by simp, Module.Basis.constr_basis]

/-! ## The inversion formula -/

/-- `x^L = ∏_{i ∈ L} xᵢ` of the word of `α` is `xᵅ`. -/
theorem prod_map_X_multiIndexWord (α : Fin n →₀ ℕ) :
    ((multiIndexWord (α : Fin n → ℕ)).map (MvPolynomial.X (R := ℝ))).prod =
      MvPolynomial.monomial α 1 := by
  rw [multiIndexWord, List.flatMap, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_map]
  simp only [Function.comp_def, List.map_replicate, List.prod_replicate]
  rw [← Fin.prod_univ_def, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

/-- `∏_{i ∈ L} xᵢ` is homogeneous of degree `|L|`. -/
theorem isHomogeneous_prod_map_X (L : List (Fin n)) :
    ((L.map (MvPolynomial.X (R := ℝ))).prod).IsHomogeneous L.length := by
  induction L with
  | nil => simpa using MvPolynomial.isHomogeneous_one (Fin n) ℝ
  | cons i L ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      exact (MvPolynomial.isHomogeneous_X ℝ i).mul ih

/-- The word operator `∏_{i ∈ L} (−Bᵢ)`. -/
def inversionWordStep (L : List (Fin n)) (P : CliffordPolynomial n) : CliffordPolynomial n :=
  L.foldr (fun i Q => -polynomialInversionStep n i Q) P

/-- `∏_{i ∈ L} (−Bᵢ)` raises the degree by `|L|`. -/
theorem inversionWordStep_mem (L : List (Fin n)) {d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) :
    inversionWordStep L P ∈ homogeneousCliffordSubmodule n (d + L.length) := by
  induction L with
  | nil => simpa [inversionWordStep] using hP
  | cons i L ih =>
      have h := neg_mem (polynomialInversionStep_mem ih i)
      simpa [inversionWordStep, List.foldr_cons, ← add_assoc] using h

/-- Right multiplication commutes with `∏_{i ∈ L} (−Bᵢ)`. -/
theorem polynomialRightMul_inversionWordStep (a : EuclideanCliffordAlgebra n) (L : List (Fin n))
    (P : CliffordPolynomial n) :
    polynomialRightMul a (inversionWordStep L P) =
      inversionWordStep L (polynomialRightMul a P) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      change polynomialRightMul a (-polynomialInversionStep n i (inversionWordStep L P)) =
        -polynomialInversionStep n i (inversionWordStep L (polynomialRightMul a P))
      rw [map_neg, polynomialRightMul_polynomialInversionStep, ih]

/-- **`∂_L I(f) = I(∏_{i ∈ L}(−Bᵢ) f)`** off the origin, for `f` homogeneous. -/
theorem smoothPartialWord_smoothInversion (L : List (Fin n)) {d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) :
    Set.EqOn (smoothPartialWord L (smoothInversion (cliffordPolynomialRealize n P)))
      (smoothInversion (cliffordPolynomialRealize n (inversionWordStep L P))) {0}ᶜ := by
  induction L with
  | nil => intro y _; rfl
  | cons i L ih =>
      intro y hy
      rw [smoothPartialWord_cons, smoothPartial_eqOn_of_eqOn isOpen_compl_singleton ih i hy,
        smoothPartial_smoothInversion_realize (inversionWordStep_mem L hP) hy]
      change _ = cauchyKernel n y * cliffordPolynomialRealize n
        (-polynomialInversionStep n i (inversionWordStep L P)) (inversionMap y)
      rw [map_neg, Pi.neg_apply, mul_neg]
      rfl

/-- **The constant of the inversion formula**: `C_k = (−1)^{k+1} ∏_{j<k} (n + 2j)`. -/
def inversionConstant (n k : ℕ) : ℝ :=
  (-1) ^ (k + 1) * ∏ j ∈ Finset.range k, ((n : ℝ) + 2 * j)

/-- **The algebraic half of the inversion formula**: `∏_{i ∈ L}(−Bᵢ)(a) = −C_k π_M(x^L a)`,
`k = |L|`, by the corrected Lemma and `π_M(xᵢ π_M g) = π_M(xᵢ g)`. -/
theorem inversionWordStep_tmul_one (hn : 0 < n) (a : EuclideanCliffordAlgebra n) :
    ∀ (L : List (Fin n)) (k : ℕ) (hk : L.length = k),
      inversionWordStep L (CliffordPolynomial.tmul a 1) =
        -(inversionConstant n k • (homogeneousMonogenicProjectionLinearMap hn k
          ⟨CliffordPolynomial.tmul a (L.map MvPolynomial.X).prod,
            tmul_mem_homogeneous a (hk ▸ isHomogeneous_prod_map_X L)⟩).1) := by
  intro L
  induction L with
  | nil =>
      intro k hk
      subst hk
      rw [homogeneousMonogenicProjection_eq_sum]
      simp [inversionWordStep, inversionConstant, monogenicProjectionCoeff]
      module
  | cons i L ih =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨L.length, by simp at hk; omega⟩
      have hk' : L.length = k := by simpa using hk
      have hih := ih k hk'
      set g : HomogeneousCliffordPolynomial n k :=
        ⟨CliffordPolynomial.tmul a (L.map MvPolynomial.X).prod,
          tmul_mem_homogeneous a (hk' ▸ isHomogeneous_prod_map_X L)⟩ with hg
      change -polynomialInversionStep n i (inversionWordStep L (CliffordPolynomial.tmul a 1)) = _
      rw [hih, map_neg, LinearMap.map_smul, neg_neg,
        ← polynomialInversionStep_eq_smul_monogenicProjection hn
          (homogeneousMonogenicProjectionLinearMap hn k g).2 i,
        monogenicProjection_coordinate_monogenicProjection hn g i, smul_smul]
      have hx : (⟨polynomialCoordinateMultiplication i g.1,
          polynomialCoordinateMultiplication_mem_homogeneous i g.2⟩ :
            HomogeneousCliffordPolynomial n (k + 1)) =
          ⟨CliffordPolynomial.tmul a ((i :: L).map MvPolynomial.X).prod,
            tmul_mem_homogeneous a (hk ▸ isHomogeneous_prod_map_X (i :: L))⟩ := by
        apply Subtype.ext
        simp only [hg]
        rw [polynomialCoordinateMultiplication_tmul, List.map_cons, List.prod_cons]
      have hc : inversionConstant n k * ((n : ℝ) + 2 * k) = -inversionConstant n (k + 1) := by
        simp only [inversionConstant, Finset.prod_range_succ, pow_succ]
        ring
      rw [hx, hc, neg_smul]

/-- `x/|x|ⁿ` is the inversion of `1`. -/
theorem cauchyKernel_eq_smoothInversion_one :
    cauchyKernel n =
      smoothInversion (cliffordPolynomialRealize n (CliffordPolynomial.tmul 1 1)) := by
  funext y
  change _ = cauchyKernel n y * cliffordPolynomialRealize n (CliffordPolynomial.tmul 1 1)
    (inversionMap y)
  rw [cliffordPolynomialRealize_tmul, map_one, one_smul, mul_one]

/-- On a monomial: `(xᵅ a)(∂)(x/|x|ⁿ) = I(−C_k π_M(xᵅ a))` off the origin, `|α| = k`. -/
theorem polynomialPartialSubstitution_monomial_cauchyKernel (hn : 0 < n) {k : ℕ}
    (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ)
    (hα : (MvPolynomial.monomial α (1 : ℝ)).IsHomogeneous k) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    polynomialPartialSubstitution (CliffordPolynomial.tmul a (MvPolynomial.monomial α 1))
        (cauchyKernel n) x =
      smoothInversion (cliffordPolynomialRealize n
        (-(inversionConstant n k • (homogeneousMonogenicProjectionLinearMap hn k
          ⟨_, tmul_mem_homogeneous a hα⟩).1))) x := by
  have hlen : (multiIndexWord (α : Fin n → ℕ)).length = k := by
    rw [length_multiIndexWord]
    have := hα (d := α) (by simp)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  have hP := tmul_mem_homogeneous (1 : EuclideanCliffordAlgebra n)
    (MvPolynomial.isHomogeneous_one (Fin n) ℝ)
  have hw := inversionWordStep_tmul_one hn a _ k hlen
  simp only [prod_map_X_multiIndexWord] at hw
  rw [polynomialPartialSubstitution_tmul_monomial]
  beta_reduce
  rw [smoothPartialMulti, cauchyKernel_eq_smoothInversion_one,
    smoothPartialWord_smoothInversion _ hP hx, ← hw]
  change cauchyKernel n x * cliffordPolynomialRealize n _ (inversionMap x) * a =
    cauchyKernel n x * cliffordPolynomialRealize n _ (inversionMap x)
  rw [mul_assoc, ← cliffordPolynomialRealize_polynomialRightMul,
    polynomialRightMul_inversionWordStep, polynomialRightMul_tmul, one_mul]


/-- **`f(∂)(x/|x|ⁿ) = I(−C_k π_M f)`** off the origin, for `f ∈ P_k`. -/
theorem polynomialPartialSubstitution_cauchyKernel (hn : 0 < n) {k : ℕ}
    (f : HomogeneousCliffordPolynomial n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    polynomialPartialSubstitution f.1 (cauchyKernel n) x =
      smoothInversion (cliffordPolynomialRealize n
        (-(inversionConstant n k • (homogeneousMonogenicProjectionLinearMap hn k f).1))) x := by
  let Λ1 : HomogeneousCliffordTensor n k →ₗ[ℝ] EuclideanCliffordAlgebra n :=
    (LinearMap.proj x).comp ((TensorProduct.lift
      (polynomialPartialSubstitutionBilinear (cauchyKernel n))).comp
        ((homogeneousCliffordInclusion n k).restrictScalars ℝ))
  let Λ2 : HomogeneousCliffordTensor n k →ₗ[ℝ] EuclideanCliffordAlgebra n :=
    (LinearMap.mulLeft ℝ (cauchyKernel n x)).comp ((LinearMap.proj (inversionMap x)).comp
      ((cliffordPolynomialRealize n).comp (-(inversionConstant n k •
        ((homogeneousMonogenicSubmodule n k).subtype.comp
          ((homogeneousMonogenicProjectionLinearMap hn k).comp
            ((homogeneousCliffordInclusion n k).rangeRestrict.restrictScalars ℝ)))))))
  have hsub : Submodule.span ℝ ((fun d => MvPolynomial.monomial d (1 : ℝ)) ''
      {d : Fin n →₀ ℕ | d.degree = k}) = MvPolynomial.homogeneousSubmodule (Fin n) ℝ k := by
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
      ← MvPolynomial.restrictSupport_eq_span]
    rfl
  have hΛ : Λ1 = Λ2 := by
    refine TensorProduct.ext' fun a p => ?_
    obtain ⟨q, hq⟩ := p
    have hq' : q ∈ Submodule.span ℝ ((fun d => MvPolynomial.monomial d (1 : ℝ)) ''
        {d : Fin n →₀ ℕ | d.degree = k}) := by rw [hsub]; exact hq
    revert hq
    induction hq' using Submodule.span_induction with
    | mem q hmem =>
        intro hq
        obtain ⟨α, hα, rfl⟩ := hmem
        have hq2 : (MvPolynomial.monomial α (1 : ℝ)).IsHomogeneous k := hq
        change polynomialPartialSubstitution (CliffordPolynomial.tmul a
            (MvPolynomial.monomial α 1)) (cauchyKernel n) x =
          cauchyKernel n x * cliffordPolynomialRealize n (-(inversionConstant n k •
            (homogeneousMonogenicProjectionLinearMap hn k ⟨CliffordPolynomial.tmul a
              (MvPolynomial.monomial α 1), tmul_mem_homogeneous a hq2⟩).1)) (inversionMap x)
        rw [polynomialPartialSubstitution_monomial_cauchyKernel hn a α hq2 hx]
        rfl
    | zero =>
        intro hq
        rw [show (⟨0, hq⟩ : ScalarHomogeneousPolynomial n k) = 0 from rfl, TensorProduct.tmul_zero,
          map_zero, map_zero]
    | add q r hq' hr' ihq ihr =>
        intro h
        rw [show (⟨q + r, h⟩ : ScalarHomogeneousPolynomial n k) =
          ⟨q, hsub.le hq'⟩ + ⟨r, hsub.le hr'⟩ from rfl, TensorProduct.tmul_add, map_add, map_add,
          ihq, ihr]
    | smul c q hq' ihq =>
        intro h
        rw [show (⟨c • q, h⟩ : ScalarHomogeneousPolynomial n k) = c • ⟨q, hsub.le hq'⟩ from rfl,
          TensorProduct.tmul_smul, map_smul, map_smul, ihq]
  obtain ⟨t, ht⟩ := f.2
  have h := LinearMap.congr_fun hΛ t
  have hf : (homogeneousCliffordInclusion n k).rangeRestrict t = f := Subtype.ext ht
  change polynomialPartialSubstitution (homogeneousCliffordInclusion n k t) (cauchyKernel n) x =
    cauchyKernel n x * cliffordPolynomialRealize n (-(inversionConstant n k •
      (homogeneousMonogenicProjectionLinearMap hn k
        ((homogeneousCliffordInclusion n k).rangeRestrict t)).1)) (inversionMap x) at h
  rw [ht, hf] at h
  exact h


/-- `π_M f` is homogeneous of degree `k`. -/
theorem homogeneousMonogenicProjection_mem (hn : 0 < n) {k : ℕ}
    (f : HomogeneousCliffordPolynomial n k) :
    (homogeneousMonogenicProjectionLinearMap hn k f).1 ∈ homogeneousCliffordSubmodule n k :=
  ((mem_homogeneousMonogenicSubmodule _).mp (homogeneousMonogenicProjectionLinearMap hn k f).2).1

/-- **`I[f(∂) I(1)] = C_k π_M(f)`** off the origin ([BDeSES08, proof of Theorem 2], p. 4). -/
theorem smoothInversion_polynomialPartialSubstitution (hn : 0 < n) {k : ℕ}
    (f : HomogeneousCliffordPolynomial n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (polynomialPartialSubstitution f.1 (cauchyKernel n)) x =
      inversionConstant n k • cliffordPolynomialRealize n
        (homogeneousMonogenicProjectionLinearMap hn k f).1 x := by
  change cauchyKernel n x * polynomialPartialSubstitution f.1 (cauchyKernel n) (inversionMap x) = _
  rw [polynomialPartialSubstitution_cauchyKernel hn f (inversionMap_ne_zero hx)]
  change smoothInversion (smoothInversion (cliffordPolynomialRealize n _)) x = _
  rw [smoothInversion_smoothInversion hx, map_neg, map_smul]
  simp

/-- **[BDeSES08, Theorem 2], p. 4, corrected**: for `f ∈ P_k` and `x ≠ 0`,
`C_k π_M(f)(x) = |x|^{n+2k−2} x f(∂)(x/|x|ⁿ)`, `C_k = (−1)^{k+1} (n + 2k − 2)⋯(n + 2)n`. -/
theorem inversionConstant_smul_realize_monogenicProjection (hn : 0 < n) {k : ℕ}
    (f : HomogeneousCliffordPolynomial n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    inversionConstant n k • cliffordPolynomialRealize n
        (homogeneousMonogenicProjectionLinearMap hn k f).1 x =
      euclideanNormSq x ^ (((n : ℝ) + 2 * k - 2) / 2) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          polynomialPartialSubstitution f.1 (cauchyKernel n) x) := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have hQ : -(inversionConstant n k • (homogeneousMonogenicProjectionLinearMap hn k f).1) ∈
      homogeneousCliffordSubmodule n k :=
    neg_mem (Submodule.smul_of_tower_mem _ _ (homogeneousMonogenicProjection_mem hn f))
  rw [polynomialPartialSubstitution_cauchyKernel hn f hx, smoothInversion_realize_of_mem hQ hx,
    mul_smul_comm, ← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul, smul_smul, smul_smul,
    map_neg, map_smul]
  have hexp : euclideanNormSq x ^ (((n : ℝ) + 2 * k - 2) / 2) *
      euclideanNormSq x ^ (-((n : ℝ) + 2 * k) / 2) * -euclideanNormSq x = -1 := by
    rw [← Real.rpow_add hρ, show ((n : ℝ) + 2 * k - 2) / 2 + -((n : ℝ) + 2 * k) / 2 =
      -1 by ring, Real.rpow_neg_one]
    field_simp
  rw [hexp]
  simp

/-! ## The printed forms -/

/-- The standard basis vector `eᵢ` is not zero. -/
theorem standardBasisVector_ne_zero (i : Fin n) : standardBasisVector i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [standardBasisVector] at this

/-- The value of `I[∂ᵢ I(1)]` at `eᵢ`: `n − 1`. -/
theorem smoothInversion_smoothPartial_smoothInversion_one (i : Fin n) :
    smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n
        (CliffordPolynomial.tmul 1 1)))) (standardBasisVector i) =
      ((n : ℝ) - 1) • (1 : EuclideanCliffordAlgebra n) := by
  have h1 : CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1 ∈
      homogeneousCliffordSubmodule n 0 :=
    tmul_mem_homogeneous 1 (MvPolynomial.isHomogeneous_one (Fin n) ℝ)
  have hx : standardBasisVector i ≠ 0 := standardBasisVector_ne_zero i
  rw [smoothInversion_smoothPartial_smoothInversion h1 hx,
    polynomialInversionStep_apply_of_mem h1,
    polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i h1]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication,
    cliffordPolynomialRealize_clifford_smul, smul_eq_mul, map_zero, Pi.zero_apply, mul_zero,
    cliffordPolynomialRealize_tmul, map_one, one_smul, mul_one]
  have hxi : standardBasisVector i i = (1 : ℝ) := by simp [standardBasisVector]
  rw [hxi, show CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
    euclideanCliffordGenerator i from rfl, euclideanCliffordGenerator_sq]
  push_cast
  module

/-- `c • 1 ≠ 0` in `Cl_{0,n}` for real `c ≠ 0`. -/
theorem real_smul_one_ne_zero {c : ℝ} (hc : c ≠ 0) : c • (1 : EuclideanCliffordAlgebra n) ≠ 0 :=
  smul_ne_zero hc euclideanClifford_one_ne_zero

/-- **[BDeSES08, (4)], p. 4, as printed**: `I[∂ᵢ I(f)] = −(m + 2k − 2) xᵢ f + x(x ∂ᵢ f + eᵢ f)`;
false at `f = 1`, `x = eᵢ`, where the left side is `n − 1` and the right side `−n − 1`. -/
theorem not_smoothInversion_smoothPartial_printed (hn : 0 < n) :
    ¬ ∀ (d : ℕ) (f : CliffordPolynomial n), f ∈ homogeneousMonogenicSubmodule n d →
      ∀ (i : Fin n) (x : EuclideanPoint n), x ≠ 0 →
        smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n f))) x =
          -((n : ℝ) + 2 * d) • (x i • cliffordPolynomialRealize n f x) +
            CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
                  cliffordPolynomialRealize n (polynomialPartialDerivative i f) x +
                euclideanCliffordGenerator i * cliffordPolynomialRealize n f x) := by
  intro h
  set i : Fin n := ⟨0, hn⟩
  have h1 : CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1 ∈
      homogeneousMonogenicSubmodule n 0 := one_mem_homogeneousMonogenicSubmodule
  have hx : standardBasisVector i ≠ 0 := standardBasisVector_ne_zero i
  have hp := h 0 _ h1 i _ hx
  rw [smoothInversion_smoothPartial_smoothInversion_one,
    polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i
      ((mem_homogeneousMonogenicSubmodule _).mp h1).1] at hp
  simp only [map_zero, Pi.zero_apply, mul_zero, zero_add, cliffordPolynomialRealize_tmul, map_one,
    one_smul, mul_one] at hp
  have hxi : standardBasisVector i i = (1 : ℝ) := by simp [standardBasisVector]
  rw [hxi, show CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
    euclideanCliffordGenerator i from rfl, euclideanCliffordGenerator_sq] at hp
  have hn' : (2 * n : ℝ) ≠ 0 := by positivity
  apply real_smul_one_ne_zero hn'
  rw [← sub_eq_zero.mpr hp]
  push_cast
  module

/-- `n π_M(x₀)(e₀) = n − 1`. -/
theorem smul_monogenicProjection_coordinate_apply (hn : 0 < n) :
    ((n : ℝ) + 2 * ((0 : ℕ) : ℝ)) • cliffordPolynomialRealize n
        (homogeneousMonogenicProjectionLinearMap hn (0 + 1)
          ⟨polynomialCoordinateMultiplication ⟨0, hn⟩ (CliffordPolynomial.tmul 1 1),
            polynomialCoordinateMultiplication_mem_homogeneous ⟨0, hn⟩
              (tmul_mem_homogeneous 1 (MvPolynomial.isHomogeneous_one (Fin n) ℝ))⟩).1
          (standardBasisVector ⟨0, hn⟩) =
      ((n : ℝ) - 1) • (1 : EuclideanCliffordAlgebra n) := by
  set i : Fin n := ⟨0, hn⟩
  have h1 : CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1 ∈
      homogeneousMonogenicSubmodule n 0 := one_mem_homogeneousMonogenicSubmodule
  have hx : standardBasisVector i ≠ 0 := standardBasisVector_ne_zero i
  exact (smul_monogenicProjection_eq_smoothInversion hn h1 i hx).trans
    (smoothInversion_smoothPartial_smoothInversion_one i)

/-- **[BDeSES08, Lemma], p. 4, as printed**: `−(m + 2k − 2) π_M(xᵢ f) = I[∂ᵢ I(f)]`; false for
`n ≥ 2` at `f = 1`, `x = e₀`. -/
theorem not_neg_smul_monogenicProjection_printed (hn : 2 ≤ n) :
    ¬ ∀ (d : ℕ) (M : CliffordPolynomial n) (hM : M ∈ homogeneousMonogenicSubmodule n d)
      (i : Fin n) (x : EuclideanPoint n), x ≠ 0 →
        -((n : ℝ) + 2 * d) • cliffordPolynomialRealize n (homogeneousMonogenicProjectionLinearMap
            (by omega) (d + 1) ⟨polynomialCoordinateMultiplication i M,
              polynomialCoordinateMultiplication_mem_homogeneous i
                ((mem_homogeneousMonogenicSubmodule _).mp hM).1⟩).1 x =
          smoothInversion (smoothPartial i
            (smoothInversion (cliffordPolynomialRealize n M))) x := by
  intro h
  have hn0 : 0 < n := by omega
  set i : Fin n := ⟨0, hn0⟩
  have h1 : CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1 ∈
      homogeneousMonogenicSubmodule n 0 := one_mem_homogeneousMonogenicSubmodule
  have hx : standardBasisVector i ≠ 0 := standardBasisVector_ne_zero i
  have hp := h 0 _ h1 i _ hx
  have hc := smul_monogenicProjection_eq_smoothInversion hn0 h1 i hx
  rw [← hc, neg_smul] at hp
  set w := ((n : ℝ) + 2 * ((0 : ℕ) : ℝ)) • cliffordPolynomialRealize n
    (homogeneousMonogenicProjectionLinearMap hn0 (0 + 1)
      ⟨polynomialCoordinateMultiplication i (CliffordPolynomial.tmul 1 1),
        polynomialCoordinateMultiplication_mem_homogeneous i
          ((mem_homogeneousMonogenicSubmodule _).mp h1).1⟩).1 (standardBasisVector i) with hw
  have hw0 : w = 0 := by
    have h2 : (2 : ℝ) • w = 0 := by rw [two_smul]; nth_rewrite 1 [← hp]; exact neg_add_cancel w
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hw0, smoothInversion_smoothPartial_smoothInversion_one] at hc
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact real_smul_one_ne_zero hn1 hc.symm

/-- **[BDeSES08, Theorem 2], p. 4, as printed**: `c_k π_M(f) = |x|^{m+2k−2} x f(∂)(x/|x|^m)` with
`c_k = (−1)ᵏ (m + 2k − 2)⋯(m + 2)m`; false for `n ≥ 2` at `k = 1`, `f = x₀`, `x = e₀`, the correct
constant being `−c_k`. -/
theorem not_inversionFormula_printed (hn : 2 ≤ n) :
    ¬ ∀ (k : ℕ) (f : HomogeneousCliffordPolynomial n k) (x : EuclideanPoint n), x ≠ 0 → 0 < k →
      ((-1) ^ k * ∏ j ∈ Finset.range k, ((n : ℝ) + 2 * j)) • cliffordPolynomialRealize n
          (homogeneousMonogenicProjectionLinearMap (by omega) k f).1 x =
        euclideanNormSq x ^ (((n : ℝ) + 2 * k - 2) / 2) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            polynomialPartialSubstitution f.1 (cauchyKernel n) x) := by
  intro h
  have hn0 : 0 < n := by omega
  set i : Fin n := ⟨0, hn0⟩
  have hx : standardBasisVector i ≠ 0 := standardBasisVector_ne_zero i
  set f : HomogeneousCliffordPolynomial n (0 + 1) :=
    ⟨polynomialCoordinateMultiplication i (CliffordPolynomial.tmul 1 1),
      polynomialCoordinateMultiplication_mem_homogeneous i
        (tmul_mem_homogeneous 1 (MvPolynomial.isHomogeneous_one (Fin n) ℝ))⟩ with hf
  have hp := h 1 f _ hx one_pos
  have hc := inversionConstant_smul_realize_monogenicProjection hn0 f hx
  have hv := smul_monogenicProjection_coordinate_apply hn0
  rw [← hc] at hp
  simp only [inversionConstant, pow_one, Finset.prod_range_one, Nat.cast_zero, mul_zero,
    add_zero, neg_mul, one_mul, zero_add, Nat.reduceAdd, even_two, Even.neg_one_pow] at hp hv
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply real_smul_one_ne_zero hn1
  rw [← hv]
  have h2 : (2 : ℝ) • ((n : ℝ) • cliffordPolynomialRealize n
      (homogeneousMonogenicProjectionLinearMap hn0 1 f).1 (standardBasisVector i)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hp]
    rw [neg_smul, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero


/-! ## The dual image of the Fischer decomposition -/

/-- `x · (−x/|x|²) = 1`: the inverse of the vector `x ≠ 0` is `−x/|x|²`, so `x/|x|² = −x⁻¹`. -/
theorem ι_mul_neg_inv_smul_ι {x : EuclideanPoint n} (hx : x ≠ 0) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        (-(euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) = 1 := by
  rw [mul_smul_comm, ι_mul_ι_self, smul_smul, show -(euclideanNormSq x)⁻¹ * -euclideanNormSq x = 1
    by field_simp [euclideanNormSq_ne_zero hx], one_smul]

/-- **`I` maps `xʲ M_k` to `x^{−j} M̃_k`** ([BDeSES08, p. 3]): `I(xʲ f) = (x/|x|²)ʲ I(f)
= (−1)ʲ x^{−j} I(f)` off the origin, for `f` homogeneous. -/
theorem smoothInversion_realize_polynomialPositionPower {l : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n l) (j : ℕ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower j P)) x =
      ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ j *
        smoothInversion (cliffordPolynomialRealize n P) x := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  rw [smoothInversion_realize_of_mem (polynomialPositionPower_mem_homogeneous j hP) hx,
    smoothInversion_realize_of_mem hP hx, cliffordPolynomialRealize_polynomialPositionPower,
    smul_pow, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ']
  congr 1
  rw [← Real.rpow_natCast, Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
  congr 1
  push_cast
  ring

/-- `∂(xʲ M) = −κⱼ x^{j−1} M` for every `j`, `κ₀ = 0`. -/
theorem polynomialDirac_polynomialPositionPower_eq {l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) (j : ℕ) :
    polynomialDirac (polynomialPositionPower j M) =
      -(positionPowerDiracConstant n l j • polynomialPositionPower (j - 1) M) := by
  rw [mem_homogeneousMonogenicSubmodule] at hM
  rcases j with _ | t
  · simpa [positionPowerDiracConstant, PolynomialMonogenic] using hM.2
  · exact polynomialDirac_polynomialPositionPower_succ hM.1 hM.2 t

/-- **The arrows of the dual diagram** ([BDeSES08, p. 3]): `∂ I(xʲ M) = −κⱼ I(x^{j+1} M)` off the
origin, for `M ∈ M_l`; `κ₀ = 0`, so `∂` kills `M̃_l`, and `κⱼ ≠ 0` for `j ≥ 1`. -/
theorem smoothDirac_smoothInversion_polynomialPositionPower {l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) (j : ℕ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac (smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower j M))) x =
      -(positionPowerDiracConstant n l j •
        smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower (j + 1) M)) x) := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have hMh := ((mem_homogeneousMonogenicSubmodule _).mp hM).1
  rw [smoothDirac_smoothInversion_apply hx
    ((cliffordPolynomialRealize_smooth _).differentiable (by simp) _),
    smoothDirac_cliffordPolynomialRealize, polynomialDirac_polynomialPositionPower_eq hM,
    map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, inversionMap_eq_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous
      (polynomialPositionPower_mem_homogeneous _ hMh),
    smoothInversion_realize_of_mem (polynomialPositionPower_mem_homogeneous _ hMh) hx,
    cliffordPolynomialRealize_polynomialPositionPower,
    cliffordPolynomialRealize_polynomialPositionPower]
  rcases j with _ | t
  · simp [positionPowerDiracConstant]
  · simp only [Nat.add_sub_cancel]
    set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x
    have hX : X * (X ^ (t + 1 + 1) * cliffordPolynomialRealize n M x) =
        (-euclideanNormSq x) • (X * (X ^ t * cliffordPolynomialRealize n M x)) := by
      rw [show X ^ (t + 1 + 1) = X ^ t * (X * X) by rw [pow_succ, pow_succ, mul_assoc],
        ι_mul_ι_self, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [hX]
    simp only [mul_neg, mul_smul_comm, smul_neg, neg_neg, smul_smul, neg_smul]
    rw [← Real.rpow_natCast, Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le]
    have e1 : euclideanNormSq x ^ (-(n : ℝ) / 2 - 1) *
        euclideanNormSq x ^ (-((l + t : ℕ) : ℝ)) =
        euclideanNormSq x ^ (-((n : ℝ) + 2 * ((l + (t + 1 + 1) : ℕ) : ℝ)) / 2) *
          euclideanNormSq x := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add_one hρ.ne']
      congr 1
      push_cast
      ring
    rw [← neg_smul]
    congr 1
    rw [← e1]
    ring

/-- `I(∑ₛ xˢ Mₛ) = ∑ₛ (x/|x|²)ˢ I(Mₛ)` off the origin, for `Mₛ ∈ M_{k−s}`. -/
theorem smoothInversion_realize_sum_polynomialPositionPower {k : ℕ}
    {M : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (k + 1), M s ∈ homogeneousMonogenicSubmodule n (k - s))
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n
        (∑ s ∈ Finset.range (k + 1), polynomialPositionPower s (M s))) x =
      ∑ s ∈ Finset.range (k + 1),
        ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s *
          smoothInversion (cliffordPolynomialRealize n (M s)) x := by
  change cauchyKernel n x * cliffordPolynomialRealize n _ (inversionMap x) = _
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => smoothInversion_realize_polynomialPositionPower
    ((mem_homogeneousMonogenicSubmodule _).mp (hM s hs)).1 s hx

/-- **The dual image of the Fischer decomposition** ([BDeSES08, p. 3]): for `f ∈ P_k`,
`I(f) = ∑ₛ (x/|x|²)ˢ I(Mₛ)`, `Mₛ ∈ M_{k−s}`, off the origin. -/
theorem smoothInversion_realize_eq_sum (hn : 0 < n) {k : ℕ}
    (f : HomogeneousCliffordPolynomial n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n f.1) x =
      ∑ s ∈ Finset.range (k + 1),
        ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s *
          smoothInversion (cliffordPolynomialRealize n (fischerComponent hn f s)) x := by
  conv_lhs => rw [← sum_fischerComponent hn f]
  exact smoothInversion_realize_sum_polynomialPositionPower (fun s hs =>
    fischerComponent_mem hn f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))) hx

/-- **The dual decomposition is direct**: off the origin, `∑ₛ (x/|x|²)ˢ I(Mₛ) = ∑ₛ (x/|x|²)ˢ I(Nₛ)`
with `Mₛ, Nₛ ∈ M_{k−s}` forces `Mₛ = Nₛ`, for `n ≥ 1`. -/
theorem eq_of_sum_smoothInversion_eq (hn : 0 < n) {k : ℕ} {M N : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (k + 1), M s ∈ homogeneousMonogenicSubmodule n (k - s))
    (hN : ∀ s ∈ Finset.range (k + 1), N s ∈ homogeneousMonogenicSubmodule n (k - s))
    (h : ∀ x : EuclideanPoint n, x ≠ 0 →
      ∑ s ∈ Finset.range (k + 1),
          ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s *
            smoothInversion (cliffordPolynomialRealize n (M s)) x =
        ∑ s ∈ Finset.range (k + 1),
          ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s *
            smoothInversion (cliffordPolynomialRealize n (N s)) x) :
    ∀ s ∈ Finset.range (k + 1), M s = N s := by
  have heq : Set.EqOn (cliffordPolynomialRealize n
        (∑ s ∈ Finset.range (k + 1), polynomialPositionPower s (M s)))
      (cliffordPolynomialRealize n
        (∑ s ∈ Finset.range (k + 1), polynomialPositionPower s (N s))) {0}ᶜ :=
    eqOn_of_smoothInversion_eqOn fun x hx => by
      rw [smoothInversion_realize_sum_polynomialPositionPower hM hx,
        smoothInversion_realize_sum_polynomialPositionPower hN hx, h x hx]
  have hcont : ∀ P : CliffordPolynomial n,
      Continuous (fun x => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x)) :=
    fun P => (cliffordPolynomialRealize_smooth P).continuous
  have hdense : Dense ({0}ᶜ : Set (EuclideanPoint n)) := by
    have : Nontrivial (EuclideanPoint n) := by
      exact ⟨⟨0, standardBasisVector ⟨0, hn⟩, (standardBasisVector_ne_zero _).symm⟩⟩
    exact dense_compl_singleton 0
  have hall := Continuous.ext_on hdense (hcont _) (hcont _)
    (fun x hx => congrArg (euclideanCliffordCoordinateEquiv n) (heq hx))
  exact homogeneousCliffordFischer_classical_unique hn hM hN
    (cliffordPolynomialRealize_injective n (funext fun x =>
      (euclideanCliffordCoordinateEquiv n).injective (congrFun hall x)))

end CliffordAnalysis
