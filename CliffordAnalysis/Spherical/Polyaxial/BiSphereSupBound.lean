/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SupBound
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialProjection

/-!
# Pointwise bounds on a product of two spheres

On `S = S^{a−1} × S^{b−1} ⊂ ℝ^{a+b}`, the projections `Π_{(k)}` of the polyaxial decomposition are
bounded pointwise by the `L₂(S)` norm, with a constant depending only on `(k)` — the estimate behind
the locally uniform convergence of the polyaxial expansion [DSS92, II.2.3, Lemma 2.3.1 and
Theorem 2.3.3, pp. 235–238], where `Π_{(k)}` acts on the sphere variables for fixed radii.

* **The scalar bound.** A real polynomial `q(x, y)` that is a spherical harmonic of degree `j` in
  `x ∈ ℝ^a` for every `y` and of degree `l` in `y ∈ ℝ^b` for every `x` satisfies
  `q(ω)² ≤ (dim H_j(a)/σ_a) (dim H_l(b)/σ_b) ∫_S q² dΣ` (`sq_eval_biSpherePoint_le`): the
  single-sphere bound `abs_scalarSphereRestrict_le` in `ω₁` for fixed `ω₂`, then in `ω₂` for every
  `η₁`, and Fubini for `dΣ = dσ_a dσ_b`.
* **The pieces.** `∂_{x_S}² = −∑_{i ∈ S} ∂ᵢ²` (`blockDirac_blockDirac`), and `∂_{x_j}² (x^σ P) = 0`,
  `E_j (x^σ P) = (k_j + σ_j) x^σ P` for `P ∈ M⁺_{(k)}`; so every coordinate of `x^σ P` is harmonic
  of degree `k₁ + σ₁` in `x` and `k₂ + σ₂` in `y` (`sliceFirst_coordinate_mem_scalarHarmonicSubmodule`,
  `sliceSecond_coordinate_mem_scalarHarmonicSubmodule`), and
  `∑_s q_s(ω)² ≤ (dim H_{k₁+σ₁}(a)/σ_a) (dim H_{k₂+σ₂}(b)/σ_b) ‖(x^σ P)|_S‖²`
  (`sum_sq_eval_biSpherePoint_piece_le`).
* **`Π_{(k)}`.** At radii `ρ₁`, `ρ₂`, `(Π_{(k)} f)(ρ₁ω₁, ρ₂ω₂) = ∑_σ ω^σ P_σ(ω)` with
  `P_σ ∈ M⁺_{(k)}` (`exists_biSphereRadialRestrictCoord_polyaxialProjection`); the pieces are mutually
  orthogonal, so each has norm at most `‖Π_{(k)} f(ρ·)|_S‖ ≤ ‖f(ρ·)|_S‖`, and
  `|(Π_{(k)} f)(ρ₁ω₁, ρ₂ω₂)| ≤ ∑_σ √(dim H_{k₁+σ₁}(a)/σ_a) √(dim H_{k₂+σ₂}(b)/σ_b) ‖f(ρ·)|_S‖`
  (`norm_biSphereRadialRestrictCoord_polyaxialProjection_le`; on `S` itself
  `norm_biSphereRestrictCoord_polyaxialProjection_le`), `|·|` the Euclidean norm of the
  coordinates.
* **Degrees.** `Π_{(k)}` keeps homogeneous polynomials homogeneous of the same degree
  (`polyaxialProjection_mem_homogeneous`), and `Π_{(k)} Q = 0` for `Q` homogeneous of degree
  `d < k₁ + k₂` (`polyaxialProjection_eq_zero_of_lt`): the pieces of degree `(k)` have degree at
  least `k₁ + k₂`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {a b : ℕ}

/-- `q(·, y)`, a polynomial on `ℝ^a`. -/
def sliceFirst (y : EuclideanPoint b) : MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] MvPolynomial (Fin a) ℝ :=
  aeval (Fin.append (fun i => X i) (fun j => C (y j)))

/-- `q(x, ·)`, a polynomial on `ℝ^b`. -/
def sliceSecond (x : EuclideanPoint a) : MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] MvPolynomial (Fin b) ℝ :=
  aeval (Fin.append (fun i => C (x i)) (fun j => X j))

theorem eval_sliceFirst (y : EuclideanPoint b) (x : EuclideanPoint a) (q : MvPolynomial (Fin (a + b)) ℝ) :
    eval x (sliceFirst y q) = eval (Fin.append x y) q := by
  have h : (aeval x).comp (sliceFirst (a := a) y) = aeval (Fin.append x y) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp [sliceFirst, Fin.append_left, Fin.append_right]
  exact congrArg (fun φ : MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] ℝ => φ q) h

theorem eval_sliceSecond (x : EuclideanPoint a) (y : EuclideanPoint b) (q : MvPolynomial (Fin (a + b)) ℝ) :
    eval y (sliceSecond x q) = eval (Fin.append x y) q := by
  have h : (aeval y).comp (sliceSecond (b := b) x) = aeval (Fin.append x y) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp [sliceSecond, Fin.append_left, Fin.append_right]
  exact congrArg (fun φ : MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] ℝ => φ q) h

theorem continuous_eval_biSpherePoint (q : MvPolynomial (Fin (a + b)) ℝ) :
    Continuous fun p : unitSphere a × unitSphere b => eval (biSpherePoint p) q :=
  (MvPolynomial.continuous_eval q).comp continuous_biSpherePoint

/-- The single-sphere bound in one variable, squared: `q(ω)² ≤ c² ∫ q² dσ` for `q ∈ H_k`. -/
theorem sq_scalarSphereRestrict_le {n k : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : q ∈ scalarHarmonicSubmodule n k) (ω : unitSphere n) :
    scalarSphereRestrict n q ω ^ 2 ≤
      sphericalHarmonicSupConst n k ^ 2 * ∫ η, scalarSphereRestrict n q η ^ 2 ∂sphereMeasure n := by
  have h := abs_scalarSphereRestrict_le hq ω
  rw [← norm_sphereRestrictLp_sq, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **The pointwise bound on `S^{a−1} × S^{b−1}`**: for `q` a spherical harmonic of degree `j` in `x` for every
`y` and of degree `l` in `y` for every `x`,
`q(ω)² ≤ (dim H_j(a)/σ_a) (dim H_l(b)/σ_b) ∫_S q² dΣ`. -/
theorem sq_eval_biSpherePoint_le {j l : ℕ} {q : MvPolynomial (Fin (a + b)) ℝ}
    (h1 : ∀ y : EuclideanPoint b, sliceFirst y q ∈ scalarHarmonicSubmodule a j)
    (h2 : ∀ x : EuclideanPoint a, sliceSecond x q ∈ scalarHarmonicSubmodule b l)
    (p : unitSphere a × unitSphere b) :
    eval (biSpherePoint p) q ^ 2 ≤
      sphericalHarmonicSupConst a j ^ 2 * sphericalHarmonicSupConst b l ^ 2 *
        ∫ p', eval (biSpherePoint p') q ^ 2 ∂biSphereMeasure a b := by
  set e₁ := euclideanSpaceEquiv a
  set e₂ := euclideanSpaceEquiv b
  have hpt : ∀ (η₁ : unitSphere a) (η₂ : unitSphere b),
      eval (biSpherePoint (η₁, η₂)) q = eval (Fin.append (e₁ η₁) (e₂ η₂)) q := fun _ _ => rfl
  -- the first block, for fixed `ω₂`
  have hA := sq_scalarSphereRestrict_le (h1 (e₂ p.2)) p.1
  have hrestr : ∀ η₁ : unitSphere a,
      scalarSphereRestrict a (sliceFirst (e₂ p.2) q) η₁ = eval (biSpherePoint (η₁, p.2)) q := fun η₁ => by
    show eval (e₁ η₁) (sliceFirst (e₂ p.2) q) = _
    rw [eval_sliceFirst, hpt]
  simp only [hrestr] at hA
  -- the second block, for every `η₁`
  have hB : ∀ η₁ : unitSphere a, eval (biSpherePoint (η₁, p.2)) q ^ 2 ≤
      sphericalHarmonicSupConst b l ^ 2 * ∫ η₂, eval (biSpherePoint (η₁, η₂)) q ^ 2 ∂sphereMeasure b :=
    fun η₁ => by
      have h := sq_scalarSphereRestrict_le (h2 (e₁ η₁)) p.2
      have hr : ∀ η₂ : unitSphere b,
          scalarSphereRestrict b (sliceSecond (e₁ η₁) q) η₂ = eval (biSpherePoint (η₁, η₂)) q :=
        fun η₂ => by
          show eval (e₂ η₂) (sliceSecond (e₁ η₁) q) = _
          rw [eval_sliceSecond, hpt]
      simpa only [hr] using h
  have hc : Continuous fun p' : unitSphere a × unitSphere b => eval (biSpherePoint p') q ^ 2 :=
    (continuous_eval_biSpherePoint q).pow 2
  have hint : Integrable (fun p' : unitSphere a × unitSphere b => eval (biSpherePoint p') q ^ 2)
      (biSphereMeasure a b) := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod : ∫ p', eval (biSpherePoint p') q ^ 2 ∂biSphereMeasure a b =
      ∫ η₁, ∫ η₂, eval (biSpherePoint (η₁, η₂)) q ^ 2 ∂sphereMeasure b ∂sphereMeasure a :=
    integral_prod _ hint
  have hc₁ : Continuous fun η₁ : unitSphere a => eval (biSpherePoint (η₁, p.2)) q ^ 2 :=
    hc.comp (Continuous.prodMk_left p.2)
  have hc₂ : Continuous fun η₁ : unitSphere a =>
      ∫ η₂, eval (biSpherePoint (η₁, η₂)) q ^ 2 ∂sphereMeasure b := by
    have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure b)
      (f := fun (η₁ : unitSphere a) (η₂ : unitSphere b) => eval (biSpherePoint (η₁, η₂)) q ^ 2)
      (by exact hc) isCompact_univ
    simpa [Measure.restrict_univ] using h
  have hmono : ∫ η₁, eval (biSpherePoint (η₁, p.2)) q ^ 2 ∂sphereMeasure a ≤
      sphericalHarmonicSupConst b l ^ 2 *
        ∫ η₁, ∫ η₂, eval (biSpherePoint (η₁, η₂)) q ^ 2 ∂sphereMeasure b ∂sphereMeasure a := by
    rw [← integral_const_mul]
    exact integral_mono (hc₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hc₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hB
  rw [hprod]
  calc eval (biSpherePoint p) q ^ 2
      ≤ sphericalHarmonicSupConst a j ^ 2 * ∫ η₁, eval (biSpherePoint (η₁, p.2)) q ^ 2 ∂sphereMeasure a := hA
    _ ≤ sphericalHarmonicSupConst a j ^ 2 * (sphericalHarmonicSupConst b l ^ 2 *
          ∫ η₁, ∫ η₂, eval (biSpherePoint (η₁, η₂)) q ^ 2 ∂sphereMeasure b ∂sphereMeasure a) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = _ := by ring

/-! ## The coordinates of the pieces `x^σ M⁺_{(k)}` are harmonic in each block -/

section Pieces

variable {n : ℕ}

/-- **The block Dirac square** `∂_{x_S}² F = −∑_{i ∈ S} ∂ᵢ² F`: the Dirac-square identity for the
derivatives `∂ᵢ` with `i ∈ S` and `0` otherwise. -/
theorem blockDirac_blockDirac (S : Finset (Fin n)) (F : CliffordPolynomial n) :
    blockDirac S (blockDirac S F) =
      -∑ i ∈ S, polynomialPartialDerivative i (polynomialPartialDerivative i F) := by
  classical
  set d : Fin n → CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
    fun i => if i ∈ S then polynomialPartialDerivative i else 0
  have hd1 : ∀ i G, d i G = if i ∈ S then polynomialPartialDerivative i G else 0 := fun i G => by
    simp only [d]; split_ifs <;> rfl
  have hd : ∀ G, euclideanDirac d G = blockDirac S G := fun G => by
    rw [blockDirac_apply]
    simp only [euclideanDirac, dirac, hd1, smul_ite, smul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have hcomm : ∀ i j G, d i (d j G) = d j (d i G) := fun i j G => by
    simp only [hd1]
    split_ifs <;> simp [polynomialPartialDerivative_comm_apply]
  have h := euclideanDirac_sq d hcomm F
  rw [hd, hd] at h
  rw [h, euclideanLaplacian, coordinateLaplacian]
  congr 1
  have h2 : ∀ i, d i (d i F) =
      if i ∈ S then polynomialPartialDerivative i (polynomialPartialDerivative i F) else 0 :=
    fun i => by simp only [hd1]; split_ifs <;> simp
  simp only [h2]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The coordinate polynomials of `∂ᵢ F` are the partial derivatives of those of `F`. -/
theorem cliffordPolynomialCoordinate_polynomialPartialDerivative (i : Fin n)
    (F : CliffordPolynomial n) (s : Finset (Fin n)) :
    cliffordPolynomialCoordinate n (polynomialPartialDerivative i F) s =
      pderiv i (cliffordPolynomialCoordinate n F s) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl,
        polynomialPartialDerivative_tmul]
      simp only [CliffordPolynomial.tmul, cliffordPolynomialCoordinate_tmul, Derivation.map_smul]
  | add F G hF hG => simp only [map_add, Pi.add_apply, hF, hG]

end Pieces

/-- Slicing in the first block commutes with the partial derivatives of that block. -/
theorem sliceFirst_pderiv (y : EuclideanPoint b) (i : Fin a) (q : MvPolynomial (Fin (a + b)) ℝ) :
    sliceFirst y (pderiv (Fin.castAdd b i) q) = pderiv i (sliceFirst y q) := by
  have hX : ∀ j, sliceFirst y (pderiv (Fin.castAdd b i) (X j)) = pderiv i (sliceFirst y (X j)) := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · by_cases hij : i = j
      · subst hij; simp [sliceFirst]
      · have : Fin.castAdd b i ≠ Fin.castAdd b j := fun h => hij (Fin.castAdd_injective _ _ h)
        simp [sliceFirst, pderiv_X, Ne.symm hij, Ne.symm this]
    · have : Fin.natAdd a j ≠ Fin.castAdd b i := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [sliceFirst, pderiv_X, this]
  induction q using MvPolynomial.induction_on with
  | C c => simp [sliceFirst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q j hq => rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, pderiv_mul, hq, hX]

/-- Slicing in the second block commutes with the partial derivatives of that block. -/
theorem sliceSecond_pderiv (x : EuclideanPoint a) (j : Fin b) (q : MvPolynomial (Fin (a + b)) ℝ) :
    sliceSecond x (pderiv (Fin.natAdd a j) q) = pderiv j (sliceSecond x q) := by
  have hX : ∀ i, sliceSecond x (pderiv (Fin.natAdd a j) (X i)) = pderiv j (sliceSecond x (X i)) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have : Fin.castAdd b i ≠ Fin.natAdd a j := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [sliceSecond, pderiv_X, this]
    · by_cases hij : j = i
      · subst hij; simp [sliceSecond]
      · have : Fin.natAdd a j ≠ Fin.natAdd a i := fun h => hij (Fin.natAdd_injective _ _ h)
        simp [sliceSecond, pderiv_X, Ne.symm hij, Ne.symm this]
  induction q using MvPolynomial.induction_on with
  | C c => simp [sliceSecond]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, pderiv_mul, hq, hX]

/-- An eigenpolynomial of the Euler operator, `∑ᵢ xᵢ ∂ᵢ p = d p`, is homogeneous of degree `d`. -/
theorem isHomogeneous_of_sum_X_mul_pderiv_eq {m d : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (h : ∑ i, X i * pderiv i p = (d : ℝ) • p) : p.IsHomogeneous d := by
  intro α hα
  have hc := congrArg (fun q : MvPolynomial (Fin m) ℝ => q.coeff α) h
  simp only [coeff_sum_X_mul_pderiv, MvPolynomial.coeff_smul, smul_eq_mul] at hc
  have h' : (∑ i, (α i : ℝ)) = d := mul_right_cancel₀ hα hc
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast h'

/-- **The coordinates of a block-harmonic polynomial are harmonic in the first block**: if
`∂_{x_1}² F = 0` and `E_1 F = d F`, every coordinate `q` of `F` has `q(·, y) ∈ H_d(ℝ^a)` for all `y`. -/
theorem sliceFirst_coordinate_mem_scalarHarmonicSubmodule {F : CliffordPolynomial (a + b)} {d : ℕ}
    (hD : blockDirac (firstBlock a b) (blockDirac (firstBlock a b) F) = 0)
    (hE : blockEuler (firstBlock a b) F = (d : ℝ) • F) (s : Finset (Fin (a + b)))
    (y : EuclideanPoint b) :
    sliceFirst y (cliffordPolynomialCoordinate (a + b) F s) ∈ scalarHarmonicSubmodule a d := by
  rw [mem_scalarHarmonicSubmodule]
  refine ⟨isHomogeneous_of_sum_X_mul_pderiv_eq ?_, ?_⟩
  · have h := congrArg (fun G => sliceFirst y (cliffordPolynomialCoordinate (a + b) G s)) hE
    simp only [cliffordPolynomialCoordinate_blockEuler, map_smul, Pi.smul_apply, firstBlock,
      Finset.sum_map, map_sum, map_mul, sliceFirst_pderiv, Fin.castAddEmb_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sliceFirst]
  · have h := congrArg (fun G => sliceFirst y (cliffordPolynomialCoordinate (a + b) G s)) hD
    simp only [blockDirac_blockDirac, map_neg, map_sum, Pi.neg_apply, Finset.sum_apply,
      cliffordPolynomialCoordinate_polynomialPartialDerivative, firstBlock, Finset.sum_map,
      Fin.castAddEmb_apply, sliceFirst_pderiv, map_zero, Pi.zero_apply, neg_eq_zero] at h
    rw [ScalarHarmonic, scalarLaplacian_apply, h]

/-- **The coordinates of a block-harmonic polynomial are harmonic in the second block**. -/
theorem sliceSecond_coordinate_mem_scalarHarmonicSubmodule {F : CliffordPolynomial (a + b)}
    {d : ℕ} (hD : blockDirac (secondBlock a b) (blockDirac (secondBlock a b) F) = 0)
    (hE : blockEuler (secondBlock a b) F = (d : ℝ) • F) (s : Finset (Fin (a + b)))
    (x : EuclideanPoint a) :
    sliceSecond x (cliffordPolynomialCoordinate (a + b) F s) ∈ scalarHarmonicSubmodule b d := by
  rw [mem_scalarHarmonicSubmodule]
  refine ⟨isHomogeneous_of_sum_X_mul_pderiv_eq ?_, ?_⟩
  · have h := congrArg (fun G => sliceSecond x (cliffordPolynomialCoordinate (a + b) G s)) hE
    simp only [cliffordPolynomialCoordinate_blockEuler, map_smul, Pi.smul_apply, secondBlock,
      Finset.sum_map, map_sum, map_mul, sliceSecond_pderiv, Fin.natAddEmb_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sliceSecond]
  · have h := congrArg (fun G => sliceSecond x (cliffordPolynomialCoordinate (a + b) G s)) hD
    simp only [blockDirac_blockDirac, map_neg, map_sum, Pi.neg_apply, Finset.sum_apply,
      cliffordPolynomialCoordinate_polynomialPartialDerivative, secondBlock, Finset.sum_map,
      Fin.natAddEmb_apply, sliceSecond_pderiv, map_zero, Pi.zero_apply, neg_eq_zero] at h
    rw [ScalarHarmonic, scalarLaplacian_apply, h]

/-- `∂_{x_j}² (x^σ P) = 0` for `P ∈ M⁺_{(k)}`: `∂_{x_j} (x^σ P)` is `0` or a multiple of
`x^{σ − e_j} P`, which `∂_{x_j}` kills. -/
theorem blockDirac_blockDirac_blockPositionMonomial {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (s : Fin N → Bool) (j : Fin N) :
    blockDirac (M j) (blockDirac (M j) (blockPositionMonomial M s P)) = 0 := by
  rw [blockDirac_blockPositionMonomial M hdisj k hD hE s j]
  split_ifs
  · rw [map_smul, blockDirac_blockPositionMonomial M hdisj k hD hE]
    simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, smul_zero]
  · exact map_zero _

/-- **The pointwise bound for the coordinates of a piece**: for `P ∈ M⁺_{(k)}` and every coordinate
`q` of `x^σ P`, `q(ω)² ≤ (dim H_{k₁+σ₁}(a)/σ_a) (dim H_{k₂+σ₂}(b)/σ_b) ∫_S q² dΣ`. -/
theorem sq_eval_biSpherePoint_coordinate_piece_le {k : Fin 2 → ℕ} {P : CliffordPolynomial (a + b)}
    (hP : P ∈ blockMonogenicSubmodule (twoBlocks a b) k) (σ : Fin 2 → Bool)
    (s : Finset (Fin (a + b))) (p : unitSphere a × unitSphere b) :
    eval (biSpherePoint p)
        (cliffordPolynomialCoordinate (a + b) (blockPositionMonomial (twoBlocks a b) σ P) s) ^ 2 ≤
      sphericalHarmonicSupConst a (k 0 + (σ 0).toNat) ^ 2 *
        sphericalHarmonicSupConst b (k 1 + (σ 1).toNat) ^ 2 *
        ∫ p', eval (biSpherePoint p')
          (cliffordPolynomialCoordinate (a + b) (blockPositionMonomial (twoBlocks a b) σ P) s) ^ 2
          ∂biSphereMeasure a b := by
  have hD : ∀ j, blockDirac (twoBlocks a b j) P = 0 := fun j => (hP j).1
  have hE : ∀ j, blockEuler (twoBlocks a b j) P = (k j : ℝ) • P := fun j => (hP j).2
  have hd := twoBlocks_disjoint a b
  refine sq_eval_biSpherePoint_le (fun y => ?_) (fun x => ?_) p
  · exact sliceFirst_coordinate_mem_scalarHarmonicSubmodule
      (blockDirac_blockDirac_blockPositionMonomial _ hd k hD hE σ 0)
      (blockEuler_blockPositionMonomial _ hd k hE σ 0) s y
  · exact sliceSecond_coordinate_mem_scalarHarmonicSubmodule
      (blockDirac_blockDirac_blockPositionMonomial _ hd k hD hE σ 1)
      (blockEuler_blockPositionMonomial _ hd k hE σ 1) s x

/-- **The `L₂(S; V)` norm of a restricted polynomial** is the integral of the sum of the squares of
its coordinates: `‖P|_S‖² = ∫_S ∑_s q_s(ω)² dΣ(ω)`. -/
theorem norm_biSphereRestrictL2_sq (P : CliffordPolynomial (a + b)) :
    ‖biSphereRestrictL2 a b P‖ ^ 2 =
      ∫ p, ∑ s, eval (biSpherePoint p) (cliffordPolynomialCoordinate (a + b) P s) ^ 2
        ∂biSphereMeasure a b := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [biSphereContinuousL2_ae_eq (biSphereRestrictCoord a b P)] with p hp
  change inner ℝ (biSphereContinuousL2 a b (biSphereRestrictCoord a b P) p)
    (biSphereContinuousL2 a b (biSphereRestrictCoord a b P) p) = _
  rw [hp, inner_cliffordCoordinatesEuclideanEquiv]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [biSphereRestrictCoord_apply, biSphereRestrict,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, sq]

/-- **The pointwise bound for a piece**: for `P ∈ M⁺_{(k)}`, the coordinates of `x^σ P` satisfy
`∑_s q_s(ω)² ≤ (dim H_{k₁+σ₁}(a)/σ_a) (dim H_{k₂+σ₂}(b)/σ_b) ‖(x^σ P)|_S‖²` on
`S = S^{a−1} × S^{b−1}` ([DSS92, II.2.3, p. 237, the bound behind Lemma 2.3.1]). -/
theorem sum_sq_eval_biSpherePoint_piece_le {k : Fin 2 → ℕ} {P : CliffordPolynomial (a + b)}
    (hP : P ∈ blockMonogenicSubmodule (twoBlocks a b) k) (σ : Fin 2 → Bool)
    (p : unitSphere a × unitSphere b) :
    ∑ s, eval (biSpherePoint p)
        (cliffordPolynomialCoordinate (a + b) (blockPositionMonomial (twoBlocks a b) σ P) s) ^ 2 ≤
      sphericalHarmonicSupConst a (k 0 + (σ 0).toNat) ^ 2 *
        sphericalHarmonicSupConst b (k 1 + (σ 1).toNat) ^ 2 *
        ‖biSphereRestrictL2 a b (blockPositionMonomial (twoBlocks a b) σ P)‖ ^ 2 := by
  have hint : ∀ q : MvPolynomial (Fin (a + b)) ℝ,
      Integrable (fun p' => eval (biSpherePoint p') q ^ 2) (biSphereMeasure a b) := fun q =>
    ((continuous_eval_biSpherePoint q).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [norm_biSphereRestrictL2_sq, integral_finsetSum _ fun s _ => hint _, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => sq_eval_biSpherePoint_coordinate_piece_le hP σ s p

/-! ## The pointwise bound for `Π_{(k)}` -/

/-- The constant `∑_σ √(dim H_{k₁+σ₁}(a)/σ_a) √(dim H_{k₂+σ₂}(b)/σ_b)` of the pointwise bound
for `Π_{(k)}`. -/
def polyaxialSupConst (a b : ℕ) (k : Fin 2 → ℕ) : ℝ :=
  ∑ σ : Fin 2 → Bool, sphericalHarmonicSupConst a (k 0 + (σ 0).toNat) *
    sphericalHarmonicSupConst b (k 1 + (σ 1).toNat)

theorem biSphereRestrictCoord_apply_apply (P : CliffordPolynomial (a + b))
    (p : unitSphere a × unitSphere b) (s : Finset (Fin (a + b))) :
    biSphereRestrictCoord a b P p s = eval (biSpherePoint p) (cliffordPolynomialCoordinate (a + b) P s) := by
  rw [biSphereRestrictCoord_apply, biSphereRestrict,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]

/-- `ω ↦ P(ρ₁ω₁, ρ₂ω₂)` for `P` of degree `d_j` in the block `j` is `ρ₁^{d₁} ρ₂^{d₂} P(ω)`, as continuous
coordinate functions. -/
theorem biSphereRadialRestrictCoord_of_blockEuler (ρ : Fin 2 → ℝ) {d : Fin 2 → ℕ}
    {P : CliffordPolynomial (a + b)}
    (hE : ∀ j, blockEuler (twoBlocks a b j) P = (d j : ℝ) • P) :
    biSphereRadialRestrictCoord ρ P = (ρ 0 ^ d 0 * ρ 1 ^ d 1) • biSphereRestrictCoord a b P := by
  refine ContinuousMap.ext fun q => ?_
  simp only [biSphereRadialRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, biSphereRestrictCoord_apply,
    biSphereRadialPoint, biSphereRestrict]
  rw [cliffordPolynomialRealize_blockScale_of_blockEuler _ (hE 0),
    cliffordPolynomialRealize_blockScale_of_blockEuler _ (hE 1), smul_smul, map_smul]

/-- **On `S` at radii `ρ₁`, `ρ₂`, `Π_{(k)} f = ∑_σ ω^σ P_σ(ω)`** with `P_σ ∈ M⁺_{(k)}`: the pieces
`r^{2i} x^σ P` of `Π_{(k)} f` are homogeneous in each block, so their radial factors are constants
there. -/
theorem exists_biSphereRadialRestrictCoord_polyaxialProjection (ha : 0 < a) (hb : 0 < b)
    (ρ : Fin 2 → ℝ) (k : Fin 2 → ℕ) (f : CliffordPolynomial (a + b)) :
    ∃ P : (Fin 2 → Bool) → CliffordPolynomial (a + b),
      (∀ σ, P σ ∈ blockMonogenicSubmodule (twoBlocks a b) k) ∧
      biSphereRadialRestrictCoord ρ (polyaxialProjection (twoBlocks a b) k f) =
        ∑ σ, biSphereRestrictCoord a b (blockPositionMonomial (twoBlocks a b) σ (P σ)) := by
  classical
  have hcongr : ∀ i σ Q, biSphereRestrictCoord a b (polyaxialFischerPiece (twoBlocks a b) i σ Q) =
      biSphereRestrictCoord a b (blockPositionMonomial (twoBlocks a b) σ Q) := fun i σ Q =>
    ContinuousMap.ext fun p => by
      rw [biSphereRestrictCoord_apply, biSphereRestrictCoord_apply,
        biSphereRestrict_polyaxialFischerPiece]
  have hmem := polyaxialProjection_mem (twoBlocks_disjoint a b) (twoBlocks_nonempty ha hb) k f
  obtain ⟨P, hP, h⟩ : ∃ P : (Fin 2 → Bool) → CliffordPolynomial (a + b),
      (∀ σ, P σ ∈ blockMonogenicSubmodule (twoBlocks a b) k) ∧
      biSphereRadialRestrictCoord ρ (polyaxialProjection (twoBlocks a b) k f) =
        ∑ σ, biSphereRestrictCoord a b (polyaxialFischerPiece (twoBlocks a b) 0 σ (P σ)) := by
    refine Submodule.iSup_induction _ (motive := fun g => ∃ P : (Fin 2 → Bool) →
      CliffordPolynomial (a + b), (∀ σ, P σ ∈ blockMonogenicSubmodule (twoBlocks a b) k) ∧
      biSphereRadialRestrictCoord ρ g =
        ∑ σ, biSphereRestrictCoord a b (polyaxialFischerPiece (twoBlocks a b) 0 σ (P σ)))
      hmem (fun t g hg => ?_) ⟨0, fun _ => zero_mem _, by simp⟩ (fun g g' ⟨P, hP, h⟩
        ⟨P', hP', h'⟩ => ⟨P + P', fun σ => add_mem (hP σ) (hP' σ), by
          simp only [map_add, h, h', Pi.add_apply, Finset.sum_add_distrib]⟩)
    obtain ⟨Q, hQ, rfl⟩ := hg
    set c := ρ 0 ^ (2 * t.1 0 + (t.2 0).toNat + k 0) * ρ 1 ^ (2 * t.1 1 + (t.2 1).toNat + k 1)
    refine ⟨fun σ => if σ = t.2 then c • Q else 0, fun σ => ?_, ?_⟩
    · dsimp only
      split_ifs <;> first | exact Submodule.smul_mem _ _ hQ | exact zero_mem _
    · rw [biSphereRadialRestrictCoord_of_blockEuler ρ (d := fun j => 2 * t.1 j + (t.2 j).toNat + k j)
        (blockEuler_polyaxialFischerPiece (twoBlocks_disjoint a b) k (fun j => (hQ j).2) t.1 t.2)]
      simp only [apply_ite, map_zero, map_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hcongr, c]
  exact ⟨P, hP, h.trans (Finset.sum_congr rfl fun σ _ => hcongr 0 σ (P σ))⟩

/-- **The pointwise bound for `Π_{(k)}` at radii `ρ₁`, `ρ₂`** ([DSS92, II.2.3, p. 237, the
estimate behind Theorem 2.3.3]), `0 < a`, `0 < b`: for every polynomial `f` and `ω ∈ S`, the
coordinate vector of `(Π_{(k)} f)(ρ₁ω₁, ρ₂ω₂)` has Euclidean norm at most
`∑_σ √(dim H_{k₁+σ₁}(a)/σ_a) √(dim H_{k₂+σ₂}(b)/σ_b) ‖f(ρ₁·, ρ₂·)|_S‖_{L₂(S; V)}`. The pieces
`ω^σ P_σ` are mutually orthogonal, so each has norm at most
`‖Π_{(k)} f(ρ₁·, ρ₂·)|_S‖ ≤ ‖f(ρ₁·, ρ₂·)|_S‖`, and each is bounded pointwise by
`sum_sq_eval_biSpherePoint_piece_le`. -/
theorem norm_biSphereRadialRestrictCoord_polyaxialProjection_le (ha : 0 < a) (hb : 0 < b)
    (ρ : Fin 2 → ℝ) (k : Fin 2 → ℕ) (f : CliffordPolynomial (a + b))
    (p : unitSphere a × unitSphere b) :
    ‖cliffordCoordinatesEuclideanEquiv (a + b)
        (biSphereRadialRestrictCoord ρ (polyaxialProjection (twoBlocks a b) k f) p)‖ ≤
      polyaxialSupConst a b k * ‖biSphereRadialRestrictL2 ρ f‖ := by
  classical
  obtain ⟨P, hP, hsum⟩ := exists_biSphereRadialRestrictCoord_polyaxialProjection ha hb ρ k f
  set u : (Fin 2 → Bool) → BiSphereL2 a b :=
    fun σ => biSphereRestrictL2 a b (blockPositionMonomial (twoBlocks a b) σ (P σ)) with hu_def
  have hu : biSphereRadialRestrictL2 ρ (polyaxialProjection (twoBlocks a b) k f) = ∑ σ, u σ := by
    simp only [hu_def, biSphereRadialRestrictL2, biSphereRestrictL2, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, hsum, map_sum]
  have hproj : ‖∑ σ, u σ‖ ≤ ‖biSphereRadialRestrictL2 ρ f‖ := by
    rw [← hu, ← starProjection_biSphereRadialRestrictL2 ha hb]
    exact Submodule.norm_starProjection_apply_le _ _
  have hmemσ : ∀ σ, u σ ∈ biSpherePieceL2 a b σ k := fun σ => mem_biSpherePieceL2.2 ⟨P σ, hP σ, rfl⟩
  have hσ : ∀ σ, ‖u σ‖ ≤ ‖∑ τ, u τ‖ := fun σ => by
    have hin : inner ℝ (∑ τ, u τ) (u σ) = ‖u σ‖ ^ 2 := by
      rw [sum_inner, Finset.sum_eq_single σ (fun τ _ hτ =>
        Submodule.isOrtho_iff_inner_eq.1 (biSpherePieceL2_isOrtho ha hb (Or.inl hτ)) _ (hmemσ τ) _
          (hmemσ σ)) (by simp), real_inner_self_eq_norm_sq]
    have := real_inner_le_norm (∑ τ, u τ) (u σ)
    rw [hin] at this
    nlinarith [norm_nonneg (u σ), norm_nonneg (∑ τ, u τ)]
  have hC : ∀ m l, 0 ≤ sphericalHarmonicSupConst m l := fun _ _ => Real.sqrt_nonneg _
  have hw : ∀ σ, ‖cliffordCoordinatesEuclideanEquiv (a + b)
      (biSphereRestrictCoord a b (blockPositionMonomial (twoBlocks a b) σ (P σ)) p)‖ ≤
      sphericalHarmonicSupConst a (k 0 + (σ 0).toNat) *
        sphericalHarmonicSupConst b (k 1 + (σ 1).toNat) * ‖u σ‖ := fun σ => by
    have h := sum_sq_eval_biSpherePoint_piece_le (hP σ) σ p
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (hC _ _) (hC _ _)) (norm_nonneg _)) two_ne_zero,
      ← real_inner_self_eq_norm_sq, inner_cliffordCoordinatesEuclideanEquiv]
    simp only [biSphereRestrictCoord_apply_apply, ← sq]
    calc _ ≤ _ := h
      _ = _ := by ring
  calc ‖cliffordCoordinatesEuclideanEquiv (a + b)
        (biSphereRadialRestrictCoord ρ (polyaxialProjection (twoBlocks a b) k f) p)‖
      = ‖∑ σ, cliffordCoordinatesEuclideanEquiv (a + b)
          (biSphereRestrictCoord a b (blockPositionMonomial (twoBlocks a b) σ (P σ)) p)‖ := by
        rw [hsum, ContinuousMap.coe_sum, Finset.sum_apply, map_sum]
    _ ≤ ∑ σ, ‖cliffordCoordinatesEuclideanEquiv (a + b)
          (biSphereRestrictCoord a b (blockPositionMonomial (twoBlocks a b) σ (P σ)) p)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ σ : Fin 2 → Bool, sphericalHarmonicSupConst a (k 0 + (σ 0).toNat) *
          sphericalHarmonicSupConst b (k 1 + (σ 1).toNat) * ‖biSphereRadialRestrictL2 ρ f‖ :=
        Finset.sum_le_sum fun σ _ => (hw σ).trans (mul_le_mul_of_nonneg_left
          ((hσ σ).trans hproj) (mul_nonneg (hC _ _) (hC _ _)))
    _ = polyaxialSupConst a b k * ‖biSphereRadialRestrictL2 ρ f‖ := by
        rw [polyaxialSupConst, Finset.sum_mul]

/-- **The pointwise bound for `Π_{(k)}` on `S`** ([DSS92, II.2.3, p. 237]): the radii `1`, `1`
of `norm_biSphereRadialRestrictCoord_polyaxialProjection_le`. -/
theorem norm_biSphereRestrictCoord_polyaxialProjection_le (ha : 0 < a) (hb : 0 < b)
    (k : Fin 2 → ℕ) (f : CliffordPolynomial (a + b)) (p : unitSphere a × unitSphere b) :
    ‖cliffordCoordinatesEuclideanEquiv (a + b)
        (biSphereRestrictCoord a b (polyaxialProjection (twoBlocks a b) k f) p)‖ ≤
      polyaxialSupConst a b k * ‖biSphereRestrictL2 a b f‖ := by
  have h1 : ∀ P : CliffordPolynomial (a + b),
      biSphereRadialRestrictCoord (fun _ => 1) P = biSphereRestrictCoord a b P := fun P =>
    ContinuousMap.ext fun q => by
      simp [biSphereRadialRestrictCoord, biSphereRadialPoint, blockScale_one, biSphereRestrict,
        biSphereRestrictCoord_apply]
  have h := norm_biSphereRadialRestrictCoord_polyaxialProjection_le ha hb (fun _ => 1) k f p
  rwa [h1, biSphereRadialRestrictL2_one] at h

private theorem polynomialEuler_eq_twoBlocks (F : CliffordPolynomial (a + b)) :
    polynomialEuler F = blockEuler (twoBlocks a b 0) F + blockEuler (twoBlocks a b 1) F :=
  polynomialEuler_eq_blockEuler_add (twoBlocks_disjoint a b 0 1 (by decide))
    firstBlock_union_secondBlock F

/-- `Π_{(k)}` keeps homogeneous polynomials homogeneous of the same degree, `0 < a`, `0 < b`. -/
theorem polyaxialProjection_mem_homogeneous (ha : 0 < a) (hb : 0 < b) (k : Fin 2 → ℕ) {d : ℕ}
    {P : CliffordPolynomial (a + b)} (hP : P ∈ homogeneousCliffordSubmodule (a + b) d) :
    polyaxialProjection (twoBlocks a b) k P ∈ homogeneousCliffordSubmodule (a + b) d := by
  have hdisj := twoBlocks_disjoint a b
  have hne := twoBlocks_nonempty ha hb
  refine mem_homogeneous_of_polynomialEuler_eq ?_
  rw [polynomialEuler_eq_twoBlocks, ← polyaxialProjection_blockEuler hdisj hne,
    ← polyaxialProjection_blockEuler hdisj hne, ← map_add, ← polynomialEuler_eq_twoBlocks, polynomialEuler_eq_nsmul_of_mem_homogeneous hP, ← Nat.cast_smul_eq_nsmul ℝ,
    map_smul]

/-- **`Π_{(k)}` kills the homogeneous polynomials of degree `d < k₁ + k₂`**, `0 < a`, `0 < b`:
`Π_{(k)} Q` is homogeneous of degree `d`, since `Π_{(k)}` commutes with `E = E₁ + E₂`, and lies in
the span of the pieces `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, which are homogeneous of degree
`2|i| + |σ| + k₁ + k₂ > d`. -/
theorem polyaxialProjection_eq_zero_of_lt (ha : 0 < a) (hb : 0 < b) {d : ℕ}
    {Q : CliffordPolynomial (a + b)} (hQ : Q ∈ homogeneousCliffordSubmodule (a + b) d)
    {k : Fin 2 → ℕ} (hk : d < k 0 + k 1) :
    polyaxialProjection (twoBlocks a b) k Q = 0 := by
  have hdisj := twoBlocks_disjoint a b
  have hne := twoBlocks_nonempty ha hb
  set g := polyaxialProjection (twoBlocks a b) k Q
  have hg : g ∈ homogeneousCliffordSubmodule (a + b) d := polyaxialProjection_mem_homogeneous ha hb k hQ
  have hzero : ∀ h ∈ polyaxialDegreeSpace (twoBlocks a b) k, cliffordHomogeneousComponent d h = 0 := by
    intro h hh
    refine Submodule.iSup_induction _ (motive := fun h => cliffordHomogeneousComponent d h = 0) hh
      (fun t x hx => ?_) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    obtain ⟨P, hP, rfl⟩ := hx
    have hEP := fun j => blockEuler_polyaxialFischerPiece hdisj k (fun j => (hP j).2) t.1 t.2 j
    have hhom : polyaxialFischerPiece (twoBlocks a b) t.1 t.2 P ∈ homogeneousCliffordSubmodule (a + b)
        ((2 * t.1 0 + (t.2 0).toNat + k 0) + (2 * t.1 1 + (t.2 1).toNat + k 1)) := by
      refine mem_homogeneous_of_polynomialEuler_eq ?_
      rw [polynomialEuler_eq_twoBlocks, hEP 0, hEP 1, ← add_smul]
      push_cast
      ring_nf
    rw [cliffordHomogeneousComponent_of_mem hhom]
    split_ifs with h
    · omega
    · rfl
  simpa [cliffordHomogeneousComponent_of_mem hg] using
    hzero g (polyaxialProjection_mem hdisj hne k Q)

end CliffordAnalysis
