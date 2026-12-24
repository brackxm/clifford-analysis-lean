/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.Inframonogenic
public import ClassicalAnalysis.Gaussian.GaussianDifferentialOperators
public import ClassicalAnalysis.ODE.ConstantCoefficientPair

/-!
# Inframonogenic vector fields in the plane

[MPS10, pp. 4–5]: in `ℝ²`, a vector field `f = f₁ e₁ + f₂ e₂` is inframonogenic exactly when

`∂₁₁ f₁ − ∂₂₂ f₁ + 2 ∂₁₂ f₂ = 0`,  `∂₁₁ f₂ − ∂₂₂ f₂ − 2 ∂₁₂ f₁ = 0`;

separating variables, `f₁ = α(x₁) cos(n x₂)`, `f₂ = β(x₁) sin(n x₂)`, gives the coupled system
`ClassicalAnalysis.ConstantCoefficientPair` (`ClassicalAnalysis/ODE/ConstantCoefficientPair.lean`),
whose solutions give the family (2)–(3) of inframonogenic fields, harmonic only when
`c₂ = c₄ = 0` (`n ≠ 0`).  Paper indices `x₁, x₂, e₁, e₂` are the `Fin 2` indices `0, 1`; the
real coordinate derivatives are `smoothScalarPartial`.

## Main results

* `inframonogenicOn_planeVectorField_iff` — **[MPS10, p. 4]** the second-order system, for `C²`
  components on an open set.
* `inframonogenicOn_univ_separated_of_constantCoefficientPair`,
  `inframonogenicOn_univ_separated_iff` — **[MPS10, p. 4]** the separated ansatz is inframonogenic
  when `(α, β)` solves the system, and (for `n ≠ 0`) only then.
* `inframonogenicOn_inframonogenicPlaneWave` — **[MPS10, p. 5]** the field with components (2),
  (3) is inframonogenic in `ℝ²` for all `cⱼ, n ∈ ℝ`.
* `inframonogenicPlaneWaveFirst_of_eq`, `inframonogenicPlaneWaveSecond_of_eq` — **[MPS10, p. 5]**
  the `cosh`/`sinh` form when `c₁ = c₃`, `c₂ = c₄`.
* `smoothLaplacian_inframonogenicPlaneWave`,
  `smoothLaplacian_inframonogenicPlaneWave_eq_zero_iff` — **[MPS10, p. 5]** the field is harmonic
  iff `c₂ = c₄ = 0`, for `n ≠ 0`; `smoothLaplacian_inframonogenicPlaneWave_eq_zero_iff_printed`:
  without `n ≠ 0`, as printed, the claim fails at `n = 0`.
* `exists_inframonogenicOn_not_harmonic` — **[MPS10, p. 5]** not every inframonogenic function is
  harmonic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Filter Topology

namespace CliffordAnalysis

/-! ## The vector field `f₁ e₁ + f₂ e₂` -/

/-- **[MPS10, p. 4]** The vector field `f = f₁ e₁ + f₂ e₂` of the plane with real components
`f₁, f₂`. -/
def planeVectorField (f₁ f₂ : EuclideanPoint 2 → ℝ) :
    EuclideanPoint 2 → EuclideanCliffordAlgebra 2 :=
  fun x => f₁ x • euclideanCliffordGenerator 0 + f₂ x • euclideanCliffordGenerator 1

local notation "ε" => euclideanCliffordBasis 2

/-- `∂ᵢ (a e_S + b e_T) = (∂ᵢ a) e_S + (∂ᵢ b) e_T` for distinct basis blades, with no
regularity hypothesis: the two terms live in different coordinates. -/
private theorem smoothPartial_smul_basis_add {m : ℕ} (i : Fin m) {S T : Finset (Fin m)}
    (hST : S ≠ T) (a b : EuclideanPoint m → ℝ) :
    smoothPartial i (fun x => a x • euclideanCliffordBasis m S + b x • euclideanCliffordBasis m T) =
      fun x => smoothScalarPartial i a x • euclideanCliffordBasis m S +
        smoothScalarPartial i b x • euclideanCliffordBasis m T := by
  funext x
  apply (euclideanCliffordCoordinateEquiv m).injective
  rw [smoothPartial, LinearEquiv.apply_symm_apply]
  funext U
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    euclideanCliffordCoordinateEquiv_basis_apply]
  by_cases hS : S = U
  · subst hS
    simp [Ne.symm hST, smoothScalarPartial]
  · by_cases hT : T = U
    · subst hT
      simp [hS, smoothScalarPartial]
    · simp [hS, hT]

private theorem planeVectorField_eq (f₁ f₂ : EuclideanPoint 2 → ℝ) :
    planeVectorField f₁ f₂ = fun x => f₁ x • ε {0} + f₂ x • ε {1} := by
  funext x
  simp [planeVectorField, euclideanCliffordGenerator]

private theorem pair_ne : ({0} : Finset (Fin 2)) ≠ {1} := by decide

/-- `∂ᵢ (f₁ e₁ + f₂ e₂) = (∂ᵢ f₁) e₁ + (∂ᵢ f₂) e₂`, with no regularity hypothesis. -/
private theorem smoothPartial_planeVectorField (i : Fin 2) (f₁ f₂ : EuclideanPoint 2 → ℝ) :
    smoothPartial i (planeVectorField f₁ f₂) =
      planeVectorField (smoothScalarPartial i f₁) (smoothScalarPartial i f₂) := by
  rw [planeVectorField_eq, planeVectorField_eq, smoothPartial_smul_basis_add i pair_ne]

local notation "ι₀" => CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0)
local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1)

private theorem basis_pair : ε {0, 1} = ι₀ * ι₁ := by
  rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial,
    Finset.sort_insert (r := fun a b : Fin 2 => a ≤ b) (s := {1}) (a := 0) (by simp) (by simp),
    Finset.sort_singleton]
  simp

private theorem gen_sq (i : Fin 2) :
    CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector i) *
      CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector i) = -1 :=
  euclideanCliffordGenerator_sq i

private theorem gen_one_zero : ι₁ * ι₀ = -(ι₀ * ι₁) :=
  ι_standardBasisVector_mul_comm (by decide)

/-- `D_r (f₁ e₁ + f₂ e₂) = −(∂₁ f₁ + ∂₂ f₂) + (∂₂ f₁ − ∂₁ f₂) e₁₂`, with no regularity
hypothesis. -/
private theorem smoothRightDirac_planeVectorField (f₁ f₂ : EuclideanPoint 2 → ℝ) :
    smoothRightDirac (planeVectorField f₁ f₂) = fun x =>
      (-smoothScalarPartial 0 f₁ x - smoothScalarPartial 1 f₂ x) • ε ∅ +
        (smoothScalarPartial 1 f₁ x - smoothScalarPartial 0 f₂ x) • ε {0, 1} := by
  funext x
  simp only [smoothRightDirac, Fin.sum_univ_two, smoothPartial_planeVectorField, planeVectorField,
    euclideanCliffordGenerator, euclideanCliffordBasis_empty, basis_pair, add_mul,
    smul_mul_assoc, gen_sq, gen_one_zero]
  module

/-- `D (a + b e₁₂) = (∂₁ a + ∂₂ b) e₁ + (∂₂ a − ∂₁ b) e₂`, with no regularity hypothesis. -/
private theorem smoothDirac_scalar_add_bivector (a b : EuclideanPoint 2 → ℝ) :
    smoothDirac (fun x => a x • ε ∅ + b x • ε {0, 1}) = planeVectorField
      (fun x => smoothScalarPartial 0 a x + smoothScalarPartial 1 b x)
      (fun x => smoothScalarPartial 1 a x - smoothScalarPartial 0 b x) := by
  have hne : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  funext x
  have h0 : ι₀ * (ι₀ * ι₁) = -ι₁ := by rw [← mul_assoc, gen_sq]; simp
  have h1 : ι₁ * (ι₀ * ι₁) = ι₀ := by rw [← mul_assoc, gen_one_zero, neg_mul, mul_assoc, gen_sq]; simp
  simp only [smoothDirac, Fin.sum_univ_two]
  rw [smoothPartial_smul_basis_add 0 hne, smoothPartial_smul_basis_add 1 hne]
  simp only [planeVectorField, euclideanCliffordGenerator, euclideanCliffordBasis_empty, basis_pair,
    smul_eq_mul, mul_add, mul_smul_comm, mul_one, h0, h1]
  module

/-- Real coordinate derivatives are linear at a point of differentiability. -/
private theorem smoothScalarPartial_linear {m : ℕ} {g h : EuclideanPoint m → ℝ}
    {x : EuclideanPoint m} (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x)
    (a b : ℝ) (j : Fin m) :
    smoothScalarPartial j (fun y => a * g y + b * h y) x =
      a * smoothScalarPartial j g x + b * smoothScalarPartial j h x := by
  rw [smoothScalarPartial_eq_fderiv (by fun_prop : DifferentiableAt ℝ (fun y => a * g y + b * h y) x),
    smoothScalarPartial_eq_fderiv hg, smoothScalarPartial_eq_fderiv hh,
    ((hg.hasFDerivAt.const_mul a).fun_add (hh.hasFDerivAt.const_mul b)).fderiv]
  simp

/-- Near a point of an open set where `g` is `C²`, `∂ᵢ g` is the Fréchet derivative along `eᵢ`. -/
private theorem smoothScalarPartial_eventuallyEq {m : ℕ} {g : EuclideanPoint m → ℝ}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) (i : Fin m) :
    smoothScalarPartial i g =ᶠ[𝓝 x] fun y => fderiv ℝ g y (Pi.single i 1) := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact smoothScalarPartial_eq_fderiv
    ((hg.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)) i

private theorem differentiableAt_fderiv_apply {m : ℕ} {g : EuclideanPoint m → ℝ}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (fderiv ℝ g) x :=
  ((hg.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)

private theorem differentiableAt_smoothScalarPartial {m : ℕ} {g : EuclideanPoint m → ℝ}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) (i : Fin m) :
    DifferentiableAt ℝ (smoothScalarPartial i g) x :=
  ((differentiableAt_fderiv_apply hΩ hg hx).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
    (smoothScalarPartial_eventuallyEq hΩ hg hx i)

/-- Second real coordinate derivatives of a `C²` function are entries of its Hessian. -/
private theorem smoothScalarPartial_smoothScalarPartial {m : ℕ} {g : EuclideanPoint m → ℝ}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) (i j : Fin m) :
    smoothScalarPartial j (smoothScalarPartial i g) x =
      fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single i 1) := by
  rw [smoothScalarPartial_eq_fderiv (differentiableAt_smoothScalarPartial hΩ hg hx i),
    (smoothScalarPartial_eventuallyEq hΩ hg hx i).fderiv_eq,
    ((differentiableAt_fderiv_apply hΩ hg hx).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single i 1) x)).fderiv]
  simp

/-- Schwarz: the mixed real coordinate derivatives of a `C²` function agree. -/
private theorem smoothScalarPartial_comm {m : ℕ} {g : EuclideanPoint m → ℝ}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) (i j : Fin m) :
    smoothScalarPartial j (smoothScalarPartial i g) x =
      smoothScalarPartial i (smoothScalarPartial j g) x := by
  rw [smoothScalarPartial_smoothScalarPartial hΩ hg hx, smoothScalarPartial_smoothScalarPartial hΩ hg hx]
  exact (hg.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _

/-- A vector `a e₁ + b e₂` vanishes iff both components do. -/
private theorem planeVectorField_eq_zero_iff (f₁ f₂ : EuclideanPoint 2 → ℝ) (x : EuclideanPoint 2) :
    planeVectorField f₁ f₂ x = 0 ↔ f₁ x = 0 ∧ f₂ x = 0 := by
  rw [planeVectorField_eq]
  refine ⟨fun h => ?_, fun h => by simp [h.1, h.2]⟩
  have h0 := congrArg (fun v => euclideanCliffordCoordinateEquiv 2 v {0}) h
  have h1 := congrArg (fun v => euclideanCliffordCoordinateEquiv 2 v {1}) h
  simp only [map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, euclideanCliffordCoordinateEquiv_basis_apply] at h0 h1
  exact ⟨by simpa [pair_ne] using h0, by simpa [pair_ne.symm] using h1⟩

private theorem cliffordContDiffOn_planeVectorField {f₁ f₂ : EuclideanPoint 2 → ℝ}
    {Ω : Set (EuclideanPoint 2)} {k : ℕ} (hf₁ : ContDiffOn ℝ k f₁ Ω) (hf₂ : ContDiffOn ℝ k f₂ Ω) :
    CliffordContDiffOn k (planeVectorField f₁ f₂) Ω := by
  have h : cliffordCoordinates (planeVectorField f₁ f₂) = fun x =>
      f₁ x • euclideanCliffordCoordinateEquiv 2 (euclideanCliffordGenerator 0) +
        f₂ x • euclideanCliffordCoordinateEquiv 2 (euclideanCliffordGenerator 1) := by
    funext x
    simp [planeVectorField]
  unfold CliffordContDiffOn
  rw [h]
  exact (hf₁.smul contDiffOn_const).add (hf₂.smul contDiffOn_const)

/-- **[MPS10, p. 4]** For `C²` real components on an open `Ω ⊆ ℝ²`, the vector field
`f = f₁ e₁ + f₂ e₂` is inframonogenic in `Ω` iff, in `Ω`,
`∂₁₁ f₁ − ∂₂₂ f₁ + 2 ∂₁₂ f₂ = 0` and `∂₁₁ f₂ − ∂₂₂ f₂ − 2 ∂₁₂ f₁ = 0`
(paper indices `1, 2` are `0, 1` here; `∂ᵢⱼ` is `smoothScalarPartial i (smoothScalarPartial j ·)`).
In fact `∂ₓ f ∂ₓ = −(∂₁₁ f₁ − ∂₂₂ f₁ + 2 ∂₁₂ f₂) e₁ + (∂₁₁ f₂ − ∂₂₂ f₂ − 2 ∂₁₂ f₁) e₂`. -/
theorem inframonogenicOn_planeVectorField_iff {f₁ f₂ : EuclideanPoint 2 → ℝ}
    {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω) (hf₁ : ContDiffOn ℝ 2 f₁ Ω)
    (hf₂ : ContDiffOn ℝ 2 f₂ Ω) :
    InframonogenicOn (planeVectorField f₁ f₂) Ω ↔ ∀ x ∈ Ω,
      smoothScalarPartial 0 (smoothScalarPartial 0 f₁) x -
          smoothScalarPartial 1 (smoothScalarPartial 1 f₁) x +
          2 * smoothScalarPartial 0 (smoothScalarPartial 1 f₂) x = 0 ∧
        smoothScalarPartial 0 (smoothScalarPartial 0 f₂) x -
          smoothScalarPartial 1 (smoothScalarPartial 1 f₂) x -
          2 * smoothScalarPartial 0 (smoothScalarPartial 1 f₁) x = 0 := by
  have key : ∀ x ∈ Ω, smoothDirac (smoothRightDirac (planeVectorField f₁ f₂)) x = 0 ↔
      (smoothScalarPartial 0 (smoothScalarPartial 0 f₁) x -
          smoothScalarPartial 1 (smoothScalarPartial 1 f₁) x +
          2 * smoothScalarPartial 0 (smoothScalarPartial 1 f₂) x = 0 ∧
        smoothScalarPartial 0 (smoothScalarPartial 0 f₂) x -
          smoothScalarPartial 1 (smoothScalarPartial 1 f₂) x -
          2 * smoothScalarPartial 0 (smoothScalarPartial 1 f₁) x = 0) := by
    intro x hx
    have d₁ := differentiableAt_smoothScalarPartial hΩ hf₁ hx
    have d₂ := differentiableAt_smoothScalarPartial hΩ hf₂ hx
    have hA : ∀ j, smoothScalarPartial j
        (fun y => -smoothScalarPartial 0 f₁ y - smoothScalarPartial 1 f₂ y) x =
          -1 * smoothScalarPartial j (smoothScalarPartial 0 f₁) x +
            -1 * smoothScalarPartial j (smoothScalarPartial 1 f₂) x := fun j => by
      rw [← smoothScalarPartial_linear (d₁ 0) (d₂ 1)]
      congr 1
      funext y
      ring
    have hB : ∀ j, smoothScalarPartial j
        (fun y => smoothScalarPartial 1 f₁ y - smoothScalarPartial 0 f₂ y) x =
          1 * smoothScalarPartial j (smoothScalarPartial 1 f₁) x +
            -1 * smoothScalarPartial j (smoothScalarPartial 0 f₂) x := fun j => by
      rw [← smoothScalarPartial_linear (d₁ 1) (d₂ 0)]
      congr 1
      funext y
      ring
    rw [smoothRightDirac_planeVectorField, smoothDirac_scalar_add_bivector,
      planeVectorField_eq_zero_iff, hA, hA, hB, hB, smoothScalarPartial_comm hΩ hf₂ hx 0 1,
      smoothScalarPartial_comm hΩ hf₁ hx 0 1]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linear_combination -h₁, by linear_combination h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linear_combination -h₁, by linear_combination h₂⟩
  refine ⟨fun h x hx => (key x hx).1 (h.2 x hx), fun h =>
    ⟨cliffordContDiffOn_planeVectorField hf₁ hf₂, fun x hx => (key x hx).2 (h x hx)⟩⟩

/-! ## Separation of variables -/

/-- The product `a(x₁) b(x₂)` of two functions of one variable. -/
private def sep (a b : ℝ → ℝ) : EuclideanPoint 2 → ℝ := fun x => a (x 0) * b (x 1)

private theorem smoothScalarPartial_zero_sep (a b : ℝ → ℝ) :
    smoothScalarPartial 0 (sep a b) = sep (deriv a) b := by
  funext x
  simp [smoothScalarPartial, sep]

private theorem smoothScalarPartial_one_sep (a b : ℝ → ℝ) :
    smoothScalarPartial 1 (sep a b) = sep a (deriv b) := by
  funext x
  simp [smoothScalarPartial, sep]

private theorem deriv_cos_mul (n : ℝ) :
    deriv (fun s => Real.cos (n * s)) = fun s => -(n * Real.sin (n * s)) := by
  funext s
  rw [(((hasDerivAt_id' s).const_mul n).cos).deriv]
  ring

private theorem deriv_sin_mul (n : ℝ) :
    deriv (fun s => Real.sin (n * s)) = fun s => n * Real.cos (n * s) := by
  funext s
  rw [(((hasDerivAt_id' s).const_mul n).sin).deriv]
  ring

private theorem deriv_neg_mul_sin_mul (n : ℝ) :
    deriv (fun s => -(n * Real.sin (n * s))) = fun s => -(n ^ 2 * Real.cos (n * s)) := by
  rw [show (fun s => -(n * Real.sin (n * s))) = fun s => -n * Real.sin (n * s)
    from funext fun _ => by ring]
  funext s
  rw [((((hasDerivAt_id' s).const_mul n).sin).const_mul (-n)).deriv]
  ring

private theorem deriv_mul_cos_mul (n : ℝ) :
    deriv (fun s => n * Real.cos (n * s)) = fun s => -(n ^ 2 * Real.sin (n * s)) := by
  funext s
  rw [((((hasDerivAt_id' s).const_mul n).cos).const_mul n).deriv]
  ring

private theorem deriv_deriv_cos_mul (n : ℝ) :
    deriv (deriv (fun s => Real.cos (n * s))) = fun s => -(n ^ 2 * Real.cos (n * s)) := by
  rw [deriv_cos_mul, deriv_neg_mul_sin_mul]

private theorem deriv_deriv_sin_mul (n : ℝ) :
    deriv (deriv (fun s => Real.sin (n * s))) = fun s => -(n ^ 2 * Real.sin (n * s)) := by
  rw [deriv_sin_mul, deriv_mul_cos_mul]

private theorem contDiff_sep {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (sep a b) := by
  unfold sep
  fun_prop

/-- The two second-order expressions of [MPS10, p. 4] on the separated ansatz. -/
private theorem separated_expressions (α β : ℝ → ℝ) (n : ℝ) (x : EuclideanPoint 2) :
    (smoothScalarPartial 0 (smoothScalarPartial 0 (sep α fun s => Real.cos (n * s))) x -
        smoothScalarPartial 1 (smoothScalarPartial 1 (sep α fun s => Real.cos (n * s))) x +
        2 * smoothScalarPartial 0 (smoothScalarPartial 1 (sep β fun s => Real.sin (n * s))) x =
      (deriv (deriv α) (x 0) + n ^ 2 * α (x 0) + 2 * n * deriv β (x 0)) * Real.cos (n * x 1)) ∧
    (smoothScalarPartial 0 (smoothScalarPartial 0 (sep β fun s => Real.sin (n * s))) x -
        smoothScalarPartial 1 (smoothScalarPartial 1 (sep β fun s => Real.sin (n * s))) x -
        2 * smoothScalarPartial 0 (smoothScalarPartial 1 (sep α fun s => Real.cos (n * s))) x =
      (deriv (deriv β) (x 0) + n ^ 2 * β (x 0) + 2 * n * deriv α (x 0)) * Real.sin (n * x 1)) := by
  simp only [smoothScalarPartial_zero_sep, smoothScalarPartial_one_sep, deriv_cos_mul,
    deriv_sin_mul, deriv_neg_mul_sin_mul, deriv_mul_cos_mul, sep]
  constructor <;> ring

/-- **[MPS10, p. 4]** If `α, β ∈ C²(ℝ)` solve `α'' + n² α + 2n β' = 0`,
`β'' + n² β + 2n α' = 0`, then `f = α(x₁) cos(n x₂) e₁ + β(x₁) sin(n x₂) e₂` is inframonogenic
in `ℝ²`. -/
theorem inframonogenicOn_univ_separated_of_constantCoefficientPair {α β : ℝ → ℝ}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) {n : ℝ} (h : ConstantCoefficientPair n α β) :
    InframonogenicOn (planeVectorField (fun x => α (x 0) * Real.cos (n * x 1))
      (fun x => β (x 0) * Real.sin (n * x 1))) Set.univ := by
  have hc : ContDiff ℝ 2 fun s => Real.cos (n * s) := by fun_prop
  have hs : ContDiff ℝ 2 fun s => Real.sin (n * s) := by fun_prop
  change InframonogenicOn (planeVectorField (sep α fun s => Real.cos (n * s))
    (sep β fun s => Real.sin (n * s))) Set.univ
  rw [inframonogenicOn_planeVectorField_iff isOpen_univ (contDiff_sep hα hc).contDiffOn
    (contDiff_sep hβ hs).contDiffOn]
  intro x _
  rw [(separated_expressions α β n x).1, (separated_expressions α β n x).2, (h (x 0)).1,
    (h (x 0)).2]
  simp

/-- **[MPS10, p. 4]** "It easily follows that `α` and `β` must fulfill the system": for `n ≠ 0`
and `α, β ∈ C²(ℝ)`, `f = α(x₁) cos(n x₂) e₁ + β(x₁) sin(n x₂) e₂` is inframonogenic in `ℝ²` iff
`α'' + n² α + 2n β' = 0` and `β'' + n² β + 2n α' = 0`.

The hypothesis `n ≠ 0` is needed for the necessity: at `n = 0` the second component
`β(x₁) sin(0)` vanishes, `β` is unconstrained, and only `α'' = 0` is forced. -/
theorem inframonogenicOn_univ_separated_iff {α β : ℝ → ℝ} (hα : ContDiff ℝ 2 α)
    (hβ : ContDiff ℝ 2 β) {n : ℝ} (hn : n ≠ 0) :
    InframonogenicOn (planeVectorField (fun x => α (x 0) * Real.cos (n * x 1))
      (fun x => β (x 0) * Real.sin (n * x 1))) Set.univ ↔ ConstantCoefficientPair n α β := by
  refine ⟨fun h t => ?_, inframonogenicOn_univ_separated_of_constantCoefficientPair hα hβ⟩
  have hc : ContDiff ℝ 2 fun s => Real.cos (n * s) := by fun_prop
  have hs : ContDiff ℝ 2 fun s => Real.sin (n * s) := by fun_prop
  change InframonogenicOn (planeVectorField (sep α fun s => Real.cos (n * s))
    (sep β fun s => Real.sin (n * s))) Set.univ at h
  rw [inframonogenicOn_planeVectorField_iff isOpen_univ (contDiff_sep hα hc).contDiffOn
    (contDiff_sep hβ hs).contDiffOn] at h
  have h₁ := (h ![t, 0] trivial).1
  have h₂ := (h ![t, Real.pi / (2 * n)] trivial).2
  rw [(separated_expressions α β n _).1] at h₁
  rw [(separated_expressions α β n _).2] at h₂
  have hpi : n * (Real.pi / (2 * n)) = Real.pi / 2 := by field_simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.cos_zero, mul_one,
    hpi, Real.sin_pi_div_two] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-! ## The family (2)–(3) -/

/-- **[MPS10, p. 4, (2)]** The first component
`f₁(x) = ((c₁ + c₂ x₁) e^{n x₁} + (c₃ + c₄ x₁) e^{−n x₁}) cos(n x₂)`. -/
def inframonogenicPlaneWaveFirst (c₁ c₂ c₃ c₄ n : ℝ) (x : EuclideanPoint 2) : ℝ :=
  ((c₁ + c₂ * x 0) * Real.exp (n * x 0) + (c₃ + c₄ * x 0) * Real.exp (-n * x 0)) *
    Real.cos (n * x 1)

/-- **[MPS10, p. 4, (3)]** The second component
`f₂(x) = ((c₃ + c₄ x₁) e^{−n x₁} − (c₁ + c₂ x₁) e^{n x₁}) sin(n x₂)`. -/
def inframonogenicPlaneWaveSecond (c₁ c₂ c₃ c₄ n : ℝ) (x : EuclideanPoint 2) : ℝ :=
  ((c₃ + c₄ * x 0) * Real.exp (-n * x 0) - (c₁ + c₂ * x 0) * Real.exp (n * x 0)) *
    Real.sin (n * x 1)

/-- **[MPS10, p. 5]** The vector field `f = f₁ e₁ + f₂ e₂` with components (2), (3). -/
def inframonogenicPlaneWave (c₁ c₂ c₃ c₄ n : ℝ) : EuclideanPoint 2 → EuclideanCliffordAlgebra 2 :=
  planeVectorField (inframonogenicPlaneWaveFirst c₁ c₂ c₃ c₄ n)
    (inframonogenicPlaneWaveSecond c₁ c₂ c₃ c₄ n)

/-- **[MPS10, p. 5]** The vector field with components (2), (3) is inframonogenic in `ℝ²`, for
all `cⱼ, n ∈ ℝ`. -/
theorem inframonogenicOn_inframonogenicPlaneWave (c₁ c₂ c₃ c₄ n : ℝ) :
    InframonogenicOn (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) Set.univ :=
  inframonogenicOn_univ_separated_of_constantCoefficientPair
    (contDiff_constantCoefficientPairFirst c₁ c₂ c₃ c₄ n)
    (contDiff_constantCoefficientPairSecond c₁ c₂ c₃ c₄ n)
    (constantCoefficientPair_first_second c₁ c₂ c₃ c₄ n)

/-- **[MPS10, p. 5]** If `c₁ = c₃` and `c₂ = c₄`, then
`f₁(x) = 2 (c₁ + c₂ x₁) cosh(n x₁) cos(n x₂)`. -/
theorem inframonogenicPlaneWaveFirst_of_eq {c₁ c₂ c₃ c₄ : ℝ} (h₁₃ : c₁ = c₃) (h₂₄ : c₂ = c₄)
    (n : ℝ) (x : EuclideanPoint 2) :
    inframonogenicPlaneWaveFirst c₁ c₂ c₃ c₄ n x =
      2 * (c₁ + c₂ * x 0) * Real.cosh (n * x 0) * Real.cos (n * x 1) := by
  subst h₁₃ h₂₄
  rw [inframonogenicPlaneWaveFirst, Real.cosh_eq, neg_mul]
  ring

/-- **[MPS10, p. 5]** If `c₁ = c₃` and `c₂ = c₄`, then
`f₂(x) = −2 (c₁ + c₂ x₁) sinh(n x₁) sin(n x₂)`. -/
theorem inframonogenicPlaneWaveSecond_of_eq {c₁ c₂ c₃ c₄ : ℝ} (h₁₃ : c₁ = c₃) (h₂₄ : c₂ = c₄)
    (n : ℝ) (x : EuclideanPoint 2) :
    inframonogenicPlaneWaveSecond c₁ c₂ c₃ c₄ n x =
      -2 * (c₁ + c₂ * x 0) * Real.sinh (n * x 0) * Real.sin (n * x 1) := by
  subst h₁₃ h₂₄
  rw [inframonogenicPlaneWaveSecond, Real.sinh_eq, neg_mul]
  ring

/-- **[MPS10, p. 5]** The Laplacian of the field (2)–(3):
`Δ f₁ = 2n (c₂ e^{n x₁} − c₄ e^{−n x₁}) cos(n x₂)`,
`Δ f₂ = −2n (c₂ e^{n x₁} + c₄ e^{−n x₁}) sin(n x₂)`. -/
theorem smoothLaplacian_inframonogenicPlaneWave (c₁ c₂ c₃ c₄ n : ℝ) (x : EuclideanPoint 2) :
    smoothLaplacian (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) x =
      (2 * n * (c₂ * Real.exp (n * x 0) - c₄ * Real.exp (-n * x 0)) * Real.cos (n * x 1)) •
          euclideanCliffordGenerator 0 +
        (-2 * n * (c₂ * Real.exp (n * x 0) + c₄ * Real.exp (-n * x 0)) * Real.sin (n * x 1)) •
          euclideanCliffordGenerator 1 := by
  have hα := contDiff_constantCoefficientPairFirst c₁ c₂ c₃ c₄ n (k := 2)
  have hβ := contDiff_constantCoefficientPairSecond c₁ c₂ c₃ c₄ n (k := 2)
  have hc : ContDiff ℝ 2 fun s => Real.cos (n * s) := by fun_prop
  have hs : ContDiff ℝ 2 fun s => Real.sin (n * s) := by fun_prop
  have hreg : CliffordContDiff 2 (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) := by
    rw [← cliffordContDiffOn_univ]
    exact cliffordContDiffOn_planeVectorField (contDiff_sep hα hc).contDiffOn
      (contDiff_sep hβ hs).contDiffOn
  rw [smoothLaplacian_eq_sum_of_cliffordContDiff hreg]
  change ∑ i, smoothPartial i (smoothPartial i (planeVectorField
    (sep (constantCoefficientPairFirst c₁ c₂ c₃ c₄ n) fun s => Real.cos (n * s))
    (sep (constantCoefficientPairSecond c₁ c₂ c₃ c₄ n) fun s => Real.sin (n * s)))) x = _
  simp only [Fin.sum_univ_two, smoothPartial_planeVectorField, smoothScalarPartial_zero_sep,
    smoothScalarPartial_one_sep, deriv_deriv_cos_mul, deriv_deriv_sin_mul, planeVectorField, sep,
    deriv_deriv_constantCoefficientPairFirst, deriv_deriv_constantCoefficientPairSecond,
    constantCoefficientPairFirst, constantCoefficientPairSecond]
  module

/-- **[MPS10, p. 5]** For `n ≠ 0`, the field with components (2), (3) is harmonic in `ℝ²` (its
Clifford-valued Laplacian vanishes, i.e. both components are harmonic) iff `c₂ = c₄ = 0`. -/
theorem smoothLaplacian_inframonogenicPlaneWave_eq_zero_iff {n : ℝ} (hn : n ≠ 0)
    (c₁ c₂ c₃ c₄ : ℝ) :
    (∀ x, smoothLaplacian (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) x = 0) ↔ c₂ = 0 ∧ c₄ = 0 := by
  have hform : ∀ x, smoothLaplacian (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) x =
      planeVectorField
        (fun x => 2 * n * (c₂ * Real.exp (n * x 0) - c₄ * Real.exp (-n * x 0)) *
          Real.cos (n * x 1))
        (fun x => -2 * n * (c₂ * Real.exp (n * x 0) + c₄ * Real.exp (-n * x 0)) *
          Real.sin (n * x 1)) x :=
    smoothLaplacian_inframonogenicPlaneWave c₁ c₂ c₃ c₄ n
  simp only [hform, planeVectorField_eq_zero_iff]
  constructor
  · intro h
    have h₁ := (h ![0, 0]).1
    have h₂ := (h ![0, Real.pi / (2 * n)]).2
    have hpi : n * (Real.pi / (2 * n)) = Real.pi / 2 := by field_simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.exp_zero,
      Real.cos_zero, mul_one, hpi, Real.sin_pi_div_two] at h₁ h₂
    have h2n : (2 : ℝ) * n ≠ 0 := mul_ne_zero two_ne_zero hn
    have e₁ : c₂ - c₄ = 0 := (mul_eq_zero.1 h₁).resolve_left h2n
    have e₂ : c₂ + c₄ = 0 :=
      (mul_eq_zero.1 (by linear_combination -h₂ : 2 * n * (c₂ + c₄) = 0)).resolve_left h2n
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ x
    simp

/-- The claim as printed in [MPS10, p. 5], "the functions (2) and (3) are harmonic in `ℝ²` if
and only if `c₂ = c₄ = 0`", for all `cⱼ, n ∈ ℝ`, is false: at `n = 0` the field is
`(c₁ + c₃ + (c₂ + c₄) x₁) e₁`, harmonic for every choice of the constants. The corrected
statement is `smoothLaplacian_inframonogenicPlaneWave_eq_zero_iff` (`n ≠ 0`). -/
theorem smoothLaplacian_inframonogenicPlaneWave_eq_zero_iff_printed :
    ¬ ∀ c₁ c₂ c₃ c₄ n : ℝ,
      ((∀ x, smoothLaplacian (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) x = 0) ↔
        c₂ = 0 ∧ c₄ = 0) := by
  intro h
  have := (h 0 1 0 0 0).1 fun x => by
    rw [smoothLaplacian_inframonogenicPlaneWave]
    simp
  norm_num at this

/-- **[MPS10, p. 5]** Not every inframonogenic function is harmonic: the field (2)–(3) with
`n = 1`, `c₂ = 1`, `c₁ = c₃ = c₄ = 0` is inframonogenic in `ℝ²` and not harmonic. -/
theorem exists_inframonogenicOn_not_harmonic :
    ∃ f : EuclideanPoint 2 → EuclideanCliffordAlgebra 2,
      InframonogenicOn f Set.univ ∧ ¬ ∀ x, smoothLaplacian f x = 0 :=
  ⟨inframonogenicPlaneWave 0 1 0 0 1, inframonogenicOn_inframonogenicPlaneWave 0 1 0 0 1,
    fun h => by
      have := (smoothLaplacian_inframonogenicPlaneWave_eq_zero_iff one_ne_zero 0 1 0 0).1 h
      norm_num at this⟩

end CliffordAnalysis
