/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Spherical.HilbertSum
import CliffordAnalysis.Spherical.Rotation
import CliffordAnalysis.Gegenbauer.Basic
import CliffordAnalysis.Scalar.HarmonicDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Zonal harmonics and the addition theorem

The spherical harmonics of degree `k` form a finite-dimensional subspace `H_k` of `L²(σ)`
(`sphericalHarmonicLp`).  Every class in it has a unique continuous representative (`σ`
charges every open set), so evaluation at a point `ω` is a linear functional on `H_k`
(`sphericalHarmonicEval`), represented by an element `Z_ω ∈ H_k` (`zonalHarmonic`, Riesz).
The **zonal kernel** `Z_k(ω, η) = Z_ω(η)` (`zonalKernel`) is the reproducing kernel of `H_k`.
This file proves its classical properties and identifies it with a Gegenbauer polynomial of
`⟨ω, η⟩`: the formula `S_k f(ξ) = N(m + 1; k)/A_{m+1} ∫ P_{k,m+1}(ω · ξ) f(ω) dΣ(ω)` of
[DSS92, II.1.3, p. 164] and the characterization of the Legendre polynomial `L_{k,m+1}` of
[BDS82, 11.1.2, p. 66], on `S^m ⊂ ℝ^{m+1}` (`m + 1 = n` here).

## Main results

* `zonalKernel_eq_sum`, `zonalKernel_eq_sum_of_orthonormal` — **`Z_k(ω, η) = ∑ⱼ Yⱼ(ω) Yⱼ(η)`**
  for every orthonormal basis `(Yⱼ)` of `H_k`, as classes in `L²(σ)` or as functions; the sum
  does not depend on the basis.
* `integral_zonalKernel_mul`, `sphericalHarmonicProjection_ae_eq_integral` — **the reproducing
  property**: `∫ Z_k(ω, η) f(η) dσ(η) = (S(k) f)(ω)` for `f ∈ L²(σ)`, `S(k)` the projection
  onto `H_k` (`sphericalHarmonicProjection`).
* `zonalKernel_comm`, `zonalKernel_orthogonalSphereHomeomorph`, `abs_zonalKernel_le` —
  symmetry, `Z_k(A ω, A η) = Z_k(ω, η)` for `A ∈ O(n)`, and `|Z_k(ω, η)| ≤ Z_k(η, η)`.
* `exists_orthogonal_apply_eq_apply_eq`, `zonalKernel_eq_of_inner_eq` — **zonality**: `O(n)`
  is transitive on pairs of points with the same inner product (two reflections), so
  `Z_k(ω, η)` depends only on `⟨ω, η⟩`.
* `integral_zonalKernel_self`, `zonalKernel_self`, `zonalKernel_self_eq_finrank_div` — **the
  diagonal**: `∫ Z_k(ω, ω) dσ = dim H_k`, and, the diagonal being constant,
  `Z_k(ω, ω) = dim H_k / σ(S^{n−1})`.
* `exists_zonalProfile` — for `n ≥ 2`, `Z_k(ω, η) = F(⟨ω, η⟩)` with `F` a polynomial of degree
  at most `k` solving `(1 − t²) F'' − (n − 1) t F' + k(k + n − 2) F = 0`
  (`exists_profile_of_invariant`: every harmonic depending only on `ω₀` is such a profile).
* `zonalKernel_eq_gegenbauerPolynomial`, `zonalKernel_eq_div_gegenbauerPolynomial`,
  `sum_mul_eq_gegenbauerPolynomial_of_orthonormal`,
  `sphericalHarmonicProjection_eval_eq_integral` — **the addition theorem**, `n ≥ 3`,
  `μ = (n − 2)/2`: `Z_k(ω, η) = (2k + n − 2)/((n − 2) σ(S^{n−1})) C_k^μ(⟨ω, η⟩)
  = (dim H_k / σ(S^{n−1})) C_k^μ(⟨ω, η⟩)/C_k^μ(1)`, and the integral formula of
  [DSS92, II.1.3, p. 164] for `S(k)`.
* `gegenbauerPolynomial_inner_mem_sphericalHarmonicSubmodule`,
  `eq_gegenbauerPolynomial_of_invariant`, `abs_gegenbauerPolynomial_le` — [BDS82, 11.1.2,
  p. 66] for `n ≥ 3`: `ω ↦ C_k^μ(⟨ω, ξ⟩)` is a spherical harmonic, every spherical harmonic
  invariant under the rotations fixing `ξ` is `Y(ξ) C_k^μ(⟨ω, ξ⟩)/C_k^μ(1)`, and
  `|C_k^μ(t)| ≤ C_k^μ(1)` on `[−1, 1]`.
* `zonalKernel_two_eq_chebyshev`, `zonalKernel_two_eq_cos` — `n = 2`, `k ≥ 1`:
  `Z_k(ω, η) = T_k(⟨ω, η⟩)/π = cos(kθ)/π`; `zonalKernel_one` — `n = 1`:
  `Z_k(ω, η) = (dim H_k / 2) ⟨ω, η⟩^k`.
* Auxiliary: `gegenbauerPolynomial_eval_one` (`C_k^μ(1) = (2μ)_k/k!`, [DLMF, Table 18.6.1]),
  `finrank_scalarHarmonic_mul_eq` (`(n − 2) dim H_k = (2k + n − 2) C_k^{(n−2)/2}(1)`), the
  operator `zonalOperator` and the uniqueness of its polynomial solutions
  (`eq_C_mul_of_zonalOperator_eq_zero`), and the Laplacian of the axial polynomials
  `x₀ᵃ (|x|² − x₀²)ᵇ` (`scalarLaplacian_X_pow_mul_axialRadiusSquared_pow`).

## The route

By zonality, `Z_k(·, e₀)` is the restriction of a harmonic `p` whose values depend only on
`ω₀`.  Averaging `p(t e₀ ± s e₁)` over the sign of `s` keeps the even powers of `s`, and
`s² = 1 − t²` turns it into a polynomial `F(t)` of degree at most `k` (`planeProfile`); the
matching homogeneous polynomial `∑ c x₀ᵃ (|x|² − x₀²)ᵇ` (`axialPart`) agrees with `p` on the
sphere, hence equals `p` and is harmonic.  Its Laplacian along the great circle through `e₀` and
`e₁` is the zonal operator applied to `F`, so `F` solves the Gegenbauer equation for
`μ = (n − 2)/2`; its polynomial solutions of degree at most `k` are the multiples of `C_k^μ`
(descending recurrence on the coefficients), and `F(1) = Z_k(e₀, e₀)` fixes the constant.  No
integration against the Gegenbauer weight (Funk–Hecke) is needed.

## Hypotheses

The kernel, its reproducing property, symmetry, rotation invariance, zonality and diagonal
hold for every `n` (for `n = 0` the sphere is empty).  The profile needs `n ≥ 2` (a point
`t e₀ + s e₁`); `n = 1` is `zonalKernel_one`.  The Gegenbauer form needs `n ≥ 3`: at `n = 2`,
`μ = 0` and `C_k^0 = 0` for `k ≥ 1` in this normalization, and the Chebyshev polynomials take
over (`k ≥ 1`; for `k = 0` the kernel is the constant `1/(2π)` of `zonalKernel_self`).

## Sources

[BDS82, 11.1.2, p. 66] defines `L_{k,m+1}` by a Rodrigues formula (see below) and states
that `L_{k,m+1}(⟨ω, ω*⟩)` is the unique surface harmonic with value `1` at `ω*` invariant under
the orthogonal maps fixing `ω*`, and `|L_{k,m+1}| ≤ 1` on `[−1, 1]`; here `L_{k,n}` is
`C_k^{(n−2)/2}/C_k^{(n−2)/2}(1)`, identified through that characterization.
[DSS92, II.1.3, p. 164] writes `S_k` with the kernel `N(m + 1; k)/A_{m+1} P_{k,m+1}(ω · ξ)`,
`A_{m+1} = σ(S^m)`.  Both checked on the page images; no error found.

## What is not here

The Funk–Hecke formula and the pushforward are `Spherical/FunkHecke.lean`; the Laplace–Beltrami
eigenvalue [BDS82, 11.1.3] is `Spherical/LaplaceBeltrami.lean`, on polynomials; the Rodrigues and
derivative formulas of [BDS82, 11.1.2] are `Gegenbauer/Rodrigues.lean`.  Not here: the zonal
kernels of the spherical monogenics.  The `n = 2` case of [BDS82, 11.1.2] is `ZonalCircle.lean`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Continuous representatives of the spherical harmonics in `L²(σ)` -/

/-- `sphericalHarmonicLp n k` is the image of the continuous spherical harmonics under `toLp`. -/
theorem sphericalHarmonicLp_eq_map_toLp (k : ℕ) :
    sphericalHarmonicLp n k = (sphericalHarmonicContinuous n k).map
      (ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure n) ℝ).toLinearMap := by
  unfold sphericalHarmonicLp sphericalHarmonicContinuous sphereRestrictLp
  exact Submodule.map_comp _ _ _

/-- The continuous spherical harmonics of degree `k` and their classes in `L²(σ)` are the same
space: `toLp` is injective on continuous functions, `σ` charging every open set. -/
def sphericalHarmonicContinuousEquiv (n k : ℕ) :
    sphericalHarmonicContinuous n k ≃ₗ[ℝ] sphericalHarmonicLp n k :=
  (Submodule.equivMapOfInjective _ (ContinuousMap.toLp_injective (E := ℝ) (p := 2)
    (sphereMeasure n) (𝕜 := ℝ)) _).trans
    (LinearEquiv.ofEq _ _ (sphericalHarmonicLp_eq_map_toLp k).symm)

/-- The class of a continuous spherical harmonic; true by `rfl`. -/
theorem coe_sphericalHarmonicContinuousEquiv (k : ℕ) (F : sphericalHarmonicContinuous n k) :
    (sphericalHarmonicContinuousEquiv n k F : Lp ℝ 2 (sphereMeasure n)) =
      ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure n) ℝ F :=
  rfl

/-- **Point evaluation on the spherical harmonics of degree `k` in `L²(σ)`**: the value at `ω` of
the continuous representative. -/
def sphericalHarmonicEval (n k : ℕ) (ω : unitSphere n) : sphericalHarmonicLp n k →ₗ[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ω).toLinearMap ∘ₗ (sphericalHarmonicContinuous n k).subtype ∘ₗ
    (sphericalHarmonicContinuousEquiv n k).symm.toLinearMap

/-- Unfolding the evaluation; true by `rfl`. -/
theorem sphericalHarmonicEval_apply (k : ℕ) (ω : unitSphere n) (f : sphericalHarmonicLp n k) :
    sphericalHarmonicEval n k ω f =
      ((sphericalHarmonicContinuousEquiv n k).symm f : C(unitSphere n, ℝ)) ω :=
  rfl

/-- The continuous representative is continuous. -/
theorem continuous_sphericalHarmonicEval (k : ℕ) (f : sphericalHarmonicLp n k) :
    Continuous fun ω => sphericalHarmonicEval n k ω f :=
  ((sphericalHarmonicContinuousEquiv n k).symm f : C(unitSphere n, ℝ)).continuous

/-- The class `f` is represented by its continuous representative. -/
theorem sphericalHarmonicEval_ae_eq (k : ℕ) (f : sphericalHarmonicLp n k) :
    (f : Lp ℝ 2 (sphereMeasure n)) =ᵐ[sphereMeasure n] fun ω => sphericalHarmonicEval n k ω f := by
  conv_lhs => rw [← (sphericalHarmonicContinuousEquiv n k).apply_symm_apply f]
  rw [coe_sphericalHarmonicContinuousEquiv]
  exact ContinuousMap.coeFn_toLp (E := ℝ) (𝕜 := ℝ) (sphereMeasure n) _

/-- **A continuous function representing `f` is its continuous representative.** -/
theorem sphericalHarmonicEval_eq_of_ae_eq {k : ℕ} {f : sphericalHarmonicLp n k}
    {g : unitSphere n → ℝ} (hg : Continuous g)
    (hfg : (f : Lp ℝ 2 (sphereMeasure n)) =ᵐ[sphereMeasure n] g) (ω : unitSphere n) :
    sphericalHarmonicEval n k ω f = g ω := by
  have h := (sphericalHarmonicEval_ae_eq k f).symm.trans hfg
  rw [Continuous.ae_eq_iff_eq _ (continuous_sphericalHarmonicEval k f) hg] at h
  exact congrFun h ω

/-- On the restriction of a harmonic polynomial, evaluation is evaluation of the polynomial. -/
theorem sphericalHarmonicEval_sphereRestrictLp {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) (ω : unitSphere n) :
    sphericalHarmonicEval n k ω ⟨sphereRestrictLp n p, p, hp, rfl⟩ = scalarSphereRestrict n p ω :=
  sphericalHarmonicEval_eq_of_ae_eq (f := ⟨sphereRestrictLp n p, p, hp, rfl⟩)
    ((sphereRestrictAlgHom n p).continuous.congr fun u => sphereRestrictAlgHom_apply p u)
    (sphereRestrictLp_ae_eq p) ω

/-- Every element of `sphericalHarmonicLp n k` is, pointwise, the restriction of a homogeneous
harmonic polynomial of degree `k`. -/
theorem exists_sphericalHarmonicEval_eq (k : ℕ) (f : sphericalHarmonicLp n k) :
    ∃ p ∈ scalarHarmonicSubmodule n k,
      ∀ ω, sphericalHarmonicEval n k ω f = scalarSphereRestrict n p ω := by
  obtain ⟨f, p, hp, rfl⟩ := f
  exact ⟨p, hp, sphericalHarmonicEval_sphereRestrictLp hp⟩

/-! ## The reproducing kernel of `H_k` -/

/-- **The zonal harmonic of degree `k` with pole `ω`**: the element of `H_k ⊆ L²(σ)` representing
evaluation at `ω` (Riesz), `⟪Z_ω, f⟫ = f(ω)` (`inner_zonalHarmonic`). -/
def zonalHarmonic (n k : ℕ) (ω : unitSphere n) : sphericalHarmonicLp n k :=
  (InnerProductSpace.toDual ℝ (sphericalHarmonicLp n k)).symm
    (LinearMap.toContinuousLinearMap (sphericalHarmonicEval n k ω))

/-- **The reproducing property in `H_k`**: `⟪Z_ω, f⟫ = f(ω)`. -/
theorem inner_zonalHarmonic (k : ℕ) (ω : unitSphere n) (f : sphericalHarmonicLp n k) :
    inner ℝ (zonalHarmonic n k ω) f = sphericalHarmonicEval n k ω f := by
  rw [zonalHarmonic, InnerProductSpace.toDual_symm_apply]
  rfl

/-- `Z_ω` is the only element of `H_k` representing evaluation at `ω`. -/
theorem eq_zonalHarmonic_of_inner {k : ℕ} {ω : unitSphere n} {g : sphericalHarmonicLp n k}
    (hg : ∀ f, inner ℝ g f = sphericalHarmonicEval n k ω f) : g = zonalHarmonic n k ω :=
  ext_inner_right ℝ fun f => by rw [hg, inner_zonalHarmonic]

/-- **The zonal kernel** `Z_k(ω, η) = Z_ω(η)`, the reproducing kernel of the degree-`k` spherical
harmonics in `L²(σ)`. -/
def zonalKernel (n k : ℕ) (ω η : unitSphere n) : ℝ :=
  sphericalHarmonicEval n k η (zonalHarmonic n k ω)

/-- `Z_k(ω, η) = ⟪Z_η, Z_ω⟫`. -/
theorem zonalKernel_eq_inner (k : ℕ) (ω η : unitSphere n) :
    zonalKernel n k ω η = inner ℝ (zonalHarmonic n k η) (zonalHarmonic n k ω) :=
  (inner_zonalHarmonic k η _).symm

/-- **Symmetry**: `Z_k(ω, η) = Z_k(η, ω)`. -/
theorem zonalKernel_comm (k : ℕ) (ω η : unitSphere n) :
    zonalKernel n k ω η = zonalKernel n k η ω := by
  rw [zonalKernel_eq_inner, zonalKernel_eq_inner, real_inner_comm]

/-- `Z_k(ω, ω) = ‖Z_ω‖² ≥ 0`. -/
theorem zonalKernel_self_eq_norm_sq (k : ℕ) (ω : unitSphere n) :
    zonalKernel n k ω ω = ‖zonalHarmonic n k ω‖ ^ 2 := by
  rw [zonalKernel_eq_inner, real_inner_self_eq_norm_sq]

/-- **The kernel in an orthonormal basis**: for every orthonormal basis `(Y_i)` of `H_k` in
`L²(σ)`, `Z_k(ω, η) = ∑ᵢ Yᵢ(ω) Yᵢ(η)`; in particular the sum does not depend on the basis. -/
theorem zonalKernel_eq_sum {k : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (sphericalHarmonicLp n k)) (ω η : unitSphere n) :
    zonalKernel n k ω η =
      ∑ i, sphericalHarmonicEval n k ω (b i) * sphericalHarmonicEval n k η (b i) := by
  have h := b.sum_repr' (zonalHarmonic n k ω)
  rw [zonalKernel, ← h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, real_inner_comm, inner_zonalHarmonic]

/-- **The reproducing property in `L²(σ)`**: for every `f ∈ L²(σ)`,
`∫ Z_k(ω, η) f(η) dσ(η) = (S(k) f)(ω)`, the value at `ω` of the continuous representative of the
projection `S(k) f` of `f` onto `H_k` (`sphericalHarmonicProjection`). -/
theorem integral_zonalKernel_mul (k : ℕ) (ω : unitSphere n) (f : Lp ℝ 2 (sphereMeasure n)) :
    ∫ η, zonalKernel n k ω η * f η ∂sphereMeasure n =
      sphericalHarmonicEval n k ω
        ⟨sphericalHarmonicProjection n k f, sphericalHarmonicProjection_mem k f⟩ := by
  have hZ := sphericalHarmonicEval_ae_eq k (zonalHarmonic n k ω)
  have h1 : ∫ η, zonalKernel n k ω η * f η ∂sphereMeasure n =
      inner ℝ (zonalHarmonic n k ω : Lp ℝ 2 (sphereMeasure n)) f := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hZ] with η h
    rw [h, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have h2 : inner ℝ (zonalHarmonic n k ω : Lp ℝ 2 (sphereMeasure n)) f =
      inner ℝ (zonalHarmonic n k ω : Lp ℝ 2 (sphereMeasure n))
        (sphericalHarmonicProjection n k f) := by
    rw [← sub_eq_zero, ← inner_sub_right]
    exact Submodule.inner_right_of_mem_orthogonal (zonalHarmonic n k ω).2
      (Submodule.sub_starProjection_mem_orthogonal f)
  rw [h1, h2, ← inner_zonalHarmonic]
  rfl

/-- **`S(k) f` is the integral operator with kernel `Z_k`**: in `L²(σ)`,
`S(k) f = ∫ Z_k(·, η) f(η) dσ(η)`. -/
theorem sphericalHarmonicProjection_ae_eq_integral (k : ℕ) (f : Lp ℝ 2 (sphereMeasure n)) :
    sphericalHarmonicProjection n k f =ᵐ[sphereMeasure n]
      fun ω => ∫ η, zonalKernel n k ω η * f η ∂sphereMeasure n := by
  filter_upwards [sphericalHarmonicEval_ae_eq k
    ⟨sphericalHarmonicProjection n k f, sphericalHarmonicProjection_mem k f⟩] with ω h
  rw [integral_zonalKernel_mul]
  exact h

/-! ## Rotation invariance -/

/-- The action of `A ∈ O(n)` on `H_k ⊆ L²(σ)`, `f ↦ f ∘ A⁻¹`. -/
def sphericalHarmonicOrthogonal (k : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : sphericalHarmonicLp n k) : sphericalHarmonicLp n k :=
  ⟨sphereOrthogonalLp A f, sphereOrthogonalLp_mem_sphericalHarmonicLp A f.2⟩

/-- **Evaluation intertwines the action**: `(A · f)(ω) = f(A⁻¹ ω)` for the continuous
representatives. -/
theorem sphericalHarmonicEval_sphericalHarmonicOrthogonal (k : ℕ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : sphericalHarmonicLp n k) (ω : unitSphere n) :
    sphericalHarmonicEval n k ω (sphericalHarmonicOrthogonal k A f) =
      sphericalHarmonicEval n k (orthogonalSphereHomeomorph A⁻¹ ω) f := by
  refine sphericalHarmonicEval_eq_of_ae_eq
    ((continuous_sphericalHarmonicEval k f).comp (orthogonalSphereHomeomorph A⁻¹).continuous) ?_ ω
  filter_upwards [sphereOrthogonalLp_ae_eq A (f : Lp ℝ 2 (sphereMeasure n)),
    (measurePreserving_orthogonalSphereHomeomorph A⁻¹).quasiMeasurePreserving.ae_eq_comp
      (sphericalHarmonicEval_ae_eq k f)] with u h₁ h₂
  exact h₁.trans h₂

/-- The action of `A` on `Z_ω` is `Z_{A ω}`. -/
theorem sphericalHarmonicOrthogonal_zonalHarmonic (k : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω : unitSphere n) :
    sphericalHarmonicOrthogonal k A (zonalHarmonic n k ω) =
      zonalHarmonic n k (orthogonalSphereHomeomorph A ω) := by
  refine eq_zonalHarmonic_of_inner fun f => ?_
  have hf : f = sphericalHarmonicOrthogonal k A (sphericalHarmonicOrthogonal k A⁻¹ f) :=
    Subtype.ext (by
      change (f : Lp ℝ 2 (sphereMeasure n)) = sphereOrthogonalLp A (sphereOrthogonalLp A⁻¹ f)
      rw [← sphereOrthogonalLp_mul, mul_inv_cancel, sphereOrthogonalLp_one])
  rw [hf, Submodule.coe_inner]
  change inner ℝ (sphereOrthogonalLp A _) (sphereOrthogonalLp A _) = _
  rw [inner_sphereOrthogonalLp, ← Submodule.coe_inner, inner_zonalHarmonic,
    sphericalHarmonicEval_sphericalHarmonicOrthogonal, ← hf, inv_inv]

/-- **Rotation invariance of the zonal kernel**: `Z_k(A ω, A η) = Z_k(ω, η)` for `A ∈ O(n)`. -/
theorem zonalKernel_orthogonalSphereHomeomorph (k : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω η : unitSphere n) :
    zonalKernel n k (orthogonalSphereHomeomorph A ω) (orthogonalSphereHomeomorph A η) =
      zonalKernel n k ω η := by
  rw [zonalKernel, ← sphericalHarmonicOrthogonal_zonalHarmonic,
    sphericalHarmonicEval_sphericalHarmonicOrthogonal, ← orthogonalSphereHomeomorph_mul,
    inv_mul_cancel, orthogonalSphereHomeomorph_one]
  rfl

/-! ## Two-point homogeneity of the sphere -/

/-- The coordinates of the rotated point `A ω`: `(A ω)ⱼ = ∑ₖ Aⱼₖ ωₖ`. -/
theorem orthogonalSphereHomeomorph_apply_coord (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω : unitSphere n) (j : Fin n) :
    (orthogonalSphereHomeomorph A ω : EuclideanSpace ℝ (Fin n)) j =
      ∑ k, orthogonalMatrix A j k * (ω : EuclideanSpace ℝ (Fin n)) k := by
  rw [← euclideanSpaceEquiv_apply_coord, euclideanSpaceEquiv_orthogonalSphereHomeomorph,
    linearSubstMap_apply]
  rfl

/-- **The reflection exchanging two points of the sphere**: for `ω`, `η ∈ S^{n−1}` there is
`A ∈ O(n)` with `A ω = η` fixing every point of the sphere orthogonal to `ω − η` (the reflection
in `(ω − η)^⊥`, or the identity if `ω = η`). -/
theorem exists_orthogonal_apply_eq (ω η : unitSphere n) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalSphereHomeomorph A ω = η ∧
      ∀ ζ : unitSphere n, inner ℝ (ζ : EuclideanSpace ℝ (Fin n))
        ((ω : EuclideanSpace ℝ (Fin n)) - η) = 0 → orthogonalSphereHomeomorph A ζ = ζ := by
  set e := euclideanSpaceEquiv n
  have hsq : ∀ ζ : unitSphere n, ∑ k, e ζ k ^ 2 = 1 := fun ζ => by
    simpa [e, euclideanSpaceEquiv_apply_coord] using sum_sq_of_mem_unitSphere ζ.2
  obtain ⟨A, hA, hfix⟩ := exists_reflection_linearSubstMap_eq (n := n)
    (x := e ω) (y := e η) (by rw [hsq, hsq])
  have hcoord : ∀ ζ : unitSphere n,
      e (orthogonalSphereHomeomorph A ζ : EuclideanSpace ℝ (Fin n)) =
        linearSubstMap (orthogonalMatrix A) (e ζ) :=
    euclideanSpaceEquiv_orthogonalSphereHomeomorph A
  refine ⟨A, Subtype.ext (e.injective ?_), fun ζ hζ => Subtype.ext (e.injective ?_)⟩
  · rw [hcoord, hA]
  · rw [hcoord]
    refine hfix _ ?_
    rw [real_inner_euclideanSpace_eq_sum] at hζ
    rw [← hζ]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [e, euclideanSpaceEquiv_apply_coord]

/-- `A ∈ O(n)` preserves the inner product of points of the sphere. -/
theorem inner_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω η : unitSphere n) :
    inner ℝ (orthogonalSphereHomeomorph A ω : EuclideanSpace ℝ (Fin n))
        (orthogonalSphereHomeomorph A η) = inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
  (orthogonalIsometry A).inner_map_map _ _

/-- **`O(n)` is transitive on pairs of points of the sphere with the same inner product**: if
`⟨ω, η⟩ = ⟨ω', η'⟩` there is `A ∈ O(n)` with `A ω = ω'` and `A η = η'` (a product of two
reflections). -/
theorem exists_orthogonal_apply_eq_apply_eq {ω η ω' η' : unitSphere n}
    (h : inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η = inner ℝ (ω' : EuclideanSpace ℝ (Fin n)) η') :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ,
      orthogonalSphereHomeomorph A ω = ω' ∧ orthogonalSphereHomeomorph A η = η' := by
  obtain ⟨R₁, hR₁, -⟩ := exists_orthogonal_apply_eq η η'
  obtain ⟨R₂, hR₂, hfix⟩ := exists_orthogonal_apply_eq (orthogonalSphereHomeomorph R₁ ω) ω'
  refine ⟨R₂ * R₁, by rw [orthogonalSphereHomeomorph_mul, hR₂], ?_⟩
  rw [orthogonalSphereHomeomorph_mul, hR₁]
  refine hfix η' ?_
  have e : inner ℝ (η' : EuclideanSpace ℝ (Fin n)) (orthogonalSphereHomeomorph R₁ ω) =
      inner ℝ (η' : EuclideanSpace ℝ (Fin n)) ω' := by
    calc inner ℝ (η' : EuclideanSpace ℝ (Fin n)) (orthogonalSphereHomeomorph R₁ ω)
        = inner ℝ (orthogonalSphereHomeomorph R₁ η : EuclideanSpace ℝ (Fin n))
            (orthogonalSphereHomeomorph R₁ ω) := by rw [hR₁]
      _ = inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω := inner_orthogonalSphereHomeomorph R₁ η ω
      _ = inner ℝ (ω' : EuclideanSpace ℝ (Fin n)) η' := by rw [real_inner_comm, h]
      _ = inner ℝ (η' : EuclideanSpace ℝ (Fin n)) ω' := real_inner_comm _ _
  rw [inner_sub_right, e, sub_self]

/-- **Zonality**: `Z_k(ω, η)` depends only on `⟨ω, η⟩`. -/
theorem zonalKernel_eq_of_inner_eq (k : ℕ) {ω η ω' η' : unitSphere n}
    (h : inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η = inner ℝ (ω' : EuclideanSpace ℝ (Fin n)) η') :
    zonalKernel n k ω η = zonalKernel n k ω' η' := by
  obtain ⟨A, rfl, rfl⟩ := exists_orthogonal_apply_eq_apply_eq h
  exact (zonalKernel_orthogonalSphereHomeomorph k A ω η).symm

/-- The diagonal of the zonal kernel is constant on the sphere. -/
theorem zonalKernel_self_eq (k : ℕ) (ω η : unitSphere n) :
    zonalKernel n k ω ω = zonalKernel n k η η :=
  zonalKernel_eq_of_inner_eq k (by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 ω.2,
      mem_unitSphere_iff.1 η.2])

/-! ## The diagonal: `Z_k(ω, ω) = dim H_k / σ(S^{n−1})` -/

/-- The `L²(σ)` inner product of two elements of `H_k` is the integral of the product of their
continuous representatives. -/
theorem inner_eq_integral_sphericalHarmonicEval {k : ℕ} (f g : sphericalHarmonicLp n k) :
    inner ℝ f g = ∫ ω, sphericalHarmonicEval n k ω f * sphericalHarmonicEval n k ω g
      ∂sphereMeasure n := by
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sphericalHarmonicEval_ae_eq k f, sphericalHarmonicEval_ae_eq k g] with ω h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

/-- **The trace of the kernel is the dimension**: `∫ Z_k(ω, ω) dσ(ω) = dim H_k`. -/
theorem integral_zonalKernel_self (k : ℕ) :
    ∫ ω, zonalKernel n k ω ω ∂sphereMeasure n = Module.finrank ℝ (sphericalHarmonicLp n k) := by
  set b := stdOrthonormalBasis ℝ (sphericalHarmonicLp n k)
  have hint : ∀ i, Integrable (fun ω => sphericalHarmonicEval n k ω (b i) *
      sphericalHarmonicEval n k ω (b i)) (sphereMeasure n) := fun i =>
    integrable_sphereMeasure_of_continuous ((continuous_sphericalHarmonicEval k (b i)).mul
      (continuous_sphericalHarmonicEval k (b i)))
  simp_rw [zonalKernel_eq_sum b]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp_rw [← inner_eq_integral_sphericalHarmonicEval, real_inner_self_eq_norm_sq, b.orthonormal.1,
    one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **The diagonal of the zonal kernel**: `Z_k(ω, ω) = dim H_k / σ(S^{n−1})` for every `ω`, from
the rotation invariance of the diagonal (`zonalKernel_self_eq`) and its trace
(`integral_zonalKernel_self`).  No hypothesis on `n`: for `n = 0` there is no `ω`. -/
theorem zonalKernel_self (k : ℕ) (ω : unitSphere n) :
    zonalKernel n k ω ω =
      Module.finrank ℝ (sphericalHarmonicLp n k) / (sphereMeasure n).real Set.univ := by
  have hpos : 0 < (sphereMeasure n).real Set.univ := by
    have : Nonempty (unitSphere n) := ⟨ω⟩
    exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ Set.univ_nonempty)
      (measure_ne_top _ _)
  rw [eq_div_iff hpos.ne', ← integral_zonalKernel_self]
  have h : ∀ η, zonalKernel n k η η = zonalKernel n k ω ω := fun η => zonalKernel_self_eq k η ω
  simp_rw [h, integral_const, smul_eq_mul, mul_comm]

/-- The classes in `L²(σ)` of the degree-`k` spherical harmonics have the dimension of the
spherical harmonics as functions. -/
theorem finrank_sphericalHarmonicLp (k : ℕ) :
    Module.finrank ℝ (sphericalHarmonicLp n k) =
      Module.finrank ℝ (sphericalHarmonicSubmodule n k) := by
  have hmap : sphericalHarmonicSubmodule n k = (sphericalHarmonicContinuous n k).map
      (ContinuousMap.coeFnLinearMap ℝ (α := unitSphere n) (M := ℝ)) := by
    rw [sphericalHarmonicSubmodule, sphericalHarmonicContinuous, ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun p => funext fun u => ?_
    exact (sphereRestrictAlgHom_apply p u).symm
  rw [hmap, ← (sphericalHarmonicContinuousEquiv n k).finrank_eq]
  exact (Submodule.equivMapOfInjective _ (fun f g h => ContinuousMap.ext (congrFun h))
    _).finrank_eq

/-- **The diagonal in terms of `dim H_k`**: for `n ≥ 1`,
`Z_k(ω, ω) = dim H_k / σ(S^{n−1})` with `H_k` the homogeneous harmonic polynomials of degree
`k`. -/
theorem zonalKernel_self_eq_finrank_div (hn : 0 < n) (k : ℕ) (ω : unitSphere n) :
    zonalKernel n k ω ω =
      Module.finrank ℝ (scalarHarmonicSubmodule n k) / (sphereMeasure n).real Set.univ := by
  rw [zonalKernel_self, finrank_sphericalHarmonicLp, ← (sphericalHarmonicEquiv hn).finrank_eq]

/-- **Orthonormal bases of spherical harmonics, as functions**: if `Y₁, …, Y_d` are spherical
harmonics of degree `k`, orthonormal in `L²(σ)` (`∫ Yᵢ Yⱼ dσ = δᵢⱼ`), and `d = dim H_k`, then
`Z_k(ω, η) = ∑ᵢ Yᵢ(ω) Yᵢ(η)`. -/
theorem zonalKernel_eq_sum_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {Y : ι → unitSphere n → ℝ} (hY : ∀ i, Y i ∈ sphericalHarmonicSubmodule n k)
    (hon : ∀ i j, ∫ ω, Y i ω * Y j ω ∂sphereMeasure n = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n k))
    (ω η : unitSphere n) :
    zonalKernel n k ω η = ∑ i, Y i ω * Y i η := by
  choose p hp hpY using hY
  set y : ι → sphericalHarmonicLp n k := fun i => ⟨sphereRestrictLp n (p i), p i, hp i, rfl⟩
  have hy : ∀ i ω, sphericalHarmonicEval n k ω (y i) = Y i ω := fun i ω => by
    rw [sphericalHarmonicEval_sphereRestrictLp (hp i), hpY]
  have hon' : Orthonormal ℝ y := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_eq_integral_sphericalHarmonicEval]
    simp_rw [hy]
    exact hon i j
  have hsp := hon'.linearIndependent.span_eq_top_of_card_eq_finrank'
    (hcard.trans (finrank_sphericalHarmonicLp k).symm)
  rw [zonalKernel_eq_sum (OrthonormalBasis.mk hon' hsp.ge)]
  simp only [OrthonormalBasis.coe_mk, hy]

/-! ## The zonal differential operator on `ℝ[X]` -/

section ZonalOperator

open Polynomial

/-- The operator `(1 − t²) y'' − a t y' + c y`. -/
def zonalOperator (a c : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  LinearMap.mulLeft ℝ (1 - X ^ 2) ∘ₗ derivative ∘ₗ derivative -
    LinearMap.mulLeft ℝ (C a * X) ∘ₗ derivative + c • LinearMap.id

/-- Unfolding the zonal operator. -/
theorem zonalOperator_apply (a c : ℝ) (p : ℝ[X]) :
    zonalOperator a c p =
      (1 - X ^ 2) * derivative (derivative p) - C a * X * derivative p + C c * p := by
  simp [zonalOperator, smul_eq_C_mul, mul_assoc]

/-- **The zonal operator on `tᵃ (1 − t²)ᵇ`**, `k = a + 2b`, `a = ν − 1`, `c = k(k + ν − 2)`:
`a(a − 1) tᵃ⁻² (1 − t²)ᵇ + 2b(2b + ν − 3) tᵃ (1 − t²)ᵇ⁻¹`, the Laplacian of
`x₀ᵃ (|x|² − x₀²)ᵇ` in `ℝ^ν` on the sphere (`scalarLaplacian_X_pow_mul_axialRadiusSquared_pow`). -/
theorem zonalOperator_X_pow_mul (ν : ℝ) (a b : ℕ) :
    zonalOperator (ν - 1) (((a + 2 * b : ℕ) : ℝ) * ((a + 2 * b : ℕ) + ν - 2))
        (X ^ a * (1 - X ^ 2) ^ b) =
      C ((a : ℝ) * (a - 1)) * X ^ (a - 2) * (1 - X ^ 2) ^ b +
        C (2 * (b : ℝ) * (2 * b + ν - 3)) * X ^ a * (1 - X ^ 2) ^ (b - 1) := by
  rw [zonalOperator_apply]
  have e2 : ∀ m : ℕ, m + 1 + 1 - 2 = m := fun m => by omega
  rcases a with _ | _ | a <;> rcases b with _ | _ | b
  all_goals
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_add,
      derivative_X, derivative_C, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero,
      zero_add, add_zero, Nat.add_sub_cancel, Nat.sub_self, derivative_one, derivative_zero, e2]
    simp only [map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one, map_zero, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    ring

/-- **Uniqueness for the operator, top coefficient zero**: a solution of degree `≤ k` of
`(1 − t²) y'' − a t y' + c y = 0` whose coefficient of `t^k` vanishes is zero, provided
`c − i(i − 1) − a i ≠ 0` for `i < k`. -/
theorem eq_zero_of_zonalOperator_eq_zero {a c : ℝ} {k : ℕ}
    (hc : ∀ i < k, c - (i : ℝ) * ((i : ℝ) - 1) - a * i ≠ 0) {F : ℝ[X]}
    (hF : zonalOperator a c F = 0) (hdeg : F.natDegree ≤ k) (hk : F.coeff k = 0) : F = 0 := by
  have key : ∀ d i, k - i ≤ d → F.coeff i = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      rcases lt_trichotomy i k with h | rfl | h
      · have hcoef := congrArg (fun p => p.coeff i) hF
        simp only [zonalOperator_apply, coeff_gegenbauerOperator, coeff_zero] at hcoef
        have h2 : F.coeff (i + 2) = 0 := by
          rcases le_or_gt (i + 2) k with h' | h'
          · exact ih (k - (i + 2)) (by omega) (i + 2) le_rfl
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h2, mul_zero, zero_add] at hcoef
        exact (mul_eq_zero.1 hcoef).resolve_left (hc i h)
      · exact hk
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  ext i
  simpa using key (k - i) i le_rfl

/-- **Uniqueness for the operator**: two solutions of degree `≤ k`, the second with nonzero
coefficient of `t^k`, are proportional. -/
theorem eq_C_mul_of_zonalOperator_eq_zero {a c : ℝ} {k : ℕ}
    (hc : ∀ i < k, c - (i : ℝ) * ((i : ℝ) - 1) - a * i ≠ 0) {F G : ℝ[X]}
    (hF : zonalOperator a c F = 0) (hG : zonalOperator a c G = 0) (hFdeg : F.natDegree ≤ k)
    (hGdeg : G.natDegree ≤ k) (hGk : G.coeff k ≠ 0) :
    F = C (F.coeff k / G.coeff k) * G := by
  rw [← sub_eq_zero]
  refine eq_zero_of_zonalOperator_eq_zero hc ?_ ?_ ?_
  · rw [map_sub, ← smul_eq_C_mul, map_smul, hF, hG, smul_zero, sub_zero]
  · exact (natDegree_sub_le _ _).trans (max_le hFdeg ((natDegree_C_mul_le _ _).trans hGdeg))
  · rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hGk, sub_self]

/-- **The value at `1`** [DLMF, Table 18.6.1]: `C_k^μ(1) = (2μ)_k / k!`. -/
theorem gegenbauerPolynomial_eval_one (μ : ℝ) :
    ∀ k : ℕ, (gegenbauerPolynomial μ k).eval 1 =
      (ascPochhammer ℝ k).eval (2 * μ) / (k.factorial : ℝ)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have h1 : (ascPochhammer ℝ (k + 1)).eval (2 * μ) =
          (ascPochhammer ℝ k).eval (2 * μ) * (2 * μ + k) := ascPochhammer_succ_eval _ _
      have h2 : (ascPochhammer ℝ (k + 2)).eval (2 * μ) =
          (ascPochhammer ℝ k).eval (2 * μ) * (2 * μ + k) * (2 * μ + (k + 1 : ℕ)) := by
        rw [ascPochhammer_succ_eval, h1]
      rw [gegenbauerPolynomial_add_two, eval_mul, eval_sub, eval_mul, eval_mul, eval_mul, eval_C,
        eval_C, eval_C, eval_X, gegenbauerPolynomial_eval_one μ (k + 1),
        gegenbauerPolynomial_eval_one μ k, h1, h2]
      have f1 : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have f2 : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      rw [f1, f2]
      push_cast
      have : (0 : ℝ) < k.factorial := by positivity
      field_simp
      ring

/-- **The dimension of `H_k` against `C_k^{(n−2)/2}(1)`**: for `n ≥ 3`,
`(n − 2) dim H_k = (2k + n − 2) C_k^{(n−2)/2}(1)`. -/
theorem finrank_scalarHarmonic_mul_eq (hn : 3 ≤ n) (k : ℕ) :
    ((n : ℝ) - 2) * Module.finrank ℝ (scalarHarmonicSubmodule n k) =
      (2 * k + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hn0 : 0 < m + 3 := by omega
  rw [gegenbauerPolynomial_eval_one, show 2 * ((((m + 3 : ℕ) : ℝ) - 2) / 2) = ((m + 1 : ℕ) : ℝ) by
    push_cast; ring, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose]
  have hf : (0 : ℝ) < k.factorial := by positivity
  push_cast
  rw [mul_div_cancel_left₀ _ hf.ne']
  rcases k with _ | _ | j
  · rw [finrank_scalarHarmonic_degree_zero hn0]
    simp
  · rw [finrank_scalarHarmonic_degree_one hn0]
    push_cast
    simp
    ring
  · have hsum := finrank_scalarHomogeneous_add_two hn0 j
    rw [finrank_scalarHomogeneous_closedForm, finrank_scalarHomogeneous_closedForm,
      show m + 3 + (j + 2) - 1 = m + j + 4 by omega,
      show m + 3 + j - 1 = m + j + 2 by omega] at hsum
    have p1 : (m + j + 4).choose (j + 2) =
        (m + j + 3).choose (j + 1) + (m + j + 3).choose (j + 2) := Nat.choose_succ_succ _ _
    have p2 : (m + j + 3).choose (j + 1) = (m + j + 2).choose j + (m + j + 2).choose (j + 1) :=
      Nat.choose_succ_succ _ _
    have p3 : (m + j + 3).choose (j + 2) =
        (m + j + 2).choose (j + 1) + (m + j + 2).choose (j + 2) := Nat.choose_succ_succ _ _
    have p4 := Nat.choose_succ_right_eq (m + j + 2) (j + 1)
    rw [show m + j + 2 - (j + 1) = m + 1 by omega] at p4
    rw [show m + (j + 1 + 1) = m + j + 2 by ring]
    have q := congrArg (fun x : ℕ => (x : ℝ)) (hsum.symm.trans (p1.trans (by rw [p2, p3])))
    have q4 := congrArg (fun x : ℕ => (x : ℝ)) p4
    push_cast at q q4 ⊢
    linear_combination (↑m + 1 : ℝ) * q - 2 * q4

end ZonalOperator

/-! ## The Laplacian of axial polynomials -/

section Axial

open MvPolynomial

/-- The gradient pairing `Γ(u, v) = ∑ᵢ ∂ᵢu ∂ᵢv` of two real polynomials. -/
def scalarGradientPairing (u v : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, pderiv i u * pderiv i v

/-- **The Laplacian of a product**: `Δ(u v) = u Δv + v Δu + 2 Γ(u, v)`. -/
theorem scalarLaplacian_mul (u v : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (u * v) =
      u * scalarLaplacian v + v * scalarLaplacian u + 2 * scalarGradientPairing u v := by
  simp only [scalarLaplacian_apply, scalarGradientPairing, Derivation.leibniz, smul_eq_mul,
    map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∂ᵢ(uᵃ) = a uᵃ⁻¹ ∂ᵢu`. -/
theorem pderiv_pow_eq_natCast_mul (i : Fin n) (u : MvPolynomial (Fin n) ℝ) (a : ℕ) :
    pderiv i (u ^ a) = (a : MvPolynomial (Fin n) ℝ) * u ^ (a - 1) * pderiv i u := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- **The Laplacian of a power**: `Δ(uᵃ) = a(a − 1) uᵃ⁻² Γ(u, u) + a uᵃ⁻¹ Δu`. -/
theorem scalarLaplacian_pow (u : MvPolynomial (Fin n) ℝ) (a : ℕ) :
    scalarLaplacian (u ^ a) =
      ((a : MvPolynomial (Fin n) ℝ) * ((a - 1 : ℕ) : MvPolynomial (Fin n) ℝ)) * u ^ (a - 2) *
          scalarGradientPairing u u +
        (a : MvPolynomial (Fin n) ℝ) * u ^ (a - 1) * scalarLaplacian u := by
  simp only [scalarLaplacian_apply, scalarGradientPairing, pderiv_pow_eq_natCast_mul,
    Derivation.leibniz,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, show a - 1 - 1 = a - 2 by omega]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hC : pderiv i (a : MvPolynomial (Fin n) ℝ) = 0 := by
    rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin n) ℝ), pderiv_C]
  rw [hC]
  ring

/-- `Γ(u, vᵇ) = b vᵇ⁻¹ Γ(u, v)`. -/
theorem scalarGradientPairing_pow_right (u v : MvPolynomial (Fin n) ℝ) (b : ℕ) :
    scalarGradientPairing u (v ^ b) =
      (b : MvPolynomial (Fin n) ℝ) * v ^ (b - 1) * scalarGradientPairing u v := by
  simp only [scalarGradientPairing, pderiv_pow_eq_natCast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Γ(uᵃ, v) = a uᵃ⁻¹ Γ(u, v)`. -/
theorem scalarGradientPairing_pow_left (u v : MvPolynomial (Fin n) ℝ) (a : ℕ) :
    scalarGradientPairing (u ^ a) v =
      (a : MvPolynomial (Fin n) ℝ) * u ^ (a - 1) * scalarGradientPairing u v := by
  simp only [scalarGradientPairing, pderiv_pow_eq_natCast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The polynomial `|x|² − x_{i₀}²`, the squared distance to the axis through `e_{i₀}`. -/
def axialRadiusSquared (i₀ : Fin n) : MvPolynomial (Fin n) ℝ :=
  scalarRadiusSquared n - X i₀ ^ 2

/-- `∂ᵢ(|x|² − x_{i₀}²) = 2xᵢ − 2x_{i₀} δᵢᵢ₀`. -/
theorem pderiv_axialRadiusSquared (i₀ i : Fin n) :
    pderiv i (axialRadiusSquared i₀) = 2 * X i - if i = i₀ then 2 * X i₀ else 0 := by
  classical
  simp only [axialRadiusSquared, scalarRadiusSquared, map_sub, map_sum, pderiv_pow_eq_natCast_mul,
    pderiv_X]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = i₀
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- `Γ(x_{i₀}, x_{i₀}) = 1`. -/
theorem scalarGradientPairing_X_X (i₀ : Fin n) :
    scalarGradientPairing (X i₀) (X i₀) = (1 : MvPolynomial (Fin n) ℝ) := by
  classical
  simp [scalarGradientPairing, pderiv_X, Pi.single_apply]

/-- `Δ x_{i₀} = 0`. -/
theorem scalarLaplacian_X (i₀ : Fin n) :
    scalarLaplacian (X i₀ : MvPolynomial (Fin n) ℝ) = 0 := by
  simp [scalarLaplacian_apply, pderiv_X, Pi.single_apply, apply_ite]

/-- `Γ(x_{i₀}, |x|² − x_{i₀}²) = 0`: the axial and the radial-to-the-axis directions are
orthogonal. -/
theorem scalarGradientPairing_X_axialRadiusSquared (i₀ : Fin n) :
    scalarGradientPairing (X i₀) (axialRadiusSquared i₀) = 0 := by
  classical
  simp [scalarGradientPairing, pderiv_X, Pi.single_apply, pderiv_axialRadiusSquared]

/-- `Γ(W, W) = 4W` for `W = |x|² − x_{i₀}²`. -/
theorem scalarGradientPairing_axialRadiusSquared (i₀ : Fin n) :
    scalarGradientPairing (axialRadiusSquared i₀) (axialRadiusSquared i₀) =
      4 * axialRadiusSquared i₀ := by
  classical
  have h : ∀ i, (2 * X i - if i = i₀ then 2 * X i₀ else 0) *
      (2 * X i - if i = i₀ then 2 * X i₀ else 0) =
        4 * X i ^ 2 - if i = i₀ then 4 * X i₀ ^ 2 else (0 : MvPolynomial (Fin n) ℝ) := by
    intro i
    split_ifs with h
    · subst h; ring
    · ring
  rw [scalarGradientPairing]
  simp only [pderiv_axialRadiusSquared, h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ← Finset.mul_sum, axialRadiusSquared, scalarRadiusSquared]
  ring

/-- `Δ(|x|² − x_{i₀}²) = 2(n − 1)`. -/
theorem scalarLaplacian_axialRadiusSquared (i₀ : Fin n) :
    scalarLaplacian (axialRadiusSquared i₀) = 2 * ((n : MvPolynomial (Fin n) ℝ) - 1) := by
  classical
  rw [scalarLaplacian_apply]
  simp only [pderiv_axialRadiusSquared]
  have h2 : ∀ i, pderiv i (2 : MvPolynomial (Fin n) ℝ) = 0 := fun i => by
    rw [← map_ofNat C 2]
    exact pderiv_C
  have e : ∀ i, pderiv i (2 * X i - if i = i₀ then 2 * X i₀ else 0) =
      2 - if i = i₀ then (2 : MvPolynomial (Fin n) ℝ) else 0 := fun i => by
    split_ifs with h
    · subst h
      simp
    · simp [Derivation.leibniz, h2, pderiv_X]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The Laplacian of `x_{i₀}ᵃ (|x|² − x_{i₀}²)ᵇ`**:
`Δ(x_{i₀}ᵃ Wᵇ) = a(a − 1) x_{i₀}ᵃ⁻² Wᵇ + 2b(2b + n − 3) x_{i₀}ᵃ Wᵇ⁻¹`, `W = |x|² − x_{i₀}²`. -/
theorem scalarLaplacian_X_pow_mul_axialRadiusSquared_pow (i₀ : Fin n) (a b : ℕ) :
    scalarLaplacian (X i₀ ^ a * axialRadiusSquared i₀ ^ b) =
      (a : MvPolynomial (Fin n) ℝ) * ((a : MvPolynomial (Fin n) ℝ) - 1) * X i₀ ^ (a - 2) *
          axialRadiusSquared i₀ ^ b +
        2 * (b : MvPolynomial (Fin n) ℝ) *
          (2 * (b : MvPolynomial (Fin n) ℝ) + (n : MvPolynomial (Fin n) ℝ) - 3) * X i₀ ^ a *
          axialRadiusSquared i₀ ^ (b - 1) := by
  rw [scalarLaplacian_mul, scalarLaplacian_pow, scalarLaplacian_pow, scalarGradientPairing_pow_left,
    scalarGradientPairing_pow_right, scalarGradientPairing_X_X, scalarLaplacian_X,
    scalarGradientPairing_X_axialRadiusSquared, scalarGradientPairing_axialRadiusSquared,
    scalarLaplacian_axialRadiusSquared]
  have ha : (a : MvPolynomial (Fin n) ℝ) * ((a - 1 : ℕ) : MvPolynomial (Fin n) ℝ) =
      (a : MvPolynomial (Fin n) ℝ) * ((a : MvPolynomial (Fin n) ℝ) - 1) := by
    rcases a with _ | a
    · simp
    · rw [Nat.add_sub_cancel]
      push_cast
      ring
  rw [ha]
  rcases b with _ | _ | b
  · simp
  · simp
    ring
  · rw [show b + 2 - 1 = b + 1 by omega, show b + 2 - 2 = b by omega]
    push_cast
    ring

end Axial

/-! ## A great circle through the pole -/

/-- The point `t e₀ + s e₁` of `ℝⁿ`, `n ≥ 2`. -/
def planePoint (hn : 2 ≤ n) (t s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, by omega⟩ t + EuclideanSpace.single ⟨1, by omega⟩ s

/-- The coordinates of `t e₀ + s e₁`. -/
theorem planePoint_apply (hn : 2 ≤ n) (t s : ℝ) (i : Fin n) :
    planePoint hn t s i =
      (if i = ⟨0, by omega⟩ then t else 0) + (if i = ⟨1, by omega⟩ then s else 0) := by
  simp [planePoint]

/-- `|t e₀ + s e₁|² = t² + s²`. -/
theorem sum_sq_planePoint (hn : 2 ≤ n) (t s : ℝ) :
    ∑ i, planePoint hn t s i ^ 2 = t ^ 2 + s ^ 2 := by
  have h : ∀ i : Fin n, planePoint hn t s i ^ 2 =
      (if i = ⟨0, by omega⟩ then t ^ 2 else 0) + (if i = ⟨1, by omega⟩ then s ^ 2 else 0) := by
    intro i
    rw [planePoint_apply]
    split_ifs with h0 h1 h1
    · exact absurd (h0.symm.trans h1) (by simp)
    · ring
    · ring
    · ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `t e₀ + s e₁` lies on the sphere when `t² + s² = 1`. -/
theorem planePoint_mem_unitSphere (hn : 2 ≤ n) {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    planePoint hn t s ∈ unitSphere n := by
  rw [mem_unitSphere_iff]
  have h2 := EuclideanSpace.real_norm_sq_eq (planePoint hn t s)
  rw [sum_sq_planePoint, h] at h2
  nlinarith [norm_nonneg (planePoint hn t s)]

/-- The point `t e₀ + s e₁` of the sphere, `t² + s² = 1`. -/
def planeSpherePoint (hn : 2 ≤ n) (t s : ℝ) (h : t ^ 2 + s ^ 2 = 1) : unitSphere n :=
  ⟨planePoint hn t s, planePoint_mem_unitSphere hn h⟩

/-- The pole `e₀` of the sphere. -/
def zonalPole (hn : 2 ≤ n) : unitSphere n :=
  planeSpherePoint hn 1 0 (by norm_num)

/-- `⟨ω, e₀⟩ = ω₀`. -/
theorem inner_zonalPole (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (zonalPole hn : EuclideanSpace ℝ (Fin n)) = x ⟨0, by omega⟩ := by
  rw [real_inner_euclideanSpace_eq_sum]
  change ∑ i, x i * planePoint hn 1 0 i = _
  simp [planePoint_apply]

/-- `(t e₀ + s e₁)₀ = t`. -/
theorem planePoint_apply_zero (hn : 2 ≤ n) (t s : ℝ) :
    planePoint hn t s ⟨0, by omega⟩ = t := by
  rw [planePoint_apply]
  simp

/-! ## Restriction of a polynomial to the plane of `e₀`, `e₁` -/

/-- The substitution `x ↦ t e₀ + s e₁`, from polynomials in `n` variables to polynomials in
`(t, s)`. -/
def planeRestriction (hn : 2 ≤ n) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval fun i => if i = (⟨0, by omega⟩ : Fin n) then MvPolynomial.X 0
    else if i = (⟨1, by omega⟩ : Fin n) then MvPolynomial.X 1 else 0

/-- `(p ∘ plane)(t, s) = p(t e₀ + s e₁)`. -/
theorem eval_planeRestriction (hn : 2 ≤ n) (p : MvPolynomial (Fin n) ℝ) (t s : ℝ) :
    MvPolynomial.eval ![t, s] (planeRestriction hn p) =
      MvPolynomial.eval (euclideanSpaceEquiv n (planePoint hn t s)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i _ =>
      simp only [map_mul, MvPolynomial.eval_X, euclideanSpaceEquiv_apply_coord,
        planePoint_apply, planeRestriction, MvPolynomial.aeval_X]
      congr 1
      split_ifs with h0 h1 <;> simp_all

/-- The restriction to the plane preserves homogeneity. -/
theorem isHomogeneous_planeRestriction (hn : 2 ≤ n) {p : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) : (planeRestriction hn p).IsHomogeneous k := by
  have h := hp.aeval (fun i => if i = (⟨0, by omega⟩ : Fin n) then MvPolynomial.X 0
    else if i = (⟨1, by omega⟩ : Fin n) then MvPolynomial.X 1 else (0 : MvPolynomial (Fin 2) ℝ))
    (n := 1) fun i => by
      split_ifs
      · exact MvPolynomial.isHomogeneous_X _ _
      · exact MvPolynomial.isHomogeneous_X _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
  rwa [one_mul] at h

/-! ## The profile of a polynomial along the pole -/

/-- The even part in `s` of `p(t e₀ + s e₁)`, with `s²` replaced by `1 − t²`: a polynomial `F` in
`t` with `F(ω₀) = p(ω)` for every `p` invariant under the rotations fixing `e₀`
(`zonalProfile`). -/
def planeProfile (hn : 2 ≤ n) (p : MvPolynomial (Fin n) ℝ) : Polynomial ℝ :=
  ∑ m ∈ (planeRestriction hn p).support, if Even (m 1) then
    Polynomial.C ((planeRestriction hn p).coeff m) * Polynomial.X ^ (m 0) *
      (1 - Polynomial.X ^ 2) ^ (m 1 / 2) else 0

/-- The same expression as a polynomial on `ℝⁿ`: `∑ c_m x₀^{m₀} (|x|² − x₀²)^{m₁/2}` over the
monomials with `m₁` even. -/
def axialPart (hn : 2 ≤ n) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ m ∈ (planeRestriction hn p).support, if Even (m 1) then
    MvPolynomial.C ((planeRestriction hn p).coeff m) * MvPolynomial.X ⟨0, by omega⟩ ^ (m 0) *
      axialRadiusSquared ⟨0, by omega⟩ ^ (m 1 / 2) else 0

/-- `(sʲ + (−s)ʲ) / 2 = (s²)^{j/2}` for even `j`, and `0` for odd `j`. -/
theorem pow_add_neg_pow_div_two (s : ℝ) (j : ℕ) :
    (s ^ j + (-s) ^ j) / 2 = if Even j then (s ^ 2) ^ (j / 2) else 0 := by
  split_ifs with h
  · rw [h.neg_pow, ← pow_mul, Nat.two_mul_div_two_of_even h]
    ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_pow]
    ring

/-- **The even part in `s` is the profile**: `(p(t e₀ + s e₁) + p(t e₀ − s e₁)) / 2 = F(t)` when
`s² = 1 − t²`. -/
theorem eval_planePoint_add_eval_planePoint_neg (hn : 2 ≤ n) (p : MvPolynomial (Fin n) ℝ)
    {t s : ℝ} (h : s ^ 2 = 1 - t ^ 2) :
    (MvPolynomial.eval (euclideanSpaceEquiv n (planePoint hn t s)) p +
        MvPolynomial.eval (euclideanSpaceEquiv n (planePoint hn t (-s))) p) / 2 =
      (planeProfile hn p).eval t := by
  rw [← eval_planeRestriction, ← eval_planeRestriction, MvPolynomial.eval_eq',
    MvPolynomial.eval_eq', ← Finset.sum_add_distrib, Finset.sum_div, planeProfile,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e := pow_add_neg_pow_div_two s (m 1)
  split_ifs with hm
  · simp only [hm, ↓reduceIte] at e
    rw [h] at e
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one]
    rw [← e]
    ring
  · simp only [hm, ↓reduceIte] at e
    simp only [Polynomial.eval_zero]
    linear_combination (planeRestriction hn p).coeff m * t ^ (m 0) * e

/-- A monomial of a homogeneous polynomial in two variables has total degree the degree. -/
theorem add_eq_of_mem_support_of_isHomogeneous {g : MvPolynomial (Fin 2) ℝ} {k : ℕ}
    (hg : g.IsHomogeneous k) {m : Fin 2 →₀ ℕ} (hm : m ∈ g.support) : m 0 + m 1 = k := by
  have := hg (MvPolynomial.mem_support_iff.1 hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this

/-- On the sphere, the axial part is the profile of `ω₀`. -/
theorem eval_axialPart (hn : 2 ≤ n) (p : MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) :
    MvPolynomial.eval x (axialPart hn p) = (planeProfile hn p).eval (x ⟨0, by omega⟩) := by
  rw [axialPart, planeProfile, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · simp [axialRadiusSquared, scalarRadiusSquared, hx]
  · simp

/-- The axial part of a homogeneous polynomial is homogeneous of the same degree. -/
theorem isHomogeneous_axialPart (hn : 2 ≤ n) {p : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) : (axialPart hn p).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  split_ifs with he
  · have hk := add_eq_of_mem_support_of_isHomogeneous (isHomogeneous_planeRestriction hn hp) hm
    have hW : (axialRadiusSquared (⟨0, by omega⟩ : Fin n)).IsHomogeneous 2 :=
      (scalarRadiusSquared_isHomogeneous n).sub (MvPolynomial.isHomogeneous_X_pow _ 2)
    have h := ((MvPolynomial.isHomogeneous_C (Fin n) ((planeRestriction hn p).coeff m)).mul
      (MvPolynomial.isHomogeneous_X_pow (⟨0, by omega⟩ : Fin n) (m 0))).mul (hW.pow (m 1 / 2))
    have e : 0 + m 0 + 2 * (m 1 / 2) = k := by
      have := Nat.two_mul_div_two_of_even he
      omega
    rwa [e] at h
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- The profile of a homogeneous polynomial of degree `k` has degree at most `k`. -/
theorem natDegree_planeProfile_le (hn : 2 ≤ n) {p : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) : (planeProfile hn p).natDegree ≤ k := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with he
  · have hk := add_eq_of_mem_support_of_isHomogeneous (isHomogeneous_planeRestriction hn hp) hm
    have h2 : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine (add_le_add (Polynomial.natDegree_C_mul_X_pow_le _ _)
      ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h2))).trans ?_
    have := Nat.div_mul_cancel (even_iff_two_dvd.1 he)
    omega
  · simp

/-- `|x|² − x₀²` at `t e₀ + s e₁` is `s²`. -/
theorem eval_axialRadiusSquared_planePoint (hn : 2 ≤ n) (t s : ℝ) :
    MvPolynomial.eval (euclideanSpaceEquiv n (planePoint hn t s))
      (axialRadiusSquared (⟨0, by omega⟩ : Fin n)) = s ^ 2 := by
  have h := sum_sq_planePoint hn t s
  simp only [axialRadiusSquared, scalarRadiusSquared, map_sub, map_sum, map_pow,
    MvPolynomial.eval_X, euclideanSpaceEquiv_apply_coord, planePoint_apply_zero, h]
  ring

/-- **The Laplacian of the axial part along the great circle**: at `t e₀ + s e₁` with
`s² = 1 − t²`, `Δ(axial part of p)` is the zonal operator
`(1 − t²) F'' − (n − 1) t F' + k(k + n − 2) F` applied to the profile `F` of `p`. -/
theorem eval_scalarLaplacian_axialPart (hn : 2 ≤ n) {p : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) {t s : ℝ} (h : s ^ 2 = 1 - t ^ 2) :
    MvPolynomial.eval (euclideanSpaceEquiv n (planePoint hn t s))
        (scalarLaplacian (axialPart hn p)) =
      (zonalOperator ((n : ℝ) - 1) ((k : ℝ) * (k + n - 2)) (planeProfile hn p)).eval t := by
  rw [axialPart, map_sum, map_sum, planeProfile, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with he
  · have hk := add_eq_of_mem_support_of_isHomogeneous (isHomogeneous_planeRestriction hn hp) hm
    have hab : m 0 + 2 * (m 1 / 2) = k := by
      have := Nat.two_mul_div_two_of_even he
      omega
    set c := (planeRestriction hn p).coeff m
    have e1 : scalarLaplacian (MvPolynomial.C c * MvPolynomial.X (⟨0, by omega⟩ : Fin n) ^ (m 0) *
        axialRadiusSquared (⟨0, by omega⟩ : Fin n) ^ (m 1 / 2)) =
        c • scalarLaplacian (MvPolynomial.X (⟨0, by omega⟩ : Fin n) ^ (m 0) *
          axialRadiusSquared (⟨0, by omega⟩ : Fin n) ^ (m 1 / 2)) := by
      rw [mul_assoc, MvPolynomial.C_mul', map_smul]
    have e2 : zonalOperator ((n : ℝ) - 1) ((k : ℝ) * (k + n - 2))
        (Polynomial.C c * Polynomial.X ^ (m 0) * (1 - Polynomial.X ^ 2) ^ (m 1 / 2)) =
        c • zonalOperator ((n : ℝ) - 1) ((k : ℝ) * (k + n - 2))
          (Polynomial.X ^ (m 0) * (1 - Polynomial.X ^ 2) ^ (m 1 / 2)) := by
      rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul]
    rw [e1, e2, MvPolynomial.smul_eval, Polynomial.eval_smul,
      scalarLaplacian_X_pow_mul_axialRadiusSquared_pow, ← hab, zonalOperator_X_pow_mul]
    simp only [map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat, MvPolynomial.eval_X,
      euclideanSpaceEquiv_apply_coord, planePoint_apply_zero, eval_axialRadiusSquared_planePoint,
      h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, smul_eq_mul, map_one,
      Polynomial.eval_natCast, Polynomial.eval_ofNat]
  · simp

/-! ## The zonal profile -/

/-- A point of the sphere has coordinates in `[−1, 1]`: `ωᵢ² ≤ 1`. -/
theorem sq_unitSphere_apply_le_one (ω : unitSphere n) (i : Fin n) :
    (ω : EuclideanSpace ℝ (Fin n)) i ^ 2 ≤ 1 := by
  rw [← sum_sq_of_mem_unitSphere ω.2]
  exact Finset.single_le_sum (f := fun j => (ω : EuclideanSpace ℝ (Fin n)) j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- A point of the sphere with prescribed first coordinate `t ∈ [−1, 1]`: `t e₀ + √(1 − t²) e₁`. -/
theorem exists_planeSpherePoint (hn : 2 ≤ n) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    ∃ ω : unitSphere n, (ω : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩ = t :=
  ⟨planeSpherePoint hn t (Real.sqrt (1 - t ^ 2)) (by rw [Real.sq_sqrt (by linarith)]; ring),
    planePoint_apply_zero hn t _⟩

/-- **Harmonics invariant about the pole are Gegenbauer profiles**: for `n ≥ 2`, if the
restriction to the sphere of `p ∈ H_k` depends only on `ω₀`, then `p(ω) = F(ω₀)` for a polynomial
`F` of degree at most `k` solving `(1 − t²) F'' − (n − 1) t F' + k(k + n − 2) F = 0`. -/
theorem exists_profile_of_invariant (hn : 2 ≤ n) {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k)
    (hinv : ∀ ω ω' : unitSphere n,
      (ω : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩ = (ω' : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩ →
        scalarSphereRestrict n p ω = scalarSphereRestrict n p ω') :
    ∃ F : Polynomial ℝ, F.natDegree ≤ k ∧
      zonalOperator ((n : ℝ) - 1) ((k : ℝ) * (k + n - 2)) F = 0 ∧
      ∀ ω : unitSphere n,
        scalarSphereRestrict n p ω = F.eval ((ω : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩) := by
  rw [mem_scalarHarmonicSubmodule] at hp
  set F := planeProfile hn p
  set i₀ : Fin n := ⟨0, by omega⟩
  -- `p(ω) = F(ω₀)`: average over the two points `t e₀ ± s e₁` with the same `ω₀`
  have hZ : ∀ ω : unitSphere n, scalarSphereRestrict n p ω =
      F.eval ((ω : EuclideanSpace ℝ (Fin n)) i₀) := by
    intro ω
    set t := (ω : EuclideanSpace ℝ (Fin n)) i₀
    have ht := sq_unitSphere_apply_le_one ω i₀
    set s := Real.sqrt (1 - t ^ 2)
    have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    have hpos : t ^ 2 + s ^ 2 = 1 := by rw [hs]; ring
    have hneg : t ^ 2 + (-s) ^ 2 = 1 := by rw [neg_sq, hs]; ring
    have epos := hinv ω (planeSpherePoint hn t s hpos) (planePoint_apply_zero hn t s).symm
    have eneg := hinv ω (planeSpherePoint hn t (-s) hneg) (planePoint_apply_zero hn t (-s)).symm
    rw [← eval_planePoint_add_eval_planePoint_neg hn p hs]
    change _ = (scalarSphereRestrict n p (planeSpherePoint hn t s hpos) +
      scalarSphereRestrict n p (planeSpherePoint hn t (-s) hneg)) / 2
    rw [← epos, ← eneg]
    ring
  -- `p` is its axial part, hence the axial part is harmonic
  have hP : p = axialPart hn p := by
    refine scalarSphereRestrict_injOn_homogeneous (by omega)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).2 hp.1)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (isHomogeneous_axialPart hn hp.1))
      (funext fun ω => ?_)
    rw [hZ, scalarSphereRestrict_apply,
      eval_axialPart hn p (x := euclideanSpaceEquiv n ω) (sum_sq_of_mem_unitSphere ω.2)]
    rfl
  -- the differential equation, on `[−1, 1]` and hence identically
  have hL : zonalOperator ((n : ℝ) - 1) ((k : ℝ) * (k + n - 2)) F = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht => ?_)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hs : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    have h := eval_scalarLaplacian_axialPart hn hp.1 hs
    rw [← hP, hp.2, map_zero] at h
    exact h.symm
  exact ⟨F, natDegree_planeProfile_le hn hp.1, hL, hZ⟩

/-- `|⟨ω, η⟩| ≤ 1` on the sphere. -/
theorem sq_inner_unitSphere_le_one (ω η : unitSphere n) :
    inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ^ 2 ≤ 1 := by
  have h := abs_real_inner_le_norm (ω : EuclideanSpace ℝ (Fin n)) η
  rw [mem_unitSphere_iff.1 ω.2, mem_unitSphere_iff.1 η.2, one_mul] at h
  nlinarith [abs_le.1 h]

/-- **The zonal profile**: for `n ≥ 2` there is a polynomial `F` of degree at most `k` with
`Z_k(ω, η) = F(⟨ω, η⟩)`, and `F` solves `(1 − t²) F'' − (n − 1) t F' + k(k + n − 2) F = 0`. -/
theorem exists_zonalProfile (hn : 2 ≤ n) (k : ℕ) :
    ∃ F : Polynomial ℝ, F.natDegree ≤ k ∧
      zonalOperator ((n : ℝ) - 1) ((k : ℝ) * (k + n - 2)) F = 0 ∧
      ∀ ω η : unitSphere n,
        zonalKernel n k ω η = F.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) := by
  obtain ⟨p, hp, hpZ⟩ := exists_sphericalHarmonicEval_eq k (zonalHarmonic n k (zonalPole hn))
  have hv : ∀ ζ : unitSphere n, zonalKernel n k ζ (zonalPole hn) = scalarSphereRestrict n p ζ :=
    fun ζ => by rw [zonalKernel_comm, zonalKernel, hpZ]
  obtain ⟨F, hdeg, hL, hZ⟩ := exists_profile_of_invariant hn hp fun ω ω' h => by
    rw [← hv, ← hv]
    exact zonalKernel_eq_of_inner_eq k (by rw [inner_zonalPole, inner_zonalPole, h])
  refine ⟨F, hdeg, hL, fun ω η => ?_⟩
  obtain ⟨ω', hω'⟩ := exists_planeSpherePoint hn (sq_inner_unitSphere_le_one ω η)
  rw [zonalKernel_eq_of_inner_eq k (ω' := ω') (η' := zonalPole hn)
    (by rw [inner_zonalPole, hω']), hv, hZ, hω']

/-- For `n ≥ 1` the sphere has positive area. -/
theorem sphereMeasure_real_univ_pos (hn : 0 < n) : 0 < (sphereMeasure n).real Set.univ := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty hn
  have : Nonempty (unitSphere n) := ⟨⟨u, hu⟩⟩
  exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ Set.univ_nonempty) (measure_ne_top _ _)

/-- The pole is a unit vector: `⟨e₀, e₀⟩ = 1`. -/
theorem inner_zonalPole_self (hn : 2 ≤ n) :
    inner ℝ (zonalPole hn : EuclideanSpace ℝ (Fin n)) (zonalPole hn) = 1 := by
  rw [inner_zonalPole]
  exact planePoint_apply_zero hn 1 0

/-- **The kernel is bounded by its diagonal**: `|Z_k(ω, η)| ≤ Z_k(η, η)` (Cauchy–Schwarz in
`H_k`, the diagonal being constant). -/
theorem abs_zonalKernel_le (k : ℕ) (ω η : unitSphere n) :
    |zonalKernel n k ω η| ≤ zonalKernel n k η η := by
  have h := abs_real_inner_le_norm (zonalHarmonic n k η) (zonalHarmonic n k ω)
  rw [← zonalKernel_eq_inner] at h
  have hn : ‖zonalHarmonic n k ω‖ = ‖zonalHarmonic n k η‖ := by
    have e := zonalKernel_self_eq k ω η
    rw [zonalKernel_self_eq_norm_sq, zonalKernel_self_eq_norm_sq] at e
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e
  rw [hn, ← sq, ← zonalKernel_self_eq_norm_sq] at h
  exact h

/-! ## The addition theorem, `n ≥ 3` -/

/-- `C_k^{(n−2)/2}` solves the zonal equation `(1 − t²) y'' − (n − 1) t y' + k(k + n − 2) y = 0`
(the Gegenbauer equation at `μ = (n − 2)/2`); no hypothesis on `n`. -/
theorem zonalOperator_gegenbauerPolynomial (n k : ℕ) :
    zonalOperator ((n : ℝ) - 1) ((k : ℝ) * (k + n - 2))
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k) = 0 := by
  have h := gegenbauerPolynomial_differentialEquation (((n : ℝ) - 2) / 2) k
  rw [show 2 * (((n : ℝ) - 2) / 2) + 1 = (n : ℝ) - 1 by ring,
    show (k : ℝ) * (k + 2 * (((n : ℝ) - 2) / 2)) = k * (k + n - 2) by ring] at h
  rw [zonalOperator_apply]
  exact h

/-- `C_k^{(n−2)/2}(1) = (n − 2)_k / k! > 0` for `n ≥ 3`. -/
theorem gegenbauerPolynomial_eval_one_pos (hn : 3 ≤ n) (k : ℕ) :
    0 < (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [gegenbauerPolynomial_eval_one]
  have := ascPochhammer_pos k (2 * (((n : ℝ) - 2) / 2)) (by linarith)
  positivity

/-- **The polynomial solutions of the zonal equation are the multiples of `C_k^{(n−2)/2}`**, for
`n ≥ 3`: `F = (F(1) / C_k^μ(1)) C_k^μ` for every solution of degree at most `k`. -/
theorem eq_C_mul_gegenbauerPolynomial (hn : 3 ≤ n) {k : ℕ} {F : Polynomial ℝ}
    (hdeg : F.natDegree ≤ k) (hL : zonalOperator ((n : ℝ) - 1) ((k : ℝ) * (k + n - 2)) F = 0) :
    F = Polynomial.C (F.eval 1 / (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) *
      gegenbauerPolynomial (((n : ℝ) - 2) / 2) k := by
  set G := gegenbauerPolynomial (((n : ℝ) - 2) / 2) k
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hGk : G.coeff k ≠ 0 := by
    rw [coeff_gegenbauerPolynomial_self]
    have := ascPochhammer_pos k (((n : ℝ) - 2) / 2) (by linarith)
    positivity
  have hc : ∀ i < k, (k : ℝ) * (k + n - 2) - (i : ℝ) * ((i : ℝ) - 1) - ((n : ℝ) - 1) * i ≠ 0 := by
    intro i hi
    have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    rw [show (k : ℝ) * (k + n - 2) - (i : ℝ) * ((i : ℝ) - 1) - ((n : ℝ) - 1) * i =
      (k - i) * (k + i + n - 2) by ring]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact mul_ne_zero (by linarith) (by linarith)
  have hFG := eq_C_mul_of_zonalOperator_eq_zero hc hL (zonalOperator_gegenbauerPolynomial n k)
    hdeg (natDegree_gegenbauerPolynomial_le _ k) hGk
  have h1 : F.eval 1 / G.eval 1 = F.coeff k / G.coeff k := by
    have hG1 := (gegenbauerPolynomial_eval_one_pos hn k).ne'
    conv_lhs => rw [hFG]
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_div_cancel_right₀ _ hG1]
  rw [h1]
  exact hFG

/-- **The addition theorem, normalized form** ([DSS92, II.1.3, p. 164]; [BDS82, 11.1.2,
p. 66]): for `n ≥ 3`, `Z_k(ω, η) = (dim H_k / σ(S^{n−1})) · C_k^μ(⟨ω, η⟩) / C_k^μ(1)`,
`μ = (n − 2)/2`; `C_k^μ / C_k^μ(1)` is the Legendre polynomial `P_{k,n}` of the sources. -/
theorem zonalKernel_eq_div_gegenbauerPolynomial (hn : 3 ≤ n) (k : ℕ) (ω η : unitSphere n) :
    zonalKernel n k ω η =
      Module.finrank ℝ (scalarHarmonicSubmodule n k) / (sphereMeasure n).real Set.univ *
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) := by
  obtain ⟨F, hdeg, hL, hZ⟩ := exists_zonalProfile (by omega : 2 ≤ n) k
  have hF1 : F.eval 1 = Module.finrank ℝ (scalarHarmonicSubmodule n k) /
      (sphereMeasure n).real Set.univ := by
    have h := hZ (zonalPole (by omega)) (zonalPole (by omega))
    rw [inner_zonalPole_self, zonalKernel_self_eq_finrank_div (by omega)] at h
    exact h.symm
  rw [hZ, eq_C_mul_gegenbauerPolynomial hn hdeg hL, Polynomial.eval_mul, Polynomial.eval_C, hF1]
  ring

/-- `dim H_k / C_k^{(n−2)/2}(1) = (2k + n − 2) / (n − 2)` for `n ≥ 3`. -/
theorem finrank_div_gegenbauerPolynomial_eval_one (hn : 3 ≤ n) (k : ℕ) :
    (Module.finrank ℝ (scalarHarmonicSubmodule n k) : ℝ) /
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 =
      (2 * k + n - 2) / (n - 2) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hG1 := (gegenbauerPolynomial_eval_one_pos hn k).ne'
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [div_eq_div_iff hG1 hn2, mul_comm, finrank_scalarHarmonic_mul_eq hn k]

/-- **The addition theorem**: for `n ≥ 3`, with `μ = (n − 2)/2`,
`Z_k(ω, η) = (2k + n − 2) / ((n − 2) σ(S^{n−1})) · C_k^μ(⟨ω, η⟩)`. -/
theorem zonalKernel_eq_gegenbauerPolynomial (hn : 3 ≤ n) (k : ℕ) (ω η : unitSphere n) :
    zonalKernel n k ω η =
      (2 * k + n - 2) / ((n - 2) * (sphereMeasure n).real Set.univ) *
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
          (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) := by
  rw [zonalKernel_eq_div_gegenbauerPolynomial hn]
  have h := finrank_div_gegenbauerPolynomial_eval_one hn k
  calc _ = (Module.finrank ℝ (scalarHarmonicSubmodule n k) : ℝ) /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 / (sphereMeasure n).real Set.univ *
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
          (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) := by ring
    _ = _ := by rw [h, div_div]

/-- **The addition theorem for orthonormal bases**: for `n ≥ 3`, if `Y₁, …, Y_d` are spherical
harmonics of degree `k`, orthonormal in `L²(σ)`, and `d = dim H_k`, then
`∑ᵢ Yᵢ(ω) Yᵢ(η) = (2k + n − 2) / ((n − 2) σ(S^{n−1})) · C_k^{(n−2)/2}(⟨ω, η⟩)`. -/
theorem sum_mul_eq_gegenbauerPolynomial_of_orthonormal (hn : 3 ≤ n) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} {Y : ι → unitSphere n → ℝ}
    (hY : ∀ i, Y i ∈ sphericalHarmonicSubmodule n k)
    (hon : ∀ i j, ∫ ω, Y i ω * Y j ω ∂sphereMeasure n = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule n k))
    (ω η : unitSphere n) :
    ∑ i, Y i ω * Y i η =
      (2 * k + n - 2) / ((n - 2) * (sphereMeasure n).real Set.univ) *
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
          (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) := by
  rw [← zonalKernel_eq_sum_of_orthonormal hY hon hcard, zonalKernel_eq_gegenbauerPolynomial hn]

/-- **The projection onto `H_k` as an integral operator** ([DSS92, II.1.3, p. 164]): for `n ≥ 3`
and `f ∈ L²(σ)`, `(S(k) f)(ξ) = (dim H_k / σ(S^{n−1})) ∫ P_k(⟨ω, ξ⟩) f(ω) dσ(ω)`, with
`P_k = C_k^{(n−2)/2} / C_k^{(n−2)/2}(1)`. -/
theorem sphericalHarmonicProjection_eval_eq_integral (hn : 3 ≤ n) (k : ℕ)
    (f : Lp ℝ 2 (sphereMeasure n)) (ξ : unitSphere n) :
    sphericalHarmonicEval n k ξ
        ⟨sphericalHarmonicProjection n k f, sphericalHarmonicProjection_mem k f⟩ =
      Module.finrank ℝ (scalarHarmonicSubmodule n k) / (sphereMeasure n).real Set.univ *
        ∫ ω, (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) ξ) /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * f ω ∂sphereMeasure n := by
  rw [← integral_zonalKernel_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [zonalKernel_comm, zonalKernel_eq_div_gegenbauerPolynomial hn]
  ring

/-- **The zonal harmonic exists** ([BDS82, 11.1.2, p. 66]): for `n ≥ 3` and every pole `ξ`,
`ω ↦ C_k^{(n−2)/2}(⟨ω, ξ⟩)` is a spherical harmonic of degree `k`. -/
theorem gegenbauerPolynomial_inner_mem_sphericalHarmonicSubmodule (hn : 3 ≤ n) (k : ℕ)
    (ξ : unitSphere n) :
    (fun ω : unitSphere n => (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
      (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) ξ)) ∈ sphericalHarmonicSubmodule n k := by
  obtain ⟨p, hp, hpZ⟩ := exists_sphericalHarmonicEval_eq k (zonalHarmonic n k ξ)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set c := (2 * k + n - 2) / ((n - 2) * (sphereMeasure n).real Set.univ)
  have hc : c ≠ 0 := by
    have := sphereMeasure_real_univ_pos (by omega : 0 < n)
    have : (0 : ℝ) < n - 2 := by linarith
    have : (0 : ℝ) < 2 * k + n - 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    positivity
  have h : (fun ω : unitSphere n => (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
      (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) ξ)) = c⁻¹ • scalarSphereRestrict n p := by
    funext ω
    rw [Pi.smul_apply, ← hpZ, ← zonalKernel, zonalKernel_comm,
      zonalKernel_eq_gegenbauerPolynomial hn, smul_eq_mul, inv_mul_cancel_left₀ hc]
  rw [h]
  exact Submodule.smul_mem _ _ ⟨p, hp, rfl⟩

/-- **The zonal harmonic is unique** ([BDS82, 11.1.2, p. 66]): for `n ≥ 3`, a spherical
harmonic `Y` of degree `k` with `Y(A ω) = Y(ω)` for every `A ∈ O(n)` fixing the pole `ξ` is
`Y(ω) = Y(ξ) C_k^μ(⟨ω, ξ⟩) / C_k^μ(1)`, `μ = (n − 2)/2`. -/
theorem eq_gegenbauerPolynomial_of_invariant (hn : 3 ≤ n) {k : ℕ} {Y : unitSphere n → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule n k) (ξ : unitSphere n)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalSphereHomeomorph A ξ = ξ →
      ∀ ω, Y (orthogonalSphereHomeomorph A ω) = Y ω)
    (ω : unitSphere n) :
    Y ω = Y ξ * ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
        (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) ξ) /
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨p, hp, rfl⟩ := hY
  obtain ⟨R, hR, -⟩ := exists_orthogonal_apply_eq (zonalPole hn2) ξ
  -- `q = p ∘ R`, a harmonic whose restriction depends only on `ω₀`
  set q := scalarLinearSubst (orthogonalMatrix R) p
  have hq : q ∈ scalarHarmonicSubmodule n k := scalarLinearSubst_mem_scalarHarmonicSubmodule R.2 hp
  have hqR : ∀ ζ, scalarSphereRestrict n q ζ =
      scalarSphereRestrict n p (orthogonalSphereHomeomorph R ζ) := fun ζ => by
    rw [scalarSphereRestrict_scalarLinearSubst]
  have hinner : ∀ ζ : unitSphere n, inner ℝ (orthogonalSphereHomeomorph R ζ :
      EuclideanSpace ℝ (Fin n)) ξ = (ζ : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩ := fun ζ => by
    rw [← hR, inner_orthogonalSphereHomeomorph, inner_zonalPole]
  obtain ⟨F, hdeg, hL, hF⟩ := exists_profile_of_invariant hn2 hq fun ζ ζ' h => by
    rw [hqR, hqR]
    obtain ⟨A, hA, hAξ⟩ := exists_orthogonal_apply_eq_apply_eq (ω := orthogonalSphereHomeomorph R ζ)
      (η := ξ) (ω' := orthogonalSphereHomeomorph R ζ') (η' := ξ) (by rw [hinner, hinner, h])
    rw [← hA, hinv A hAξ]
  have hF' := eq_C_mul_gegenbauerPolynomial hn hdeg hL
  -- evaluate at `ζ = R⁻¹ ω`
  have key : ∀ ω' : unitSphere n, scalarSphereRestrict n p ω' = F.eval 1 /
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 *
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
        (inner ℝ (ω' : EuclideanSpace ℝ (Fin n)) ξ) := fun ω' => by
    have hω' : orthogonalSphereHomeomorph R (orthogonalSphereHomeomorph R⁻¹ ω') = ω' := by
      rw [← orthogonalSphereHomeomorph_mul, mul_inv_cancel, orthogonalSphereHomeomorph_one]
    have h := hF (orthogonalSphereHomeomorph R⁻¹ ω')
    rw [hqR, hω', ← hinner, hω', hF', Polynomial.eval_mul, Polynomial.eval_C] at h
    exact h
  have hG1 := (gegenbauerPolynomial_eval_one_pos hn k).ne'
  have hξ := key ξ
  rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 ξ.2, one_pow,
    div_mul_cancel₀ _ hG1] at hξ
  rw [key ω, hξ]
  ring

/-- **The bound of [BDS82, 11.1.2, p. 66]**: `|C_k^{(n−2)/2}(t)| ≤ C_k^{(n−2)/2}(1)` on
`[−1, 1]` for `n ≥ 3`, i.e. `|P_k| ≤ 1` for the normalized polynomial; from
`|Z_k(ω, η)| ≤ Z_k(η, η)`. -/
theorem abs_gegenbauerPolynomial_le (hn : 3 ≤ n) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t| ≤
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨ω, hω⟩ := exists_planeSpherePoint hn2 (t := t) (by nlinarith [ht.1, ht.2])
  have h := abs_zonalKernel_le k ω (zonalPole hn2)
  rw [zonalKernel_eq_gegenbauerPolynomial hn, zonalKernel_eq_gegenbauerPolynomial hn,
    inner_zonalPole, hω, inner_zonalPole_self, abs_mul] at h
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (2 * k + n - 2) / ((n - 2) * (sphereMeasure n).real Set.univ) := by
    have := sphereMeasure_real_univ_pos (by omega : 0 < n)
    have : (0 : ℝ) < n - 2 := by linarith
    have : (0 : ℝ) < 2 * k + n - 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    positivity
  rw [abs_of_pos hc] at h
  exact le_of_mul_le_mul_left h hc

/-- The length of the circle: `σ(S¹) = 2π`. -/
theorem sphereMeasure_real_univ_two : (sphereMeasure 2).real Set.univ = 2 * Real.pi := by
  rw [sphereMeasure_real_univ]
  norm_num [Real.sq_sqrt Real.pi_pos.le, Real.Gamma_two]

/-- **The zonal harmonics of the circle** (`n = 2`, the Chebyshev case `μ = 0`): for `k ≥ 1`,
`Z_k(ω, η) = T_k(⟨ω, η⟩) / π`, `T_k` the Chebyshev polynomial of the first kind. -/
theorem zonalKernel_two_eq_chebyshev {k : ℕ} (hk : 1 ≤ k) (ω η : unitSphere 2) :
    zonalKernel 2 k ω η =
      (Polynomial.Chebyshev.T ℝ k).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) / Real.pi := by
  obtain ⟨F, hdeg, hL, hZ⟩ := exists_zonalProfile le_rfl k
  set G := Polynomial.Chebyshev.T ℝ k with hGdef
  have hG : zonalOperator (((2 : ℕ) : ℝ) - 1) ((k : ℝ) * (k + (2 : ℕ) - 2)) G = 0 := by
    have h := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T
      (R := ℝ) (k : ℤ)
    rw [zonalOperator_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      Function.id_def] at h
    rw [hGdef, h]
    simp only [Nat.cast_ofNat, Int.cast_natCast]
    rw [show ((2 : ℝ) - 1) = 1 by norm_num, show (k : ℝ) * (k + 2 - 2) = k ^ 2 by ring]
    simp [map_pow]
  have hdegG : G.natDegree = k := by
    rw [Polynomial.Chebyshev.natDegree_T]
    simp
  have hGk : G.coeff k ≠ 0 := by
    rw [← hdegG, Polynomial.coeff_natDegree, Polynomial.Chebyshev.leadingCoeff_T]
    positivity
  have hc : ∀ i < k, (k : ℝ) * (k + (2 : ℕ) - 2) - (i : ℝ) * ((i : ℝ) - 1) -
      (((2 : ℕ) : ℝ) - 1) * i ≠ 0 := by
    intro i hi
    have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [show (k : ℝ) * (k + (2 : ℕ) - 2) - (i : ℝ) * ((i : ℝ) - 1) - (((2 : ℕ) : ℝ) - 1) * i =
      (k - i) * (k + i) by push_cast; ring]
    exact mul_ne_zero (by linarith) (by linarith)
  have hFG := eq_C_mul_of_zonalOperator_eq_zero hc hL hG hdeg hdegG.le hGk
  have hdim : Module.finrank ℝ (scalarHarmonicSubmodule 2 k) = 2 := by
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ : k = 1 ∨ ∃ d, k = d + 2 := by
      rcases k with _ | _ | d
      · omega
      · exact Or.inl rfl
      · exact Or.inr ⟨d, rfl⟩
    · exact finrank_scalarHarmonic_degree_one (by norm_num)
    · exact finrank_scalarHarmonic_two_dim d
  have hc1 := hZ (zonalPole le_rfl) (zonalPole le_rfl)
  rw [inner_zonalPole_self, hFG, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.Chebyshev.T_eval_one, mul_one, zonalKernel_self_eq_finrank_div (by norm_num), hdim,
    sphereMeasure_real_univ_two] at hc1
  rw [hZ, hFG, Polynomial.eval_mul, Polynomial.eval_C, ← hc1]
  have := Real.pi_pos
  field_simp
  ring

/-- The circle in angular form: if `⟨ω, η⟩ = cos θ`, then `Z_k(ω, η) = cos(kθ) / π`, `k ≥ 1`. -/
theorem zonalKernel_two_eq_cos {k : ℕ} (hk : 1 ≤ k) {ω η : unitSphere 2} {θ : ℝ}
    (h : inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η = Real.cos θ) :
    zonalKernel 2 k ω η = Real.cos (k * θ) / Real.pi := by
  rw [zonalKernel_two_eq_chebyshev hk, h, Polynomial.Chebyshev.T_real_cos]
  norm_cast

/-- `σ(S⁰) = 2`: the surface measure of `{±1}` is the counting measure. -/
theorem sphereMeasure_real_univ_one : (sphereMeasure 1).real Set.univ = 2 := by
  rw [sphereMeasure_real_univ]
  have h : ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  norm_num

/-- **`n = 1`**: on `S⁰ = {±1}`, `Z_k(ω, η) = (dim H_k / 2) ⟨ω, η⟩^k`, with `dim H_0 = dim H_1 = 1`
and `H_k = 0` for `k ≥ 2` (`scalarHarmonicSubmodule_one_eq_bot`). -/
theorem zonalKernel_one (k : ℕ) (ω η : unitSphere 1) :
    zonalKernel 1 k ω η = Module.finrank ℝ (scalarHarmonicSubmodule 1 k) / 2 *
      inner ℝ (ω : EuclideanSpace ℝ (Fin 1)) η ^ k := by
  obtain ⟨p, hp, hpZ⟩ := exists_sphericalHarmonicEval_eq k (zonalHarmonic 1 k η)
  rw [mem_scalarHarmonicSubmodule] at hp
  set t := inner ℝ (ω : EuclideanSpace ℝ (Fin 1)) η
  have hη := sum_sq_of_mem_unitSphere η.2
  have hωt : (ω : EuclideanSpace ℝ (Fin 1)) = t • (η : EuclideanSpace ℝ (Fin 1)) := by
    ext i
    fin_cases i
    simp only [Fin.sum_univ_one] at hη
    simp only [t, real_inner_euclideanSpace_eq_sum, Fin.sum_univ_one, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta]
    linear_combination -(ω : EuclideanSpace ℝ (Fin 1)) 0 * hη
  have hv : ∀ ζ : unitSphere 1, zonalKernel 1 k η ζ =
      MvPolynomial.eval (euclideanSpaceEquiv 1 ζ) p := fun ζ => by
    rw [zonalKernel, hpZ, scalarSphereRestrict_apply]
  rw [zonalKernel_comm, hv, hωt, map_smul, mvPolynomial_eval_smul_of_isHomogeneous hp.1, ← hv,
    zonalKernel_self_eq_finrank_div (by norm_num), sphereMeasure_real_univ_one]
  ring

end CliffordAnalysis
