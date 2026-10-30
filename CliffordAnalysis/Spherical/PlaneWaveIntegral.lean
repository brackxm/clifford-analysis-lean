/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphereIntegral
public import CliffordAnalysis.Spherical.Harmonics
public import CliffordAnalysis.CK.PlaneWave
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Homogeneous polynomials as integrals of plane waves

[DSS92, II.1.4, p. 172]: every homogeneous polynomial `R` of degree `d` on `ℝⁿ` is a superposition
of the plane waves `⟨x, ω⟩^d` over the unit sphere,
`R(x) = ∫_{S^{n−1}} ⟨x, ω⟩^d Q(ω) dσ(ω)`, with `Q` homogeneous of degree `d`; and the CK extension
of `R` is the same superposition of the monogenic plane waves `(⟨x, ω⟩ − x₀ e_ω)^d`.

## The argument

The source computes `Q` through the Funk–Hecke formula. Here `Q` is found by linear algebra: the
plane-wave transform `T Q (x) = ∫ ⟨x, ω⟩^d Q(ω) dσ(ω)` is a polynomial, homogeneous of degree `d`
(`planeWaveTransform`, `eval_planeWaveTransform`), and on that finite-dimensional space it is
injective — if `T Q = 0` then `Q` is `σ`-orthogonal to every `⟨·, t⟩^d`, which span
(`span_sum_smul_X_pow_eq_homogeneousSubmodule`), so to `Q` itself, and `∫ Q² dσ = 0` forces
`Q = 0` — hence onto.

## Main results

* `planeWaveTransform`, `eval_planeWaveTransform` — the transform, with
  `(T Q)(x) = ∫ ⟨x, ω⟩^d Q(ω) dσ(ω)`.
* `planeWaveTransform_injOn` — injective on the homogeneous polynomials of degree `d`, `n ≥ 1`.
* `exists_eq_integral_planeWave` — **the plane-wave integral formula** [DSS92, II.1.4, p. 172]:
  `R(x) = ∫ ⟨x, ω⟩^d Q(ω) dσ(ω)` for some homogeneous `Q` of degree `d`, unique.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-- The point `ω ∈ S^{n−1}` in the library's coordinates on `ℝⁿ`. -/
def spherePoint (ω : unitSphere n) : Fin n → ℝ :=
  euclideanSpaceEquiv n ω.1

theorem continuous_spherePoint : Continuous (spherePoint (n := n)) :=
  (euclideanSpaceEquiv n).continuous.comp continuous_subtype_val

theorem continuous_eval_spherePoint (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun ω : unitSphere n => eval (spherePoint ω) p :=
  (MvPolynomial.continuous_eval p).comp continuous_spherePoint

/-- The coefficient of `x^k` in the plane wave `⟨x, ω⟩^d`, times `Q(ω)`. -/
def planeWaveCoeff (Q : MvPolynomial (Fin n) ℝ) (k : Fin n → ℕ) (ω : unitSphere n) : ℝ :=
  (Nat.multinomial Finset.univ k : ℝ) * (∏ i, (spherePoint ω) i ^ k i) * eval (spherePoint ω) Q

theorem continuous_planeWaveCoeff (Q : MvPolynomial (Fin n) ℝ) (k : Fin n → ℕ) :
    Continuous (planeWaveCoeff Q k) := by
  unfold planeWaveCoeff
  refine (continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)).mul
    (continuous_eval_spherePoint Q)
  exact ((continuous_apply i).comp continuous_spherePoint).pow _

/-- The plane-wave function `T Q`, as a polynomial with integral coefficients. -/
def planeWaveTransformFun (d : ℕ) (Q : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ k ∈ Finset.piAntidiag Finset.univ d,
    (∫ ω, planeWaveCoeff Q k ω ∂sphereMeasure n) • monomial (Finsupp.equivFunOnFinite.symm k) 1

/-- **`(T Q)(x) = ∫ ⟨x, ω⟩^d Q(ω) dσ(ω)`**: the multinomial theorem under the integral. -/
theorem eval_planeWaveTransformFun (d : ℕ) (Q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (planeWaveTransformFun d Q) =
      ∫ ω, (∑ i, x i * (spherePoint ω) i) ^ d * eval (spherePoint ω) Q ∂sphereMeasure n := by
  simp only [planeWaveTransformFun, map_sum, smul_eval, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun k _ =>
    (integrable_sphereMeasure_of_continuous (continuous_planeWaveCoeff Q k)).mul_const _]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [planeWaveCoeff]
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ∏ i, (x i * (spherePoint ω) i) ^ k i = (∏ i, x i ^ k i) * ∏ i, (spherePoint ω) i ^ k i by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    ring

theorem continuous_planeWave (x : Fin n → ℝ) (d : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    Continuous fun ω : unitSphere n => (∑ i, x i * spherePoint ω i) ^ d * eval (spherePoint ω) Q :=
  ((continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_apply i).comp continuous_spherePoint)).pow d).mul (continuous_eval_spherePoint Q)

theorem integrable_planeWave (x : Fin n → ℝ) (d : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun ω : unitSphere n => (∑ i, x i * spherePoint ω i) ^ d * eval (spherePoint ω) Q)
      (sphereMeasure n) :=
  integrable_sphereMeasure_of_continuous (continuous_planeWave x d Q)

/-- **The plane-wave transform** `T Q (x) = ∫ ⟨x, ω⟩^d Q(ω) dσ(ω)`, a linear map of polynomials
(`eval_planeWaveTransform`). -/
def planeWaveTransform (n d : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun := planeWaveTransformFun d
  map_add' P Q := MvPolynomial.funext fun x => by
    simp only [map_add, eval_planeWaveTransformFun]
    rw [← integral_add (integrable_planeWave x d P) (integrable_planeWave x d Q)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
  map_smul' c Q := MvPolynomial.funext fun x => by
    simp only [smul_eval, eval_planeWaveTransformFun, RingHom.id_apply]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)

/-- `(T Q)(x) = ∫ ⟨x, ω⟩^d Q(ω) dσ(ω)`. -/
theorem eval_planeWaveTransform (d : ℕ) (Q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (planeWaveTransform n d Q) =
      ∫ ω, (∑ i, x i * spherePoint ω i) ^ d * eval (spherePoint ω) Q ∂sphereMeasure n :=
  eval_planeWaveTransformFun d Q x

/-- `T Q` is homogeneous of degree `d`. -/
theorem planeWaveTransform_mem (d : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    planeWaveTransform n d Q ∈ homogeneousSubmodule (Fin n) ℝ d := by
  classical
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
  rw [mem_homogeneousSubmodule]
  refine isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm]
  exact (Finset.mem_piAntidiag.1 hk).1

/-- The homogeneous polynomials of degree `d` are finite-dimensional: finitely many `⟨·, t⟩^d`
span them (`exists_finset_span_sum_smul_X_pow_eq_homogeneousSubmodule`). -/
instance finiteDimensional_homogeneousSubmodule (d : ℕ) :
    FiniteDimensional ℝ (homogeneousSubmodule (Fin n) ℝ d) := by
  obtain ⟨T, hT⟩ := exists_finset_span_sum_smul_X_pow_eq_homogeneousSubmodule n d
  rw [← hT]
  exact FiniteDimensional.span_of_finite ℝ (T.finite_toSet.image _)

/-- **`T` is injective on the homogeneous polynomials of degree `d`**, `n ≥ 1`: if `T Q = 0`,
`Q` is `σ`-orthogonal to every `⟨·, x⟩^d`, hence to their span, which contains `Q`; so
`∫ Q² dσ = 0`, `Q` vanishes on the sphere, and so everywhere. -/
theorem eq_zero_of_planeWaveTransform_eq_zero (hn : 0 < n) {d : ℕ} {Q : MvPolynomial (Fin n) ℝ}
    (hQ : Q ∈ homogeneousSubmodule (Fin n) ℝ d) (h : planeWaveTransform n d Q = 0) : Q = 0 := by
  have hint : ∀ S : MvPolynomial (Fin n) ℝ,
      Integrable (fun ω => eval (spherePoint ω) S * eval (spherePoint ω) Q) (sphereMeasure n) :=
    fun S => integrable_sphereMeasure_of_continuous
      ((continuous_eval_spherePoint S).mul (continuous_eval_spherePoint Q))
  let W : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
    { carrier := {S | ∫ ω, eval (spherePoint ω) S * eval (spherePoint ω) Q ∂sphereMeasure n = 0}
      zero_mem' := by simp
      add_mem' := fun {S T} hS hT => by
        simp only [Set.mem_ofPred_eq, map_add, add_mul] at hS hT ⊢
        rw [integral_add (hint S) (hint T), hS, hT, add_zero]
      smul_mem' := fun c S hS => by
        simp only [Set.mem_ofPred_eq, smul_eval, mul_assoc] at hS ⊢
        rw [integral_const_mul, hS, mul_zero] }
  have hspan : homogeneousSubmodule (Fin n) ℝ d ≤ W := by
    rw [← span_sum_smul_X_pow_eq_homogeneousSubmodule, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx := congrArg (eval x) h
    rw [eval_planeWaveTransform, map_zero] at hx
    change ∫ ω, eval (spherePoint ω) ((∑ i, x i • X i) ^ d) * eval (spherePoint ω) Q
      ∂sphereMeasure n = 0
    rw [← hx]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [eval_pow, map_sum, smul_eval, eval_X, mul_comm (x _)]
  have hQQ : ∫ ω, eval (spherePoint ω) Q * eval (spherePoint ω) Q ∂sphereMeasure n = 0 := hspan hQ
  rw [integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) (hint Q)] at hQQ
  have hzero := (Continuous.ae_eq_iff_eq (sphereMeasure n)
    ((continuous_eval_spherePoint Q).mul (continuous_eval_spherePoint Q)) continuous_const).1 hQQ
  refine scalarSphereRestrict_injOn_homogeneous hn hQ (Submodule.zero_mem _) ?_
  funext ω
  have h0 : eval (spherePoint ω) Q * eval (spherePoint ω) Q = 0 := congrFun hzero ω
  simpa [scalarSphereRestrict_apply, spherePoint] using mul_self_eq_zero.1 h0

theorem planeWaveTransform_injOn (hn : 0 < n) (d : ℕ) :
    Set.InjOn (planeWaveTransform n d) ↑(homogeneousSubmodule (Fin n) ℝ d) := by
  intro P hP Q hQ hPQ
  rw [← sub_eq_zero]
  exact eq_zero_of_planeWaveTransform_eq_zero hn (Submodule.sub_mem _ hP hQ)
    (by rw [map_sub, hPQ, sub_self])

/-- **The plane-wave integral formula** [DSS92, II.1.4, p. 172], `n ≥ 1`: every homogeneous
polynomial `R` of degree `d` is `R(x) = ∫_{S^{n−1}} ⟨x, ω⟩^d Q(ω) dσ(ω)` for a homogeneous `Q` of
degree `d` — the only one (`planeWaveTransform_injOn`). -/
theorem exists_eq_integral_planeWave (hn : 0 < n) {d : ℕ} {R : MvPolynomial (Fin n) ℝ}
    (hR : R.IsHomogeneous d) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.IsHomogeneous d ∧ planeWaveTransform n d Q = R ∧
      ∀ x, eval x R = ∫ ω, (∑ i, x i * spherePoint ω i) ^ d * eval (spherePoint ω) Q
        ∂sphereMeasure n := by
  let T : homogeneousSubmodule (Fin n) ℝ d →ₗ[ℝ] homogeneousSubmodule (Fin n) ℝ d :=
    (planeWaveTransform n d).restrict fun Q _ => planeWaveTransform_mem d Q
  have hinj : Function.Injective T := fun P Q hPQ => Subtype.ext
    (planeWaveTransform_injOn hn d P.2 Q.2 (congrArg Subtype.val hPQ))
  obtain ⟨Q, hQ⟩ := LinearMap.injective_iff_surjective.1 hinj
    ⟨R, (mem_homogeneousSubmodule d R).2 hR⟩
  have hTQ : planeWaveTransform n d Q = R := congrArg Subtype.val hQ
  refine ⟨Q, (mem_homogeneousSubmodule d _).1 Q.2, hTQ, fun x => ?_⟩
  rw [← hTQ, eval_planeWaveTransform]

end CliffordAnalysis
