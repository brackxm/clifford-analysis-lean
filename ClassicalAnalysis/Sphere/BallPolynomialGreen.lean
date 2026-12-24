/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.BallDivergence
public import ClassicalAnalysis.SphericalHarmonics.Harmonics

/-!
# Green's formulae for polynomials on the unit ball

The divergence theorem on the unit ball `B` of `ℝᴺ` (`integral_ball_ballDiv`) for polynomial vector
fields, and what it gives for real polynomials `p`, `q` (`ballPoly p` is the polynomial function on
`ℝᴺ`, `scalarSphereRestrict` its restriction to `S = ∂B`):

* `integral_ball_polyDiv` — `∫_B ∑ᵢ ∂ᵢGᵢ = ∫_S ∑ᵢ ωᵢ Gᵢ(ω) dσ`;
* `integral_ball_green` — **Green's first formula** `∫_B (∇p·∇q + p Δq) = ∫_S p ∂_r q`, with
  `∂_r q = ∑ᵢ xᵢ ∂ᵢq` on `S`;
* `integral_ball_of_isHomogeneous` — **polar coordinates** for a homogeneous `q` of degree `d`,
  `(N + d) ∫_B q = ∫_S q`;
* `integral_ball_grad_sq_of_harmonic` — the **Dirichlet energy of a harmonic** `P` homogeneous of
  degree `j`, `∫_B |∇P|² = j ∫_S P²`;
* `integral_ball_grad_sq_le` — the **Dirichlet principle**: for `h` harmonic with `h = p` on `S`,
  `∫_B |∇h|² ≤ ∫_B |∇p|²`;
* `integral_sphere_sq_le` — the **trace inequality** `∫_S p² ≤ (N + 1) ∫_B p² + ∫_B |∇p|²`.

These are the identities from which the Sobolev scales of the ball and of the sphere are compared
on polynomials (`CliffordAnalysis/Spherical/BallSobolevTrace.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial

namespace ClassicalAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)

/-! ## Polynomial functions -/

/-- The polynomial function of a real polynomial on `ℝᴺ`. -/
def ballPoly (p : MvPolynomial (Fin N) ℝ) (x : 𝔼) : ℝ := eval (euclideanSpaceEquiv N x) p

@[simp] theorem ballPoly_add (p q : MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    ballPoly (p + q) x = ballPoly p x + ballPoly q x := by simp [ballPoly]

@[simp] theorem ballPoly_sub (p q : MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    ballPoly (p - q) x = ballPoly p x - ballPoly q x := by simp [ballPoly]

@[simp] theorem ballPoly_neg (p : MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    ballPoly (-p) x = -ballPoly p x := by simp [ballPoly]

@[simp] theorem ballPoly_mul (p q : MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    ballPoly (p * q) x = ballPoly p x * ballPoly q x := by simp [ballPoly]

@[simp] theorem ballPoly_smul (c : ℝ) (p : MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    ballPoly (c • p) x = c * ballPoly p x := by simp [ballPoly, smul_eval]

@[simp] theorem ballPoly_zero (x : 𝔼) : ballPoly (0 : MvPolynomial (Fin N) ℝ) x = 0 := by
  simp [ballPoly]

@[simp] theorem ballPoly_one (x : 𝔼) : ballPoly (1 : MvPolynomial (Fin N) ℝ) x = 1 := by
  simp [ballPoly]

@[simp] theorem ballPoly_X (i : Fin N) (x : 𝔼) : ballPoly (X i) x = x i := by simp [ballPoly]

@[simp] theorem ballPoly_C (a : ℝ) (x : 𝔼) : ballPoly (C a : MvPolynomial (Fin N) ℝ) x = a := by
  simp [ballPoly]

@[simp] theorem ballPoly_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    ballPoly (∑ i ∈ s, p i) x = ∑ i ∈ s, ballPoly (p i) x := by simp [ballPoly]

@[simp] theorem ballPoly_pow (p : MvPolynomial (Fin N) ℝ) (k : ℕ) (x : 𝔼) :
    ballPoly (p ^ k) x = ballPoly p x ^ k := by simp [ballPoly]

/-- On the sphere, the polynomial function is the restriction. -/
theorem scalarSphereRestrict_eq_ballPoly (p : MvPolynomial (Fin N) ℝ) (ω : unitSphere N) :
    scalarSphereRestrict N p ω = ballPoly p ω := rfl

theorem contDiff_ballPoly (p : MvPolynomial (Fin N) ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (ballPoly p) :=
  (contDiff_eval_mvPolynomial p).comp (euclideanSpaceEquiv N).contDiff

theorem continuous_ballPoly (p : MvPolynomial (Fin N) ℝ) : Continuous (ballPoly p) :=
  (contDiff_ballPoly p (k := 0)).continuous

/-- **The derivative of a polynomial function**: `Dp(x) = ∑ⱼ ∂ⱼp(x) dxⱼ`. -/
theorem hasFDerivAt_ballPoly (p : MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    HasFDerivAt (ballPoly p) (∑ j, ballPoly (pderiv j p) x • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : ballPoly (C a : MvPolynomial (Fin N) ℝ) = fun _ => a := funext fun y => ballPoly_C a y
    rw [e]
    exact (hasFDerivAt_const a x).congr_fderiv (by ext v; simp [ballPoly])
  | add p q hp hq =>
    have e : ballPoly (p + q) = fun y => ballPoly p y + ballPoly q y := funext fun y => ballPoly_add p q y
    rw [e]
    refine (hp.add hq).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, ballPoly_add, add_smul]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun y : 𝔼 => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : 𝔼 →L[ℝ] ℝ).hasFDerivAt
    have e : ballPoly (p * X i) = fun y => ballPoly p y * y i := funext fun y => by simp
    rw [e]
    refine (hp.mul hX).congr_fderiv ?_
    have hXj : ∀ j, ballPoly (pderiv j (X i : MvPolynomial (Fin N) ℝ)) x = if j = i then 1 else 0 :=
      fun j => by
        rw [pderiv_X]
        by_cases h : j = i
        · subst h; simp
        · simp [h]
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
      smul_eq_mul, PiLp.proj_apply, Derivation.leibniz, ballPoly_add, ballPoly_mul, ballPoly_X, hXj]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf


/-- The partial derivative of a polynomial function. -/
theorem fderiv_ballPoly_single (p : MvPolynomial (Fin N) ℝ) (x : 𝔼) (a : Fin N) :
    fderiv ℝ (ballPoly p) x (EuclideanSpace.single a 1) = ballPoly (pderiv a p) x := by
  classical
  rw [(hasFDerivAt_ballPoly p x).fderiv]
  simp

/-- A continuous function is integrable on the unit ball. -/
theorem integrableOn_ball_of_continuous {f : 𝔼 → ℝ} (hf : Continuous f) :
    IntegrableOn f (ball (0 : 𝔼) 1) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : 𝔼) 1)).mono_set ball_subset_closedBall

theorem integrableOn_ball_ballPoly (p : MvPolynomial (Fin N) ℝ) :
    IntegrableOn (ballPoly p) (ball (0 : 𝔼) 1) :=
  integrableOn_ball_of_continuous (continuous_ballPoly p)

/-- The integral over the ball is linear in the polynomial. -/
theorem integral_ball_ballPoly_add (p q : MvPolynomial (Fin N) ℝ) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (p + q) x =
      (∫ x in ball (0 : 𝔼) 1, ballPoly p x) + ∫ x in ball (0 : 𝔼) 1, ballPoly q x := by
  simp only [ballPoly_add]
  exact integral_add (integrableOn_ball_ballPoly p) (integrableOn_ball_ballPoly q)

theorem integral_ball_ballPoly_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin N) ℝ) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i ∈ s, p i) x =
      ∑ i ∈ s, ∫ x in ball (0 : 𝔼) 1, ballPoly (p i) x := by
  simp only [ballPoly_sum]
  exact integral_finsetSum s fun i _ => integrableOn_ball_ballPoly (p i)


/-! ## The divergence theorem for polynomial fields -/

/-- The covector field `x ↦ ∑ᵢ Gᵢ(x) dxᵢ` of a polynomial vector field. -/
def polyField (G : Fin N → MvPolynomial (Fin N) ℝ) (x : 𝔼) : 𝔼 →L[ℝ] ℝ :=
  ∑ i, ballPoly (G i) x • EuclideanSpace.proj (𝕜 := ℝ) i

private theorem hasFDerivAt_polyField (G : Fin N → MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    HasFDerivAt (polyField G)
      (∑ i, (∑ j, ballPoly (pderiv j (G i)) x • EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) i : 𝔼 →L[ℝ] ℝ)) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (hasFDerivAt_ballPoly (G i) x).smul_const (EuclideanSpace.proj (𝕜 := ℝ) i : 𝔼 →L[ℝ] ℝ)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [polyField])

private theorem contDiff_polyField (G : Fin N → MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ 1 (polyField G) := by
  have : polyField G = fun x => ∑ i, ballPoly (G i) x • EuclideanSpace.proj (𝕜 := ℝ) i :=
    funext fun x => rfl
  rw [this]
  exact ContDiff.sum fun i _ => (contDiff_ballPoly (G i)).smul contDiff_const

/-- The divergence of a polynomial field: `div(∑ᵢ Gᵢ dxᵢ) = ∑ᵢ ∂ᵢGᵢ`. -/
theorem ballDiv_polyField (G : Fin N → MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    ballDiv (polyField G) x = ballPoly (∑ i, pderiv i (G i)) x := by
  classical
  simp only [ballDiv, (hasFDerivAt_polyField G x).fderiv, ballPoly_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **The divergence theorem for a polynomial field on the unit ball**:
`∫_B ∑ᵢ ∂ᵢGᵢ = ∫_S ∑ᵢ ωᵢ Gᵢ(ω) dσ`. -/
theorem integral_ball_polyDiv (hN : 0 < N) (G : Fin N → MvPolynomial (Fin N) ℝ) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i (G i)) x =
      ∫ ω, scalarSphereRestrict N (∑ i, X i * G i) ω ∂sphereMeasure N := by
  have h := integral_ball_ballDiv hN (V := ℝ) isOpen_univ (contDiff_polyField G).contDiffOn one_pos
    (subset_univ _)
  simp only [ballDiv_polyField] at h
  rw [h, sphereFlux]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [polyField, one_smul, one_pow, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, scalarSphereRestrict_eq_ballPoly,
    ballPoly_sum, ballPoly_mul, ballPoly_X]
  rw [one_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Green's formula and polar coordinates -/

/-- **Green's first formula** on the unit ball: `∫_B (∇p·∇q + p Δq) = ∫_S p ∂_r q`. -/
theorem integral_ball_green (hN : 0 < N) (p q : MvPolynomial (Fin N) ℝ) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i p * pderiv i q + p * scalarLaplacian q) x =
      ∫ ω, scalarSphereRestrict N (p * ∑ i, X i * pderiv i q) ω ∂sphereMeasure N := by
  have h := integral_ball_polyDiv hN fun i => p * pderiv i q
  have e1 : ∑ i, pderiv i (p * pderiv i q) =
      ∑ i, pderiv i p * pderiv i q + p * scalarLaplacian q := by
    simp only [Derivation.leibniz, smul_eq_mul, scalarLaplacian_apply, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ∑ i, X i * (p * pderiv i q) = p * ∑ i, X i * pderiv i q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rwa [e1, e2] at h

/-- `∑ᵢ ωᵢ² = 1` on the sphere, as polynomials restricted. -/
private theorem scalarSphereRestrict_sum_X_sq_mul (p : MvPolynomial (Fin N) ℝ) :
    scalarSphereRestrict N ((∑ i, X i * X i) * p) = scalarSphereRestrict N p := by
  funext ω
  have h := sum_sq_euclideanSpaceEquiv ω
  simp only [scalarSphereRestrict_apply, map_mul, map_sum, eval_X] at h ⊢
  rw [show ∑ i, euclideanSpaceEquiv N ω.1 i * euclideanSpaceEquiv N ω.1 i = 1 by
    simpa [sq] using h, one_mul]

/-- **Polar coordinates for a homogeneous polynomial**: `(N + d) ∫_B q = ∫_S q`. -/
theorem integral_ball_of_isHomogeneous (hN : 0 < N) {q : MvPolynomial (Fin N) ℝ} {d : ℕ}
    (hq : q.IsHomogeneous d) :
    ((N + d : ℕ) : ℝ) * ∫ x in ball (0 : 𝔼) 1, ballPoly q x =
      ∫ ω, scalarSphereRestrict N q ω ∂sphereMeasure N := by
  have h := integral_ball_polyDiv hN fun i => X i * q
  have e1 : ∑ i, pderiv i (X i * q) = ((N + d : ℕ) : ℝ) • q := by
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_self, Finset.sum_add_distrib]
    rw [hq.sum_X_mul_pderiv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_one]
    rw [Nat.cast_add, add_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, add_comm]
  have e2 : ∑ i, X i * (X i * q) = (∑ i, X i * X i) * q := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, scalarSphereRestrict_sum_X_sq_mul] at h
  rw [← h]
  simp only [ballPoly_smul]
  exact (integral_const_mul _ _).symm

/-! ## The Dirichlet energy -/

/-- **The Dirichlet energy of a homogeneous harmonic**: `∫_B |∇P|² = j ∫_S P²`. -/
theorem integral_ball_grad_sq_of_harmonic (hN : 0 < N) {P : MvPolynomial (Fin N) ℝ} {j : ℕ}
    (hP : P.IsHomogeneous j) (hΔ : scalarLaplacian P = 0) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i P * pderiv i P) x =
      (j : ℝ) * ∫ ω, scalarSphereRestrict N (P * P) ω ∂sphereMeasure N := by
  have h := integral_ball_green hN P P
  rw [hΔ, mul_zero, add_zero, hP.sum_X_mul_pderiv] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [scalarSphereRestrict_apply, map_mul, nsmul_eq_mul, map_natCast]
  ring

/-- `∑ᵢ (∂ᵢp)²` pointwise. -/
private theorem ballPoly_sum_pderiv_sq (p : MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    ballPoly (∑ i, pderiv i p * pderiv i p) x = ∑ i, ballPoly (pderiv i p) x ^ 2 := by
  simp [sq]

/-- **The Dirichlet principle** on the unit ball: a harmonic `h` with the trace of `p` has no larger
Dirichlet energy, `∫_B |∇h|² ≤ ∫_B |∇p|²`. -/
theorem integral_ball_grad_sq_le (hN : 0 < N) {p h : MvPolynomial (Fin N) ℝ}
    (hΔ : scalarLaplacian h = 0) (htr : scalarSphereRestrict N h = scalarSphereRestrict N p) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i h * pderiv i h) x ≤
      ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i p * pderiv i p) x := by
  set w := p - h
  have hcross : ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i w * pderiv i h) x = 0 := by
    have hg := integral_ball_green hN w h
    rw [hΔ, mul_zero, add_zero] at hg
    rw [hg]
    have hw : ∀ ω, scalarSphereRestrict N w ω = 0 := fun ω => by
      simp only [w, map_sub, htr, sub_self, Pi.zero_apply]
    have : scalarSphereRestrict N (w * ∑ i, X i * pderiv i h) = 0 := by
      funext ω
      have h0 := hw ω
      simp only [scalarSphereRestrict_apply] at h0 ⊢
      rw [map_mul, h0, zero_mul, Pi.zero_apply]
    rw [this]; simp
  have hp : p = h + w := by simp [w]
  have expand : ∑ i, pderiv i p * pderiv i p =
      ∑ i, pderiv i h * pderiv i h + (2 : ℝ) • ∑ i, pderiv i w * pderiv i h +
        ∑ i, pderiv i w * pderiv i w := by
    rw [hp]
    simp only [map_add, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul, map_ofNat C 2]
    ring
  rw [expand, integral_ball_ballPoly_add, integral_ball_ballPoly_add]
  simp only [ballPoly_smul]
  rw [integral_const_mul, hcross, mul_zero, add_zero, le_add_iff_nonneg_right]
  refine setIntegral_nonneg measurableSet_ball fun x _ => ?_
  rw [ballPoly_sum_pderiv_sq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- **The trace inequality** on the unit ball: `∫_S p² ≤ (N + 1) ∫_B p² + ∫_B |∇p|²`. -/
theorem integral_sphere_sq_le (hN : 0 < N) (p : MvPolynomial (Fin N) ℝ) :
    ∫ ω, scalarSphereRestrict N (p * p) ω ∂sphereMeasure N ≤
      ((N : ℝ) + 1) * (∫ x in ball (0 : 𝔼) 1, ballPoly (p * p) x) +
        ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i p * pderiv i p) x := by
  have h := integral_ball_polyDiv hN fun i => X i * (p * p)
  have e2 : ∑ i, X i * (X i * (p * p)) = (∑ i, X i * X i) * (p * p) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, scalarSphereRestrict_sum_X_sq_mul] at h
  rw [← h, ← integral_const_mul, ← integral_add (by
    exact (integrableOn_ball_ballPoly _).const_mul _) (integrableOn_ball_ballPoly _)]
  refine setIntegral_mono_on (integrableOn_ball_ballPoly _)
    (((integrableOn_ball_ballPoly _).const_mul _).add (integrableOn_ball_ballPoly _))
    measurableSet_ball fun x hx => ?_
  have hx1 : ∑ i, x i ^ 2 ≤ 1 := by
    have := EuclideanSpace.real_norm_sq_eq x
    rw [← this]
    have : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    nlinarith [norm_nonneg x]
  have hCS : (∑ i, x i * ballPoly (pderiv i p) x) ^ 2 ≤ ∑ i, ballPoly (pderiv i p) x ^ 2 := by
    calc (∑ i, x i * ballPoly (pderiv i p) x) ^ 2
        ≤ (∑ i, x i ^ 2) * ∑ i, ballPoly (pderiv i p) x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 1 * ∑ i, ballPoly (pderiv i p) x ^ 2 :=
          mul_le_mul_of_nonneg_right hx1 (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ = _ := one_mul _
  have e1 : ballPoly (∑ i, pderiv i (X i * (p * p))) x =
      (N : ℝ) * ballPoly p x ^ 2 + 2 * ballPoly p x * ∑ i, x i * ballPoly (pderiv i p) x := by
    have e : ∀ i, ballPoly (pderiv i (X i * (p * p))) x =
        ballPoly p x ^ 2 + 2 * ballPoly p x * (x i * ballPoly (pderiv i p) x) := fun i => by
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_self, ballPoly_add, ballPoly_mul,
        ballPoly_X, ballPoly_one]
      ring
    rw [ballPoly_sum, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [e1, ballPoly_mul, ballPoly_sum_pderiv_sq]
  nlinarith [sq_nonneg (ballPoly p x - ∑ i, x i * ballPoly (pderiv i p) x)]

end ClassicalAnalysis
