/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.BallSobolevTrace
public import ClassicalAnalysis.PolynomialFischer.LaplacianSurjective

/-!
# The Dirichlet problem on the unit ball with regularity up to the boundary, on polynomials

For real polynomials on the unit ball `B` of `ℝᴺ`, `N ≥ 2`, and the squared Sobolev norms
`S_k p = ∑_{|w| ≤ k} ∫_B (∂_w p)²` of `Spherical/BallSobolevTrace.lean`:

* `ballSobolevSq_two_le` — **the `W₂²` estimate**: `S₂ w ≤ 3 ∫_B (Δw)²` for `w` vanishing on the
  sphere. The Poincaré inequality `∫_B w² ≤ ∫_B |∇w|²` (the divergence of `x w²`), the energy
  identity `∫_B |∇w|² = −∫_B w Δw` (Green's formula), and the Hessian identity
  `∫_B |∇²w|² = ∫_B (Δw)² − (N − 1)∫_S (∂_r w)²` (the divergence of
  `∑ᵢ ∂ᵢw ∇∂ᵢw − Δw ∇w`); on the sphere `∇w = (∂_r w) x` and the tangential divergence of
  `∇w − (∂_r w) x` vanishes, since the angular derivatives `L_{ab}` are tangential;
* `ballSobolevSq_le_of_restrict_eq_zero` — **the `W₂^{k+2}` estimate**:
  `S_{k+2} w ≤ R_k S_k (Δw)` for `w` vanishing on the sphere, every `k`. From `k` to `k + 1`:
  `∂ᵢw = (∂ᵢw − hᵢ) + hᵢ` with `hᵢ` the harmonic polynomial with the trace of `∂ᵢw`; the first
  term vanishes on the sphere with Laplacian `∂ᵢΔw`, the second is bounded by its trace in
  `W₂^{k+3/2}(S)` (`ballSobolevSq_le_traceSum`), which is estimated through the angular
  derivatives: `L_{ab}w` vanishes on the sphere with Laplacian `L_{ab}Δw`, and
  `L_{ab}∂ᵢ = ∂ᵢL_{ab} − δᵢₐ∂_b + δᵢ_b∂ₐ`;
* `ballDirichletPoly` — **the polynomial Dirichlet solution operator**: `Δ(G f) = f`, `G f = 0` on
  the sphere, `S_{k+2}(G f) ≤ R_k S_k f`.

This is the regularity up to the boundary of the Dirichlet problem on the ball, on the polynomial
core, from which the Teodorescu transform of [ABBDeSMS14] on the ball gains one derivative
(`Hermitian/BallCoreSobolev.lean`); see the reference key in `references.md`. Clifford-free in content; it lives here beside the trace
estimates it uses.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)
local notation "𝒫" => MvPolynomial (Fin N) ℝ

/-! ## The gradient on the sphere of a polynomial vanishing there -/

/-- **`∇q = (∂_r q) x` on the sphere** for `q` vanishing on the sphere: `xⱼ∂ᵢq − xᵢ∂ⱼq = 0` there
(`L_{ji}` is tangential), multiplied by `xⱼ` and summed. -/
private theorem eval_pderiv_of_restrict_eq_zero {q : 𝒫} (hq : scalarSphereRestrict N q = 0)
    (i : Fin N) (ω : unitSphere N) :
    eval (euclideanSpaceEquiv N ω.1) (pderiv i q) = euclideanSpaceEquiv N ω.1 i *
      ∑ j, euclideanSpaceEquiv N ω.1 j * eval (euclideanSpaceEquiv N ω.1) (pderiv j q) := by
  have hL : ∀ j, euclideanSpaceEquiv N ω.1 j * eval (euclideanSpaceEquiv N ω.1) (pderiv i q) =
      euclideanSpaceEquiv N ω.1 i * eval (euclideanSpaceEquiv N ω.1) (pderiv j q) := fun j => by
    have h := congrFun (scalarSphereRestrict_angular_eq_zero hq j i) ω
    simp only [scalarSphereRestrict_apply, scalarAngularMomentum_apply, map_sub, map_mul, eval_X,
      Pi.zero_apply] at h
    linarith
  have hs := sum_sq_euclideanSpaceEquiv ω
  calc eval (euclideanSpaceEquiv N ω.1) (pderiv i q)
      = (∑ j, euclideanSpaceEquiv N ω.1 j ^ 2) * eval (euclideanSpaceEquiv N ω.1) (pderiv i q) := by
        rw [hs, one_mul]
    _ = ∑ j, euclideanSpaceEquiv N ω.1 j *
          (euclideanSpaceEquiv N ω.1 j * eval (euclideanSpaceEquiv N ω.1) (pderiv i q)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, euclideanSpaceEquiv N ω.1 j *
          (euclideanSpaceEquiv N ω.1 i * eval (euclideanSpaceEquiv N ω.1) (pderiv j q)) :=
        Finset.sum_congr rfl fun j _ => by rw [hL j]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- The radial derivative `∑ⱼ xⱼ∂ⱼp`. -/
private def radialP (p : 𝒫) : 𝒫 := ∑ j, X j * pderiv j p

/-- `∂ⱼw − xⱼ∂_r w` vanishes on the sphere when `w` does. -/
private theorem restrict_tangential_eq_zero {w : 𝒫} (hw : scalarSphereRestrict N w = 0) (j : Fin N) :
    scalarSphereRestrict N (pderiv j w - X j * radialP w) = 0 := by
  funext ω
  have h := eval_pderiv_of_restrict_eq_zero hw j ω
  simp only [scalarSphereRestrict_apply, radialP, map_sub, map_mul, eval_X, map_sum, Pi.zero_apply]
  rw [h, sub_self]

/-- The algebra of the boundary term of the Hessian identity. -/
private theorem boundary_alg (x d : Fin N → ℝ) (H : Fin N → Fin N → ℝ) (hx : ∑ i, x i ^ 2 = 1)
    (hH : ∀ i j, H i j = H j i) (hd : ∀ i, d i = x i * ∑ l, x l * d l)
    (hU : ∑ j, (H j j - x j * (∑ l, x l * H j l + d j) - ∑ l, x l * d l) =
      ∑ j, ∑ i, x i * x j * (H i j - x j * (∑ l, x l * H i l + d i) -
        if j = i then ∑ l, x l * d l else 0)) :
    ∑ i, d i * ∑ j, x j * H j i - (∑ j, H j j) * ∑ j, x j * d j =
      -((N : ℝ) - 1) * (∑ j, x j * d j) ^ 2 := by
  have a0 : ∑ j, x j * (∑ l, x l * H j l + d j) =
      (∑ i, x i * ∑ l, x l * H i l) + ∑ l, x l * d l := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  generalize hG : ∑ l, x l * d l = G at hd hU a0 ⊢
  generalize hR : ∑ i, x i * ∑ l, x l * H i l = R at a0
  have e1 : ∑ j, (H j j - x j * (∑ l, x l * H j l + d j) - G) =
      (∑ j, H j j) - R - G - (N : ℝ) * G := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, a0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have e2 : ∑ j, ∑ i, x i * x j * (H i j - x j * (∑ l, x l * H i l + d i) -
      if j = i then G else 0) = -2 * G := by
    have a1 : ∑ j, ∑ i, x i * x j * H i j = R := by
      rw [Finset.sum_comm, ← hR]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have a2 : ∑ j, ∑ i, x i * x j * (x j * (∑ l, x l * H i l + d i)) = R + G := by
      have hRG : ∑ i, x i * (∑ l, x l * H i l + d i) = R + G := by
        rw [← hR, ← hG, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have : ∀ j, ∑ i, x i * x j * (x j * (∑ l, x l * H i l + d i)) =
          x j ^ 2 * (R + G) := fun j => by
        rw [← hRG, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul, hx, one_mul]
    have a3 : ∑ j, ∑ i, x i * x j * (if j = i then G else 0) = G := by
      have : ∀ j, ∑ i, x i * x j * (if j = i then G else 0) = x j ^ 2 * G := fun j => by
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul, hx, one_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [a1, a2, a3]; ring
  rw [e1, e2] at hU
  have e3 : ∑ i, d i * ∑ j, x j * H j i = G * R := by
    rw [← hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hH l i]; ring
  rw [e3]
  linear_combination (-G) * hU

/-- **The boundary term of the Hessian identity**: on the sphere, for `w` vanishing there,
`∑ᵢ ∂ᵢw ∂_r∂ᵢw − Δw ∂_r w = −(N − 1)(∂_r w)²`. -/
private theorem restrict_hessian_boundary {w : 𝒫} (hw : scalarSphereRestrict N w = 0) (ω : unitSphere N) :
    scalarSphereRestrict N ((∑ i, pderiv i w * ∑ j, X j * pderiv j (pderiv i w)) -
      scalarLaplacian w * radialP w) ω = -((N : ℝ) - 1) * scalarSphereRestrict N (radialP w) ω ^ 2 := by
  set x := euclideanSpaceEquiv N ω.1 with hxdef
  set d : Fin N → ℝ := fun i => eval x (pderiv i w) with hddef
  set H : Fin N → Fin N → ℝ := fun i j => eval x (pderiv i (pderiv j w)) with hHdef
  have hx : ∑ i, x i ^ 2 = 1 := sum_sq_euclideanSpaceEquiv ω
  have hH : ∀ i j, H i j = H j i := fun i j => by
    simp only [hHdef]; rw [mvPolynomial_pderiv_comm]
  have hd : ∀ i, d i = x i * ∑ l, x l * d l := fun i => eval_pderiv_of_restrict_eq_zero hw i ω
  have hq : ∀ j, scalarSphereRestrict N (pderiv j w - X j * radialP w) = 0 :=
    restrict_tangential_eq_zero hw
  have hUeval : ∀ i j, eval x (pderiv i (pderiv j w - X j * radialP w)) =
      H i j - x j * (∑ l, x l * H i l + d i) - if j = i then ∑ l, x l * d l else 0 := fun i j => by
    have hg : pderiv i (radialP w) = ∑ l, X l * pderiv i (pderiv l w) + pderiv i w := by
      simp [radialP, map_sum, Finset.sum_add_distrib, Pi.single_apply]
    rw [map_sub, pderiv_X_mul, hg]
    simp only [map_sub, map_add, map_mul, eval_X, map_sum, hHdef, hddef]
    split_ifs <;> simp only [radialP, map_sum, map_mul, eval_X, map_zero] <;> ring
  have hU : ∑ j, (H j j - x j * (∑ l, x l * H j l + d j) - ∑ l, x l * d l) =
      ∑ j, ∑ i, x i * x j * (H i j - x j * (∑ l, x l * H i l + d i) -
        if j = i then ∑ l, x l * d l else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ i, eval x (pderiv i (pderiv j w - X j * radialP w)) =
        x i * ∑ l, x l * eval x (pderiv l (pderiv j w - X j * radialP w)) := fun i =>
      eval_pderiv_of_restrict_eq_zero (hq j) i ω
    generalize hV : ∑ l, x l * eval x (pderiv l (pderiv j w - X j * radialP w)) = V at h1
    have hjj : H j j - x j * (∑ l, x l * H j l + d j) - ∑ l, x l * d l = x j * V := by
      rw [← h1 j, hUeval j j]; simp only [↓reduceIte]
    rw [hjj]
    calc x j * V = ∑ i, x i * x j * (x i * V) := by
          rw [← one_mul (x j * V), ← hx, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [← h1 i, hUeval i j]
  have key := boundary_alg x d H hx hH hd hU
  simp only [scalarSphereRestrict_apply, map_sub, map_mul, map_sum, eval_X, radialP,
    scalarLaplacian_apply, ← hxdef]
  convert key using 2

/-! ## Integrals of polynomials over the ball -/

private theorem integral_ballPoly_sub (p q : 𝒫) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (p - q) x =
      (∫ x in ball (0 : 𝔼) 1, ballPoly p x) - ∫ x in ball (0 : 𝔼) 1, ballPoly q x := by
  simp only [ballPoly_sub]; exact integral_sub (integrableOn_ball_ballPoly p) (integrableOn_ball_ballPoly q)

private theorem integral_ballPoly_mono {p q : 𝒫} (h : ∀ x ∈ ball (0 : 𝔼) 1, ballPoly p x ≤ ballPoly q x) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly p x ≤ ∫ x in ball (0 : 𝔼) 1, ballPoly q x :=
  setIntegral_mono_on (integrableOn_ball_ballPoly p) (integrableOn_ball_ballPoly q) measurableSet_ball h

/-- A polynomial vanishing on the sphere times any polynomial vanishes on the sphere. -/
theorem scalarSphereRestrict_mul_eq_zero {w : 𝒫} (hw : scalarSphereRestrict N w = 0) (r : 𝒫) :
    scalarSphereRestrict N (w * r) = 0 := by
  funext ω
  have h := congrFun hw ω
  simp only [scalarSphereRestrict_apply, Pi.zero_apply, map_mul] at h ⊢
  rw [h, zero_mul]

private theorem sq_radial_le {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) 1) (p : 𝒫) :
    (∑ i, x i * ballPoly (pderiv i p) x) ^ 2 ≤ ∑ i, ballPoly (pderiv i p) x ^ 2 := by
  have hx1 : ∑ i, x i ^ 2 ≤ 1 := by
    have := EuclideanSpace.real_norm_sq_eq x
    rw [← this]
    have : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    nlinarith [norm_nonneg x]
  calc (∑ i, x i * ballPoly (pderiv i p) x) ^ 2
      ≤ (∑ i, x i ^ 2) * ∑ i, ballPoly (pderiv i p) x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * ∑ i, ballPoly (pderiv i p) x ^ 2 :=
        mul_le_mul_of_nonneg_right hx1 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    _ = _ := one_mul _

/-! ## The `W₂²` estimate -/

/-- **The Poincaré inequality** on the ball: `∫_B w² ≤ ∫_B |∇w|²` for `w` vanishing on the sphere,
`N ≥ 2` (the divergence of `x w²`). -/
theorem ballSq_le_energy (hN : 2 ≤ N) {w : 𝒫} (hw : scalarSphereRestrict N w = 0) :
    ballSq w ≤ ∑ i, ballSq (pderiv i w) := by
  have hN0 : 0 < N := by omega
  have h := integral_ball_polyDiv hN0 fun i => X i * (w * w)
  have h0 : scalarSphereRestrict N (∑ i, X i * (X i * (w * w))) = 0 := by
    have e : ∑ i, X i * (X i * (w * w)) = w * (∑ i, X i * X i * w) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]; exact scalarSphereRestrict_mul_eq_zero hw _
  rw [h0] at h
  simp only [Pi.zero_apply, integral_zero] at h
  rw [ballSq_eq_integral_mul, ← integral_ball_grad_sq_eq_sum]
  have hle : ∫ x in ball (0 : 𝔼) 1, ballPoly (w * w) x ≤ ∫ x in ball (0 : 𝔼) 1,
      ballPoly ((∑ i, pderiv i (X i * (w * w))) + ∑ i, pderiv i w * pderiv i w) x := by
    refine integral_ballPoly_mono fun x hx => ?_
    have e1 : ballPoly (∑ i, pderiv i (X i * (w * w))) x =
        (N : ℝ) * ballPoly w x ^ 2 + 2 * ballPoly w x * ∑ i, x i * ballPoly (pderiv i w) x := by
      have e : ∀ i, ballPoly (pderiv i (X i * (w * w))) x =
          ballPoly w x ^ 2 + 2 * ballPoly w x * (x i * ballPoly (pderiv i w) x) := fun i => by
        simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_self, ballPoly_add, ballPoly_mul,
          ballPoly_X, ballPoly_one]
        ring
      rw [ballPoly_sum, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hs : ballPoly (∑ i, pderiv i w * pderiv i w) x = ∑ i, ballPoly (pderiv i w) x ^ 2 := by
      simp [sq]
    rw [ballPoly_add, e1, hs, ballPoly_mul]
    have hc := sq_radial_le hx w
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [sq_nonneg (ballPoly w x + ∑ i, x i * ballPoly (pderiv i w) x), sq_nonneg (ballPoly w x)]
  rwa [integral_ball_ballPoly_add, h, zero_add] at hle

/-- **The energy estimate**: `∫_B |∇w|² ≤ ∫_B (Δw)²` for `w` vanishing on the sphere, `N ≥ 2`
(Green's formula `∫_B |∇w|² = −∫_B w Δw` and the Poincaré inequality). -/
private theorem energy_le (hN : 2 ≤ N) {w : 𝒫} (hw : scalarSphereRestrict N w = 0) :
    ∑ i, ballSq (pderiv i w) ≤ ballSq (scalarLaplacian w) := by
  have hN0 : 0 < N := by omega
  have hg := integral_ball_green hN0 w w
  rw [scalarSphereRestrict_mul_eq_zero hw] at hg
  simp only [Pi.zero_apply, integral_zero] at hg
  have hP := ballSq_le_energy hN hw
  set A := ∑ i, pderiv i w * pderiv i w + w * scalarLaplacian w
  have hle : ∫ x in ball (0 : 𝔼) 1, ballPoly ((∑ i, pderiv i w * pderiv i w) +
      ∑ i, pderiv i w * pderiv i w) x ≤ ∫ x in ball (0 : 𝔼) 1,
        ballPoly (A + A + w * w + scalarLaplacian w * scalarLaplacian w) x := by
    refine integral_ballPoly_mono fun x _ => ?_
    simp only [A, ballPoly_add, ballPoly_mul]
    nlinarith [sq_nonneg (ballPoly w x + ballPoly (scalarLaplacian w) x)]
  rw [integral_ball_ballPoly_add, integral_ball_ballPoly_add, integral_ball_ballPoly_add, integral_ball_ballPoly_add, hg,
    integral_ball_grad_sq_eq_sum, ← ballSq_eq_integral_mul, ← ballSq_eq_integral_mul] at hle
  linarith

/-- The divergence of `∑ᵢ ∂ᵢw ∇∂ᵢw − Δw ∇w` is `|∇²w|² − (Δw)²`. -/
private theorem sum_pderiv_hessianField (w : 𝒫) :
    ∑ j, pderiv j ((∑ i, pderiv i w * pderiv j (pderiv i w)) - scalarLaplacian w * pderiv j w) =
      (∑ i, ∑ j, pderiv j (pderiv i w) * pderiv j (pderiv i w)) -
        scalarLaplacian w * scalarLaplacian w := by
  have hl : ∀ i, ∑ j, pderiv i w * pderiv j (pderiv j (pderiv i w)) =
      pderiv i w * pderiv i (scalarLaplacian w) := fun i => by
    rw [← Finset.mul_sum, ← scalarLaplacian_pderiv, scalarLaplacian_apply]
  have e1 : ∑ j, pderiv j (∑ i, pderiv i w * pderiv j (pderiv i w)) =
      (∑ i, ∑ j, pderiv j (pderiv i w) * pderiv j (pderiv i w)) +
        ∑ i, pderiv i w * pderiv i (scalarLaplacian w) := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hl i, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, pderiv j (scalarLaplacian w * pderiv j w) =
      scalarLaplacian w * scalarLaplacian w + ∑ i, pderiv i w * pderiv i (scalarLaplacian w) := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← scalarLaplacian_apply]
  simp only [map_sub, Finset.sum_sub_distrib]
  rw [e1, e2]
  ring

/-- **The Hessian estimate**: `∫_B |∇²w|² ≤ ∫_B (Δw)²` for `w` vanishing on the sphere, `N ≥ 2`
(the identity `∫_B |∇²w|² = ∫_B (Δw)² − (N − 1)∫_S (∂_r w)²`). -/
private theorem hessian_le (hN : 2 ≤ N) {w : 𝒫} (hw : scalarSphereRestrict N w = 0) :
    ∑ i, ∑ j, ballSq (pderiv j (pderiv i w)) ≤ ballSq (scalarLaplacian w) := by
  have hN0 : 0 < N := by omega
  have h := integral_ball_polyDiv hN0 fun j =>
    (∑ i, pderiv i w * pderiv j (pderiv i w)) - scalarLaplacian w * pderiv j w
  have ebd : ∑ j, X j * ((∑ i, pderiv i w * pderiv j (pderiv i w)) - scalarLaplacian w * pderiv j w) =
      (∑ i, pderiv i w * ∑ j, X j * pderiv j (pderiv i w)) - scalarLaplacian w * radialP w := by
    simp only [mul_sub, Finset.sum_sub_distrib, radialP, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [sum_pderiv_hessianField, ebd] at h
  have hnp : ∫ ω, scalarSphereRestrict N ((∑ i, pderiv i w * ∑ j, X j * pderiv j (pderiv i w)) -
      scalarLaplacian w * radialP w) ω ∂sphereMeasure N ≤ 0 :=
    integral_nonpos fun ω => by
      rw [Pi.zero_apply, restrict_hessian_boundary hw ω]
      have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith [sq_nonneg (scalarSphereRestrict N (radialP w) ω)]
  rw [← h, integral_ballPoly_sub, integral_ball_ballPoly_sum, ← ballSq_eq_integral_mul] at hnp
  have e : ∀ i, ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ j, pderiv j (pderiv i w) * pderiv j (pderiv i w)) x =
      ∑ j, ballSq (pderiv j (pderiv i w)) := fun i => by
    rw [integral_ball_ballPoly_sum]
    exact Finset.sum_congr rfl fun j _ => (ballSq_eq_integral_mul _).symm
  simp only [e] at hnp
  linarith

/-- **The `W₂²` estimate of the Dirichlet problem**: `S₂ w ≤ 3 ∫_B (Δw)²` for `w` vanishing on the
sphere, `N ≥ 2`. -/
theorem ballSobolevSq_two_le (hN : 2 ≤ N) {w : 𝒫} (hw : scalarSphereRestrict N w = 0) :
    ballSobolevSq 2 w ≤ 3 * ballSq (scalarLaplacian w) := by
  have h1 := ballSq_le_energy hN hw
  have h2 := energy_le hN hw
  have h3 := hessian_le hN hw
  have e : ballSobolevSq 2 w = ballSq w + ∑ i, (ballSq (pderiv i w) +
      ∑ j, ballSq (pderiv j (pderiv i w))) := rfl
  rw [e, Finset.sum_add_distrib]
  linarith

/-! ## The traces of the gradient -/

private theorem sphereSq_add_le (p q : 𝒫) : sphereSq (p + q) ≤ 2 * sphereSq p + 2 * sphereSq q := by
  unfold sphereSq
  have hi : ∀ p : 𝒫, Integrable (fun ω => scalarSphereRestrict N p ω ^ 2) (sphereMeasure N) :=
    fun p => integrable_sphereMeasure_of_continuous ((continuous_scalarSphereRestrict p).pow 2)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi p).const_mul _) ((hi q).const_mul _)]
  refine integral_mono (hi _) (((hi p).const_mul _).add ((hi q).const_mul _)) fun ω => ?_
  simp only [map_add, Pi.add_apply]
  nlinarith [sq_nonneg (scalarSphereRestrict N p ω - scalarSphereRestrict N q ω)]

private theorem traceSum_add_le (k D : ℕ) (p q : 𝒫) :
    traceSum k D (p + q) ≤ 2 * traceSum k D p + 2 * traceSum k D q := by
  unfold traceSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_add]
  have := sphereSq_add_le (homogeneousComponent j p) (homogeneousComponent j q)
  have hw := traceWeight_pos k j
  nlinarith

private theorem traceSum_neg (k D : ℕ) (p : 𝒫) : traceSum k D (-p) = traceSum k D p := by
  simp [traceSum, sphereSq, map_neg]

private theorem traceSum_ite (k D : ℕ) (c : Prop) [Decidable c] (p : 𝒫) :
    traceSum k D (if c then p else 0) = if c then traceSum k D p else 0 := by
  split_ifs <;> simp [traceSum, sphereSq]

/-- The commutator `[∂ᵢ, L_{ab}] = δₐᵢ∂_b − δ_bᵢ∂ₐ`. -/
private theorem pderiv_angular (i a b : Fin N) (p : 𝒫) :
    pderiv i (scalarAngularMomentum a b p) = scalarAngularMomentum a b (pderiv i p) +
      ((if a = i then pderiv b p else 0) - if b = i then pderiv a p else 0) := by
  simp only [scalarAngularMomentum_apply, map_sub, pderiv_X_mul, mvPolynomial_pderiv_comm i b,
    mvPolynomial_pderiv_comm i a]
  split_ifs <;> ring

/-- The harmonic family with the traces of `∇(L_{ab}w)`, from one with the traces of `∇w`. -/
private def angFamily (h : Fin N → 𝒫) (a b i : Fin N) : 𝒫 :=
  scalarAngularMomentum a b (h i) + ((if a = i then h b else 0) - if b = i then h a else 0)

/-- The constant of the traces of the gradient. -/
def gradTraceConst (N : ℕ) : ℕ → ℝ
  | 0 => 3 * trConst N 0
  | m + 1 => gradTraceConst N m * (2 + 8 * N + 2 * N ^ 2 * angConst N m)

private theorem gradTraceConst_nonneg (m : ℕ) : 0 ≤ gradTraceConst N m := by
  induction m with
  | zero => simp only [gradTraceConst]; have := trConst_nonneg (N := N) 0; positivity
  | succ m ih =>
    simp only [gradTraceConst, angConst]
    have := mulConst_nonneg (N := N) m
    positivity

/-- **The traces of the gradient in `W₂^{m+1/2}(S)`**: for `w` vanishing on the sphere and harmonic
`hᵢ` with the traces of `∂ᵢw`, `∑ᵢ ‖hᵢ‖²_{m+1/2} ≤ C S_m(Δw)`. -/
private theorem sum_traceSum_le (hN : 2 ≤ N) (m : ℕ) : ∀ (w : 𝒫) (D : ℕ) (h : Fin N → 𝒫),
    scalarSphereRestrict N w = 0 → (∀ i, scalarLaplacian (h i) = 0) →
    (∀ i j, D < j → homogeneousComponent j (h i) = 0) →
    (∀ i, scalarSphereRestrict N (h i) = scalarSphereRestrict N (pderiv i w)) →
      ∑ i, traceSum (m + 1) D (h i) ≤ gradTraceConst N m * ballSobolevSq m (scalarLaplacian w) := by
  induction m with
  | zero =>
    intro w D h hw hΔ hD htr
    have hi : ∀ i, traceSum 1 D (h i) ≤ trConst N 0 * ballSobolevSq 1 (pderiv i w) := fun i =>
      traceSum_le_ballSobolevSq hN 0 D (pderiv i w) (h i) (hΔ i) (hD i) (htr i)
    have hs : ∑ i, ballSobolevSq 1 (pderiv i w) ≤ ballSobolevSq 2 w :=
      le_add_of_nonneg_left (ballSq_nonneg w)
    have h2 := ballSobolevSq_two_le hN hw
    have hT : 0 ≤ trConst N 0 := trConst_nonneg 0
    calc ∑ i, traceSum 1 D (h i) ≤ ∑ i, trConst N 0 * ballSobolevSq 1 (pderiv i w) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = trConst N 0 * ∑ i, ballSobolevSq 1 (pderiv i w) := by rw [Finset.mul_sum]
      _ ≤ trConst N 0 * (3 * ballSq (scalarLaplacian w)) :=
          mul_le_mul_of_nonneg_left (hs.trans h2) hT
      _ = _ := by simp only [gradTraceConst, ballSobolevSq]; ring
  | succ m ih =>
    intro w D h hw hΔ hD htr
    have hq := gradTraceConst_nonneg (N := N) m
    have hL : ∀ a b, ∑ i, traceSum (m + 1) D (angFamily h a b i) ≤
        gradTraceConst N m * (angConst N m * ballSobolevSq (m + 1) (scalarLaplacian w)) := fun a b => by
      refine (ih (scalarAngularMomentum a b w) D (angFamily h a b)
        (scalarSphereRestrict_angular_eq_zero hw a b) ?_ ?_ ?_).trans ?_
      · intro i
        simp only [angFamily, map_add, map_sub, scalarLaplacian_scalarAngularMomentum, hΔ, map_zero]
        split_ifs <;> simp [hΔ]
      · intro i j hj
        simp only [angFamily, map_add, map_sub, homogeneousComponent_angular, hD i j hj, map_zero]
        split_ifs <;> simp [hD _ j hj]
      · intro i
        rw [pderiv_angular]
        have ht : scalarSphereRestrict N (scalarAngularMomentum a b (h i)) =
            scalarSphereRestrict N (scalarAngularMomentum a b (pderiv i w)) := by
          have h0 := scalarSphereRestrict_angular_eq_zero (q := h i - pderiv i w)
            (by rw [map_sub, htr i, sub_self]) a b
          rwa [map_sub, map_sub, sub_eq_zero] at h0
        simp only [angFamily, map_add, map_sub, ht]
        split_ifs <;> simp [htr]
      · rw [scalarLaplacian_scalarAngularMomentum]
        exact mul_le_mul_of_nonneg_left (ballSobolevSq_angular_le m a b _) hq
    have hLi : ∀ a b, ∑ i, traceSum (m + 1) D (scalarAngularMomentum a b (h i)) ≤
        2 * ∑ i, traceSum (m + 1) D (angFamily h a b i) + 4 * traceSum (m + 1) D (h b) +
          4 * traceSum (m + 1) D (h a) := fun a b => by
      have hi : ∀ i, traceSum (m + 1) D (scalarAngularMomentum a b (h i)) ≤
          2 * traceSum (m + 1) D (angFamily h a b i) +
            4 * (if a = i then traceSum (m + 1) D (h b) else 0) +
              4 * (if b = i then traceSum (m + 1) D (h a) else 0) := fun i => by
        have e : scalarAngularMomentum a b (h i) = angFamily h a b i +
            (-(if a = i then h b else 0) + if b = i then h a else 0) := by
          simp only [angFamily]; abel
        rw [e]
        refine (traceSum_add_le _ _ _ _).trans ?_
        have h2 := traceSum_add_le (m + 1) D (-(if a = i then h b else 0)) (if b = i then h a else 0)
        rw [traceSum_neg, traceSum_ite, traceSum_ite] at h2
        linarith
      refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp
    have hstep : ∀ i, traceSum (m + 1 + 1) D (h i) ≤ 2 * traceSum (m + 1) D (h i) +
        ∑ a, ∑ b, traceSum (m + 1) D (scalarAngularMomentum a b (h i)) := fun i =>
      traceSum_succ_succ_le hN m D (hΔ i)
    have hih := ih w D h hw hΔ hD htr
    have hS := ballSobolevSq_le_succ m (scalarLaplacian w)
    have hT : ∑ i, traceSum (m + 1) D (h i) ≤
        gradTraceConst N m * ballSobolevSq (m + 1) (scalarLaplacian w) :=
      hih.trans (mul_le_mul_of_nonneg_left hS hq)
    have hA : 0 ≤ angConst N m := by
      unfold angConst; have := mulConst_nonneg (N := N) m; positivity
    have hS1 := ballSobolevSq_nonneg (m + 1) (scalarLaplacian w)
    calc ∑ i, traceSum (m + 1 + 1) D (h i)
        ≤ ∑ i, (2 * traceSum (m + 1) D (h i) +
            ∑ a, ∑ b, traceSum (m + 1) D (scalarAngularMomentum a b (h i))) :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = 2 * ∑ i, traceSum (m + 1) D (h i) +
            ∑ a, ∑ b, ∑ i, traceSum (m + 1) D (scalarAngularMomentum a b (h i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          exact (Finset.sum_comm (f := fun i a => ∑ b,
            traceSum (m + 1) D (scalarAngularMomentum a b (h i)))).trans
            (Finset.sum_congr rfl fun a _ => Finset.sum_comm)
      _ ≤ 2 * ∑ i, traceSum (m + 1) D (h i) + ∑ a, ∑ b,
            (2 * (gradTraceConst N m * (angConst N m * ballSobolevSq (m + 1) (scalarLaplacian w))) +
              4 * traceSum (m + 1) D (h b) + 4 * traceSum (m + 1) D (h a)) := by
          gcongr with a _ b _
          linarith [hLi a b, hL a b]
      _ = (2 + 8 * N) * ∑ i, traceSum (m + 1) D (h i) + (N : ℝ) ^ 2 *
            (2 * (gradTraceConst N m * (angConst N m * ballSobolevSq (m + 1) (scalarLaplacian w)))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          simp only [gradTraceConst]
          have h8 : (0 : ℝ) ≤ 2 + 8 * N := by positivity
          linear_combination mul_le_mul_of_nonneg_left hT h8

/-! ## The `W₂^{k+2}` estimate -/

/-- The constant of the Dirichlet problem. -/
def dirConst (N : ℕ) : ℕ → ℝ
  | 0 => 3
  | k + 1 => 3 + 2 * N * dirConst N k + 2 * extConst N (k + 2) * gradTraceConst N (k + 1)

theorem dirConst_nonneg (k : ℕ) : 0 ≤ dirConst N k := by
  induction k with
  | zero => simp [dirConst]
  | succ k ih =>
    simp only [dirConst]
    have := extConst_nonneg (N := N) (k + 2)
    have := gradTraceConst_nonneg (N := N) (k + 1)
    positivity

/-- **Regularity up to the boundary of the Dirichlet problem on the ball**, on polynomials:
`S_{k+2} w ≤ R_k S_k(Δw)` for `w` vanishing on the sphere, every `k`, `N ≥ 2`. -/
theorem ballSobolevSq_le_of_restrict_eq_zero (hN : 2 ≤ N) (k : ℕ) : ∀ w : 𝒫,
    scalarSphereRestrict N w = 0 →
      ballSobolevSq (k + 2) w ≤ dirConst N k * ballSobolevSq k (scalarLaplacian w) := by
  have hN0 : 0 < N := by omega
  induction k with
  | zero => intro w hw; exact ballSobolevSq_two_le hN hw
  | succ k ih =>
    intro w hw
    set h : Fin N → 𝒫 := fun i => scalarDirichletSolution hN0 (pderiv i w) with hh
    set D := Finset.univ.sup fun i => (h i).totalDegree
    have hΔ : ∀ i, scalarLaplacian (h i) = 0 := fun i =>
      scalarHarmonic_scalarDirichletSolution hN0 _
    have hD : ∀ i j, D < j → homogeneousComponent j (h i) = 0 := fun i j hj =>
      homogeneousComponent_eq_zero j (h i)
        (lt_of_le_of_lt (Finset.le_sup (f := fun i => (h i).totalDegree) (Finset.mem_univ i)) hj)
    have htr : ∀ i, scalarSphereRestrict N (h i) = scalarSphereRestrict N (pderiv i w) := fun i =>
      scalarSphereRestrict_scalarDirichletSolution hN0 _
    have hG := sum_traceSum_le hN (k + 1) w D h hw hΔ hD htr
    have hi : ∀ i, ballSobolevSq (k + 2) (pderiv i w) ≤
        2 * (dirConst N k * ballSobolevSq (k + 1) (scalarLaplacian w)) +
          2 * (extConst N (k + 2) * traceSum (k + 2) D (h i)) := fun i => by
      have e : pderiv i w = (pderiv i w - h i) + h i := by ring
      have h1 := ih (pderiv i w - h i) (by rw [map_sub, htr i, sub_self])
      rw [map_sub, hΔ i, sub_zero, scalarLaplacian_pderiv] at h1
      have h1' := h1.trans (mul_le_mul_of_nonneg_left (ballSobolevSq_pderiv_le k _ i)
        (dirConst_nonneg k))
      have h2 := ballSobolevSq_le_traceSum hN0 (k + 2) D (h i) (hΔ i) (hD i)
      calc ballSobolevSq (k + 2) (pderiv i w) = ballSobolevSq (k + 2) ((pderiv i w - h i) + h i) := by
            rw [← e]
        _ ≤ _ := (ballSobolevSq_add_le _ _ _).trans (by linarith)
    have hb : ballSq w ≤ 3 * ballSobolevSq (k + 1) (scalarLaplacian w) := by
      have h2 := ballSobolevSq_two_le hN hw
      have h3 := ballSq_le_ballSobolevSq 2 w
      have h4 := ballSq_le_ballSobolevSq (k + 1) (scalarLaplacian w)
      linarith
    have hE := extConst_nonneg (N := N) (k + 2)
    show ballSq w + ∑ i, ballSobolevSq (k + 2) (pderiv i w) ≤ _
    have hsum : ∑ i, ballSobolevSq (k + 2) (pderiv i w) ≤
        2 * N * (dirConst N k * ballSobolevSq (k + 1) (scalarLaplacian w)) +
          2 * extConst N (k + 2) * ∑ i, traceSum (k + 2) D (h i) := by
      refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hG' := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 2 * extConst N (k + 2))
    simp only [dirConst]
    nlinarith

/-! ## The polynomial Dirichlet solution operator -/

/-- **The solution operator of the polynomial Dirichlet problem** `Δw = f`, `w|_S = 0`. -/
def ballDirichletPoly (hN : 0 < N) : 𝒫 →ₗ[ℝ] 𝒫 :=
  (LinearMap.id - scalarDirichletSolution hN) ∘ₗ
    ((scalarLaplacian (n := N)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (scalarLaplacian_surjective hN))).choose

theorem scalarLaplacian_ballDirichletPoly (hN : 0 < N) (f : 𝒫) :
    scalarLaplacian (ballDirichletPoly hN f) = f := by
  have h := LinearMap.congr_fun ((scalarLaplacian (n := N)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (scalarLaplacian_surjective hN))).choose_spec f
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  simp only [ballDirichletPoly, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, h]
  rw [(scalarHarmonic_scalarDirichletSolution hN _ : scalarLaplacian _ = 0), sub_zero]

theorem scalarSphereRestrict_ballDirichletPoly (hN : 0 < N) (f : 𝒫) :
    scalarSphereRestrict N (ballDirichletPoly hN f) = 0 := by
  simp only [ballDirichletPoly, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, scalarSphereRestrict_scalarDirichletSolution, sub_self]

/-- **The Dirichlet solution gains two derivatives up to the boundary**:
`S_{k+2}(G f) ≤ R_k S_k f`. -/
theorem ballSobolevSq_ballDirichletPoly_le (hN : 2 ≤ N) (k : ℕ) (f : 𝒫) :
    ballSobolevSq (k + 2) (ballDirichletPoly (by omega) f) ≤ dirConst N k * ballSobolevSq k f := by
  have h := ballSobolevSq_le_of_restrict_eq_zero hN k _
    (scalarSphereRestrict_ballDirichletPoly (by omega) f)
  rwa [scalarLaplacian_ballDirichletPoly] at h

end CliffordAnalysis
