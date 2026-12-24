/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.PiecewiseSmoothSurface
public import ClassicalAnalysis.SmoothDomain.UnitBallDomain

/-!
# The ball as a piecewise-smooth domain

Plan item 7, stage 1 and stage 2 in part, agreement
with the existing classes: the closed Euclidean unit ball of `ℝ^{n+1}` as an explicit
piecewise-smooth domain (`ClassicalAnalysis/Forms/PiecewiseSmoothDomain.lean`), an inner cube and
the `2(n + 1)` pieces between its faces and the sphere, the cancellation of the interior faces of
its boundary chain, and its boundary flux against the divergence theorems on the ball.

* `ballCubeSide n = 1/(2(n + 1))`, the half side `c` of the inner cube `[−c, c]^{n+1}`;
* `ballPieceMap` — **the template piece** `w ↦ μ(w) y(w)` over the top face `x_n = c`:
  `y(w) = (c(2w₀ − 1), …, c(2w_{n−1} − 1), c)` (`ballFacePoint`), `μ = 1 − t + t/|y|`, `t = w_n`
  (`ballRadial`, `ballFaceGauge`), injective on `I^{n+1}` (`injOn_ballPieceMap`) with positive
  Jacobian there (`det_fderiv_ballPieceMap_pos`, as `D(outer) ∘ D(inner)`, an upper and a lower
  triangular matrix), its image the cone `ballConeSet` over the top face cut off by the sphere;
* `ballFaceMap i b` — the cyclic insertion `x ↦ (x₀, …, x_{i−1}, σ x_n, x_i, …, x_{n−1})`, an
  isometry carrying the top face to the face `x_i = σc`, of determinant `σ (−1)^{n+i}`
  (`det_ballFaceMap`); `ballPiece` — the inner cube `boxCube (−c) c` and the pieces
  `ballFaceMap i b ∘ ballPieceMap`, `ballPieceSign` the sign of their Jacobians;
* **the interior faces cancel**: the bottom face of each piece is a face of the inner cube
  (`ballPiece_none_face`), each lateral face of a piece is, as a map, a lateral face of exactly one
  other piece (`ballPiece_face_castSucc`), with opposite coefficients, so
  `cubeChainBoundary_ballPiece` — `∂(∑ₖ oₖ φₖ)` is exactly `ballOuterChain`, the `2(n + 1)` outer
  faces, which lie on the unit sphere (`euclideanNormSq_of_mem_support_ballOuterChain`);
* `PiecewiseSmoothDomain.ball` — **the ball as a piecewise-smooth domain**, `ofSigned` of the
  `2n + 3` pieces (`PiecewiseSmoothDomain.ballSigned`) with the outer boundary `ballOuterChain`
  (`withBoundary`); `carrier_ball` — its carrier is the closed ball `{|x|² ≤ 1}`,
  `carrier_ball_ae_eq` — a.e. the interior of `unitBallDomain`; the open ball lies in the interior
  of the carrier and off the outer faces (`setOf_euclideanNormSq_lt_one_subset_interior`,
  `notMem_image_of_mem_support_boundary_ball`), so the Cauchy formulas hold at every point of the
  open ball (`Harmonic/CauchyPiecewiseSmoothBall.lean`);
* `PiecewiseSmoothDomain.ball_flux_eq_sphereFlux` — **agreement with
  `ClassicalAnalysis/Sphere/BallDivergence.lean`**: `∫_{∂B} ι_V dx = ∫_{S^n} V(ω)·ω dσ(ω)`
  (`sphereFlux (coordField V) 1`), both being `∫_B div V`;
  `PiecewiseSmoothDomain.ball_flux_eq_surfaceMeasure` — **agreement with the surface measure** of
  `unitBallDomain`, through `cubeChainIntegral_fluxForm_eq_surfaceMeasure`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## The template piece -/

/-- The half side `c = 1/(2(n + 1))` of the inner cube `[−c, c]^{n+1}` of the ball. -/
def ballCubeSide (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 1))

private theorem ballCubeSide_pos (n : ℕ) : 0 < ballCubeSide n := by
  unfold ballCubeSide; positivity

/-- `(n + 1) c² < 1`: the inner cube lies in the open ball. -/
private theorem natCast_succ_mul_ballCubeSide_sq_lt_one (n : ℕ) :
    ((n : ℝ) + 1) * ballCubeSide n ^ 2 < 1 := by
  unfold ballCubeSide
  have h : (0 : ℝ) < n + 1 := by positivity
  rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
  nlinarith

/-- `|x|² ≤ (n + 1) c² < 1` when every coordinate is at most `c` in absolute value. -/
private theorem euclideanNormSq_lt_one_of_abs_le {x : Fin (n + 1) → ℝ}
    (hx : ∀ k, |x k| ≤ ballCubeSide n) : euclideanNormSq x < 1 := by
  calc euclideanNormSq x ≤ ∑ _k : Fin (n + 1), ballCubeSide n ^ 2 :=
        Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
    _ = ((n : ℝ) + 1) * ballCubeSide n ^ 2 := by simp
    _ < 1 := natCast_succ_mul_ballCubeSide_sq_lt_one n

/-- The point `y(w)` of the top face `x_n = c` of the inner cube read off `w`:
`yⱼ = c(2wⱼ − 1)` for `j < n`, `y_n = c`. -/
def ballFacePoint (n : ℕ) (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update (fun j => ballCubeSide n * (2 * w j - 1)) (Fin.last n) (ballCubeSide n)

private theorem contDiff_ballFacePoint {k : WithTop ℕ∞} : ContDiff ℝ k (ballFacePoint n) := by
  refine contDiff_pi.2 fun j => ?_
  simp only [ballFacePoint, Function.update_apply]
  split_ifs
  · exact contDiff_const
  · exact contDiff_const.mul ((contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) j)).sub
      contDiff_const)

private theorem ballFacePoint_last (w : Fin (n + 1) → ℝ) :
    ballFacePoint n w (Fin.last n) = ballCubeSide n := by
  simp [ballFacePoint]

private theorem ballFacePoint_of_ne (w : Fin (n + 1) → ℝ) {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    ballFacePoint n w j = ballCubeSide n * (2 * w j - 1) := by
  simp [ballFacePoint, hj]

/-- `y(w)` does not depend on `w_n`. -/
private theorem ballFacePoint_congr {w w' : Fin (n + 1) → ℝ} (h : ∀ j ≠ Fin.last n, w j = w' j) :
    ballFacePoint n w = ballFacePoint n w' := by
  funext j
  by_cases hj : j = Fin.last n
  · subst hj; rw [ballFacePoint_last, ballFacePoint_last]
  · rw [ballFacePoint_of_ne w hj, ballFacePoint_of_ne w' hj, h j hj]

private theorem sq_le_euclideanNormSq_ballFacePoint (w : Fin (n + 1) → ℝ) :
    ballCubeSide n ^ 2 ≤ euclideanNormSq (ballFacePoint n w) := by
  have h := Finset.single_le_sum (f := fun j => ballFacePoint n w j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ (Fin.last n))
  simpa [euclideanNormSq, ballFacePoint_last] using h

private theorem euclideanNormSq_ballFacePoint_pos (w : Fin (n + 1) → ℝ) :
    0 < euclideanNormSq (ballFacePoint n w) :=
  lt_of_lt_of_le (pow_pos (ballCubeSide_pos n) 2) (sq_le_euclideanNormSq_ballFacePoint w)

private theorem abs_ballFacePoint_le {w : Fin (n + 1) → ℝ} (hw : ∀ j ≠ Fin.last n, w j ∈ Icc (0 : ℝ) 1)
    (j : Fin (n + 1)) : |ballFacePoint n w j| ≤ ballCubeSide n := by
  have hc := ballCubeSide_pos n
  by_cases hj : j = Fin.last n
  · subst hj; rw [ballFacePoint_last, abs_of_pos hc]
  · rw [ballFacePoint_of_ne w hj, abs_mul, abs_of_pos hc]
    have h := hw j hj
    exact mul_le_of_le_one_right hc.le (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- `g(w) = 1/|y(w)|`, the factor taking `y(w)` to the sphere. -/
def ballFaceGauge (n : ℕ) (w : Fin (n + 1) → ℝ) : ℝ :=
  (√(euclideanNormSq (ballFacePoint n w)))⁻¹

private theorem contDiff_ballFaceGauge {k : WithTop ℕ∞} : ContDiff ℝ k (ballFaceGauge n) :=
  ((contDiff_euclideanNormSq.comp contDiff_ballFacePoint).sqrt fun w =>
    (euclideanNormSq_ballFacePoint_pos w).ne').inv fun w =>
      (Real.sqrt_pos.2 (euclideanNormSq_ballFacePoint_pos w)).ne'

private theorem ballFaceGauge_congr {w w' : Fin (n + 1) → ℝ} (h : ∀ j ≠ Fin.last n, w j = w' j) :
    ballFaceGauge n w = ballFaceGauge n w' := by
  simp only [ballFaceGauge, ballFacePoint_congr h]

private theorem one_lt_ballFaceGauge {w : Fin (n + 1) → ℝ} (hw : ∀ j ≠ Fin.last n, w j ∈ Icc (0 : ℝ) 1) :
    1 < ballFaceGauge n w := by
  rw [ballFaceGauge, one_lt_inv_iff₀]
  refine ⟨Real.sqrt_pos.2 (euclideanNormSq_ballFacePoint_pos w), ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact euclideanNormSq_lt_one_of_abs_le (abs_ballFacePoint_le hw)

private theorem ballFaceGauge_sq_mul (w : Fin (n + 1) → ℝ) :
    ballFaceGauge n w ^ 2 * euclideanNormSq (ballFacePoint n w) = 1 := by
  rw [ballFaceGauge, inv_pow, Real.sq_sqrt (euclideanNormSq_nonneg _),
    inv_mul_cancel₀ (euclideanNormSq_ballFacePoint_pos w).ne']

/-- The radial factor `μ(w) = 1 − t + t g(w)`, `t = w_n`. -/
def ballRadial (n : ℕ) (w : Fin (n + 1) → ℝ) : ℝ :=
  1 - w (Fin.last n) + w (Fin.last n) * ballFaceGauge n w

private theorem contDiff_ballRadial {k : WithTop ℕ∞} : ContDiff ℝ k (ballRadial n) :=
  (contDiff_const.sub (contDiff_apply ℝ (fun _ => ℝ) (Fin.last n))).add
    ((contDiff_apply ℝ (fun _ => ℝ) (Fin.last n)).mul contDiff_ballFaceGauge)

/-- **The template piece** `w ↦ μ(w) y(w)`: the segment from the point `y(w)` of the top face of the
inner cube to its radial projection `y(w)/|y(w)|` on the sphere. -/
def ballPieceMap (n : ℕ) (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ballRadial n w • ballFacePoint n w

theorem contDiff_ballPieceMap {k : WithTop ℕ∞} : ContDiff ℝ k (ballPieceMap n) :=
  contDiff_ballRadial.smul contDiff_ballFacePoint

private theorem coord_mem_Icc {w : Fin (n + 1) → ℝ} (hw : w ∈ cubeSet (n + 1)) :
    ∀ j ≠ Fin.last n, w j ∈ Icc (0 : ℝ) 1 :=
  fun j _ => ⟨hw.1 j, hw.2 j⟩

private theorem one_le_ballRadial {w : Fin (n + 1) → ℝ} (hw : w ∈ cubeSet (n + 1)) :
    1 ≤ ballRadial n w := by
  have hg := one_lt_ballFaceGauge (coord_mem_Icc hw)
  have ht : 0 ≤ w (Fin.last n) := hw.1 _
  unfold ballRadial; nlinarith

private theorem ballRadial_le {w : Fin (n + 1) → ℝ} (hw : w ∈ cubeSet (n + 1)) :
    ballRadial n w ≤ ballFaceGauge n w := by
  have hg := one_lt_ballFaceGauge (coord_mem_Icc hw)
  have ht : w (Fin.last n) ≤ 1 := hw.2 _
  unfold ballRadial; nlinarith

theorem injOn_ballPieceMap : InjOn (ballPieceMap n) (cubeSet (n + 1)) := by
  intro w hw w' hw' h
  have hc := ballCubeSide_pos n
  have hlast := congrFun h (Fin.last n)
  simp only [ballPieceMap, Pi.smul_apply, smul_eq_mul, ballFacePoint_last] at hlast
  have hμ : ballRadial n w = ballRadial n w' := mul_right_cancel₀ hc.ne' hlast
  have hμ0 : ballRadial n w' ≠ 0 := (lt_of_lt_of_le one_pos (one_le_ballRadial hw')).ne'
  have hinit : ∀ j ≠ Fin.last n, w j = w' j := fun j hj => by
    have hj' := congrFun h j
    simp only [ballPieceMap, Pi.smul_apply, smul_eq_mul, ballFacePoint_of_ne _ hj, hμ] at hj'
    have := mul_left_cancel₀ hc.ne' (mul_left_cancel₀ hμ0 hj')
    linarith
  have hg := ballFaceGauge_congr hinit
  have hg1 := one_lt_ballFaceGauge (coord_mem_Icc hw')
  funext j
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [ballRadial, hg] at hμ
    have h0 : (w (Fin.last n) - w' (Fin.last n)) * (ballFaceGauge n w' - 1) = 0 := by
      linear_combination hμ
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith
  · exact hinit j hj

/-- The cone over the top face of the inner cube, cut off by the sphere: the image of the template
piece. -/
def ballConeSet (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | ballCubeSide n ≤ x (Fin.last n) ∧ (∀ k, |x k| ≤ x (Fin.last n)) ∧ euclideanNormSq x ≤ 1}

private theorem ballPieceMap_mem_ballConeSet {w : Fin (n + 1) → ℝ} (hw : w ∈ cubeSet (n + 1)) :
    ballPieceMap n w ∈ ballConeSet n := by
  have hc := ballCubeSide_pos n
  have h1 := one_le_ballRadial hw
  have hle := ballRadial_le hw
  refine ⟨?_, fun k => ?_, ?_⟩
  · simp only [ballPieceMap, Pi.smul_apply, smul_eq_mul, ballFacePoint_last]; nlinarith
  · simp only [ballPieceMap, Pi.smul_apply, smul_eq_mul, ballFacePoint_last, abs_mul,
      abs_of_pos (lt_of_lt_of_le one_pos h1)]
    exact mul_le_mul_of_nonneg_left (abs_ballFacePoint_le (coord_mem_Icc hw) k) (by linarith)
  · rw [ballPieceMap, euclideanNormSq_smul]
    calc ballRadial n w ^ 2 * euclideanNormSq (ballFacePoint n w)
        ≤ ballFaceGauge n w ^ 2 * euclideanNormSq (ballFacePoint n w) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hle 2)
            (euclideanNormSq_nonneg _)
      _ = 1 := ballFaceGauge_sq_mul w

theorem exists_ballPieceMap_eq {x : Fin (n + 1) → ℝ} (hx : x ∈ ballConeSet n) :
    ∃ w ∈ cubeSet (n + 1), ballPieceMap n w = x := by
  obtain ⟨hca, habs, hx1⟩ := hx
  have hc := ballCubeSide_pos n
  set c := ballCubeSide n with hcdef
  set a := x (Fin.last n) with hadef
  have ha : 0 < a := lt_of_lt_of_le hc hca
  set w₀ : Fin (n + 1) → ℝ := fun k => (x k / a + 1) / 2 with hw₀def
  have hy₀ : ballFacePoint n w₀ = (c / a) • x := by
    funext k
    by_cases hk : k = Fin.last n
    · subst hk
      rw [ballFacePoint_last]
      simp only [Pi.smul_apply, smul_eq_mul, ← hadef]
      field_simp
      exact hcdef.symm
    · rw [ballFacePoint_of_ne _ hk]
      simp only [w₀, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  have hw₀ : ∀ j ≠ Fin.last n, w₀ j ∈ Icc (0 : ℝ) 1 := fun j _ => by
    have hj := abs_le.1 (habs j)
    have h1 : -1 ≤ x j / a := by rw [le_div_iff₀ ha]; linarith
    have h2 : x j / a ≤ 1 := by rw [div_le_one ha]; linarith
    exact ⟨by simp only [w₀]; linarith, by simp only [w₀]; linarith⟩
  set g := ballFaceGauge n w₀ with hgdef
  have hg1 : 1 < g := one_lt_ballFaceGauge hw₀
  have hax : a ^ 2 ≤ euclideanNormSq x := by
    have h := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ (Fin.last n))
    simpa [euclideanNormSq] using h
  set r := √(euclideanNormSq x) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hax)
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hx1
  have hg : g = a / (c * r) := by
    rw [hgdef, ballFaceGauge, hy₀, euclideanNormSq_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), ← hrdef]
    field_simp
  set t := (a / c - 1) / (g - 1) with htdef
  have hac : 1 ≤ a / c := by rw [le_div_iff₀ hc]; linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one (by linarith), hg]
    have : a / c ≤ a / (c * r) :=
      div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith)
    linarith
  refine ⟨Function.update w₀ (Fin.last n) t, ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · by_cases hj : j = Fin.last n
    · subst hj; simpa using ht0
    · simpa [Function.update_of_ne hj] using (hw₀ j hj).1
  · by_cases hj : j = Fin.last n
    · subst hj; simpa using ht1
    · simpa [Function.update_of_ne hj] using (hw₀ j hj).2
  · have hcongr : ∀ j ≠ Fin.last n, Function.update w₀ (Fin.last n) t j = w₀ j :=
      fun j hj => Function.update_of_ne hj _ _
    rw [ballPieceMap, ballFacePoint_congr hcongr, hy₀, smul_smul, ballRadial,
      ballFaceGauge_congr hcongr, ← hgdef, Function.update_self]
    have hμ : 1 - t + t * g = a / c := by
      rw [htdef]; field_simp; ring
    rw [hμ, show a / c * (c / a) = 1 by field_simp, one_smul]

/-! ## The Jacobian of the template piece -/

private theorem fderiv_apply_coord {m : ℕ} {f : (Fin m → ℝ) → Fin m → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (v : Fin m → ℝ) (i : Fin m) :
    fderiv ℝ f x v i = fderiv ℝ (fun y => f y i) x v := by
  have h : HasFDerivAt (fun y => f y i) ((ContinuousLinearMap.proj i).comp (fderiv ℝ f x)) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) i (f x)).comp x hf.hasFDerivAt
  rw [h.fderiv]
  rfl

private theorem det_pos_of_isUpperTriangular {m : ℕ} (A : (Fin m → ℝ) →L[ℝ] Fin m → ℝ)
    (h0 : ∀ i j, j < i → A (Pi.single j 1) i = 0) (hd : ∀ i, 0 < A (Pi.single i 1) i) :
    0 < A.det := by
  change 0 < LinearMap.det (A : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ)
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular
    (M := LinearMap.toMatrix' (A : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ)) fun i j hij => h0 i j hij]
  exact Finset.prod_pos fun i _ => hd i

private theorem det_pos_of_isLowerTriangular {m : ℕ} (A : (Fin m → ℝ) →L[ℝ] Fin m → ℝ)
    (h0 : ∀ i j, i < j → A (Pi.single j 1) i = 0) (hd : ∀ i, 0 < A (Pi.single i 1) i) :
    0 < A.det := by
  change 0 < LinearMap.det (A : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ)
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular
    (LinearMap.toMatrix' (A : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ)) fun i j hij =>
      h0 i j (OrderDual.toDual_lt_toDual.1 hij)]
  exact Finset.prod_pos fun i _ => hd i

/-- The inner factor `w ↦ (c(2w₀ − 1), …, c(2w_{n−1} − 1), μ(w))` of the template piece. -/
private def ballPieceInner (n : ℕ) (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update (fun j => ballCubeSide n * (2 * w j - 1)) (Fin.last n) (ballRadial n w)

/-- The outer factor `p ↦ p_n (p₀, …, p_{n−1}, c)` of the template piece. -/
private def ballPieceOuter (n : ℕ) (p : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  p (Fin.last n) • Function.update p (Fin.last n) (ballCubeSide n)

private theorem ballPieceOuter_comp_inner :
    ballPieceOuter n ∘ ballPieceInner n = ballPieceMap n := by
  funext w
  simp only [Function.comp, ballPieceOuter, ballPieceInner, Function.update_self,
    Function.update_idem, ballPieceMap, ballFacePoint]

private theorem contDiff_ballPieceInner : ContDiff ℝ 2 (ballPieceInner n) := by
  refine contDiff_pi.2 fun j => ?_
  simp only [ballPieceInner, Function.update_apply]
  split_ifs
  · exact contDiff_ballRadial
  · exact contDiff_const.mul ((contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) j)).sub
      contDiff_const)

private theorem contDiff_ballPieceOuter : ContDiff ℝ 2 (ballPieceOuter n) := by
  refine (contDiff_apply ℝ (fun _ => ℝ) (Fin.last n)).smul (contDiff_pi.2 fun j => ?_)
  simp only [Function.update_apply]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply ℝ (fun _ => ℝ) j

private theorem fderiv_ballPieceInner_of_ne (w v : Fin (n + 1) → ℝ) {i : Fin (n + 1)}
    (hi : i ≠ Fin.last n) : fderiv ℝ (ballPieceInner n) w v i = ballCubeSide n * (2 * v i) := by
  rw [fderiv_apply_coord ((contDiff_ballPieceInner.differentiable two_ne_zero) w)]
  have h : (fun y => ballPieceInner n y i) = fun y => ballCubeSide n * (2 * y i - 1) := by
    funext y; simp [ballPieceInner, hi]
  have hd : HasFDerivAt (fun y : Fin (n + 1) → ℝ => ballCubeSide n * (2 * y i - 1))
      (ballCubeSide n • (2 : ℝ) • ContinuousLinearMap.proj i) w :=
    (((hasFDerivAt_apply (𝕜 := ℝ) i w).const_mul 2).sub_const 1).const_mul _
  rw [h, hd.fderiv]
  simp

private theorem fderiv_ballPieceInner_last (w : Fin (n + 1) → ℝ) :
    fderiv ℝ (ballPieceInner n) w (Pi.single (Fin.last n) 1) (Fin.last n) =
      ballFaceGauge n w - 1 := by
  rw [fderiv_apply_coord ((contDiff_ballPieceInner.differentiable two_ne_zero) w)]
  have h : (fun y => ballPieceInner n y (Fin.last n)) = ballRadial n := by
    funext y; simp [ballPieceInner]
  rw [h]
  set e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1 with hedef
  have hline : HasDerivAt (fun s : ℝ => w + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w
  have h1 := ((contDiff_ballRadial (n := n) (k := 2)).differentiable two_ne_zero
    w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hcongr : ∀ s : ℝ, ballRadial n (w + s • e) =
      1 - (w (Fin.last n) + s) + (w (Fin.last n) + s) * ballFaceGauge n w := fun s => by
    have hg : ballFaceGauge n (w + s • e) = ballFaceGauge n w :=
      ballFaceGauge_congr fun j hj => by simp [e, hj]
    simp [ballRadial, hg, e]
  have h2 : HasDerivAt (fun s : ℝ => 1 - (w (Fin.last n) + s) +
      (w (Fin.last n) + s) * ballFaceGauge n w) (ballFaceGauge n w - 1) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add (w (Fin.last n))).const_sub 1).add
      (((hasDerivAt_id (0 : ℝ)).const_add (w (Fin.last n))).mul_const
        (ballFaceGauge n w))).congr_deriv (by ring)
  simp only [Function.comp_def, hcongr] at h1
  exact h1.unique h2

private theorem det_fderiv_ballPieceInner_pos {w : Fin (n + 1) → ℝ} (hw : w ∈ cubeSet (n + 1)) :
    0 < (fderiv ℝ (ballPieceInner n) w).det := by
  have hc := ballCubeSide_pos n
  refine det_pos_of_isLowerTriangular _ (fun i j hij => ?_) (fun i => ?_)
  · have hi : i ≠ Fin.last n := (lt_of_lt_of_le hij (Fin.le_last j)).ne
    simp [fderiv_ballPieceInner_of_ne w _ hi, hij.ne]
  · by_cases hi : i = Fin.last n
    · subst hi
      rw [fderiv_ballPieceInner_last]
      linarith [one_lt_ballFaceGauge (coord_mem_Icc hw)]
    · rw [fderiv_ballPieceInner_of_ne w _ hi, Pi.single_eq_same]
      positivity

private theorem fderiv_ballPieceOuter_apply (p v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    fderiv ℝ (ballPieceOuter n) p v i = if i = Fin.last n then v (Fin.last n) * ballCubeSide n
      else p (Fin.last n) * v i + p i * v (Fin.last n) := by
  rw [fderiv_apply_coord ((contDiff_ballPieceOuter.differentiable two_ne_zero) p)]
  split_ifs with hi
  · subst hi
    have h : (fun q => ballPieceOuter n q (Fin.last n)) =
        fun q => q (Fin.last n) * ballCubeSide n := by
      funext q; simp [ballPieceOuter, mul_comm]
    rw [h, ((hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) p).mul_const (ballCubeSide n)).fderiv]
    simp [mul_comm]
  · have h : (fun q => ballPieceOuter n q i) = fun q => q (Fin.last n) * q i := by
      funext q; simp [ballPieceOuter, hi]
    have hd : HasFDerivAt (fun q : Fin (n + 1) → ℝ => q (Fin.last n) * q i)
        (p (Fin.last n) • ContinuousLinearMap.proj i +
          p i • ContinuousLinearMap.proj (Fin.last n)) p :=
      (hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) p).mul (hasFDerivAt_apply (𝕜 := ℝ) i p)
    rw [h, hd.fderiv]
    simp [mul_comm]

private theorem det_fderiv_ballPieceOuter_pos {p : Fin (n + 1) → ℝ} (hp : 0 < p (Fin.last n)) :
    0 < (fderiv ℝ (ballPieceOuter n) p).det := by
  have hc := ballCubeSide_pos n
  refine det_pos_of_isUpperTriangular _ (fun i j hij => ?_) (fun i => ?_)
  · have hj : j ≠ Fin.last n := (lt_of_lt_of_le hij (Fin.le_last i)).ne
    simp [fderiv_ballPieceOuter_apply, hij.ne', Ne.symm hj]
  · by_cases hi : i = Fin.last n
    · subst hi; simpa [fderiv_ballPieceOuter_apply] using hc
    · simpa [fderiv_ballPieceOuter_apply, hi, Ne.symm hi] using hp

/-- **The Jacobian of the template piece is positive** on `I^{n+1}`: it is
`det D(outer) · det D(inner) = μⁿ c · (2c)ⁿ (g − 1)`, an upper and a lower triangular matrix. -/
theorem det_fderiv_ballPieceMap_pos {w : Fin (n + 1) → ℝ} (hw : w ∈ cubeSet (n + 1)) :
    0 < (fderiv ℝ (ballPieceMap n) w).det := by
  rw [← ballPieceOuter_comp_inner, fderiv_comp w
    ((contDiff_ballPieceOuter.differentiable two_ne_zero) _)
    ((contDiff_ballPieceInner.differentiable two_ne_zero) w)]
  have hp : 0 < ballPieceInner n w (Fin.last n) := by
    simp only [ballPieceInner, Function.update_self]; linarith [one_le_ballRadial hw]
  change 0 < LinearMap.det
    ((fderiv ℝ (ballPieceOuter n) (ballPieceInner n w) : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)
      ∘ₗ (fderiv ℝ (ballPieceInner n) w : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ))
  rw [LinearMap.det_comp]
  exact mul_pos (det_fderiv_ballPieceOuter_pos hp) (det_fderiv_ballPieceInner_pos hw)

/-! ## The pieces over the other faces -/

/-- The sign `σ = 1` for `true`, `−1` for `false`. -/
def ballSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem ballSign_true : ballSign true = 1 := rfl

@[simp] theorem ballSign_false : ballSign false = -1 := rfl

private theorem ballSign_mul_self (b : Bool) : ballSign b * ballSign b = 1 := by
  cases b <;> norm_num

private theorem abs_ballSign (b : Bool) : |ballSign b| = 1 := by
  cases b <;> norm_num

private theorem ballSign_ne_zero (b : Bool) : ballSign b ≠ 0 := by
  cases b <;> norm_num

/-- The sign `σ` as an integer, a coefficient of the boundary chain. -/
def ballIntSign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem ballIntSign_true : ballIntSign true = 1 := rfl

@[simp] theorem ballIntSign_false : ballIntSign false = -1 := rfl

@[simp] theorem cast_ballIntSign (b : Bool) : ((ballIntSign b : ℤ) : ℝ) = ballSign b := by
  cases b <;> simp [ballIntSign, ballSign]

/-- The face coordinate `t = 1` for `true`, `0` for `false`, so that `2t − 1 = σ`. -/
def ballFaceCoord (b : Bool) : ℝ := if b then 1 else 0

private theorem two_mul_ballFaceCoord_sub_one (b : Bool) : 2 * ballFaceCoord b - 1 = ballSign b := by
  cases b <;> norm_num [ballFaceCoord]

/-- **The cyclic insertion map** `R x = (x₀, …, x_{i−1}, σ x_n, x_i, …, x_{n−1})`, an isometry
taking the top face `x_n = c` of the inner cube to the face `x_i = σc`. -/
def ballFaceMap (i : Fin (n + 1)) (b : Bool) : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Fin.insertNth (α := fun _ => ℝ) i (ballSign b * x (Fin.last n))
        fun a => x a.castSucc
      map_add' := fun x y => by
        funext p
        refine Fin.succAboveCases i ?_ (fun a => ?_) p
        · simp only [Fin.insertNth_apply_same, Pi.add_apply]; ring
        · simp only [Fin.insertNth_apply_succAbove, Pi.add_apply]
      map_smul' := fun r x => by
        funext p
        refine Fin.succAboveCases i ?_ (fun a => ?_) p
        · simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply] }

private theorem ballFaceMap_apply (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → ℝ) :
    ballFaceMap i b x =
      Fin.insertNth (α := fun _ => ℝ) i (ballSign b * x (Fin.last n)) fun a => x a.castSucc :=
  rfl

@[simp] theorem ballFaceMap_apply_self (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → ℝ) :
    ballFaceMap i b x i = ballSign b * x (Fin.last n) := by
  rw [ballFaceMap_apply, Fin.insertNth_apply_same]

@[simp] theorem ballFaceMap_apply_succAbove (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → ℝ)
    (a : Fin n) : ballFaceMap i b x (i.succAbove a) = x a.castSucc := by
  rw [ballFaceMap_apply, Fin.insertNth_apply_succAbove]

/-- The inverse `Q x = (x ∘ i.succAbove, σ xᵢ)` of the cyclic insertion map. -/
private def ballFaceMapInv (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun a => x (i.succAbove a)) (ballSign b * x i)

private theorem ballFaceMapInv_ballFaceMap (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → ℝ) :
    ballFaceMapInv i b (ballFaceMap i b x) = x := by
  funext p
  refine Fin.lastCases ?_ (fun a => ?_) p
  · simp [ballFaceMapInv, ← mul_assoc, ballSign_mul_self]
  · simp [ballFaceMapInv]

private theorem ballFaceMap_ballFaceMapInv (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → ℝ) :
    ballFaceMap i b (ballFaceMapInv i b x) = x := by
  funext p
  refine Fin.succAboveCases i ?_ (fun a => ?_) p
  · simp [ballFaceMapInv, ← mul_assoc, ballSign_mul_self]
  · simp [ballFaceMapInv]

private theorem injective_ballFaceMap (i : Fin (n + 1)) (b : Bool) :
    Function.Injective (ballFaceMap i b) :=
  Function.LeftInverse.injective (ballFaceMapInv_ballFaceMap i b)

private theorem euclideanNormSq_ballFaceMapInv (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → ℝ) :
    euclideanNormSq (ballFaceMapInv i b x) = euclideanNormSq x := by
  have h : ballSign b ^ 2 = 1 := by rw [sq, ballSign_mul_self]
  unfold euclideanNormSq ballFaceMapInv
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove (fun k => x k ^ 2) i]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_pow, h, one_mul]
  ring

theorem euclideanNormSq_ballFaceMap (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → ℝ) :
    euclideanNormSq (ballFaceMap i b x) = euclideanNormSq x := by
  rw [← euclideanNormSq_ballFaceMapInv i b (ballFaceMap i b x), ballFaceMapInv_ballFaceMap]

/-- The permutation `e` with `ballFaceMap i true x = x ∘ e`: the product of two cycles. -/
private def ballFacePerm (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (Fin.cycleRange i).trans (Fin.cycleRange (Fin.last n)).symm

private theorem ballFacePerm_self (i : Fin (n + 1)) : ballFacePerm i i = Fin.last n := by
  rw [ballFacePerm, Equiv.trans_apply, Fin.cycleRange_self, Equiv.symm_apply_eq,
    Fin.cycleRange_self]

private theorem ballFacePerm_succAbove (i : Fin (n + 1)) (a : Fin n) :
    ballFacePerm i (i.succAbove a) = a.castSucc := by
  rw [ballFacePerm, Equiv.trans_apply, Fin.cycleRange_succAbove, Equiv.symm_apply_eq,
    show a.castSucc = (Fin.last n).succAbove a by simp, Fin.cycleRange_succAbove]

/-- **The determinant of the cyclic insertion map** is `σ (−1)^{n+i}`: a diagonal matrix with the
rows permuted by the product of the cycles `(0 … i)` and `(0 … n)⁻¹`. -/
theorem det_ballFaceMap (i : Fin (n + 1)) (b : Bool) :
    (ballFaceMap i b).det = ballSign b * (-1) ^ (n + (i : ℕ)) := by
  have hM : LinearMap.toMatrix' (ballFaceMap i b : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) =
      (Matrix.diagonal (Function.update 1 (Fin.last n) (ballSign b))).submatrix
        (ballFacePerm i) id := by
    ext p q
    rw [LinearMap.toMatrix'_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
    refine Fin.succAboveCases i ?_ (fun a => ?_) p
    · rw [ContinuousLinearMap.coe_coe, ballFaceMap_apply_self, ballFacePerm_self]
      by_cases hq : q = Fin.last n
      · subst hq; simp
      · simp [Ne.symm hq]
    · rw [ContinuousLinearMap.coe_coe, ballFaceMap_apply_succAbove, ballFacePerm_succAbove]
      by_cases hq : q = a.castSucc
      · subst hq; simp [(Fin.castSucc_lt_last a).ne]
      · simp [Ne.symm hq]
  change LinearMap.det (ballFaceMap i b : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) = _
  rw [← LinearMap.det_toMatrix', hM, Matrix.det_permute, Matrix.det_diagonal,
    Fin.prod_univ_castSucc]
  simp [ballFacePerm, Equiv.Perm.sign_trans, Fin.sign_cycleRange, (Fin.castSucc_lt_last _).ne,
    pow_add]
  ring

/-- The part of the closed ball over the face `x_i = σc` of the inner cube. -/
private def ballFaceSet (i : Fin (n + 1)) (b : Bool) : Set (Fin (n + 1) → ℝ) :=
  {x | ballCubeSide n ≤ ballSign b * x i ∧ (∀ k, |x k| ≤ ballSign b * x i) ∧
    euclideanNormSq x ≤ 1}

private theorem ballFaceMapInv_mem_ballConeSet_iff {i : Fin (n + 1)} {b : Bool} {x : Fin (n + 1) → ℝ} :
    ballFaceMapInv i b x ∈ ballConeSet n ↔ x ∈ ballFaceSet i b := by
  have hl : ballFaceMapInv i b x (Fin.last n) = ballSign b * x i := by simp [ballFaceMapInv]
  have habs : |ballSign b * x i| = |x i| := by rw [abs_mul, abs_ballSign, one_mul]
  simp only [ballConeSet, ballFaceSet, mem_ofPred_eq, euclideanNormSq_ballFaceMapInv, hl]
  refine and_congr Iff.rfl (and_congr ⟨fun h k => ?_, fun h k => ?_⟩ Iff.rfl)
  · refine Fin.succAboveCases i ?_ (fun a => ?_) k
    · have := h (Fin.last n); rwa [hl, habs] at this
    · simpa [ballFaceMapInv] using h a.castSucc
  · refine Fin.lastCases ?_ (fun a => ?_) k
    · rw [hl, habs]; exact h i
    · simpa [ballFaceMapInv] using h (i.succAbove a)

/-- **The pieces of the ball**: the inner cube `[−c, c]^{n+1}` (`none`) and the template piece
moved to the face `x_i = σc` (`some (i, b)`). -/
def ballPiece (n : ℕ) : Option (Fin (n + 1) × Bool) → SingularCube (Fin (n + 1) → ℝ) (n + 1)
  | none => boxCube (fun _ => -ballCubeSide n) (fun _ => ballCubeSide n)
  | some (i, b) => ⟨ballFaceMap i b ∘ ballPieceMap n,
      (ballFaceMap i b).contDiff.comp contDiff_ballPieceMap⟩

/-- The sign of the Jacobian of each piece: `1` for the inner cube, `σ (−1)^{n+i}` for the piece
over the face `x_i = σc` (`det_ballFaceMap`). -/
def ballPieceSign (n : ℕ) : Option (Fin (n + 1) × Bool) → ℤ
  | none => 1
  | some (i, b) => ballIntSign b * (-1) ^ (n + (i : ℕ))

private theorem ballPieceSign_eq_one_or (a : Option (Fin (n + 1) × Bool)) :
    ballPieceSign n a = 1 ∨ ballPieceSign n a = -1 := by
  rcases a with _ | ⟨i, b⟩
  · exact Or.inl rfl
  · rcases neg_one_pow_eq_or ℤ (n + (i : ℕ)) with h | h <;> cases b <;>
      simp [ballPieceSign, ballIntSign, h]

private theorem neg_ballCubeSide_lt (k : Fin (n + 1)) :
    (fun _ => -ballCubeSide n) k < (fun _ : Fin (n + 1) => ballCubeSide n) k := by
  have := ballCubeSide_pos n
  show -ballCubeSide n < ballCubeSide n
  linarith

theorem injOn_ballPiece : ∀ a, InjOn (ballPiece n a).1 (cubeSet (n + 1))
  | none => (injective_boxCube neg_ballCubeSide_lt).injOn
  | some (i, b) => (injective_ballFaceMap i b).comp_injOn injOn_ballPieceMap

theorem det_ballPiece : ∀ a, (ballPieceSign n a = 1 ∧
      ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (ballPiece n a).1 u).det) ∨
    (ballPieceSign n a = -1 ∧ ∀ u ∈ cubeSet (n + 1), (fderiv ℝ (ballPiece n a).1 u).det < 0)
  | none => Or.inl ⟨rfl, fun u _ => det_fderiv_boxCube_pos neg_ballCubeSide_lt u⟩
  | some (i, b) => by
    have hd : ∀ u, (fderiv ℝ (ballPiece n (some (i, b))).1 u).det =
        (ballPieceSign n (some (i, b)) : ℝ) * (fderiv ℝ (ballPieceMap n) u).det := fun u => by
      have h : fderiv ℝ (ballPiece n (some (i, b))).1 u =
          (ballFaceMap i b).comp (fderiv ℝ (ballPieceMap n) u) :=
        ((ballFaceMap i b).hasFDerivAt.comp u
          ((contDiff_ballPieceMap (k := 2)).differentiable two_ne_zero u).hasFDerivAt).fderiv
      rw [h]
      change LinearMap.det ((ballFaceMap i b : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) ∘ₗ
        (fderiv ℝ (ballPieceMap n) u : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)) = _
      rw [LinearMap.det_comp]
      change (ballFaceMap i b).det * _ = _
      rw [det_ballFaceMap]
      simp [ballPieceSign]
    rcases ballPieceSign_eq_one_or (some (i, b)) with h | h
    · refine Or.inl ⟨h, fun u hu => ?_⟩
      rw [hd, h, Int.cast_one, one_mul]; exact det_fderiv_ballPieceMap_pos hu
    · refine Or.inr ⟨h, fun u hu => ?_⟩
      rw [hd, h, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_zero]
      exact det_fderiv_ballPieceMap_pos hu

private theorem image_ballPiece_none : (ballPiece n none).1 '' cubeSet (n + 1) =
    Icc (fun _ => -ballCubeSide n) (fun _ => ballCubeSide n) :=
  image_boxCube neg_ballCubeSide_lt

private theorem image_ballPiece_some_subset (i : Fin (n + 1)) (b : Bool) :
    (ballPiece n (some (i, b))).1 '' cubeSet (n + 1) ⊆ ballFaceSet i b := by
  rintro _ ⟨w, hw, rfl⟩
  rw [← ballFaceMapInv_mem_ballConeSet_iff]
  show ballFaceMapInv i b (ballFaceMap i b (ballPieceMap n w)) ∈ _
  rw [ballFaceMapInv_ballFaceMap]
  exact ballPieceMap_mem_ballConeSet hw

private theorem ballFaceSet_subset_image (i : Fin (n + 1)) (b : Bool) :
    ballFaceSet i b ⊆ (ballPiece n (some (i, b))).1 '' cubeSet (n + 1) := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := exists_ballPieceMap_eq (ballFaceMapInv_mem_ballConeSet_iff.2 hx)
  refine ⟨w, hw, ?_⟩
  show ballFaceMap i b (ballPieceMap n w) = x
  rw [hwx, ballFaceMap_ballFaceMapInv]

/-- **The pieces cover the closed ball** `{|x|² ≤ 1}`. -/
theorem iUnion_image_ballPiece :
    ⋃ a, (ballPiece n a).1 '' cubeSet (n + 1) = {x | euclideanNormSq x ≤ 1} := by
  rw [iUnion_option, image_ballPiece_none]
  apply Subset.antisymm
  · refine union_subset (fun x hx => ?_) (iUnion_subset fun ib =>
      (image_ballPiece_some_subset ib.1 ib.2).trans fun x hx => hx.2.2)
    exact (euclideanNormSq_lt_one_of_abs_le fun k => abs_le.2 ⟨hx.1 k, hx.2 k⟩).le
  · intro x hx
    by_cases h : ∀ k, |x k| ≤ ballCubeSide n
    · exact Or.inl ⟨fun k => (abs_le.1 (h k)).1, fun k => (abs_le.1 (h k)).2⟩
    · push Not at h
      obtain ⟨k₀, hk₀⟩ := h
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_max_image Finset.univ (fun k => |x k|) Finset.univ_nonempty
      have hσ : ballSign (decide (0 ≤ x i)) * x i = |x i| := by
        by_cases h0 : 0 ≤ x i
        · simp [h0, abs_of_nonneg h0]
        · simp [h0, abs_of_neg (not_le.1 h0)]
      refine Or.inr (mem_iUnion.2 ⟨(i, decide (0 ≤ x i)),
        ballFaceSet_subset_image _ _ ⟨?_, fun k => ?_, hx⟩⟩)
      · rw [hσ]; exact hk₀.le.trans (hi k₀ (Finset.mem_univ _))
      · rw [hσ]; exact hi k (Finset.mem_univ _)

/-- A hyperplane `{ℓ = a}`, `ℓ ≠ 0`, is a null set. -/
private theorem volume_setOf_linearMap_eq {m : ℕ} (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (a : ℝ) : volume {x | ℓ x = a} = 0 := by
  by_cases h : ∃ x₀, ℓ x₀ = a
  · obtain ⟨x₀, rfl⟩ := h
    have hs : {x | ℓ x = ℓ x₀} =
        (fun x => x + -x₀) ⁻¹' (LinearMap.ker ℓ : Set (Fin m → ℝ)) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        ← sub_eq_add_neg, map_sub, sub_eq_zero]
    rw [hs, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume _ fun htop => hℓ (LinearMap.ker_eq_top.1 htop)
  · push Not at h
    simp [h]

/-- **The pieces meet in null sets**: the inner cube meets a face piece in the hyperplane
`x_i = σc`, two face pieces over distinct faces meet in `σ x_i = σ' x_j` or not at all. -/
theorem aedisjoint_ballPiece : Pairwise fun a a' : Option (Fin (n + 1) × Bool) =>
    AEDisjoint volume ((ballPiece n a).1 '' cubeSet (n + 1))
      ((ballPiece n a').1 '' cubeSet (n + 1)) := by
  have hc := ballCubeSide_pos n
  have hIcc : ∀ i b, AEDisjoint volume (Icc (fun _ => -ballCubeSide n) (fun _ => ballCubeSide n))
      (ballFaceSet i b) := fun i b => by
    refine measure_mono_null (fun x hx => ?_) (volume_setOf_linearMap_eq (LinearMap.proj i)
      (fun h => by simpa using LinearMap.congr_fun h (Pi.single i 1))
      (ballSign b * ballCubeSide n))
    obtain ⟨⟨h1, h2⟩, h3, -, -⟩ := hx
    have h1 : -ballCubeSide n ≤ x i := h1 i
    have h2 : x i ≤ ballCubeSide n := h2 i
    show x i = ballSign b * ballCubeSide n
    cases b
    · simp only [ballSign_false] at h3 ⊢; linarith
    · simp only [ballSign_true] at h3 ⊢; linarith
  have hface : ∀ (i : Fin (n + 1)) (b : Bool) (j : Fin (n + 1)) (b' : Bool), (i, b) ≠ (j, b') →
      AEDisjoint volume (ballFaceSet i b) (ballFaceSet j b') := by
    intro i b j b' hne
    by_cases hij : i = j
    · subst hij
      have hbb : b ≠ b' := fun h => hne (by rw [h])
      have hσ : ballSign b' = -ballSign b := by cases b <;> cases b' <;> simp_all
      refine measure_mono_null (fun x hx => ?_) measure_empty
      obtain ⟨⟨h1, -, -⟩, h2, -, -⟩ := hx
      rw [hσ] at h2
      have : ballSign b * x i + -ballSign b * x i = 0 := by ring
      exfalso
      linarith
    · refine measure_mono_null (fun x hx => ?_) (volume_setOf_linearMap_eq
        (ballSign b • LinearMap.proj i - ballSign b' • LinearMap.proj j) (fun h => ?_) 0)
      · obtain ⟨⟨-, hi, -⟩, -, hj, -⟩ := hx
        have h1 := hi j
        have h2 := hj i
        have h3 : ballSign b' * x j ≤ |x j| :=
          (le_abs_self _).trans (le_of_eq (by rw [abs_mul, abs_ballSign, one_mul]))
        have h4 : ballSign b * x i ≤ |x i| :=
          (le_abs_self _).trans (le_of_eq (by rw [abs_mul, abs_ballSign, one_mul]))
        show (ballSign b • LinearMap.proj i - ballSign b' • LinearMap.proj j :
          (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) x = 0
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        linarith
      · have := LinearMap.congr_fun h (Pi.single i 1)
        simp [Ne.symm hij, ballSign_ne_zero] at this
  rintro (_ | ⟨i, b⟩) (_ | ⟨j, b'⟩) hne
  · exact absurd rfl hne
  · exact (hIcc j b').mono image_ballPiece_none.subset (image_ballPiece_some_subset j b')
  · exact ((hIcc i b).mono image_ballPiece_none.subset (image_ballPiece_some_subset i b)).symm
  · exact (hface i b j b' fun h => hne (congrArg some h)).mono (image_ballPiece_some_subset i b)
      (image_ballPiece_some_subset j b')


/-! ## The faces of the pieces and the outer boundary chain -/

/-- The piece over the face `x_i = σc` is `w ↦ μ(w) R(y(w))`. -/
private theorem ballPiece_some_apply (i : Fin (n + 1)) (b : Bool) (w : Fin (n + 1) → ℝ) :
    (ballPiece n (some (i, b))).1 w = ballRadial n w • ballFaceMap i b (ballFacePoint n w) := by
  show ballFaceMap i b (ballRadial n w • ballFacePoint n w) = _
  rw [map_smul]

/-- `R(y(w)) = (c(2w₀ − 1), …, σc, …, c(2w_{n−1} − 1))`, `σc` in the place `i`. -/
private theorem ballFaceMap_ballFacePoint (i : Fin (n + 1)) (b : Bool) (w : Fin (n + 1) → ℝ) :
    ballFaceMap i b (ballFacePoint n w) = Fin.insertNth (α := fun _ => ℝ) i
      (ballSign b * ballCubeSide n) fun a => ballCubeSide n * (2 * w a.castSucc - 1) := by
  rw [ballFaceMap_apply, ballFacePoint_last]
  congr 1
  funext a
  exact ballFacePoint_of_ne w (Fin.castSucc_lt_last a).ne

/-- Two insertions commute: inserting `β` in the place `j` and then `α` in the place `i` is
inserting `α` in the place `j.predAbove i` and then `β` in the place `i.succAbove j`. -/
private theorem insertNth_insertNth {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1)) (α β : ℝ)
    (z : Fin m → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i α (Fin.insertNth (α := fun _ => ℝ) j β z) =
      Fin.insertNth (α := fun _ => ℝ) (i.succAbove j) β
        (Fin.insertNth (α := fun _ => ℝ) (j.predAbove i) α z) := by
  funext p
  refine Fin.succAboveCases i ?_ (fun a => ?_) p
  · have h1 : Fin.insertNth (α := fun _ => ℝ) (i.succAbove j) β
        (Fin.insertNth (α := fun _ => ℝ) (j.predAbove i) α z)
        ((i.succAbove j).succAbove (j.predAbove i)) = α := by
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    rw [Fin.succAbove_succAbove_predAbove] at h1
    rw [h1, Fin.insertNth_apply_same]
  · refine Fin.succAboveCases j ?_ (fun q => ?_) a
    · simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        ← Fin.succAbove_succAbove_succAbove_predAbove i j q]
      simp only [Fin.insertNth_apply_succAbove]

private theorem insertNth_castSucc_apply_castSucc {m : ℕ} (j : Fin (m + 1)) (t : ℝ)
    (v : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    Fin.insertNth (α := fun _ => ℝ) j.castSucc t v a.castSucc =
      Fin.insertNth (α := fun _ => ℝ) j t (fun q => v q.castSucc) a := by
  refine Fin.succAboveCases j ?_ (fun q => ?_) a
  · simp only [Fin.insertNth_apply_same]
  · rw [← Fin.castSucc_succAbove_castSucc]
    simp only [Fin.insertNth_apply_succAbove]

private theorem insertNth_castSucc_apply_last {m : ℕ} (j : Fin (m + 1)) (t : ℝ)
    (v : Fin (m + 1) → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) j.castSucc t v (Fin.last (m + 1)) = v (Fin.last m) := by
  rw [← Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j).ne, Fin.insertNth_apply_succAbove]

/-- **The bottom face of a piece is a face of the inner cube**: the face `x_k = σc` of the inner
cube is the face `w_n = 0` of the piece over it, as maps. -/
theorem ballPiece_none_face (k : Fin (n + 1)) (t : Bool) :
    (ballPiece n none).face k (ballFaceCoord t) =
      (ballPiece n (some (k, t))).face (Fin.last n) (ballFaceCoord false) := by
  apply Subtype.ext
  funext v
  have hr : ballRadial n (cubeFace n (Fin.last n) (ballFaceCoord false) v) = 1 := by
    simp [ballRadial, cubeFace, ballFaceCoord]
  show (ballPiece n none).1 (cubeFace n k (ballFaceCoord t) v) =
    (ballPiece n (some (k, t))).1 (cubeFace n (Fin.last n) (ballFaceCoord false) v)
  rw [ballPiece_some_apply, hr, one_smul, ballFaceMap_ballFacePoint]
  funext p
  simp only [ballPiece, boxCube, Pi.add_apply, boxCubeLinear_apply, cubeFace]
  refine Fin.succAboveCases k ?_ (fun a => ?_) p
  · simp only [Fin.insertNth_apply_same]
    rw [← two_mul_ballFaceCoord_sub_one]; ring
  · simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_last', Fin.snoc_castSucc]
    ring

/-- **Two lateral faces of the pieces are equal**: the face `w_j = t` of the piece over
`x_k = σc` is the face `w_{j'} = t'` of the piece over `x_K = (2t − 1)c`, `K = k.succAbove j`,
`j' = j.predAbove k`, `2t' − 1 = σ`, both being `v ↦ μ (…, σc, …, (2t − 1)c, …)`. -/
theorem ballPiece_face_castSucc (k : Fin (n + 1)) (b : Bool) (j : Fin n) (t : Bool) :
    (ballPiece n (some (k, b))).face j.castSucc (ballFaceCoord t) =
      (ballPiece n (some (k.succAbove j, t))).face (j.predAbove k).castSucc (ballFaceCoord b) := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    apply Subtype.ext
    funext v
    show (ballPiece (m + 1) (some (k, b))).1 (cubeFace (m + 1) j.castSucc (ballFaceCoord t) v) =
      (ballPiece (m + 1) (some (k.succAbove j, t))).1
        (cubeFace (m + 1) (j.predAbove k).castSucc (ballFaceCoord b) v)
    set w := cubeFace (m + 1) j.castSucc (ballFaceCoord t) v with hw
    set w' := cubeFace (m + 1) (j.predAbove k).castSucc (ballFaceCoord b) v with hw'
    have hcomp : ∀ (l : Fin (m + 1)) (s : Bool),
        (fun a : Fin (m + 1) => ballCubeSide (m + 1) *
          (2 * cubeFace (m + 1) l.castSucc (ballFaceCoord s) v a.castSucc - 1)) =
        Fin.insertNth (α := fun _ => ℝ) l (ballSign s * ballCubeSide (m + 1))
          (fun q => ballCubeSide (m + 1) * (2 * v q.castSucc - 1)) := fun l s => by
      funext a
      simp only [cubeFace, insertNth_castSucc_apply_castSucc]
      refine Fin.succAboveCases l ?_ (fun q => ?_) a
      · simp only [Fin.insertNth_apply_same]
        rw [← two_mul_ballFaceCoord_sub_one]; ring
      · simp only [Fin.insertNth_apply_succAbove]
    have hY : ballFaceMap k b (ballFacePoint (m + 1) w) =
        ballFaceMap (k.succAbove j) t (ballFacePoint (m + 1) w') := by
      rw [ballFaceMap_ballFacePoint, ballFaceMap_ballFacePoint, hw, hw', hcomp, hcomp,
        insertNth_insertNth]
    have hlast : w (Fin.last (m + 1)) = w' (Fin.last (m + 1)) := by
      simp only [hw, hw', cubeFace, insertNth_castSucc_apply_last]
    have hg : ballFaceGauge (m + 1) w = ballFaceGauge (m + 1) w' := by
      simp only [ballFaceGauge]
      rw [← euclideanNormSq_ballFaceMap k b, hY, euclideanNormSq_ballFaceMap]
    rw [ballPiece_some_apply, ballPiece_some_apply, hY]
    simp only [ballRadial, hg, hlast]

/-- **The outer faces lie on the unit sphere**: the face `w_n = 1` of every piece. -/
theorem euclideanNormSq_ballPiece_face_last (k : Fin (n + 1)) (b : Bool) (v : Fin n → ℝ) :
    euclideanNormSq (((ballPiece n (some (k, b))).face (Fin.last n) 1).1 v) = 1 := by
  show euclideanNormSq ((ballPiece n (some (k, b))).1 (cubeFace n (Fin.last n) 1 v)) = 1
  have hr : ballRadial n (cubeFace n (Fin.last n) 1 v) =
      ballFaceGauge n (cubeFace n (Fin.last n) 1 v) := by
    simp [ballRadial, cubeFace]
  rw [ballPiece_some_apply, euclideanNormSq_smul, euclideanNormSq_ballFaceMap, hr,
    ballFaceGauge_sq_mul]

/-- **The outer boundary chain of the ball**: the `2(n + 1)` faces `w_n = 1` of the pieces, on
the unit sphere, the face of the piece over `x_k = σc` with the coefficient `σ (−1)^k`. -/
def ballOuterChain (n : ℕ) : CubeChain (Fin (n + 1) → ℝ) n :=
  ∑ a : Fin (n + 1) × Bool, Finsupp.single ((ballPiece n (some a)).face (Fin.last n) 1)
    (ballIntSign a.2 * (-1) ^ (a.1 : ℕ))

/-- The faces of `ballOuterChain` lie on the unit sphere `{|x|² = 1}`. -/
theorem euclideanNormSq_of_mem_support_ballOuterChain {τ : SingularCube (Fin (n + 1) → ℝ) n}
    (hτ : τ ∈ (ballOuterChain n).support) {v : Fin n → ℝ} : euclideanNormSq (τ.1 v) = 1 := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset ha)
  exact euclideanNormSq_ballPiece_face_last a.1 a.2 v

/-- The terms of `∂(∑ₐ oₐ φₐ)`: the face `(i, t)` of the piece `a` with the coefficient
`oₐ (−1)ⁱ (±1)`. -/
private def ballTerm (n : ℕ) (x : Option (Fin (n + 1) × Bool) × Fin (n + 1) × Bool) :
    CubeChain (Fin (n + 1) → ℝ) n :=
  Finsupp.single ((ballPiece n x.1).face x.2.1 (ballFaceCoord x.2.2))
    (ballPieceSign n x.1 * (-1) ^ (x.2.1 : ℕ) * ballIntSign x.2.2)

private theorem cubeChainBoundary_ballPiece_eq_sum :
    cubeChainBoundary (∑ a, Finsupp.single (ballPiece n a) (ballPieceSign n a)) =
      ∑ x, ballTerm n x := by
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, cubeChainBoundary, Finsupp.linearCombination_single,
    singularCubeBoundary, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, smul_sub, Finsupp.smul_single, Finsupp.smul_single]
  simp only [ballTerm, ballFaceCoord, ballIntSign, ↓reduceIte, Bool.false_eq_true,
    smul_eq_mul, mul_one, mul_neg, Finsupp.single_neg, sub_eq_add_neg]

private theorem neg_one_pow_add_neg_one_pow {a b : ℕ} (h : a + 1 = b ∨ b + 1 = a) :
    (-1 : ℤ) ^ a + (-1) ^ b = 0 := by
  rcases h with rfl | rfl <;> ring

private theorem val_succAbove_add_val_predAbove (k : Fin (n + 1)) (j : Fin n) :
    ((k : ℕ) + j) + 1 = (k.succAbove j : ℕ) + (j.predAbove k : ℕ) ∨
      ((k.succAbove j : ℕ) + (j.predAbove k : ℕ)) + 1 = (k : ℕ) + j := by
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
    Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem ballTerm_none_add (k : Fin (n + 1)) (t : Bool) :
    ballTerm n (none, k, t) + ballTerm n (some (k, t), Fin.last n, false) = 0 := by
  rw [ballTerm, ballTerm]
  simp only
  rw [ballPiece_none_face, ← Finsupp.single_add]
  have h2 : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h : ballPieceSign n none * (-1) ^ (k : ℕ) * ballIntSign t +
      ballPieceSign n (some (k, t)) * (-1) ^ ((Fin.last n : Fin (n + 1)) : ℕ) *
        ballIntSign false = 0 := by
    simp only [ballPieceSign, Fin.val_last, ballIntSign, Bool.false_eq_true, ↓reduceIte, pow_add]
    linear_combination (-(if t = true then (1 : ℤ) else -1) * (-1) ^ (k : ℕ)) * h2
  rw [h, Finsupp.single_zero]

/-- The outer terms: the faces `w_n = 1`. -/
private def IsBallOuter (x : Option (Fin (n + 1) × Bool) × Fin (n + 1) × Bool) : Prop :=
  x.1.isSome ∧ x.2.1 = Fin.last n ∧ x.2.2 = true

/-- The involution of the interior terms pairing equal faces. -/
private def ballPartner (n : ℕ) :
    Option (Fin (n + 1) × Bool) × Fin (n + 1) × Bool →
      Option (Fin (n + 1) × Bool) × Fin (n + 1) × Bool
  | (none, k, t) => (some (k, t), Fin.last n, false)
  | (some (k, b), i, t) => Fin.lastCases (motive := fun _ => Option (Fin (n + 1) × Bool) ×
      Fin (n + 1) × Bool) (if t then (some (k, b), Fin.last n, true) else (none, k, b))
      (fun j => (some (k.succAbove j, t), (j.predAbove k).castSucc, b)) i

private theorem ballTerm_add_ballPartner (x : Option (Fin (n + 1) × Bool) × Fin (n + 1) × Bool)
    (hx : ¬ IsBallOuter x) :
    ballTerm n x + ballTerm n (ballPartner n x) = 0 ∧ ballPartner n x ≠ x ∧
      ¬ IsBallOuter (ballPartner n x) ∧ ballPartner n (ballPartner n x) = x := by
  rcases x with ⟨_ | ⟨k, b⟩, i, t⟩
  · refine ⟨ballTerm_none_add i t, by simp [ballPartner], by simp [ballPartner, IsBallOuter], ?_⟩
    simp [ballPartner]
  · induction i using Fin.lastCases with
    | last =>
      have ht : t = false := by simpa [IsBallOuter] using hx
      subst ht
      refine ⟨?_, by simp [ballPartner], by simp [ballPartner, IsBallOuter], by simp [ballPartner]⟩
      simp only [ballPartner, Fin.lastCases_last, Bool.false_eq_true, ↓reduceIte]
      exact (add_comm _ _).trans (ballTerm_none_add k b)
    | cast j =>
      simp only [ballPartner, Fin.lastCases_castSucc]
      refine ⟨?_, ?_, by simp [IsBallOuter, (Fin.castSucc_lt_last _).ne], ?_⟩
      · rw [ballTerm, ballTerm]
        simp only
        rw [ballPiece_face_castSucc, ← Finsupp.single_add]
        have h := neg_one_pow_add_neg_one_pow (val_succAbove_add_val_predAbove k j)
        have h' : ballPieceSign n (some (k, b)) * (-1) ^ (j.castSucc : ℕ) * ballIntSign t +
            ballPieceSign n (some (k.succAbove j, t)) * (-1) ^ ((j.predAbove k).castSucc : ℕ) *
              ballIntSign b = 0 := by
          simp only [ballPieceSign, Fin.val_castSucc, pow_add] at h ⊢
          linear_combination (ballIntSign b * ballIntSign t * (-1) ^ n) * h
        rw [h', Finsupp.single_zero]
      · intro h
        exact Fin.succAbove_ne k j (by simpa using congrArg (fun y => y.1) h)
      · simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

/-- **The interior faces of the ball's boundary chain cancel**: `∂(∑ₐ oₐ φₐ)` is the outer chain
exactly, every interior face of a piece being, as a map, a face of exactly one other piece with the
opposite coefficient (`ballPiece_none_face`, `ballPiece_face_castSucc`). -/
theorem cubeChainBoundary_ballPiece :
    cubeChainBoundary (∑ a, Finsupp.single (ballPiece n a) (ballPieceSign n a)) =
      ballOuterChain n := by
  classical
  rw [cubeChainBoundary_ballPiece_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ IsBallOuter]
  have hout : Finset.univ.filter IsBallOuter =
      Finset.univ.image fun a : Fin (n + 1) × Bool => ((some a, Fin.last n, true) :
        Option (Fin (n + 1) × Bool) × Fin (n + 1) × Bool) := by
    ext ⟨_ | a, i, t⟩
    · simp [IsBallOuter]
    · simp only [IsBallOuter, Option.isSome_some, true_and, Finset.mem_filter, Finset.mem_univ,
        Finset.mem_image, Prod.mk.injEq, Option.some.injEq, exists_eq_left]
      exact and_congr eq_comm eq_comm
  have hin : ∑ x ∈ Finset.univ.filter (fun x => ¬ IsBallOuter x), ballTerm n x = 0 := by
    refine Finset.sum_involution (fun x _ => ballPartner n x) (fun x hx => ?_)
      (fun x hx _ => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · exact (ballTerm_add_ballPartner x (Finset.mem_filter.1 hx).2).1
    · exact (ballTerm_add_ballPartner x (Finset.mem_filter.1 hx).2).2.1
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (ballTerm_add_ballPartner x (Finset.mem_filter.1 hx).2).2.2.1⟩
    · exact (ballTerm_add_ballPartner x (Finset.mem_filter.1 hx).2).2.2.2
  rw [hin, add_zero, hout, Finset.sum_image fun a _ b _ h => by simpa using h, ballOuterChain]
  refine Finset.sum_congr rfl fun ⟨i, b⟩ _ => ?_
  have h2 : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simp only [ballTerm, ballFaceCoord, ↓reduceIte, Fin.val_last, ballPieceSign, ballIntSign_true]
  congr 1
  rw [pow_add]
  linear_combination (ballIntSign b * (-1) ^ (i : ℕ)) * h2

/-! ## The ball -/

/-- The closed unit ball `{|x|² ≤ 1}` read through `euclideanSpaceEquiv`. -/
private theorem setOf_euclideanNormSq_le_one :
    {x : EuclideanPoint (n + 1) | euclideanNormSq x ≤ 1} =
      (euclideanSpaceEquiv (n + 1)).symm ⁻¹' Metric.closedBall 0 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_closedBall_zero_iff,
    ← norm_sq_euclideanSpaceEquiv_symm]
  exact sq_le_one_iff₀ (norm_nonneg _)

/-- The interior of `unitBallDomain` is the open ball read through `euclideanSpaceEquiv`. -/
private theorem domainInner_unitBallDomain_eq_preimage :
    domainInner (unitBallDomain (n + 1)) =
      (euclideanSpaceEquiv (n + 1)).symm ⁻¹' Metric.ball 0 1 := by
  ext x
  change ‖(euclideanSpaceEquiv (n + 1)).symm x‖ ^ 2 - 1 < 0 ↔ _
  rw [sub_neg, mem_preimage, mem_ball_zero_iff]
  exact sq_lt_one_iff₀ (norm_nonneg _)

/-- The closed unit ball is a.e. the open one. -/
private theorem setOf_euclideanNormSq_le_one_ae_eq :
    {x : EuclideanPoint (n + 1) | euclideanNormSq x ≤ 1} =ᵐ[volume]
      (euclideanSpaceEquiv (n + 1)).symm ⁻¹' Metric.ball 0 1 := by
  rw [setOf_euclideanNormSq_le_one]
  refine measurePreserving_euclideanSpaceEquiv_symm.quasiMeasurePreserving.preimage_ae_eq ?_
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume 0 1
  · rw [sdiff_eq_empty.2 Metric.ball_subset_closedBall, measure_empty]


namespace PiecewiseSmoothDomain

/-- The ball as `ofSigned` of the `2n + 3` pieces, with the boundary `∂(∑ₖ oₖ φₖ)`; `ball` is it
with the boundary `ballOuterChain`, equal to it. -/
def ballSigned (n : ℕ) : PiecewiseSmoothDomain n :=
  ofSigned (fun k => ballPiece n ((Fintype.equivFin _).symm k))
    (fun k => ballPieceSign n ((Fintype.equivFin _).symm k)) (fun _ => injOn_ballPiece _)
    (fun _ => det_ballPiece _)
    (fun _ _ hkl => aedisjoint_ballPiece ((Fintype.equivFin _).symm.injective.ne hkl))

private theorem carrier_ballSigned : (ballSigned n).carrier = {x | euclideanNormSq x ≤ 1} :=
  (carrier_ofSigned _ _ _ _ _).trans <| ((Fintype.equivFin _).symm.surjective.iUnion_comp
    (fun a => (ballPiece n a).1 '' cubeSet (n + 1))).trans iUnion_image_ballPiece

private theorem boundary_ballSigned : (ballSigned n).boundary = ballOuterChain n := by
  rw [← cubeChainBoundary_ballPiece]
  exact congrArg cubeChainBoundary (Equiv.sum_comp (Fintype.equivFin _).symm
    fun a => Finsupp.single (ballPiece n a) (ballPieceSign n a))

/-- **The closed unit ball of `ℝ^{n+1}` as a piecewise-smooth domain**: the inner cube and the
`2(n + 1)` pieces `ballFaceMap i b ∘ ballPieceMap` between its faces and the sphere, each with the
sign of its Jacobian (`ofSigned`), and with the outer boundary chain `ballOuterChain`, the faces on
the sphere, which is `∂(∑ₖ oₖ φₖ)` exactly (`cubeChainBoundary_ballPiece`). -/
def ball (n : ℕ) : PiecewiseSmoothDomain n :=
  (ballSigned n).withBoundary (ballOuterChain n)
    (by rw [boundary_ballSigned, sub_self]; exact zero_mem _)
    fun τ hτ => by
      rintro _ ⟨v, -, rfl⟩
      rw [carrier_ballSigned]
      exact (euclideanNormSq_of_mem_support_ballOuterChain hτ).le

/-- The carrier of `ball n` is the closed Euclidean unit ball. -/
theorem carrier_ball : (ball n).carrier = {x | euclideanNormSq x ≤ 1} :=
  carrier_ballSigned

/-- The outer boundary chain of `ball n` is `ballOuterChain n`, the `2(n + 1)` faces on the
sphere. -/
theorem boundary_ball : (ball n).boundary = ballOuterChain n := rfl

/-- The open ball `{|x|² < 1}` lies in the interior of the carrier of `ball n`. -/
theorem setOf_euclideanNormSq_lt_one_subset_interior :
    {x : Fin (n + 1) → ℝ | euclideanNormSq x < 1} ⊆ interior (ball n).carrier :=
  interior_maximal (by rw [carrier_ball]; exact fun x (hx : euclideanNormSq x < 1) => hx.le)
    (isOpen_lt continuous_euclideanNormSq continuous_const)

/-- **No point of the open ball lies on a face of the outer boundary of `ball n`**, the faces lying
on the sphere. -/
theorem notMem_image_of_mem_support_boundary_ball {x : Fin (n + 1) → ℝ}
    (hx : euclideanNormSq x < 1) {τ : SingularCube (Fin (n + 1) → ℝ) n}
    (hτ : τ ∈ (ball n).boundary.support) : x ∉ τ.1 '' cubeSet n := by
  rintro ⟨v, -, rfl⟩
  rw [euclideanNormSq_of_mem_support_ballOuterChain hτ] at hx
  exact lt_irrefl _ hx

/-- The carrier of `ball n` is a.e. the interior of `unitBallDomain`, as
`cubeChainIntegral_fluxForm_eq_surfaceMeasure` needs. -/
theorem carrier_ball_ae_eq :
    (ball n).carrier =ᵐ[volume] domainInner (unitBallDomain (n + 1)) := by
  rw [carrier_ball, domainInner_unitBallDomain_eq_preimage]
  exact setOf_euclideanNormSq_le_one_ae_eq

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The flux through the boundary of the piecewise-smooth ball is the sphere flux** of
`ClassicalAnalysis/Sphere/BallDivergence.lean`: `∫_{∂B} ι_V dx = ∫_{S^n} V(ω)·ω dσ(ω)`, both being
`∫_B div V`, for `V` of class `C¹` near the closed ball. -/
theorem ball_flux_eq_sphereFlux {V : Fin (n + 1) → EuclideanPoint (n + 1) → F}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hK : {x | euclideanNormSq x ≤ 1} ⊆ U) (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    cubeChainIntegral (ball n).boundary (fluxForm V) = sphereFlux (coordField V) 1 := by
  have hU' : IsOpen (euclideanSpaceEquiv (n + 1) ⁻¹' U) :=
    hU.preimage (euclideanSpaceEquiv (n + 1)).continuous
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ⊆
      euclideanSpaceEquiv (n + 1) ⁻¹' U := fun ζ hζ => hK (by
    rw [setOf_euclideanNormSq_le_one]; simpa using hζ)
  rw [← integral_ball_ballDiv (Nat.succ_pos n) hU' (contDiffOn_coordField hV) one_pos hball,
    ← (ball n).setIntegral_familyDiv hU (by rw [carrier_ball]; exact hK) hV, carrier_ball,
    setIntegral_congr_set setOf_euclideanNormSq_le_one_ae_eq,
    ← setIntegral_euclideanSpaceEquiv (fun y => familyDiv V y)]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ =>
    (ballDiv_coordField fun j => ?_).symm
  exact ((hV j).contDiffAt (hU.mem_nhds
    (hball (Metric.ball_subset_closedBall hζ)))).differentiableAt one_ne_zero

/-- **The flux through the boundary of the piecewise-smooth ball is the surface-measure flux** of
`unitBallDomain`, through `cubeChainIntegral_fluxForm_eq_surfaceMeasure`. -/
theorem ball_flux_eq_surfaceMeasure {V : Fin (n + 1) → EuclideanPoint (n + 1) → F}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hK : {x | euclideanNormSq x ≤ 1} ⊆ U) (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    cubeChainIntegral (ball n).boundary (fluxForm V) =
      ∫ ζ, ∑ j, (unitBallDomain (n + 1)).normal ζ j • V j (euclideanSpaceEquiv (n + 1) ζ)
        ∂(unitBallDomain (n + 1)).surfaceMeasure := by
  refine (ball n).cubeChainIntegral_fluxForm_eq_surfaceMeasure _ carrier_ball_ae_eq hU
    (by rw [carrier_ball]; exact hK) ?_ hV
  rw [closure_domainInner]
  intro x hx
  apply hK
  change ‖(euclideanSpaceEquiv (n + 1)).symm x‖ ^ 2 - 1 ≤ 0 at hx
  rw [norm_sq_euclideanSpaceEquiv_symm] at hx
  show euclideanNormSq x ≤ 1
  linarith

end PiecewiseSmoothDomain

end ClassicalAnalysis
