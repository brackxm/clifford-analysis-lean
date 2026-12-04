/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.TwoSidedHermiteWavelet
public import CliffordAnalysis.Transform.CliffordHermiteHeat
public import CliffordAnalysis.Transform.FourierBesselOperational

/-!
# The heat equation and the two-sided Clifford–Hermite wavelets

[BS01, §7], pp. 15–16: the two-sided wavelets `ψ_{p,q,k} = (−∂)^p (e^{−|x|²/2} P_k) (−∂)^q`
(`Transform/TwoSidedHermiteWavelet.lean`), for `P_k` harmonic and homogeneous of degree `k`, their
dilations and their rotations solve the heat equation once the power of `t` is right.

## The argument

The operators `W_c = Δ + E + c` (`waveletOp`) satisfy `∂ W_c = W_{c+1} ∂` on smooth functions
(`smoothDirac_waveletOp`, [BS00]); reversion commutes with `Δ`, `E` and real scalars and turns
the left Dirac operator into the right one, so `W_c f = 0` gives `W_{c+1}((−∂) f) = 0` and
`W_{c+1}((f)(−∂)) = 0` (`waveletOp_neg_smoothDirac_eq_zero`,
`waveletOp_neg_smoothRightDirac_eq_zero`).  From `Δ(eP_k) = e(|x|² − m − 2k)P_k` and
`E(eP_k) = e(k − |x|²)P_k` (`waveletOp_gaussian_smul_realize`), `(Δ + E + m + k + p + q) ψ_{p,q,k} = 0`
(`waveletOp_twoSidedHermiteWavelet`).  For `G` smooth with `ΔG + EG = −cG`, the function
`u(t, x) = κ t^α G((2t)^{−1/2}(x − b))` satisfies `∂_t u = Δ_x u + ((α + c/2)/t) u` and the same
with `Δ_b` (`hasDerivAt_rpow_smul_dilate_heat`, `hasDerivAt_rpow_smul_dilate_heat_right`), so
the heat equation holds exactly for `α = −c/2`.  Rotations `y ↦ s̄ y s`, `s ∈ Spin(m)`, are linear
isometries, so `Δ` and `E` commute with them, and `v ↦ s v s̄` is linear, so `W_c` commutes with
`G ↦ s G(s̄ · s) s̄` (`waveletOp_spinRotateFun`).  The `t`-derivatives are taken in the coordinates
of `ℝ_{0,m}`; `Δ` is the library's `smoothLaplacian`.

## Main results

* `integral_twoSidedHermiteWavelet_zero` — `ψ_{0,0,0} = e^{−|x|²/2}` has zero momentum `(2π)^{m/2} ≠ 0`;
* `printedHeatKernel_eq`, `not_forall_integral_printedHeatKernel_eq_one` — the printed
  `h = (2π)^{−m} ψ_{0,0,0}`, `h_t(x) = (2t)^{−m/2} h(x/√(2t))` has `∫ h_t = (2π)^{−m/2} ≠ 1`: it is
  `(2π)^{−m/2}` times the heat kernel (`euclideanHeatKernel_eq`, `integral_euclideanHeatKernel`);
* `hasDerivAt_exp_smul_realize_heat` — `(∂_t − Δ)(e^{−|x|²/(4t)} P_k(x/√(2t))) =
  ((m + k)/(2t)) e^{−|x|²/(4t)} P_k(x/√(2t))`;
* `hasDerivAt_rpow_exp_smul_realize_heat` — `(∂_t − Δ)(t^{−(m+k)/2} e^{−|x|²/(4t)} P_k(x/√(2t))) = 0`;
* `hasDerivAt_twoSidedHermiteWavelet_heat` — `(∂_t − Δ)(t^{−(p+q+m+k)/2} ψ_{p,q,k}(x/√(2t))) = 0`;
* `twoSidedHermiteWaveletFamily` — `ψ^{a,b,s}_{p,q,k}(x) = a^{−m/2} s ψ_{p,q,k}(s̄(x − b)s/a) s̄`;
  `hasDerivAt_twoSidedHermiteWaveletFamily_heat` — `(∂_t − Δ)(t^{−(2p+2q+m+2k)/4} ψ^{√(2t),b,s}_{p,q,k}) = 0`;
* `hasDerivAt_twoSidedHermiteWaveletFamily_sqrt` — the modified heat equation
  `(∂_t − Δ_b − (m + 2(p + q + k))/(4t)) ψ^{√(2t),b,s}_{p,q,k}(x) = 0`;
* `twoSidedHermiteUmbrella`, `hasDerivAt_twoSidedHermiteUmbrella` — the umbrella wavelets
  `Ψ = exp((2(p + q + k) + m) x₀) ψ^{√(2t),b,s}_{p,q,k}(x)` satisfy `(∂_t − Δ_b − (1/(4t))∂_{x₀}) Ψ = 0`.

## Printed forms

[BS01, §7], p. 15 normalizes the heat kernel as `(2π)^{−m} ψ_{0,0,0}`; its integral is `(2π)^{−m/2}`,
the fundamental solution is `(2π)^{−m/2} ψ_{0,0,0}` dilated (`not_forall_integral_printedHeatKernel_eq_one`).
On p. 16 every `k` enters with the wrong sign: `(m − k)/(2t)`, `t^{−(m−k)/2}`, `t^{−(p+q+m−k)/2}`,
`t^{−(2p+2q+m−2k)/4}`, `(m + 2(p + q − k))/(4t)` and `exp((2(p + q − k) + m)x₀)` are refuted for
`P = x₁`, `k = 1` (`not_forall_hasDerivAt_rpow_exp_smul_realize_printed`,
`not_forall_hasDerivAt_twoSidedHermiteWavelet_heat_printed`,
`not_forall_hasDerivAt_twoSidedHermiteWaveletFamily_heat_printed`,
`not_forall_hasDerivAt_twoSidedHermiteWaveletFamily_sqrt_printed`,
`not_forall_hasDerivAt_twoSidedHermiteUmbrella_printed`), since `E P_k = k P_k` adds `k`.
The operator `(∂_t − Δ_b − (1/(4t))∂_{x₀})` is read with `∂_{x₀}` the derivative in `x₀`, given as
a hypothesis `D`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## Reversion and the operators `W_c = Δ + E + c` -/

/-- Reversion preserves smoothness. -/
theorem cliffordSmooth_smoothReverse {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : CliffordSmooth (smoothReverse f) := by
  rw [cliffordSmooth_iff] at hf ⊢
  rw [show smoothReverse f = fun y => (CliffordAlgebra.reverse :
      EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) (f y) from rfl,
    cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap _).contDiff.comp hf

/-- `Δ(rev f) = rev(Δ f)`. -/
theorem smoothLaplacian_smoothReverse {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothLaplacian (smoothReverse f) = smoothReverse (smoothLaplacian f) :=
  funext fun _ => smoothLaplacian_comp_linearMap_apply CliffordAlgebra.reverse
    (hf.cliffordContDiff 2).contDiffAt

/-- `E(rev f) = rev(E f)`. -/
theorem smoothEuler_smoothReverse {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothEuler (smoothReverse f) = smoothReverse (smoothEuler f) := by
  funext x
  simp only [smoothEuler, smoothReverse, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact smoothPartial_comp_linearMap_apply i CliffordAlgebra.reverse (hf.differentiable_cliffordCoordinates x)

/-- `W_c(rev f) = rev(W_c f)`. -/
theorem waveletOp_smoothReverse {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (c : ℝ) : waveletOp c (smoothReverse f) = smoothReverse (waveletOp c f) := by
  funext x
  rw [waveletOp, smoothLaplacian_smoothReverse hf, smoothEuler_smoothReverse hf]
  simp only [waveletOp, smoothReverse, map_add, map_smul]

/-- `(f)(−∂) = rev((−∂)(rev f))`. -/
theorem neg_smoothRightDirac_eq_smoothReverse {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) :
    -smoothRightDirac f = smoothReverse (-smoothDirac (smoothReverse f)) := by
  funext x
  rw [Pi.neg_apply, smoothRightDirac_apply_eq_reverse (hf.differentiable_cliffordCoordinates x)]
  simp only [smoothReverse, Pi.neg_apply, map_neg]

theorem cliffordSmooth_neg_smoothDirac {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : CliffordSmooth (-smoothDirac f) := by
  have h := hf.smoothDirac.real_smul (-1)
  simp only [neg_smul, one_smul] at h
  exact h

theorem cliffordSmooth_neg_smoothRightDirac {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : CliffordSmooth (-smoothRightDirac f) := by
  rw [neg_smoothRightDirac_eq_smoothReverse hf]
  exact cliffordSmooth_smoothReverse (cliffordSmooth_neg_smoothDirac (cliffordSmooth_smoothReverse hf))

/-- **`W_c f = 0 ⇒ W_{c+1}((−∂)f) = 0`**, from `∂ W_c = W_{c+1} ∂`. -/
theorem waveletOp_neg_smoothDirac_eq_zero {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) {c : ℝ} (h0 : waveletOp c f = 0) :
    waveletOp (c + 1) (-smoothDirac f) = 0 := by
  have h := smoothDirac_waveletOp hf (c + 1)
  rw [add_sub_cancel_right, h0, smoothDirac_zero] at h
  rw [show -smoothDirac f = (-1 : ℝ) • smoothDirac f from (neg_one_smul ℝ _).symm,
    waveletOp_real_smul hf.smoothDirac, ← h, smul_zero]

/-- **`W_c f = 0 ⇒ W_{c+1}((f)(−∂)) = 0`**, by reversion. -/
theorem waveletOp_neg_smoothRightDirac_eq_zero {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) {c : ℝ} (h0 : waveletOp c f = 0) :
    waveletOp (c + 1) (-smoothRightDirac f) = 0 := by
  have hr : waveletOp c (smoothReverse f) = 0 := by
    rw [waveletOp_smoothReverse hf, h0]
    funext x
    simp [smoothReverse]
  rw [neg_smoothRightDirac_eq_smoothReverse hf,
    waveletOp_smoothReverse (cliffordSmooth_neg_smoothDirac (cliffordSmooth_smoothReverse hf)),
    waveletOp_neg_smoothDirac_eq_zero (cliffordSmooth_smoothReverse hf) hr]
  funext x
  simp [smoothReverse]

/-- `p` left steps raise the constant by `p`. -/
theorem waveletOp_iterate_neg_smoothDirac {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) {c : ℝ} (h0 : waveletOp c f = 0) (p : ℕ) :
    CliffordSmooth ((fun h => -smoothDirac h)^[p] f) ∧
      waveletOp (c + p) ((fun h => -smoothDirac h)^[p] f) = 0 := by
  induction p with
  | zero => simpa using ⟨hf, h0⟩
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨cliffordSmooth_neg_smoothDirac ih.1, ?_⟩
    push_cast
    rw [← add_assoc]
    exact waveletOp_neg_smoothDirac_eq_zero ih.1 ih.2

/-- `q` right steps raise the constant by `q`. -/
theorem waveletOp_iterate_neg_smoothRightDirac {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) {c : ℝ} (h0 : waveletOp c f = 0) (q : ℕ) :
    CliffordSmooth ((fun h => -smoothRightDirac h)^[q] f) ∧
      waveletOp (c + q) ((fun h => -smoothRightDirac h)^[q] f) = 0 := by
  induction q with
  | zero => simpa using ⟨hf, h0⟩
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨cliffordSmooth_neg_smoothRightDirac ih.1, ?_⟩
    push_cast
    rw [← add_assoc]
    exact waveletOp_neg_smoothRightDirac_eq_zero ih.1 ih.2

/-! ## `(Δ + E + m + k) (e^{−|x|²/2} P_k) = 0` -/

variable {k : ℕ} {P : CliffordPolynomial m}

/-- `(|x|² F)(y) = |y|² F(y)`. -/
theorem cliffordPolynomialRealize_polynomialRadiusSq (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRadiusSq F) y =
      euclideanNormSq y • cliffordPolynomialRealize m F y := by
  rw [polynomialRadiusSq_apply, map_neg, Pi.neg_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, cliffordPolynomialRealize_polynomialPosition, smoothPosition, ← mul_assoc, ι_mul_ι_self,
    smul_mul_assoc, one_mul, neg_smul, neg_neg]

/-- `Δ(e F) = e (|x|² F − 2EF − mF + ΔF)`, from `(−∂)²(eF) = e(x − ∂)²F`. -/
theorem smoothLaplacian_gaussian_smul_realize (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    smoothLaplacian (fun y => gaussian y • cliffordPolynomialRealize m F y) y =
      gaussian y • cliffordPolynomialRealize m
        (polynomialRadiusSq F - ((2 : ℕ) • polynomialEuler F + m • F) + polynomialLaplacian F) y := by
  have h := congrFun (iterate_two_neg_smoothDirac_gaussian_smul_realize F) y
  rw [← gaussian_smul_realize_cliffordHermite, show cliffordHermite 2 F =
      cliffordHermiteStep m (cliffordHermiteStep m F) by
    rw [show 2 = 0 + 1 + 1 from rfl, cliffordHermite_succ_eq_step, cliffordHermite_succ_eq_step,
      cliffordHermite_zero], cliffordHermiteStep_cliffordHermiteStep] at h
  have h' : smoothLaplacian (fun y => gaussian y • cliffordPolynomialRealize m F y) y =
      -((-smoothLaplacian fun y => gaussian y • cliffordPolynomialRealize m F y) y) := by simp
  rw [h', ← h, ← smul_neg]
  congr 1
  rw [← Pi.neg_apply, ← map_neg]
  exact congrArg (fun A => cliffordPolynomialRealize m A y) (by abel)

/-- `E(e F) = −|x|² e F + e E F`. -/
theorem smoothEuler_gaussian_smul {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler (fun y => gaussian y • f y) x =
      (-(euclideanNormSq x) * gaussian x) • f x + gaussian x • smoothEuler f x := by
  simp only [smoothEuler, smoothPartial_gaussian_smul _ hf, smul_add, Finset.sum_add_distrib, smul_smul,
    ← Finset.sum_smul, Finset.smul_sum]
  congr 1
  · congr 1
    rw [euclideanNormSq, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- **`W_{m+k}(e^{−|x|²/2} P_k) = 0`** for `P_k` harmonic and homogeneous of degree `k`:
`Δ(eP) = e(|x|² − m − 2k)P` and `E(eP) = e(k − |x|²)P`. -/
theorem waveletOp_gaussian_smul_realize (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) :
    waveletOp ((m : ℝ) + k) (fun y => gaussian y • cliffordPolynomialRealize m P y) = 0 := by
  funext x
  have hd := (cliffordPolynomialRealize_smooth P).differentiable_cliffordCoordinates x
  rw [waveletOp, smoothLaplacian_gaussian_smul_realize, smoothEuler_gaussian_smul hd,
    smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hP, hΔ, add_zero,
    polynomialEuler_eq_nsmul_of_mem_homogeneous hP, map_sub, map_add, map_nsmul, map_nsmul, map_nsmul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    cliffordPolynomialRealize_polynomialRadiusSq, Pi.zero_apply]
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- **`(Δ + E + m + k + p + q) ψ_{p,q,k} = 0`**: the two-sided wavelets are smooth and
`W_{m+k+p+q} ψ_{p,q,k} = 0`, for `P_k` harmonic and homogeneous of degree `k`. -/
theorem waveletOp_twoSidedHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) :
    CliffordSmooth (twoSidedHermiteWavelet P p q) ∧
      waveletOp ((m : ℝ) + k + p + q) (twoSidedHermiteWavelet P p q) = 0 := by
  have h1 := waveletOp_iterate_neg_smoothDirac (cliffordSmooth_gaussian_smul_realize P)
    (waveletOp_gaussian_smul_realize hP hΔ) p
  exact waveletOp_iterate_neg_smoothRightDirac h1.1 h1.2 q

/-- `Δψ_{p,q,k} + Eψ_{p,q,k} = −(m + k + p + q) ψ_{p,q,k}`. -/
theorem smoothLaplacian_add_smoothEuler_twoSidedHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (x : EuclideanPoint m) :
    smoothLaplacian (twoSidedHermiteWavelet P p q) x + smoothEuler (twoSidedHermiteWavelet P p q) x =
      (-((m : ℝ) + k + p + q)) • twoSidedHermiteWavelet P p q x := by
  have h := congrFun (waveletOp_twoSidedHermiteWavelet hP hΔ p q).2 x
  rw [waveletOp, Pi.zero_apply] at h
  rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add]
  exact h

/-! ## The `t`-derivative of a dilate -/

/-- **The `t`-derivative of `κ t^α G((2t)^{−1/2}(x − b))`**:
`κ t^α ((α/t) G − (1/(2t)) E G)` at `(2t)^{−1/2}(x − b)`, in coordinates. -/
theorem hasDerivAt_rpow_smul_dilate {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) (κ α : ℝ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s : ℝ => 𝔈 ((κ * s ^ α) • G (((2 * s) ^ (-(1 : ℝ) / 2)) • (x - b))))
      (𝔈 ((κ * t ^ α) • ((α / t) • G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) +
        (-(1 / (2 * t))) • smoothEuler G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b))))) t := by
  set y := x - b
  set F := cliffordCoordinates G
  have hF : Differentiable ℝ F := hG.differentiable_cliffordCoordinates
  have h2t : 0 < 2 * t := by positivity
  have hc : HasDerivAt (fun s : ℝ => κ * s ^ α) (κ * (α * t ^ (α - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul κ
  have hs : HasDerivAt (fun s : ℝ => (2 * s) ^ (-(1 : ℝ) / 2))
      (2 * (-(1 : ℝ) / 2) * (2 * t) ^ (-(1 : ℝ) / 2 - 1)) t := by
    have := ((hasDerivAt_id t).const_mul 2).rpow_const (p := -(1 : ℝ) / 2) (Or.inl h2t.ne')
    simpa using this
  have hsy := hs.smul_const y
  have hFz := (hF (((2 * t) ^ (-(1 : ℝ) / 2)) • y)).hasFDerivAt.comp_hasDerivAt t hsy
  have hprod := hc.smul hFz
  have hpt : (fun s : ℝ => 𝔈 ((κ * s ^ α) • G (((2 * s) ^ (-(1 : ℝ) / 2)) • (x - b)))) =
      fun s => (κ * s ^ α) • (F ∘ fun s => ((2 * s) ^ (-(1 : ℝ) / 2)) • y) s := by
    funext s; rw [map_smul]; rfl
  rw [hpt]
  convert hprod using 1
  set z := ((2 * t) ^ (-(1 : ℝ) / 2)) • y
  have hE : 𝔈 (smoothEuler G z) = fderiv ℝ F z z := cliffordCoordinates_smoothEuler_apply (hF z)
  have hy : y = ((2 * t) ^ ((1 : ℝ) / 2)) • z := by
    rw [smul_smul, ← Real.rpow_add h2t]; norm_num
  have hlin : fderiv ℝ F z ((2 * (-(1 : ℝ) / 2) * (2 * t) ^ (-(1 : ℝ) / 2 - 1)) • y) =
      (-(1 / (2 * t))) • fderiv ℝ F z z := by
    rw [hy, smul_smul, map_smul]
    congr 1
    rw [show (-(1 : ℝ) / 2 - 1) = -(1 : ℝ) - (1 : ℝ) / 2 by ring, Real.rpow_sub h2t, Real.rpow_neg_one]
    field_simp
  rw [hlin, ← hE, map_smul, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, add_comm]
  congr 1
  rw [Function.comp_apply]
  change _ = _ • 𝔈 (G z)
  congr 1
  rw [Real.rpow_sub ht, Real.rpow_one]
  field_simp

theorem hasDerivAt_rpow_smul_dilate_aux {t : ℝ} (ht : 0 < t) :
    ((2 * t) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * t)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
  norm_num

/-- **The heat equation for a dilate**: if `ΔG + EG = −cG`, then
`u(t, x) = κ t^α G((2t)^{−1/2}(x − b))` satisfies `∂_t u = Δ_x u + ((α + c/2)/t) u`, `t > 0`. -/
theorem hasDerivAt_rpow_smul_dilate_heat {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) {c : ℝ} (hW : waveletOp c G = 0) (κ α : ℝ) {t : ℝ} (ht : 0 < t)
    (b x : EuclideanPoint m) :
    HasDerivAt (fun s : ℝ => 𝔈 ((κ * s ^ α) • G (((2 * s) ^ (-(1 : ℝ) / 2)) • (x - b))))
      (𝔈 (smoothLaplacian (fun x' => (κ * t ^ α) • G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x' - b))) x +
        ((α + c / 2) / t) • ((κ * t ^ α) • G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b))))) t := by
  refine (hasDerivAt_rpow_smul_dilate hG κ α ht b x).congr_deriv ?_
  set s0 := (2 * t) ^ (-(1 : ℝ) / 2)
  set z := s0 • (x - b)
  have hΔ : smoothLaplacian (fun x' => (κ * t ^ α) • G (s0 • (x' - b))) x =
      (κ * t ^ α) • ((s0 ^ 2) • smoothLaplacian G z) := by
    rw [show (fun x' => (κ * t ^ α) • G (s0 • (x' - b))) = (κ * t ^ α) • fun x' => G (s0 • (x' - b)) from rfl,
      smoothLaplacian_real_smul (hG.comp_smul_sub' s0 b), Pi.smul_apply, smoothLaplacian_comp_smul_sub_left hG]
  have hid := congrFun hW z
  rw [waveletOp, Pi.zero_apply] at hid
  have hL : smoothLaplacian G z = (-c) • G z - smoothEuler G z := by
    rw [← sub_eq_zero, ← hid]; module
  rw [hΔ, hasDerivAt_rpow_smul_dilate_aux ht, hL]
  congr 1
  field_simp
  module

/-- The same in the translation variable: `∂_t u = Δ_b u + ((α + c/2)/t) u`. -/
theorem hasDerivAt_rpow_smul_dilate_heat_right {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) {c : ℝ} (hW : waveletOp c G = 0) (κ α : ℝ) {t : ℝ} (ht : 0 < t)
    (b x : EuclideanPoint m) :
    HasDerivAt (fun s : ℝ => 𝔈 ((κ * s ^ α) • G (((2 * s) ^ (-(1 : ℝ) / 2)) • (x - b))))
      (𝔈 (smoothLaplacian (fun b' => (κ * t ^ α) • G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b'))) b +
        ((α + c / 2) / t) • ((κ * t ^ α) • G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b))))) t := by
  refine (hasDerivAt_rpow_smul_dilate_heat hG hW κ α ht b x).congr_deriv ?_
  set s0 := (2 * t) ^ (-(1 : ℝ) / 2)
  rw [show (fun x' => (κ * t ^ α) • G (s0 • (x' - b))) = (κ * t ^ α) • fun x' => G (s0 • (x' - b)) from rfl,
    show (fun b' => (κ * t ^ α) • G (s0 • (x - b'))) = (κ * t ^ α) • fun b' => G (s0 • (x - b')) from rfl,
    smoothLaplacian_real_smul (hG.comp_smul_sub' s0 b), smoothLaplacian_real_smul (hG.comp_smul_sub s0 x),
    Pi.smul_apply, Pi.smul_apply, smoothLaplacian_comp_smul_sub_left hG, smoothLaplacian_comp_smul_sub_right hG]

/-- Two derivatives `L + a u` and `L + a' u` of the same function agree only if `a u = a' u`. -/
theorem smul_eq_of_hasDerivAt_add {f : ℝ → EuclideanCliffordCoordinates m} {t a a' : ℝ}
    {L u : EuclideanCliffordAlgebra m} (h : HasDerivAt f (𝔈 (L + a • u)) t)
    (h' : HasDerivAt f (𝔈 (L + a' • u)) t) : a • u = a' • u :=
  add_left_cancel ((euclideanCliffordCoordinateEquiv m).injective (h.unique h'))

/-- **A wrong exponent fails the heat equation**: if `ΔG + EG = −cG` and `u(t) = t^α G((2t)^{−1/2}(x − b))`
satisfied `∂_t u = Δ_x u + β u` at `t` with `β ≠ (α + c/2)/t`, then `u(t, x) = 0`. -/
theorem eq_zero_of_hasDerivAt_rpow_smul_dilate {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) {c : ℝ} (hW : waveletOp c G = 0) (κ α β : ℝ) (hκ : κ ≠ 0) {t : ℝ} (ht : 0 < t)
    (b x : EuclideanPoint m) (hβ : β ≠ (α + c / 2) / t)
    (h : HasDerivAt (fun s : ℝ => 𝔈 ((κ * s ^ α) • G (((2 * s) ^ (-(1 : ℝ) / 2)) • (x - b))))
      (𝔈 (smoothLaplacian (fun x' => (κ * t ^ α) • G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x' - b))) x +
        β • ((κ * t ^ α) • G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b))))) t) :
    G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) = 0 := by
  have h3 := smul_eq_of_hasDerivAt_add h (hasDerivAt_rpow_smul_dilate_heat hG hW κ α ht b x)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) hβ
  · rw [smul_eq_zero] at h3
    exact h3.resolve_left (mul_ne_zero hκ (Real.rpow_pos_of_pos ht _).ne')

/-! ## [BS01, §7], p. 15: the zero momentum and the heat kernel -/

/-- **`ψ_{0,0,0} = e^{−|x|²/2}` has nonvanishing zero momentum** ([BS01, §7], p. 15):
`ψ_{0,0,0} = e^{−|x|²/2}` for `P = 1`, and `∫ e^{−|x|²/2} dx = (2π)^{m/2} ≠ 0`. -/
theorem integral_twoSidedHermiteWavelet_zero (hm : 0 < m) :
    (∀ y : EuclideanPoint m, twoSidedHermiteWavelet (CliffordPolynomial.ofClifford 1) 0 0 y =
        gaussian y • (1 : EuclideanCliffordAlgebra m)) ∧
      ∫ y : EuclideanPoint m, gaussian y = (2 * π) ^ ((m : ℝ) / 2) ∧ (2 * π) ^ ((m : ℝ) / 2) ≠ 0 := by
  refine ⟨fun y => ?_, ?_, (Real.rpow_pos_of_pos (by positivity) _).ne'⟩
  · change gaussian y • cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y = _
    rw [cliffordPolynomialRealize_ofClifford_one]
  · rw [integral_gaussian_eq_sqrt_two_pi_pow hm, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring

/-- The printed normalization `h_t(x) = (2t)^{−m/2} (2π)^{−m} e^{−|x/√(2t)|²/2}` of [BS01, §7], p. 15. -/
def printedHeatKernel (m : ℕ) (t : ℝ) (x : Fin m → ℝ) : ℝ :=
  (2 * t) ^ (-(m : ℝ) / 2) * ((2 * π) ^ (-(m : ℝ)) * Real.exp (-sqSum ((√(2 * t))⁻¹ • x) / 2))

/-- **The printed `h_t` has integral `(2π)^{−m/2}`**: it is `(2π)^{−m/2}` times the heat kernel
`(4πt)^{−m/2} e^{−|x|²/(4t)}`, whose normalization is `(2π)^{−m/2}` in place of `(2π)^{−m}`. -/
theorem printedHeatKernel_eq {t : ℝ} (ht : 0 < t) (x : Fin m → ℝ) :
    printedHeatKernel m t x = (2 * π) ^ (-(m : ℝ) / 2) * euclideanHeatKernel m t x ∧
      ∫ y : Fin m → ℝ, printedHeatKernel m t y = (2 * π) ^ (-(m : ℝ) / 2) := by
  have h : ∀ y : Fin m → ℝ, printedHeatKernel m t y =
      (2 * π) ^ (-(m : ℝ) / 2) * euclideanHeatKernel m t y := by
    intro y
    have h2 : (2 * π) ^ (-(m : ℝ)) = (2 * π) ^ (-(m : ℝ) / 2) * (2 * π) ^ (-(m : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    rw [(euclideanHeatKernel_eq ht y).1, printedHeatKernel, h2]
    ring
  refine ⟨h x, ?_⟩
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul, integral_euclideanHeatKernel ht, mul_one]

/-- **The printed `h_t` is not the fundamental solution of the heat operator** ([BS01, §7], p. 15):
its integral is `(2π)^{−m/2} ≠ 1` for `m ≥ 1`; the heat kernel is `(2π)^{−m/2} ψ_{0,0,0}` dilated,
`euclideanHeatKernel_eq`. -/
theorem not_forall_integral_printedHeatKernel_eq_one (hm : 0 < m) :
    ¬ ∀ t : ℝ, 0 < t → ∫ y : Fin m → ℝ, printedHeatKernel m t y = 1 := by
  intro h
  have h1 := h 1 one_pos
  rw [(printedHeatKernel_eq one_pos 0).2] at h1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (2 * π) ^ (-(m : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Real.pi_gt_three]) (by linarith)
  exact hlt.ne h1

/-! ## [BS01, §7], p. 16: the heat equation -/

/-- `e^{−|(2s)^{−1/2} x|²/2} = e^{−|x|²/(4s)}`. -/
theorem gaussian_rpow_smul {s : ℝ} (hs : 0 < s) (x : EuclideanPoint m) :
    gaussian (((2 * s) ^ (-(1 : ℝ) / 2)) • x) = Real.exp (-euclideanNormSq x / (4 * s)) := by
  rw [gaussian, euclideanNormSq_smul, hasDerivAt_rpow_smul_dilate_aux hs]
  congr 1
  field_simp
  ring

/-- `κ t^α e^{−|x|²/(4t)} P(x/√(2t))` as `κ t^α G((2t)^{−1/2}(x − 0))`, `G = e^{−|y|²/2} P(y)`. -/
theorem exp_smul_realize_eq_dilate (P : CliffordPolynomial m) (α : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun x' => (s ^ α * Real.exp (-euclideanNormSq x' / (4 * s))) •
      cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x')) = fun x' =>
        ((1 : ℝ) * s ^ α) • (gaussian (((2 * s) ^ (-(1 : ℝ) / 2)) • (x' - 0)) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • (x' - 0))) := by
  funext x'
  rw [sub_zero, gaussian_rpow_smul hs, one_mul, smul_smul]

/-- **The heat operator on `e^{−|x|²/(4t)} P_k(x/√(2t))`** ([BS01, §7], p. 16), for `P_k`
harmonic and homogeneous of degree `k`, multiplied by `t^α`:
`(∂_t − Δ)(t^α e^{−|x|²/(4t)} P_k(x/√(2t))) = ((α + (m + k)/2)/t) t^α e^{−|x|²/(4t)} P_k(x/√(2t))`,
`t > 0`, the `t`-derivative in the coordinates of `ℝ_{0,m}`. -/
theorem hasDerivAt_rpow_exp_smul_realize (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (α : ℝ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 ((s ^ α * Real.exp (-euclideanNormSq x / (4 * s))) •
        cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ α * Real.exp (-euclideanNormSq x' / (4 * t))) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        ((α + ((m : ℝ) + k) / 2) / t) • ((t ^ α * Real.exp (-euclideanNormSq x / (4 * t))) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t := by
  have key := hasDerivAt_rpow_smul_dilate_heat (cliffordSmooth_gaussian_smul_realize P)
    (waveletOp_gaussian_smul_realize hP hΔ) 1 α ht 0 x
  refine (key.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact congrArg 𝔈 (congrFun (exp_smul_realize_eq_dilate P α hs) x)
  · simp only [sub_zero, gaussian_rpow_smul ht, one_mul, smul_smul]

/-- **[BS01, §7], p. 16**, `α = 0`: `(∂_t − Δ)(e^{−|x|²/(4t)} P_k(x/√(2t))) =
((m + k)/(2t)) e^{−|x|²/(4t)} P_k(x/√(2t))`, `t > 0`. -/
theorem hasDerivAt_exp_smul_realize_heat (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 (Real.exp (-euclideanNormSq x / (4 * s)) •
        cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        (((m : ℝ) + k) / (2 * t)) • (Real.exp (-euclideanNormSq x / (4 * t)) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t := by
  have h := hasDerivAt_rpow_exp_smul_realize hP hΔ 0 ht x
  simp only [Real.rpow_zero, one_mul] at h
  convert h using 4
  ring

/-- **The heat equation** ([BS01, §7], p. 16): `(∂_t − Δ)(t^{−(m+k)/2} e^{−|x|²/(4t)} P_k(x/√(2t))) = 0`,
`t > 0`. -/
theorem hasDerivAt_rpow_exp_smul_realize_heat (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 ((s ^ (-((m : ℝ) + k) / 2) * Real.exp (-euclideanNormSq x / (4 * s))) •
        cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  refine (hasDerivAt_rpow_exp_smul_realize hP hΔ _ ht x).congr_deriv ?_
  rw [show (-((m : ℝ) + k) / 2 + ((m : ℝ) + k) / 2) / t = 0 by ring, zero_smul, add_zero]

/-- **The two-sided wavelets solve the heat equation** ([BS01, §7], p. 16):
`(∂_t − Δ)(t^{−(p+q+m+k)/2} ψ_{p,q,k}(x/√(2t))) = 0`, `t > 0`, for `P_k` harmonic and homogeneous
of degree `k`. -/
theorem hasDerivAt_twoSidedHermiteWavelet_heat (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 ((s ^ (-((p : ℝ) + q + m + k) / 2)) •
        twoSidedHermiteWavelet P p q (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((p : ℝ) + q + m + k) / 2)) •
          twoSidedHermiteWavelet P p q (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  have hW := waveletOp_twoSidedHermiteWavelet hP hΔ p q
  have key := hasDerivAt_rpow_smul_dilate_heat hW.1 hW.2 1 (-((p : ℝ) + q + m + k) / 2) ht 0 x
  simp only [one_mul, sub_zero] at key
  refine key.congr_deriv ?_
  rw [show (-((p : ℝ) + q + m + k) / 2 + ((m : ℝ) + k + p + q) / 2) / t = 0 by ring, zero_smul, add_zero]

/-! ## The printed exponents -/

/-- `x₁` is harmonic and homogeneous of degree `1`, with `x₁(y) = y₁`. -/
theorem ofMvPolynomial_X_facts (i : Fin m) :
    CliffordPolynomial.ofMvPolynomial (MvPolynomial.X i) ∈ homogeneousCliffordSubmodule m 1 ∧
      polynomialLaplacian (CliffordPolynomial.ofMvPolynomial (MvPolynomial.X (R := ℝ) i)) = 0 ∧
      ∀ y : EuclideanPoint m,
        cliffordPolynomialRealize m (CliffordPolynomial.ofMvPolynomial (MvPolynomial.X i)) y =
          y i • (1 : EuclideanCliffordAlgebra m) := by
  refine ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous (MvPolynomial.isHomogeneous_X ℝ i), ?_,
    fun y => ?_⟩
  · rw [polynomialLaplacian_ofMvPolynomial, scalarLaplacian_apply]
    simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]
  · rw [CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul, MvPolynomial.eval_X]

/-- `e^{−|y|²/2} x₁(y) ≠ 0` at `y = e₁`. -/
theorem gaussian_smul_realize_X_ne_zero (i : Fin m) :
    gaussian (Pi.single i 1 : EuclideanPoint m) •
      cliffordPolynomialRealize m (CliffordPolynomial.ofMvPolynomial (MvPolynomial.X i))
        (Pi.single i 1 : EuclideanPoint m) ≠ 0 := by
  rw [(ofMvPolynomial_X_facts i).2.2, Pi.single_eq_same, one_smul]
  exact smul_ne_zero (gaussian_pos _).ne' euclideanClifford_one_ne_zero

/-- At `t = 1/2` the dilation `(2t)^{−1/2}` is the identity. -/
theorem rpow_two_mul_half : ((2 * (1 / 2 : ℝ)) ^ (-(1 : ℝ) / 2)) = 1 := by
  rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.one_rpow]

/-- **The printed exponent `−(m − k)/2` is wrong** ([BS01, §7], p. 16), and with it the printed
coefficient `(m − k)/(2t)`: for `P = x₁`, `k = 1`, `t^α e^{−|x|²/(4t)} P_k(x/√(2t))` satisfies
`∂_t u = Δu + β u` only for `β = (α + (m + k)/2)/t` (`hasDerivAt_rpow_exp_smul_realize`); the
printed `α = −(m − k)/2`, `β = 0` and `α = 0`, `β = (m − k)/(2t)` both fail. -/
theorem not_forall_hasDerivAt_rpow_exp_smul_realize_printed (hm : 0 < m) :
    (¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 (Real.exp (-euclideanNormSq x / (4 * s)) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
          (((m : ℝ) - k) / (2 * t)) • (Real.exp (-euclideanNormSq x / (4 * t)) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t) ∧
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 ((s ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x / (4 * s))) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  set i : Fin m := ⟨0, hm⟩
  obtain ⟨hP, hΔ, -⟩ := ofMvPolynomial_X_facts i
  have hne := gaussian_smul_realize_X_ne_zero i
  have hG := cliffordSmooth_gaussian_smul_realize (CliffordPolynomial.ofMvPolynomial (MvPolynomial.X (R := ℝ) i))
  have hW := waveletOp_gaussian_smul_realize hP hΔ
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  constructor
  · intro h
    have h1 := h 1 _ hP hΔ (1 / 2) ht (Pi.single i 1)
    have := eq_zero_of_hasDerivAt_rpow_smul_dilate hG hW 1 0 (((m : ℝ) - ((1 : ℕ) : ℝ)) / (2 * (1 / 2))) one_ne_zero ht 0
      (Pi.single i 1) (fun h0 => by push_cast at h0; linarith)
      ((h1.congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds ht] with s hs
        simp only [sub_zero, Real.rpow_zero, mul_one, one_smul, gaussian_rpow_smul hs])).congr_deriv (by
        simp only [sub_zero, Real.rpow_zero, mul_one, one_smul, gaussian_rpow_smul ht]))
    rw [sub_zero, rpow_two_mul_half, one_smul] at this
    exact hne this
  · intro h
    have h1 := h 1 _ hP hΔ (1 / 2) ht (Pi.single i 1)
    have := eq_zero_of_hasDerivAt_rpow_smul_dilate hG hW 1 (-((m : ℝ) - ((1 : ℕ) : ℝ)) / 2) 0 one_ne_zero ht 0
      (Pi.single i 1) (fun h0 => by push_cast at h0; linarith)
      ((h1.congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds ht] with s hs
        simp only [sub_zero, one_mul, gaussian_rpow_smul hs, smul_smul])).congr_deriv (by
        simp only [sub_zero, one_mul, gaussian_rpow_smul ht, smul_smul, zero_mul, zero_smul, add_zero]))
    rw [sub_zero, rpow_two_mul_half, one_smul] at this
    exact hne this

/-- **The printed exponent `−(p + q + m − k)/2` is wrong** ([BS01, §7], p. 16): for `P = x₁`,
`k = 1`, `p = q = 0`, `t^{−(p+q+m−k)/2} ψ_{p,q,k}(x/√(2t))` does not solve the heat equation; the
exponent is `−(p + q + m + k)/2` (`hasDerivAt_twoSidedHermiteWavelet_heat`). -/
theorem not_forall_hasDerivAt_twoSidedHermiteWavelet_heat_printed (hm : 0 < m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ p q : ℕ, ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 ((s ^ (-((p : ℝ) + q + m - k) / 2)) •
          twoSidedHermiteWavelet P p q (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((p : ℝ) + q + m - k) / 2)) •
            twoSidedHermiteWavelet P p q (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t := by
  intro h
  set i : Fin m := ⟨0, hm⟩
  obtain ⟨hP, hΔ, -⟩ := ofMvPolynomial_X_facts i
  have hW := waveletOp_twoSidedHermiteWavelet hP hΔ 0 0
  have h1 := h 1 _ hP hΔ 0 0 (1 / 2) (by norm_num) (Pi.single i 1)
  have := eq_zero_of_hasDerivAt_rpow_smul_dilate hW.1 hW.2 1 (-(((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + m - ((1 : ℕ) : ℝ)) / 2)
    0 one_ne_zero (t := 1 / 2) (by norm_num) 0 (Pi.single i 1) (fun h0 => by push_cast at h0; linarith)
    ((h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [one_mul, sub_zero])).congr_deriv (by simp only [one_mul, sub_zero, zero_smul, add_zero]))
  rw [sub_zero, rpow_two_mul_half, one_smul] at this
  exact gaussian_smul_realize_X_ne_zero i this

/-! ## Rotations: `ψ^{a,b,s}` -/

/-- The rotation `y ↦ s̄ y s` of `ℝᵐ`, `s ∈ Spin(m)`, in the coordinates `EuclideanPoint m`. -/
def spinPointRotation (s : spinGroup (euclideanQuadraticForm m)) : EuclideanPoint m ≃L[ℝ] EuclideanPoint m :=
  ((euclideanSpaceEquiv m).symm.trans (spinSandwich (star s)).toContinuousLinearEquiv).trans
    (euclideanSpaceEquiv m)

/-- **`spinPointRotation s y = s̄ y s`**. -/
theorem ι_spinPointRotation (s : spinGroup (euclideanQuadraticForm m)) (y : EuclideanPoint m) :
    ιₘ (spinPointRotation s y) = star (s : EuclideanCliffordAlgebra m) * ιₘ y * s := by
  have h := euclideanVec_spinSandwich (star s) ((euclideanSpaceEquiv m).symm y)
  rw [spinGroup.coe_star, star_star] at h
  exact h

/-- The rotated function `y ↦ s G(s̄ y s) s̄`. -/
def spinRotateFun (s : spinGroup (euclideanQuadraticForm m)) (G : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  fun y => (s : EuclideanCliffordAlgebra m) * G (spinPointRotation s y) * star (s : EuclideanCliffordAlgebra m)

/-- The sandwich `v ↦ s v s̄` as a linear map of `ℝ_{0,m}`. -/
def spinSandwichLinearMap (s : spinGroup (euclideanQuadraticForm m)) :
    EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  (LinearMap.mulRight ℝ (star (s : EuclideanCliffordAlgebra m))).comp
    (LinearMap.mulLeft ℝ (s : EuclideanCliffordAlgebra m))

theorem spinSandwichLinearMap_apply (s : spinGroup (euclideanQuadraticForm m)) (v : EuclideanCliffordAlgebra m) :
    spinSandwichLinearMap s v = (s : EuclideanCliffordAlgebra m) * v * star (s : EuclideanCliffordAlgebra m) :=
  rfl

theorem spinRotateFun_eq (s : spinGroup (euclideanQuadraticForm m))
    (G : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    spinRotateFun s G = fun y => spinSandwichLinearMap s ((fun y' => G (spinPointRotation s y')) y) :=
  rfl

theorem CliffordSmooth.comp_spinPointRotation {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) (s : spinGroup (euclideanQuadraticForm m)) :
    CliffordSmooth fun y => G (spinPointRotation s y) := by
  unfold CliffordSmooth at *
  exact hG.comp (spinPointRotation s).contDiff

theorem cliffordSmooth_spinRotateFun {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) (s : spinGroup (euclideanQuadraticForm m)) : CliffordSmooth (spinRotateFun s G) := by
  rw [spinRotateFun_eq, cliffordSmooth_iff, cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap _).contDiff.comp (hG.comp_spinPointRotation s)

/-- **`Δ` commutes with rotations**: `Δ[G(s̄ y s)] = (ΔG)(s̄ y s)`. -/
theorem smoothLaplacian_comp_spinPointRotation (s : spinGroup (euclideanQuadraticForm m))
    (G : EuclideanPoint m → EuclideanCliffordAlgebra m) (y : EuclideanPoint m) :
    smoothLaplacian (fun y' => G (spinPointRotation s y')) y = smoothLaplacian G (spinPointRotation s y) := by
  have hc : cliffordCoordinatesL2 (fun y' => G (spinPointRotation s y')) =
      cliffordCoordinatesL2 G ∘ spinSandwich (star s) := by
    funext z
    simp [cliffordCoordinatesL2, spinPointRotation]
  simp only [smoothLaplacian]
  rw [hc, laplacian_comp_linearIsometryEquiv]
  simp [spinPointRotation]

/-- **`E` commutes with rotations**: `E[G(s̄ y s)] = (EG)(s̄ y s)`. -/
theorem smoothEuler_comp_spinPointRotation (s : spinGroup (euclideanQuadraticForm m))
    {G : EuclideanPoint m → EuclideanCliffordAlgebra m} (hG : CliffordSmooth G) (y : EuclideanPoint m) :
    smoothEuler (fun y' => G (spinPointRotation s y')) y = smoothEuler G (spinPointRotation s y) := by
  have hd := hG.differentiable_cliffordCoordinates (spinPointRotation s y)
  have hR : HasFDerivAt (spinPointRotation s) (spinPointRotation s : EuclideanPoint m →L[ℝ] EuclideanPoint m) y :=
    (spinPointRotation s : EuclideanPoint m →L[ℝ] EuclideanPoint m).hasFDerivAt
  have hcomp := hd.hasFDerivAt.comp y hR
  apply (euclideanCliffordCoordinateEquiv m).injective
  rw [cliffordCoordinates_smoothEuler_apply hcomp.differentiableAt, cliffordCoordinates_smoothEuler_apply hd]
  rw [show cliffordCoordinates (fun y' => G (spinPointRotation s y')) =
    cliffordCoordinates G ∘ spinPointRotation s from rfl, hcomp.fderiv]
  rfl

/-- **`W_c` commutes with rotations**: `W_c G = 0 ⇒ W_c [s G(s̄ y s) s̄] = 0`. -/
theorem waveletOp_spinRotateFun {G : EuclideanPoint m → EuclideanCliffordAlgebra m} (hG : CliffordSmooth G)
    {c : ℝ} (hW : waveletOp c G = 0) (s : spinGroup (euclideanQuadraticForm m)) :
    waveletOp c (spinRotateFun s G) = 0 := by
  funext y
  have hR := hG.comp_spinPointRotation s
  have hΔ : smoothLaplacian (spinRotateFun s G) y =
      spinSandwichLinearMap s (smoothLaplacian G (spinPointRotation s y)) := by
    rw [spinRotateFun_eq, smoothLaplacian_comp_linearMap_apply _ (hR.cliffordContDiff 2).contDiffAt,
      smoothLaplacian_comp_spinPointRotation]
  have hE : smoothEuler (spinRotateFun s G) y =
      spinSandwichLinearMap s (smoothEuler G (spinPointRotation s y)) := by
    rw [← smoothEuler_comp_spinPointRotation s hG, spinRotateFun_eq]
    simp only [smoothEuler, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smoothPartial_comp_linearMap_apply i _ (hR.differentiable_cliffordCoordinates y)]
  have h0 := congrFun hW (spinPointRotation s y)
  rw [waveletOp, Pi.zero_apply] at h0
  rw [waveletOp, hΔ, hE, Pi.zero_apply,
    show spinRotateFun s G y = spinSandwichLinearMap s (G (spinPointRotation s y)) from rfl,
    ← map_smul, ← map_add, ← map_add, h0, map_zero]

variable (P) in
/-- **The rotated dilated translates** of [BS01, §7], p. 16:
`ψ^{a,b,s}_{p,q,k}(x) = a^{−m/2} s ψ_{p,q,k}(s̄ (x − b) s / a) s̄`, `s ∈ Spin(m)`
(`ι_spinPointRotation_smul_sub`). -/
def twoSidedHermiteWaveletFamily (p q : ℕ) (a : ℝ) (b : EuclideanPoint m)
    (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (a ^ (-(m : ℝ) / 2)) • spinRotateFun s (twoSidedHermiteWavelet P p q) (a⁻¹ • (x - b))

/-- The argument of `ψ_{p,q,k}` in `ψ^{a,b,s}_{p,q,k}` is `s̄ (x − b) s / a`. -/
theorem ι_spinPointRotation_smul_sub (s : spinGroup (euclideanQuadraticForm m)) (a : ℝ)
    (b x : EuclideanPoint m) :
    ιₘ (spinPointRotation s (a⁻¹ • (x - b))) =
      a⁻¹ • (star (s : EuclideanCliffordAlgebra m) * (ιₘ x - ιₘ b) * s) := by
  rw [ι_spinPointRotation, map_smul, map_sub, mul_smul_comm, smul_mul_assoc]

variable (P) in
/-- `ψ^{√(2t),b,s}(x) = 2^{−m/4} t^{−m/4} [s ψ(s̄ y s) s̄]` at `y = (2t)^{−1/2}(x − b)`, `t > 0`. -/
theorem twoSidedHermiteWaveletFamily_sqrt_eq (p q : ℕ) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m)
    (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanPoint m) :
    twoSidedHermiteWaveletFamily P p q √(2 * t) b s x =
      ((2 : ℝ) ^ (-(m : ℝ) / 4) * t ^ (-(m : ℝ) / 4)) •
        spinRotateFun s (twoSidedHermiteWavelet P p q) (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) := by
  have h2t : 0 ≤ 2 * t := by positivity
  rw [twoSidedHermiteWaveletFamily, ← Real.mul_rpow (by norm_num) ht.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul h2t, ← Real.rpow_neg_one, ← Real.rpow_mul h2t]
  congr 2 <;> ring_nf

variable (P) in
/-- `t^β ψ^{√(2t),b,s}(x) = 2^{−m/4} t^{β − m/4} [s ψ(s̄ y s) s̄]`, `t > 0`. -/
theorem rpow_smul_twoSidedHermiteWaveletFamily_sqrt_eq (p q : ℕ) (β : ℝ) {t : ℝ} (ht : 0 < t)
    (b : EuclideanPoint m) (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanPoint m) :
    t ^ β • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x =
      ((2 : ℝ) ^ (-(m : ℝ) / 4) * t ^ (β - (m : ℝ) / 4)) •
        spinRotateFun s (twoSidedHermiteWavelet P p q) (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) := by
  rw [twoSidedHermiteWaveletFamily_sqrt_eq P p q ht, smul_smul]
  congr 1
  rw [show β - (m : ℝ) / 4 = β + -(m : ℝ) / 4 by ring, Real.rpow_add ht]
  ring

/-- The rotated wavelet is smooth with `W_{m+k+p+q} = 0`. -/
theorem waveletOp_spinRotateFun_twoSidedHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) :
    CliffordSmooth (spinRotateFun s (twoSidedHermiteWavelet P p q)) ∧
      waveletOp ((m : ℝ) + k + p + q) (spinRotateFun s (twoSidedHermiteWavelet P p q)) = 0 := by
  have hW := waveletOp_twoSidedHermiteWavelet hP hΔ p q
  exact ⟨cliffordSmooth_spinRotateFun hW.1 s, waveletOp_spinRotateFun hW.1 hW.2 s⟩

/-- **The heat equation for `ψ^{√(2t),b,s}`, with any power of `t`**:
`(∂_t − Δ)(t^β ψ^{√(2t),b,s}_{p,q,k}(x)) = ((β + (2p + 2q + m + 2k)/4)/t) t^β ψ^{√(2t),b,s}_{p,q,k}(x)`. -/
theorem hasDerivAt_rpow_smul_twoSidedHermiteWaveletFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (β : ℝ) {t : ℝ}
    (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (r ^ β • twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun x' => t ^ β • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x') x +
        ((β + (2 * (p : ℝ) + 2 * q + m + 2 * k) / 4) / t) •
          (t ^ β • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x))) t := by
  have hW := waveletOp_spinRotateFun_twoSidedHermiteWavelet hP hΔ p q s
  have key := hasDerivAt_rpow_smul_dilate_heat hW.1 hW.2 ((2 : ℝ) ^ (-(m : ℝ) / 4)) (β - (m : ℝ) / 4) ht b x
  refine (key.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with r hr
    rw [rpow_smul_twoSidedHermiteWaveletFamily_sqrt_eq P p q β hr]
  · rw [show (fun x' => t ^ β • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x') = fun x' =>
        ((2 : ℝ) ^ (-(m : ℝ) / 4) * t ^ (β - (m : ℝ) / 4)) •
          spinRotateFun s (twoSidedHermiteWavelet P p q) (((2 * t) ^ (-(1 : ℝ) / 2)) • (x' - b)) from
        funext fun x' => rpow_smul_twoSidedHermiteWaveletFamily_sqrt_eq P p q β ht b s x',
      rpow_smul_twoSidedHermiteWaveletFamily_sqrt_eq P p q β ht b s x]
    congr 3
    ring

/-- **The heat equation** ([BS01, §7], p. 16):
`(∂_t − Δ)(t^{−(2p+2q+m+2k)/4} ψ^{√(2t),b,s}_{p,q,k}(x)) = 0`, `t > 0`. -/
theorem hasDerivAt_twoSidedHermiteWaveletFamily_heat (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) {t : ℝ}
    (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (r ^ (-(2 * (p : ℝ) + 2 * q + m + 2 * k) / 4) •
        twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun x' => t ^ (-(2 * (p : ℝ) + 2 * q + m + 2 * k) / 4) •
        twoSidedHermiteWaveletFamily P p q √(2 * t) b s x') x)) t := by
  refine (hasDerivAt_rpow_smul_twoSidedHermiteWaveletFamily hP hΔ p q s _ ht b x).congr_deriv ?_
  rw [show (-(2 * (p : ℝ) + 2 * q + m + 2 * k) / 4 + (2 * (p : ℝ) + 2 * q + m + 2 * k) / 4) / t = 0 by ring,
    zero_smul, add_zero]

/-- **The modified heat equation** ([BS01, §7], p. 16):
`(∂_t − Δ_b − (m + 2(p + q + k))/(4t)) ψ^{√(2t),b,s}_{p,q,k}(x) = 0`, `t > 0`. -/
theorem hasDerivAt_twoSidedHermiteWaveletFamily_sqrt (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) {t : ℝ}
    (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteWaveletFamily P p q √(2 * t) b' s x) b +
        (((m : ℝ) + 2 * (p + q + k)) / (4 * t)) • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x)) t := by
  have hW := waveletOp_spinRotateFun_twoSidedHermiteWavelet hP hΔ p q s
  have key := hasDerivAt_rpow_smul_dilate_heat_right hW.1 hW.2 ((2 : ℝ) ^ (-(m : ℝ) / 4)) (-(m : ℝ) / 4) ht b x
  refine (key.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with r hr
    rw [twoSidedHermiteWaveletFamily_sqrt_eq P p q hr]
  · rw [show (fun b' => twoSidedHermiteWaveletFamily P p q √(2 * t) b' s x) = fun b' =>
        ((2 : ℝ) ^ (-(m : ℝ) / 4) * t ^ (-(m : ℝ) / 4)) •
          spinRotateFun s (twoSidedHermiteWavelet P p q) (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b')) from
        funext fun b' => twoSidedHermiteWaveletFamily_sqrt_eq P p q ht b' s x,
      twoSidedHermiteWaveletFamily_sqrt_eq P p q ht b s x]
    congr 3
    field_simp
    ring

/-! ## The umbrella wavelets -/

variable (P) in
/-- **The umbrella wavelets** of [BS01, §7], p. 16:
`Ψ(t, x₀; b, s; x) = exp(λ x₀) ψ^{√(2t),b,s}_{p,q,k}(x)`. -/
def twoSidedHermiteUmbrella (p q : ℕ) (lam t x₀ : ℝ) (b : EuclideanPoint m)
    (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  Real.exp (lam * x₀) • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x

variable (P) in
/-- `∂_{x₀} Ψ = λ Ψ`. -/
theorem hasDerivAt_twoSidedHermiteUmbrella_x₀ (p q : ℕ) (lam t x₀ : ℝ) (b : EuclideanPoint m)
    (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanPoint m) :
    HasDerivAt (fun y₀ => 𝔈 (twoSidedHermiteUmbrella P p q lam t y₀ b s x))
      (𝔈 (lam • twoSidedHermiteUmbrella P p q lam t x₀ b s x)) x₀ := by
  have h := (((hasDerivAt_id x₀).const_mul lam).exp).smul_const
    (𝔈 (twoSidedHermiteWaveletFamily P p q √(2 * t) b s x))
  convert h using 1
  · funext y₀
    simp only [twoSidedHermiteUmbrella, map_smul, id]
  · simp only [twoSidedHermiteUmbrella, map_smul, smul_smul, id, mul_one]
    rw [mul_comm]

/-- `b ↦ ψ^{a,b,s}(x)` is smooth. -/
theorem cliffordSmooth_twoSidedHermiteWaveletFamily_right (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (a : ℝ) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanPoint m) : CliffordSmooth fun b' => twoSidedHermiteWaveletFamily P p q a b' s x :=
  ((waveletOp_spinRotateFun_twoSidedHermiteWavelet hP hΔ p q s).1.comp_smul_sub a⁻¹ x).real_smul _

/-- **The `t`-derivative of the umbrella wavelets**, for any `λ`:
`∂_t Ψ = Δ_b Ψ + (1/(4t)) ∂_{x₀}Ψ + ((m + 2(p + q + k) − λ)/(4t)) Ψ`, `t > 0`. -/
theorem hasDerivAt_twoSidedHermiteUmbrella_t (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (lam : ℝ) {t : ℝ}
    (ht : 0 < t) (x₀ : ℝ) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (twoSidedHermiteUmbrella P p q lam r x₀ b s x))
      (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteUmbrella P p q lam t x₀ b' s x) b +
        (1 / (4 * t)) • (lam • twoSidedHermiteUmbrella P p q lam t x₀ b s x) +
        ((((m : ℝ) + 2 * (p + q + k)) - lam) / (4 * t)) • twoSidedHermiteUmbrella P p q lam t x₀ b s x)) t := by
  have h := (hasDerivAt_twoSidedHermiteWaveletFamily_sqrt hP hΔ p q s ht b x).const_smul (Real.exp (lam * x₀))
  have hL : smoothLaplacian (fun b' => twoSidedHermiteUmbrella P p q lam t x₀ b' s x) b =
      Real.exp (lam * x₀) • smoothLaplacian (fun b' => twoSidedHermiteWaveletFamily P p q √(2 * t) b' s x) b := by
    rw [show (fun b' => twoSidedHermiteUmbrella P p q lam t x₀ b' s x) =
        Real.exp (lam * x₀) • fun b' => twoSidedHermiteWaveletFamily P p q √(2 * t) b' s x from rfl,
      smoothLaplacian_real_smul (cliffordSmooth_twoSidedHermiteWaveletFamily_right hP hΔ p q _ s x), Pi.smul_apply]
  convert h using 1
  · funext r
    simp only [twoSidedHermiteUmbrella, map_smul, Pi.smul_apply]
  · rw [hL, ← map_smul]
    congr 1
    simp only [twoSidedHermiteUmbrella]
    field_simp
    module

/-- **The umbrella wavelets** ([BS01, §7], p. 16): for `λ = 2(p + q + k) + m`,
`(∂_t − Δ_b − (1/(4t)) ∂_{x₀}) Ψ = 0`, `t > 0`: whenever `D` is the `x₀`-derivative of `Ψ`,
`∂_t Ψ = Δ_b Ψ + (1/(4t)) D`. -/
theorem hasDerivAt_twoSidedHermiteUmbrella (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) {t : ℝ}
    (ht : 0 < t) (x₀ : ℝ) (b x : EuclideanPoint m) (D : EuclideanCliffordAlgebra m)
    (hD : HasDerivAt (fun y₀ => 𝔈 (twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q + k) + m) t y₀ b s x))
      (𝔈 D) x₀) :
    HasDerivAt (fun r => 𝔈 (twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q + k) + m) r x₀ b s x))
      (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q + k) + m) t x₀ b' s x) b +
        (1 / (4 * t)) • D)) t := by
  have hD' := (euclideanCliffordCoordinateEquiv m).injective
    (hD.unique (hasDerivAt_twoSidedHermiteUmbrella_x₀ P p q _ t x₀ b s x))
  refine (hasDerivAt_twoSidedHermiteUmbrella_t hP hΔ p q s _ ht x₀ b x).congr_deriv ?_
  rw [hD', show (((m : ℝ) + 2 * (p + q + k)) - (2 * ((p : ℝ) + q + k) + m)) / (4 * t) = 0 by ring, zero_smul,
    add_zero]

/-! ## The printed exponents of [BS01, §7], p. 16, for the rotated wavelets -/

/-- `ψ^{1,0,1}_{0,0,1}[x₁](e₁) ≠ 0`, the witness for the printed forms. -/
theorem twoSidedHermiteWaveletFamily_X_ne_zero (i : Fin m) :
    twoSidedHermiteWaveletFamily (CliffordPolynomial.ofMvPolynomial (MvPolynomial.X i)) 0 0 √(2 * (1 / 2)) 0 1
      ((spinPointRotation 1).symm (Pi.single i 1)) ≠ 0 := by
  rw [twoSidedHermiteWaveletFamily_sqrt_eq _ 0 0 (by norm_num), rpow_two_mul_half, one_smul, sub_zero]
  refine smul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
    (Real.rpow_pos_of_pos (by norm_num) _).ne') ?_
  simp only [spinRotateFun, ContinuousLinearEquiv.apply_symm_apply, OneMemClass.coe_one, star_one, one_mul,
    mul_one]
  exact gaussian_smul_realize_X_ne_zero i

/-- **The printed exponent `−(2p + 2q + m − 2k)/4` is wrong** ([BS01, §7], p. 16): for `P = x₁`,
`k = 1`, `p = q = 0`, `s = 1`, `t^{−(2p+2q+m−2k)/4} ψ^{√(2t),b,s}_{p,q,k}` does not solve the heat
equation; the exponent is `−(2p + 2q + m + 2k)/4` (`hasDerivAt_twoSidedHermiteWaveletFamily_heat`). -/
theorem not_forall_hasDerivAt_twoSidedHermiteWaveletFamily_heat_printed (hm : 0 < m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (t : ℝ), 0 < t →
      ∀ b x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 (r ^ (-(2 * (p : ℝ) + 2 * q + m - 2 * k) / 4) •
          twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
        (𝔈 (smoothLaplacian (fun x' => t ^ (-(2 * (p : ℝ) + 2 * q + m - 2 * k) / 4) •
          twoSidedHermiteWaveletFamily P p q √(2 * t) b s x') x)) t := by
  intro h
  set i : Fin m := ⟨0, hm⟩
  obtain ⟨hP, hΔ, -⟩ := ofMvPolynomial_X_facts i
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := h 1 _ hP hΔ 0 0 1 (1 / 2) ht 0 ((spinPointRotation 1).symm (Pi.single i 1))
  have h2 := hasDerivAt_rpow_smul_twoSidedHermiteWaveletFamily hP hΔ 0 0 1
    (-(2 * ((0 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ) + m - 2 * ((1 : ℕ) : ℝ)) / 4) ht 0
    ((spinPointRotation 1).symm (Pi.single i 1))
  have h3 := smul_eq_of_hasDerivAt_add (a := 0) (by rw [zero_smul, add_zero]; exact h1) h2
  rw [eq_comm, ← sub_eq_zero, ← sub_smul, smul_eq_zero, smul_eq_zero] at h3
  rcases h3 with h3 | h3 | h3
  · push_cast at h3
    linarith
  · exact (Real.rpow_pos_of_pos ht _).ne' h3
  · exact twoSidedHermiteWaveletFamily_X_ne_zero i h3

/-- **The printed coefficient `(m + 2(p + q − k))/(4t)` is wrong** ([BS01, §7], p. 16): for `P = x₁`,
`k = 1`, `p = q = 0`, `s = 1`; the coefficient is `(m + 2(p + q + k))/(4t)`
(`hasDerivAt_twoSidedHermiteWaveletFamily_sqrt`). -/
theorem not_forall_hasDerivAt_twoSidedHermiteWaveletFamily_sqrt_printed (hm : 0 < m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (t : ℝ), 0 < t →
      ∀ b x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 (twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
        (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteWaveletFamily P p q √(2 * t) b' s x) b +
          (((m : ℝ) + 2 * (p + q - k)) / (4 * t)) • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x)) t := by
  intro h
  set i : Fin m := ⟨0, hm⟩
  obtain ⟨hP, hΔ, -⟩ := ofMvPolynomial_X_facts i
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := h 1 _ hP hΔ 0 0 1 (1 / 2) ht 0 ((spinPointRotation 1).symm (Pi.single i 1))
  have h2 := hasDerivAt_twoSidedHermiteWaveletFamily_sqrt hP hΔ 0 0 1 ht 0 ((spinPointRotation 1).symm (Pi.single i 1))
  have h3 := smul_eq_of_hasDerivAt_add h1 h2
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h3
  rcases h3 with h3 | h3
  · push_cast at h3
    linarith
  · exact twoSidedHermiteWaveletFamily_X_ne_zero i h3

/-- **The printed exponent `(2(p + q − k) + m) x₀` of the umbrella wavelets is wrong**
([BS01, §7], p. 16): for `P = x₁`, `k = 1`, `p = q = 0`, `s = 1`, the umbrella wavelets with
`λ = 2(p + q − k) + m` do not satisfy `(∂_t − Δ_b − (1/(4t)) ∂_{x₀}) Ψ = 0`; the exponent is
`2(p + q + k) + m` (`hasDerivAt_twoSidedHermiteUmbrella`). -/
theorem not_forall_hasDerivAt_twoSidedHermiteUmbrella_printed (hm : 0 < m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (t : ℝ), 0 < t →
      ∀ (x₀ : ℝ) (b x : EuclideanPoint m) (D : EuclideanCliffordAlgebra m),
      HasDerivAt (fun y₀ => 𝔈 (twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q - k) + m) t y₀ b s x)) (𝔈 D) x₀ →
      HasDerivAt (fun r => 𝔈 (twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q - k) + m) r x₀ b s x))
        (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q - k) + m) t x₀ b' s x) b +
          (1 / (4 * t)) • D)) t := by
  intro h
  set i : Fin m := ⟨0, hm⟩
  obtain ⟨hP, hΔ, -⟩ := ofMvPolynomial_X_facts i
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  set y := (spinPointRotation 1).symm (Pi.single i 1)
  set lam : ℝ := 2 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) + m
  have h1 := h 1 _ hP hΔ 0 0 1 (1 / 2) ht 0 0 y _
    (hasDerivAt_twoSidedHermiteUmbrella_x₀ _ 0 0 lam (1 / 2) 0 0 1 y)
  have h2 := hasDerivAt_twoSidedHermiteUmbrella_t hP hΔ 0 0 1 lam ht 0 0 y
  have h3 := smul_eq_of_hasDerivAt_add (a := 0) (by rw [zero_smul, add_zero]; exact h1) h2
  rw [eq_comm, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h3
  rcases h3 with h3 | h3
  · simp only [lam] at h3
    push_cast at h3
    linarith
  · rw [twoSidedHermiteUmbrella, smul_eq_zero] at h3
    exact h3.elim (Real.exp_pos _).ne' (twoSidedHermiteWaveletFamily_X_ne_zero i)

end CliffordAnalysis
