/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselTransform
public import ClassicalAnalysis.Gaussian.GaussianHarmonicMoments

/-!
# The Fourier–Bessel spectrum of the Clifford–Hermite functions

[BDeSS10, §4, p. 722].  The generalized Clifford–Hermite functions
`φ_{s,P}(x) = e^{−|x|²/2} H_{s,m,k}(√2 x) P(√2 x)` (`cliffordHermiteFunction`,
`Spherical/CliffordHermiteFunctions.lean`), `P` an inner spherical monogenic of degree `k`, are
eigenfunctions of the Fourier–Bessel transform `𝓕_bes` of `Transform/FourierBesselTransform.lean`:

`𝓕_bes φ_{s,P} = μ_{s,k} φ_{s,P}`,  `μ_{s,k} = μ_k ε(s, k)`,

with, `n = ⌊k/2⌋` and `ν₁ = (m − 1)/2`,
`μ_k = Γ(ν₁)(2n)!/(n! Γ(n + ν₁) 4ⁿ)` for even `k`, `μ_k = −Γ(ν₁)(2n + 1)!/(2 n! Γ(n + ν₁ + 1) 4ⁿ)`
for odd `k` (`fourierBesselEigenBase`, the forms of `eigenvalue_pochhammer_even`,
`eigenvalue_pochhammer_odd` in `ClassicalAnalysis/SpecialFunctions/EvenDimensionGammaProducts.lean`), and the sign
`ε(s, k) = (−1)^{⌊s/2⌋}`, times `−1` when `s` and `k` are both odd (`fourierBesselSign`).

The proof:

* **parity and the creation operator** — `φ_{s,P}(−x) = (−1)^{s+k} φ_{s,P}(x)` and, since
  `φ_{s+1} = −2^{−1/2}(∂ − x)φ_s`, Propositions 1–2 give `𝓕_bes(∂ − x) = (∂ − x) S 𝓕_bes`, hence
  `𝓕_bes φ_{s+1} = (−1)^{s+k} c φ_{s+1}` when `𝓕_bes φ_s = c φ_s`;
* **the base case `s = 0`** — `g = 𝓕_bes φ_0` satisfies `(x + ∂)g = 0` and `Γg = −kg`, so
  `v = e^{|ξ|²/2} g` is monogenic with `Γv = −kv`, hence `Ev = kv` and `v(tξ) = tᵏ v(ξ)`.  On the
  other side `J(x ∧ tξ) = Φ_ν(t²|x ∧ ξ|²) + t Φ_{ν+1}(t²|x ∧ ξ|²)/(m − 1) (x ∧ ξ)`; by the Taylor
  bound of the Bessel profiles and the Gaussian moments of the harmonic homogeneous `P(√2 x)`
  (`ClassicalAnalysis/Gaussian/GaussianHarmonicMoments.lean`), `∫ J(x ∧ tξ) φ_0(x) dx` is
  `tᵏ μ_k (2π)^{m/2} P(√2 ξ) + O(t^{k+1})`, and `t → 0⁺` gives `v(ξ) = μ_k P(√2 ξ)`.

## Main results

* `schwartzReflect_cliffordHermiteFunction` — `S φ_{s,P} = (−1)^{s+k} φ_{s,P}`.
* `fourierBesselC_cliffordHermiteFunction_succ` — the step `s → s + 1`.
* `isHarmonicHomogeneous_sqrtTwoRealizeC`, `sum_cliffordMulC_fderiv_sqrtTwoRealizeC` — `P(√2 x)`
  is harmonic, homogeneous of degree `k` and monogenic.
* `fourierBesselExpHalf_smul` — `v(tξ) = tᵏ v(ξ)`.
* `norm_integral_besselProfile_sub_sum_le` — the Taylor bound against Gaussian moments;
  `integral_wedgeNormSq_pow_mul_gaussian_smul_even`,
  `integral_wedgeNormSq_pow_mul_gaussian_smul_wedge_odd`
  — the moments of degree `k`; `norm_integral_fourierBesselKernel_sub_le` — the expansion of the
  kernel integral at `tξ`, `t → 0⁺`.
* `fourierBesselC_cliffordHermiteFunction_zero` — `𝓕_bes φ_{0,P} = μ_k φ_{0,P}`.
* `fourierBesselC_cliffordHermiteFunction` — **the spectrum** `𝓕_bes φ_{s,P} = μ_{s,k} φ_{s,P}`;
  `fourierBesselC_cliffordHermiteFunction_even_even`, `_even_odd`, `_odd_even`, `_odd_odd` — the
  four forms of the paper: `(−1)ᵖ μ_k` for `s = 2p`, and for `s = 2p + 1` `(−1)ᵖ μ_k` (`k` even),
  `(−1)^{p+1} μ_k` (`k` odd).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The eigenvalues -/

/-- The eigenvalue of `𝓕_bes` on `φ_{0,P}`, `P` of degree `k`, `n = ⌊k/2⌋`:
`Γ((m − 1)/2)(2n)!/(n! Γ(n + (m − 1)/2) 4ⁿ)` for even `k`,
`−Γ((m − 1)/2)(2n + 1)!/(2 n! Γ(n + (m − 1)/2 + 1) 4ⁿ)` for odd `k`. -/
def fourierBesselEigenBase (m k : ℕ) : ℝ :=
  if Even k then
    Real.Gamma (((m : ℝ) - 1) / 2) * ((2 * (k / 2)).factorial : ℝ) /
      (((k / 2).factorial : ℝ) * Real.Gamma (((k / 2 : ℕ) : ℝ) + ((m : ℝ) - 1) / 2) * 4 ^ (k / 2))
  else
    -(Real.Gamma (((m : ℝ) - 1) / 2) * ((2 * (k / 2) + 1).factorial : ℝ) /
      (2 * ((k / 2).factorial : ℝ) * Real.Gamma (((k / 2 : ℕ) : ℝ) + ((m : ℝ) - 1) / 2 + 1) *
        4 ^ (k / 2)))

/-- The sign `(−1)^{⌊s/2⌋}`, times `−1` when `s` and `k` are both odd. -/
def fourierBesselSign (s k : ℕ) : ℝ := (-1) ^ (s / 2) * (if Odd s ∧ Odd k then -1 else 1)

/-- **The eigenvalue of `𝓕_bes` on `φ_{s,P}`**, `P` of degree `k`. -/
def fourierBesselEigen (m s k : ℕ) : ℝ := fourierBesselEigenBase m k * fourierBesselSign s k

/-- `μ_{2n} = Γ((m − 1)/2)(2n)!/(n! Γ(n + (m − 1)/2) 4ⁿ)`. -/
theorem fourierBesselEigenBase_even (m n : ℕ) :
    fourierBesselEigenBase m (2 * n) =
      Real.Gamma (((m : ℝ) - 1) / 2) * ((2 * n).factorial : ℝ) /
        ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ((m : ℝ) - 1) / 2) * 4 ^ n) := by
  have h : 2 * n / 2 = n := by omega
  simp [fourierBesselEigenBase, h]

/-- `μ_{2n+1} = −Γ((m − 1)/2)(2n + 1)!/(2 n! Γ(n + (m − 1)/2 + 1) 4ⁿ)`. -/
theorem fourierBesselEigenBase_odd (m n : ℕ) :
    fourierBesselEigenBase m (2 * n + 1) =
      -(Real.Gamma (((m : ℝ) - 1) / 2) * ((2 * n + 1).factorial : ℝ) /
        (2 * (n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ((m : ℝ) - 1) / 2 + 1) * 4 ^ n)) := by
  have h : (2 * n + 1) / 2 = n := by omega
  have ho : ¬Even (2 * n + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one n)
  simp only [fourierBesselEigenBase, h, ho, ite_false]

/-- `ε(0) = 1`. -/
theorem fourierBesselSign_zero (k : ℕ) : fourierBesselSign 0 k = 1 := by
  simp [fourierBesselSign]

/-- `ε(s + 1) = (−1)^{s+k} ε(s)`. -/
theorem fourierBesselSign_succ (s k : ℕ) :
    fourierBesselSign (s + 1) k = (-1) ^ (s + k) * fourierBesselSign s k := by
  have e : ∀ p : ℕ, ¬Odd (2 * p) := fun p => Nat.not_odd_iff_even.2 (even_two_mul p)
  have e' : ∀ p : ℕ, ¬Odd (2 * p + 1 + 1) := fun p => by
    rw [show 2 * p + 1 + 1 = 2 * (p + 1) by ring]; exact e _
  have o : ∀ p : ℕ, Odd (2 * p + 1) := odd_two_mul_add_one
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · have h1 : (2 * p + 1) / 2 = p := by omega
    have h2 : 2 * p / 2 = p := by omega
    simp [fourierBesselSign, h1, h2, pow_add, pow_mul, e, o]
  · have h1 : (2 * p + 1) / 2 = p := by omega
    have h2 : 2 * p / 2 = p := by omega
    simp [fourierBesselSign, h1, h2, pow_add, pow_mul, e, o]
  · have h1 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
    have h2 : (2 * p + 1) / 2 = p := by omega
    simp [fourierBesselSign, h1, h2, pow_add, pow_mul, e, e', o, pow_succ]
  · have h1 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
    have h2 : (2 * p + 1) / 2 = p := by omega
    simp [fourierBesselSign, h1, h2, pow_add, pow_mul, e', o, pow_succ]

/-! ## Parity and the creation operator -/

/-- `φ_{s+1} = −2^{−1/2} (∂ − x) φ_s` on the smooth side. -/
theorem toSmoothC_cliffordHermiteFunction_succ (s : ℕ) (P : CliffordPolynomial m) :
    toSmoothC (cliffordHermiteFunction m (s + 1) P) = (-(√2 : ℂ)⁻¹) •
      ((smoothDiracWeylC m).dirac (toSmoothC (cliffordHermiteFunction m s P)) -
        (smoothDiracWeylC m).pos (toSmoothC (cliffordHermiteFunction m s P))) := by
  have hc := dirac_sub_pos_cliffordHermiteFunction s P
  have hne : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [← toSmoothC_dirac, ← toSmoothC_pos, ← map_sub, ← LinearMap.sub_apply, hc, map_neg,
    map_smul, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- `φ_{s+1} = −2^{−1/2} (∂ − x) φ_s`. -/
theorem cliffordHermiteFunction_succ_eq (s : ℕ) (P : CliffordPolynomial m) :
    cliffordHermiteFunction m (s + 1) P = (-(√2 : ℂ)⁻¹) •
      ((schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) -
        (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P)) := by
  have hc := dirac_sub_pos_cliffordHermiteFunction s P
  have hne : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [← LinearMap.sub_apply, hc, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne,
    one_smul]

/-- `S (∂ − x) = −(∂ − x) S` on smooth functions. -/
theorem smoothReflectC_dirac_sub_pos (g : cliffordSmoothFun m) :
    smoothReflectC ((smoothDiracWeylC m).dirac g - (smoothDiracWeylC m).pos g) =
      -((smoothDiracWeylC m).dirac (smoothReflectC g) -
        (smoothDiracWeylC m).pos (smoothReflectC g)) := by
  rw [map_sub, smoothReflectC_dirac, smoothReflectC_pos]
  abel

section Homogeneous

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
include hP

/-- **Parity of the Clifford–Hermite functions**: `φ_{s,P}(−x) = (−1)^{s+k} φ_{s,P}(x)`. -/
theorem schwartzReflect_cliffordHermiteFunction (s : ℕ) :
    schwartzReflect m (cliffordHermiteFunction m s P) =
      ((-1 : ℂ) ^ (s + k)) • cliffordHermiteFunction m s P := by
  induction s with
  | zero =>
    refine SchwartzMap.ext fun x => ?_
    rw [schwartzReflect_apply, smul_apply, cliffordHermiteFunction_apply,
      cliffordHermiteFunction_apply, cliffordHermite_zero, norm_neg]
    have hx : (fun j => √2 * (-x) j) = (-1 : ℝ) • fun j => √2 * x j := by
      funext j; simp
    rw [hx, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul, smul_comm, zero_add,
      ← Complex.coe_smul]
    push_cast
    rfl
  | succ s ih =>
    refine toSmoothC_injective ?_
    rw [toSmoothC_schwartzReflect, map_smul, toSmoothC_cliffordHermiteFunction_succ, map_smul,
      smoothReflectC_dirac_sub_pos, ← toSmoothC_schwartzReflect, ih, map_smul, map_smul, map_smul]
    rw [show s + 1 + k = (s + k) + 1 by ring, pow_succ]
    module

end Homogeneous

/-! ## From `φ_s` to `φ_{s+1}` -/

/-- **The Fourier–Bessel transform and the creation operator**: if `S φ_s = (−1)^{s+k} φ_s` and
`𝓕_bes φ_s = c φ_s`, then `𝓕_bes φ_{s+1} = (−1)^{s+k} c φ_{s+1}`. -/
theorem fourierBesselC_cliffordHermiteFunction_succ (hm : 2 ≤ m) {k s : ℕ}
    {P : CliffordPolynomial m}
    (hS : schwartzReflect m (cliffordHermiteFunction m s P) =
      ((-1 : ℂ) ^ (s + k)) • cliffordHermiteFunction m s P) {c : ℂ}
    (hc : fourierBesselC hm (cliffordHermiteFunction m s P) =
      c • toSmoothC (cliffordHermiteFunction m s P)) :
    fourierBesselC hm (cliffordHermiteFunction m (s + 1) P) =
      ((-1 : ℂ) ^ (s + k) * c) • toSmoothC (cliffordHermiteFunction m (s + 1) P) := by
  have hR : smoothReflectC (fourierBesselC hm (cliffordHermiteFunction m s P)) =
      ((-1 : ℂ) ^ (s + k) * c) • toSmoothC (cliffordHermiteFunction m s P) := by
    rw [← fourierBesselC_reflect, hS, map_smul, hc, smul_smul]
  conv_lhs => rw [cliffordHermiteFunction_succ_eq]
  rw [map_smul, map_sub, fourierBesselC_dirac, fourierBesselC_pos, hR,
    toSmoothC_cliffordHermiteFunction_succ, map_smul, map_smul]
  module

/-! ## The polynomial factor of `φ_{0,P}` -/

variable (m) in
/-- The polynomial factor `P(√2 x)` of `φ_{0,P}(x) = e^{−|x|²/2} P(√2 x)`, in `ℂ_m`. -/
def sqrtTwoRealizeC (P : CliffordPolynomial m) (x : E) : CliffordCoordVec m :=
  cliffordC m (cliffordPolynomialRealize m P (fun j => √2 * x j))

/-- `φ_{0,P}(x) = e^{−|x|²/2} P(√2 x)`. -/
theorem cliffordHermiteFunction_zero_apply (P : CliffordPolynomial m) (x : E) :
    cliffordHermiteFunction m 0 P x = Real.exp (-‖x‖ ^ 2 / 2) • sqrtTwoRealizeC m P x := by
  rw [cliffordHermiteFunction_apply, cliffordHermite_zero]
  rfl

/-- A real polynomial evaluated at `√2 x` has temperate growth. -/
theorem hasTemperateGrowth_eval_sqrtTwo (p : MvPolynomial (Fin m) ℝ) :
    (fun x : E => MvPolynomial.eval (fun j => √2 * x j) p).HasTemperateGrowth := by
  simpa using
    hasTemperateGrowth_eval_comp_real E (fun j => √2 • (EuclideanSpace.proj j : E →L[ℝ] ℝ)) p

/-- `x ↦ P(√2 x)` has temperate growth. -/
theorem hasTemperateGrowth_sqrtTwoRealizeC (P : CliffordPolynomial m) :
    (sqrtTwoRealizeC m P).HasTemperateGrowth := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    have h : sqrtTwoRealizeC m (a ⊗ₜ p) =
        fun x => MvPolynomial.eval (fun j => √2 * x j) p • cliffordC m a := funext fun x => by
      rw [sqrtTwoRealizeC, ← map_smul]
      rfl
    rw [h]
    exact (hasTemperateGrowth_eval_sqrtTwo p).smul (Function.HasTemperateGrowth.const _)
  | add P Q hP hQ =>
    have h : sqrtTwoRealizeC m (P + Q) = fun x => sqrtTwoRealizeC m P x + sqrtTwoRealizeC m Q x :=
      funext fun x => by simp [sqrtTwoRealizeC, map_add]
    rw [h]
    exact hP.add hQ

/-- `P(√2 · t x) = tᵏ P(√2 x)` for `P` homogeneous of degree `k`. -/
theorem sqrtTwoRealizeC_smul {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (t : ℝ) (x : E) :
    sqrtTwoRealizeC m P (t • x) = t ^ k • sqrtTwoRealizeC m P x := by
  have hx : (fun j => √2 * (t • x) j) = t • fun j => √2 * x j := by
    funext j; simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]; ring
  rw [sqrtTwoRealizeC, hx, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul]
  rfl

variable (m) in
/-- `x ↦ P(√2 x)` as a smooth function, `e^{|x|²/2} φ_{0,P}`. -/
def sqrtTwoRealizeSmooth (P : CliffordPolynomial m) : cliffordSmoothFun m :=
  smoothRadialMulC _ contDiff_exp_half (toSmoothC (cliffordHermiteFunction m 0 P))

/-- `sqrtTwoRealizeSmooth m P` is `x ↦ P(√2 x)`. -/
theorem coe_sqrtTwoRealizeSmooth (P : CliffordPolynomial m) :
    (sqrtTwoRealizeSmooth m P : E → CliffordCoordVec m) = sqrtTwoRealizeC m P := funext fun x => by
  change ((Real.exp (‖x‖ ^ 2 / 2) : ℝ) : ℂ) • cliffordHermiteFunction m 0 P x = _
  rw [cliffordHermiteFunction_zero_apply, Complex.coe_smul, smul_smul, ← Real.exp_add,
    show ‖x‖ ^ 2 / 2 + -‖x‖ ^ 2 / 2 = 0 by ring, Real.exp_zero, one_smul]

/-- The Laplacian on smooth functions, pointwise: `Δg(ξ) = ∑ⱼ ∂ⱼ∂ⱼ g(ξ)`. -/
theorem smoothDiracWeylC_laplacian_apply (g : cliffordSmoothFun m) (ξ : E) :
    (smoothDiracWeylC m).laplacian g ξ =
      ∑ j : Fin m, fderiv ℝ (fun y => fderiv ℝ g y (unitVec j)) ξ (unitVec j) := by
  simp only [WeylSystem.laplacian, LinearMap.sum_apply, mul_apply_eq_comp,
    cliffordSmoothFun.sum_apply]
  rfl

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
include hP

/-- `∂[P(√2 x)] = 0`. -/
theorem dirac_sqrtTwoRealizeSmooth : (smoothDiracWeylC m).dirac (sqrtTwoRealizeSmooth m P) = 0 := by
  have hPm := ((mem_homogeneousMonogenicSubmodule P).1 hP).2
  rw [sqrtTwoRealizeSmooth, smoothDiracWeylC_dirac_expHalf, ← toSmoothC_pos, ← toSmoothC_dirac,
    ← map_add, add_comm, ← LinearMap.add_apply, dirac_add_pos_cliffordHermiteFunction_zero hPm,
    map_zero, map_zero]

/-- **`x ↦ P(√2 x)` is harmonic and homogeneous of degree `k`**. -/
theorem isHarmonicHomogeneous_sqrtTwoRealizeC : IsHarmonicHomogeneous k (sqrtTwoRealizeC m P) where
  hasTemperateGrowth := hasTemperateGrowth_sqrtTwoRealizeC P
  homogeneous := sqrtTwoRealizeC_smul ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  harmonic x := by
    have h := (smoothDiracWeylC m).dirac_mul_dirac
    have h0 : (smoothDiracWeylC m).laplacian (sqrtTwoRealizeSmooth m P) = 0 := by
      rw [← neg_neg (smoothDiracWeylC m).laplacian, ← h, LinearMap.neg_apply, mul_apply_eq_comp,
        dirac_sqrtTwoRealizeSmooth hP, map_zero, neg_zero]
    have h1 := congrArg (fun g : cliffordSmoothFun m => g x) h0
    simp only [smoothDiracWeylC_laplacian_apply, coe_sqrtTwoRealizeSmooth,
      cliffordSmoothFun.zero_apply] at h1
    exact h1

/-- **`∑ⱼ eⱼ ∂ⱼ[P(√2 ·)](ξ) = 0`**. -/
theorem sum_cliffordMulC_fderiv_sqrtTwoRealizeC (ξ : E) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
      (fderiv ℝ (sqrtTwoRealizeC m P) ξ (unitVec j)) = 0 := by
  have h := congrArg (fun g : cliffordSmoothFun m => g ξ) (dirac_sqrtTwoRealizeSmooth hP)
  simp only [smoothDiracWeylC_dirac_apply, coe_sqrtTwoRealizeSmooth,
    cliffordSmoothFun.zero_apply] at h
  exact h

end Monogenic

/-! ## The transform of `φ_{0,P}` on the smooth side -/

variable (m) in
/-- `v = e^{|ξ|²/2} 𝓕_bes φ_0`. -/
def fourierBesselExpHalf (hm : 2 ≤ m) (P : CliffordPolynomial m) : cliffordSmoothFun m :=
  smoothRadialMulC _ contDiff_exp_half (fourierBesselC hm (cliffordHermiteFunction m 0 P))

section BaseSmooth

variable (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
  (hP : P ∈ homogeneousMonogenicSubmodule m k)
include hP

/-- **`(x + ∂) 𝓕_bes φ_0 = 0`**, from `(∂ + x)φ_0 = 0`, Propositions 1–2 and the parity of `φ_0`. -/
theorem pos_add_dirac_fourierBesselC_zero :
    (smoothDiracWeylC m).pos (fourierBesselC hm (cliffordHermiteFunction m 0 P)) +
      (smoothDiracWeylC m).dirac (fourierBesselC hm (cliffordHermiteFunction m 0 P)) = 0 := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have h0 := congrArg (fourierBesselC hm) (dirac_add_pos_cliffordHermiteFunction_zero hPm)
  rw [LinearMap.add_apply, map_add, fourierBesselC_dirac, fourierBesselC_pos,
    ← fourierBesselC_reflect, schwartzReflect_cliffordHermiteFunction hPh, map_smul, map_zero,
    map_smul, map_smul, ← neg_add, neg_eq_zero, ← smul_add, smul_eq_zero] at h0
  exact h0.resolve_left (pow_ne_zero _ (by norm_num))

/-- **`Γ 𝓕_bes φ_0 = −k 𝓕_bes φ_0`**. -/
theorem gamma_fourierBesselC_zero :
    (smoothDiracWeylC m).gamma (fourierBesselC hm (cliffordHermiteFunction m 0 P)) =
      (-(k : ℂ)) • fourierBesselC hm (cliffordHermiteFunction m 0 P) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  rw [← fourierBesselC_gamma, gamma_cliffordHermiteFunction hPh hPm 0, map_smul]
  simp [cliffordHermiteGammaEigenvalue]

/-- `∂v = 0`. -/
theorem dirac_fourierBesselExpHalf :
    (smoothDiracWeylC m).dirac (fourierBesselExpHalf m hm P) = 0 := by
  rw [fourierBesselExpHalf, smoothDiracWeylC_dirac_expHalf, pos_add_dirac_fourierBesselC_zero hm hP,
    map_zero]

/-- **`E v = k v`**, from `x∂ = −E − Γ`, `∂v = 0` and `Γv = −kv`. -/
theorem euler_fourierBesselExpHalf :
    (smoothDiracWeylC m).euler (fourierBesselExpHalf m hm P) =
      (k : ℂ) • fourierBesselExpHalf m hm P := by
  have h := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T (fourierBesselExpHalf m hm P))
    (smoothDiracWeylC m).pos_mul_dirac
  simp only [mul_apply_eq_comp, dirac_fourierBesselExpHalf hm hP, map_zero, LinearMap.sub_apply,
    LinearMap.neg_apply] at h
  have hG : (smoothDiracWeylC m).gamma (fourierBesselExpHalf m hm P) =
      (-(k : ℂ)) • fourierBesselExpHalf m hm P := by
    rw [fourierBesselExpHalf, smoothDiracWeylC_gamma_radialMul, gamma_fourierBesselC_zero hm hP,
      map_smul]
  rw [hG] at h
  rw [← sub_eq_zero, ← neg_eq_zero]
  convert h.symm using 1
  module

/-- **`v(tξ) = tᵏ v(ξ)`** for `t > 0`. -/
theorem fourierBesselExpHalf_smul {t : ℝ} (ht : 0 < t) (ξ : E) :
    fourierBesselExpHalf m hm P (t • ξ) = ((t ^ k : ℝ) : ℂ) • fourierBesselExpHalf m hm P ξ := by
  refine cliffordSmoothFun_homogeneous_of_euler (fun η => ?_) ht ξ
  rw [← smoothDiracWeylC_euler_apply, euler_fourierBesselExpHalf hm hP]
  rfl

omit hP in
/-- `𝓕_bes φ_0 (ξ) = e^{−|ξ|²/2} v(ξ)`. -/
theorem fourierBesselC_zero_eq_exp_smul (ξ : E) :
    fourierBesselC hm (cliffordHermiteFunction m 0 P) ξ =
      Real.exp (-‖ξ‖ ^ 2 / 2) • fourierBesselExpHalf m hm P ξ := by
  change _ = Real.exp (-‖ξ‖ ^ 2 / 2) • (((Real.exp (‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) • _)
  rw [Complex.coe_smul, smul_smul, ← Real.exp_add,
    show -‖ξ‖ ^ 2 / 2 + ‖ξ‖ ^ 2 / 2 = 0 by ring, Real.exp_zero, one_smul]

/-- **`𝓕_bes φ_0 (tξ) = e^{−t²|ξ|²/2} tᵏ v(ξ)`** for `t > 0`. -/
theorem fourierBesselC_zero_smul {t : ℝ} (ht : 0 < t) (ξ : E) :
    fourierBesselC hm (cliffordHermiteFunction m 0 P) (t • ξ) =
      (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) * t ^ k) • fourierBesselExpHalf m hm P ξ := by
  rw [fourierBesselC_zero_eq_exp_smul, fourierBesselExpHalf_smul hm hP ht, Complex.coe_smul,
    smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]

end BaseSmooth

/-! ## The Taylor expansion of the kernel against Gaussian moments -/

/-- `|x ∧ ξ|²` is a polynomial of degree `≤ 2` in `x`. -/
theorem isPolyDegLE_wedgeNormSq (ξ : E) : IsPolyDegLE 2 fun x : E => wedgeNormSq x ξ :=
  ((isPolyDegLE_norm_sq.mul (IsPolyDegLE.const 0 (‖ξ‖ ^ 2))).sub
    ((IsPolyDegLE.inner ξ).pow 2)).congr fun x => by rw [wedgeNormSq]

/-- `|x ∧ tξ|² = t² |x ∧ ξ|²`. -/
theorem wedgeNormSq_smul_right (t : ℝ) (x ξ : E) : wedgeNormSq x (t • ξ) = t ^ 2 *
    wedgeNormSq x ξ := by
  simp only [wedgeNormSq, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]
  ring

/-- `|x ∧ ξ|² ≤ |x|²|ξ|²`. -/
theorem wedgeNormSq_le (x ξ : E) : wedgeNormSq x ξ ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
  rw [wedgeNormSq]; nlinarith [sq_nonneg ⟪x, ξ⟫]

/-- **The Taylor bound against a Gaussian moment**: for `Y` of temperate growth, `μ ≥ −1/2` and
`J ∈ ℕ` there is `C` with
`‖∫ Φ_μ(t²|x ∧ ξ|²) γ Y − ∑_{j<J} c_j t^{2j} ∫ |x ∧ ξ|^{2j} γ Y‖ ≤ C t^{2J}` for all `t`. -/
theorem norm_integral_besselProfile_sub_sum_le {μ : ℝ} (hμ : -1 / 2 ≤ μ) (J : ℕ) (ξ : E)
    {Y : E → CliffordCoordVec m} (hY : Y.HasTemperateGrowth) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ,
      ‖(∫ x, (besselProfile μ (t ^ 2 * wedgeNormSq x ξ) * Real.exp (-‖x‖ ^ 2 / 2)) • Y x) -
        ∑ j ∈ range J, (besselProfileCoeff μ j * t ^ (2 * j)) •
          ∫ x, (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) • Y x‖ ≤ C * t ^ (2 * J) := by
  obtain ⟨C₀, hC₀, hT⟩ := abs_besselProfile_sub_sum_le hμ J
  have hB : IsPolyDegLE (J * 2) fun x : E => (‖x‖ ^ 2 * ‖ξ‖ ^ 2) ^ J :=
    (isPolyDegLE_norm_sq.mul (IsPolyDegLE.const 0 (‖ξ‖ ^ 2))).pow J
  have hBi := (integrable_mul_gaussian_smul hB.hasTemperateGrowth hY).norm
  refine ⟨C₀ * ∫ x, ‖((‖x‖ ^ 2 * ‖ξ‖ ^ 2) ^ J * Real.exp (-‖x‖ ^ 2 / 2)) • Y x‖,
    mul_nonneg hC₀ (integral_nonneg fun _ => norm_nonneg _), fun t => ?_⟩
  have hq : ∀ j, Integrable fun x => (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) •
      Y x := fun j =>
    integrable_mul_gaussian_smul (((isPolyDegLE_wedgeNormSq ξ).pow j).hasTemperateGrowth) hY
  have hΦ : Integrable fun x =>
      (besselProfile μ (t ^ 2 * wedgeNormSq x ξ) * Real.exp (-‖x‖ ^ 2 / 2)) • Y x :=
    integrable_mul_gaussian_smul (hasTemperateGrowth_besselProfile_comp hμ
      ((isPolyDegLE_wedgeNormSq ξ).const_mul (t ^ 2)).hasTemperateGrowth
      (fun x => mul_nonneg (sq_nonneg t) (wedgeNormSq_nonneg x ξ))) hY
  have hTi : Integrable fun x => ((∑ j ∈ range J, besselProfileCoeff μ j *
      (t ^ 2 * wedgeNormSq x ξ) ^ j) * Real.exp (-‖x‖ ^ 2 / 2)) • Y x := by
    refine integrable_mul_gaussian_smul
      (IsPolyDegLE.sum (d := J * 2) _ fun j hj => ?_).hasTemperateGrowth hY
    have hj' : j * 2 ≤ J * 2 := by have := Finset.mem_range.1 hj; omega
    exact ((((isPolyDegLE_wedgeNormSq ξ).const_mul (t ^ 2)).pow j).const_mul _).mono hj'
  have hsum : ∑ j ∈ range J, (besselProfileCoeff μ j * t ^ (2 * j)) •
      ∫ x, (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) • Y x =
      ∫ x, ((∑ j ∈ range J, besselProfileCoeff μ j * (t ^ 2 * wedgeNormSq x ξ) ^ j) *
        Real.exp (-‖x‖ ^ 2 / 2)) • Y x := by
    simp_rw [← integral_smul]
    rw [← integral_finsetSum _ fun j _ => ?_]
    swap
    · exact (hq j).smul (besselProfileCoeff μ j * t ^ (2 * j))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_mul, Finset.sum_smul, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  rw [hsum, ← integral_sub hΦ hTi]
  refine (norm_integral_le_of_norm_le (hBi.const_mul (C₀ * t ^ (2 * J)))
    (Filter.Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
  · rw [← sub_smul, ← sub_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : (0 : ℝ) ≤
        (‖x‖ ^ 2 * ‖ξ‖ ^ 2) ^ J)]
    have h1 := hT (t ^ 2 * wedgeNormSq x ξ) (mul_nonneg (sq_nonneg t) (wedgeNormSq_nonneg x ξ))
    have h2 : (t ^ 2 * wedgeNormSq x ξ) ^ J ≤ t ^ (2 * J) * (‖x‖ ^ 2 * ‖ξ‖ ^ 2) ^ J := by
      rw [mul_pow, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wedgeNormSq_nonneg x ξ)
          (wedgeNormSq_le x ξ) J)
        (by positivity)
    have h3 : |besselProfile μ (t ^ 2 * wedgeNormSq x ξ) -
        ∑ j ∈ range J, besselProfileCoeff μ j * (t ^ 2 * wedgeNormSq x ξ) ^ j| ≤
        C₀ * t ^ (2 * J) * (‖x‖ ^ 2 * ‖ξ‖ ^ 2) ^ J := by
      rw [mul_assoc]; exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀)
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-‖x‖ ^ 2 / 2)).le
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (Y x))
    calc _ ≤ _ := h5
      _ = _ := by ring
  · rw [integral_const_mul]
    ring

/-! ## Moments against the bivector part -/

variable (m) in
/-- `x ↦ (x ∧ ξ) P(√2 x)`. -/
def wedgeSqrtTwoRealizeC (P : CliffordPolynomial m) (ξ x : E) : CliffordCoordVec m :=
  cliffordMulC (euclideanWedge x ξ) (sqrtTwoRealizeC m P x)

/-- `x ↦ (x ∧ ξ) P(√2 x)` has temperate growth. -/
theorem hasTemperateGrowth_wedgeSqrtTwoRealizeC (P : CliffordPolynomial m) (ξ : E) :
    (wedgeSqrtTwoRealizeC m P ξ).HasTemperateGrowth := by
  have h := (cliffordCoordMulR m).bilinear_hasTemperateGrowth
    ((euclideanWedgeCL m).flip ξ).hasTemperateGrowth (hasTemperateGrowth_sqrtTwoRealizeC P)
  convert h using 1
  funext x
  rw [cliffordCoordMulR_apply, ContinuousLinearMap.flip_apply, euclideanWedgeCL_apply,
    cliffordCoordMul_cliffordC_left]
  rfl

/-- `(x ∧ ξ) w = ∑ᵢ xᵢ eᵢ ξ w + ⟨x, ξ⟩ w`. -/
theorem cliffordMulC_euclideanWedge (x ξ : E) (w : CliffordCoordVec m) :
    cliffordMulC (euclideanWedge x ξ) w =
      ∑ i, ⟪x, unitVec i⟫ • cliffordMulC (euclideanCliffordGenerator i * euclideanVec ξ) w +
        ⟪x, ξ⟫ • w := by
  rw [euclideanWedge_eq, cliffordMulC_add, ← cliffordMulC_mul, Algebra.algebraMap_eq_smul_one,
    cliffordMulC_smul, cliffordMulC_one, add_apply,
    ContinuousLinearMap.comp_apply, ← sum_smul_cliffordMulC, smul_apply,
    ContinuousLinearMap.id_apply, Complex.coe_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_unitVec, Complex.coe_smul, ← cliffordMulC_mul, ContinuousLinearMap.comp_apply]

/-- **The bivector moments**: `∫ f γ (x ∧ ξ) P(√2 x) = ∑ᵢ eᵢ ξ ∫ f ⟨x, eᵢ⟩ γ P(√2 x) +
∫ f ⟨x, ξ⟩ γ P(√2 x)`. -/
theorem integral_mul_gaussian_smul_wedgeSqrtTwoRealizeC (P : CliffordPolynomial m) (ξ : E)
    {f : E → ℝ} (hf : f.HasTemperateGrowth) :
    ∫ x, (f x * Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x =
      ∑ i, cliffordMulC (euclideanCliffordGenerator i * euclideanVec ξ)
          (∫ x, (f x * ⟪x, unitVec i⟫ * Real.exp (-‖x‖ ^ 2 / 2)) • sqrtTwoRealizeC m P x) +
        ∫ x, (f x * ⟪x, ξ⟫ * Real.exp (-‖x‖ ^ 2 / 2)) • sqrtTwoRealizeC m P x := by
  have hA : ∀ a : E, Integrable fun x =>
      (f x * ⟪x, a⟫ * Real.exp (-‖x‖ ^ 2 / 2)) • sqrtTwoRealizeC m P x := fun a =>
    integrable_mul_gaussian_smul (hf.mul (Function.hasTemperateGrowth_inner_left a))
      (hasTemperateGrowth_sqrtTwoRealizeC P)
  have hL : ∀ i, Integrable fun x => cliffordMulC (euclideanCliffordGenerator i * euclideanVec ξ)
      ((f x * ⟪x, unitVec i⟫ * Real.exp (-‖x‖ ^ 2 / 2)) • sqrtTwoRealizeC m P x) := fun i =>
    (cliffordMulC _).integrable_comp (hA _)
  simp_rw [← (cliffordMulC _).integral_comp_comm (hA _)]
  rw [← integral_finsetSum _ fun i _ => hL i,
    ← integral_add (integrable_finsetSum _ fun i _ => hL i) (hA ξ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [wedgeSqrtTwoRealizeC, cliffordMulC_euclideanWedge, smul_add,
    Finset.smul_sum, smul_smul, ContinuousLinearMap.map_smul_of_tower]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  · congr 1
    ring

/-- `∑ᵢ eᵢ ξ wᵢ = −ξ ∑ᵢ eᵢ wᵢ − 2 ∑ᵢ ξᵢ wᵢ`. -/
theorem sum_cliffordMulC_generator_mul_euclideanVec (ξ : E) (w : Fin m → CliffordCoordVec m) :
    ∑ i, cliffordMulC (euclideanCliffordGenerator i * euclideanVec ξ) (w i) =
      -cliffordMulC (euclideanVec ξ) (∑ i, cliffordMulC (euclideanCliffordGenerator i) (w i)) -
        (2 : ℝ) • ∑ i, ξ i • w i := by
  have h : ∀ i, euclideanCliffordGenerator i * euclideanVec ξ =
      algebraMap ℝ _ (-2 * ξ i) + -(euclideanVec ξ * euclideanCliffordGenerator i) := fun i => by
    have := euclideanVec_mul_add_mul (EuclideanSpace.single i (1 : ℝ)) ξ
    have hin : ⟪EuclideanSpace.single i (1 : ℝ), ξ⟫ = ξ i := by
      simp [EuclideanSpace.inner_single_left]
    rw [euclideanVec_single, hin] at this
    rw [← this]; abel
  simp_rw [h, cliffordMulC_add, cliffordMulC_neg, Algebra.algebraMap_eq_smul_one, cliffordMulC_smul,
    cliffordMulC_one, ← cliffordMulC_mul, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.smul_sum, Complex.coe_smul, smul_smul]
  rw [sub_eq_add_neg, add_comm]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← neg_smul]
  congr 1
  ring

section Moments

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
include hP

/-- `∫ |x ∧ ξ|^{2j} γ P(√2 x) = 0` for `2j < k`. -/
theorem integral_wedgeNormSq_pow_mul_gaussian_smul_eq_zero (ξ : E) {j : ℕ} (hj : 2 * j < k) :
    ∫ x, (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) • sqrtTwoRealizeC m P x = 0 :=
  ((isPolyDegLE_wedgeNormSq ξ).pow j).integral_mul_gaussian_smul_eq_zero (by omega)
    (isHarmonicHomogeneous_sqrtTwoRealizeC hP)

/-- `∫ |x ∧ ξ|^{2j} γ (x ∧ ξ) P(√2 x) = 0` for `2j + 1 < k`. -/
theorem integral_wedgeNormSq_pow_mul_gaussian_smul_wedge_eq_zero (ξ : E) {j : ℕ}
    (hj : 2 * j + 1 < k) :
    ∫ x, (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x = 0 := by
  have h0 : ∀ a : E, ∫ x, (wedgeNormSq x ξ ^ j * ⟪x, a⟫ * Real.exp (-‖x‖ ^ 2 / 2)) •
      sqrtTwoRealizeC m P x = 0 := fun a =>
    (((isPolyDegLE_wedgeNormSq ξ).pow j).mul (IsPolyDegLE.inner
        a)).integral_mul_gaussian_smul_eq_zero
      (by omega) (isHarmonicHomogeneous_sqrtTwoRealizeC hP)
  rw [integral_mul_gaussian_smul_wedgeSqrtTwoRealizeC P ξ
    ((isPolyDegLE_wedgeNormSq ξ).pow j).hasTemperateGrowth]
  simp [h0]

end Moments

/-- **The even moment**: `∫ |x ∧ ξ|^{2n} γ P(√2 x) = (−1)ⁿ (2π)^{m/2} (2n)! P(√2 ξ)`, `P` of
degree `2n`. -/
theorem integral_wedgeNormSq_pow_mul_gaussian_smul_even {n : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m (2 * n)) (ξ : E) :
    ∫ x, (wedgeNormSq x ξ ^ n * Real.exp (-‖x‖ ^ 2 / 2)) • sqrtTwoRealizeC m P x =
      ((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ)) • sqrtTwoRealizeC m P ξ :=
  (isHarmonicHomogeneous_sqrtTwoRealizeC hP).integral_cross_pow_mul_gaussian_smul ξ

/-- **The odd moment**:
`∫ |x ∧ ξ|^{2n} γ (x ∧ ξ) P(√2 x) = −(2n + 1)(−1)ⁿ (2π)^{m/2} (2n)! P(√2 ξ)`, `P` of degree
`2n + 1`, from `∑ᵢ eᵢ ξ ∂ᵢP + ∂_ξ P = −ξ ∂P − 2EP + EP = −(2n + 1) P`. -/
theorem integral_wedgeNormSq_pow_mul_gaussian_smul_wedge_odd {n : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m (2 * n + 1)) (ξ : E) :
    ∫ x, (wedgeNormSq x ξ ^ n * Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x =
      ((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ) * -((2 * n + 1 : ℕ) : ℝ)) •
        sqrtTwoRealizeC m P ξ := by
  have hH := isHarmonicHomogeneous_sqrtTwoRealizeC hP
  have hA : ∀ a : E, ∫ x, (wedgeNormSq x ξ ^ n * ⟪x, a⟫ * Real.exp (-‖x‖ ^ 2 / 2)) •
      sqrtTwoRealizeC m P x = ((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ)) •
        fderiv ℝ (sqrtTwoRealizeC m P) ξ a := fun a =>
    hH.integral_cross_pow_mul_inner_mul_gaussian_smul ξ a
  rw [integral_mul_gaussian_smul_wedgeSqrtTwoRealizeC P ξ
    ((isPolyDegLE_wedgeNormSq ξ).pow n).hasTemperateGrowth]
  simp_rw [hA, ContinuousLinearMap.map_smul_of_tower]
  rw [← Finset.smul_sum, sum_cliffordMulC_generator_mul_euclideanVec,
    sum_cliffordMulC_fderiv_sqrtTwoRealizeC hP, map_zero, neg_zero, zero_sub]
  have hE : ∑ i, ξ i • fderiv ℝ (sqrtTwoRealizeC m P) ξ (unitVec i) =
      fderiv ℝ (sqrtTwoRealizeC m P) ξ ξ :=
    (apply_eq_sum_single _ ξ).symm
  rw [hE, hH.euler]
  module

/-! ## The constants -/

/-- **The even eigenvalue from the Taylor coefficient**:
`μ_{2n} (2π)^{m/2} = c_n (−1)ⁿ (2π)^{m/2} (2n)!`, `c_n` the `n`-th coefficient of `Φ_ν`. -/
theorem fourierBesselEigenBase_even_mul (hm : 2 ≤ m) (n : ℕ) :
    fourierBesselEigenBase m (2 * n) * (2 * π) ^ ((m : ℝ) / 2) =
      besselProfileCoeff (fourierBesselIndex m) n *
        ((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : fourierBesselIndex m + 1 = ((m : ℝ) - 1) / 2 := by rw [fourierBesselIndex]; ring
  have h2 : (n : ℝ) + fourierBesselIndex m + 1 = (n : ℝ) + ((m : ℝ) - 1) /
      2 := by rw [fourierBesselIndex]; ring
  have hG : 0 < Real.Gamma ((n : ℝ) + ((m : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by
    have := n.cast_nonneg (α := ℝ); linarith)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [fourierBesselEigenBase_even, besselProfileCoeff, normalizedBesselCoeff, h1, h2]
  have h4 := neg_quarter_pow_mul_neg_one_pow n
  calc _ = Real.Gamma (((m : ℝ) - 1) / 2) * ((2 * n).factorial : ℝ) *
        (2 * π) ^ ((m : ℝ) / 2) / ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ((m : ℝ) - 1) / 2)) *
          (1 / 4 ^ n) := by field_simp
    _ = _ := by rw [← h4]; field_simp

/-- **The odd eigenvalue from the Taylor coefficient**:
`μ_{2n+1} (2π)^{m/2} = (d_n/(m − 1)) (−1)ⁿ (2π)^{m/2} (2n)! (−(2n + 1))`, `d_n` the `n`-th
coefficient of `Φ_{ν+1}`. -/
theorem fourierBesselEigenBase_odd_mul (hm : 2 ≤ m) (n : ℕ) :
    fourierBesselEigenBase m (2 * n + 1) * (2 * π) ^ ((m : ℝ) / 2) =
      besselProfileCoeff (fourierBesselIndex m + 1) n / ((m : ℝ) - 1) *
        ((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ) *
          -((2 * n + 1 : ℕ) : ℝ)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : fourierBesselIndex m + 1 + 1 = ((m : ℝ) - 1) / 2 + 1 := by rw [fourierBesselIndex]; ring
  have h2 : (n : ℝ) + (fourierBesselIndex m + 1) + 1 = (n : ℝ) + ((m : ℝ) - 1) / 2 + 1 := by
    rw [fourierBesselIndex]; ring
  have hν : ((m : ℝ) - 1) / 2 ≠ 0 := by intro h; linarith
  have hG : 0 < Real.Gamma ((n : ℝ) + ((m : ℝ) - 1) / 2 + 1) := Real.Gamma_pos_of_pos (by
    have := n.cast_nonneg (α := ℝ); linarith)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hm1 : (m : ℝ) - 1 ≠ 0 := by intro h; linarith
  rw [fourierBesselEigenBase_odd, besselProfileCoeff, normalizedBesselCoeff, h1, h2,
    Real.Gamma_add_one hν, Nat.factorial_succ]
  have h4 := neg_quarter_pow_mul_neg_one_pow n
  push_cast
  calc _ = -(((m : ℝ) - 1) / 2 * Real.Gamma (((m : ℝ) - 1) / 2) * ((2 * n).factorial : ℝ) *
        (2 * n + 1) * (2 * π) ^ ((m : ℝ) / 2) / ((m : ℝ) - 1) /
          ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ((m : ℝ) - 1) / 2 + 1)) * (1 / 4 ^ n)) := by
        field_simp
    _ = _ := by rw [← h4]; field_simp

/-! ## The kernel integral of `φ_{0,P}` along a ray -/

/-- `x ↦ Φ_μ(t²|x ∧ ξ|²) γ(x) Y(x)` is integrable for `Y` of temperate growth. -/
theorem integrable_besselProfile_mul_gaussian_smul {μ : ℝ} (hμ : -1 / 2 ≤ μ) (t : ℝ) (ξ : E)
    {Y : E → CliffordCoordVec m} (hY : Y.HasTemperateGrowth) :
    Integrable fun x => (besselProfile μ (t ^ 2 * wedgeNormSq x ξ) *
        Real.exp (-‖x‖ ^ 2 / 2)) • Y x :=
  integrable_mul_gaussian_smul (hasTemperateGrowth_besselProfile_comp hμ
    ((isPolyDegLE_wedgeNormSq ξ).const_mul (t ^ 2)).hasTemperateGrowth
    (fun x => mul_nonneg (sq_nonneg t) (wedgeNormSq_nonneg x ξ))) hY

/-- The integrand of `𝓕_bes φ_0 (tξ)`:
`J(x ∧ tξ) φ_0(x) = Φ_ν(t²|x ∧ ξ|²) γ P(√2 x) + t/(m − 1) Φ_{ν+1}(t²|x ∧ ξ|²) γ (x ∧ ξ) P(√2 x)`. -/
theorem cliffordCoordMul_fourierBesselKernel_cliffordHermiteFunction_zero
    (P : CliffordPolynomial m) (t : ℝ) (ξ x : E) :
    cliffordCoordMul (fourierBesselKernel m (x, t • ξ)) (cliffordHermiteFunction m 0 P x) =
      (besselProfile (fourierBesselIndex m) (t ^ 2 * wedgeNormSq x ξ) * Real.exp (-‖x‖ ^ 2 / 2)) •
          sqrtTwoRealizeC m P x +
        (t / ((m : ℝ) - 1)) • ((besselProfile (fourierBesselIndex m + 1) (t ^ 2 * wedgeNormSq x ξ) *
          Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x) := by
  rw [cliffordCoordMul_fourierBesselKernel, fourierBesselKernelR,
    cliffordHermiteFunction_zero_apply]
  simp only [wedgeNormSq_smul_right, euclideanWedge_smul_right, cliffordMulC_add, cliffordMulC_smul,
    cliffordMulC_one, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.map_smul_of_tower, Complex.coe_smul, wedgeSqrtTwoRealizeC]
  module

/-- `∫ J(x ∧ tξ) φ_0(x) dx = ∫ Φ_ν γ P(√2 x) + t/(m − 1) ∫ Φ_{ν+1} γ (x ∧ ξ) P(√2 x)`. -/
theorem integral_fourierBesselKernel_cliffordHermiteFunction_zero (hm : 2 ≤ m)
    (P : CliffordPolynomial m) (t : ℝ) (ξ : E) :
    ∫ x, cliffordCoordMul (fourierBesselKernel m (x, t • ξ)) (cliffordHermiteFunction m 0 P x) =
      (∫ x, (besselProfile (fourierBesselIndex m) (t ^ 2 * wedgeNormSq x ξ) *
          Real.exp (-‖x‖ ^ 2 / 2)) •
          sqrtTwoRealizeC m P x) +
        (t / ((m : ℝ) - 1)) • ∫ x, (besselProfile (fourierBesselIndex m + 1)
            (t ^ 2 * wedgeNormSq x ξ) *
          Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x := by
  have hν := fourierBesselIndex_ge hm
  have hB : Integrable fun x => (t / ((m : ℝ) - 1)) • ((besselProfile (fourierBesselIndex m + 1)
      (t ^ 2 * wedgeNormSq x ξ) * Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x) :=
    (integrable_besselProfile_mul_gaussian_smul (μ := fourierBesselIndex m + 1) (by linarith) t ξ
      (hasTemperateGrowth_wedgeSqrtTwoRealizeC P ξ)).smul (t / ((m : ℝ) - 1))
  simp_rw [cliffordCoordMul_fourierBesselKernel_cliffordHermiteFunction_zero]
  rw [integral_add (integrable_besselProfile_mul_gaussian_smul hν t ξ
    (hasTemperateGrowth_sqrtTwoRealizeC P)) hB, integral_smul]

/-- **The kernel integral of `φ_0` near the origin**: for `0 < t ≤ 1`,
`‖∫ J(x ∧ tξ) φ_0(x) dx − tᵏ μ_k (2π)^{m/2} P(√2 ξ)‖ ≤ C t^{k+1}`.  The Taylor polynomials of
`Φ_ν`, `Φ_{ν+1}` contribute only through the Gaussian moments of degree `k`; the remainders are
`O(t^{k+1})`. -/
theorem norm_integral_fourierBesselKernel_sub_le (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    ∃ C, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖(∫ x, cliffordCoordMul (fourierBesselKernel m (x, t • ξ))
          (cliffordHermiteFunction m 0 P x)) -
        t ^ k • ((fourierBesselEigenBase m k * (2 * π) ^ ((m : ℝ) / 2)) •
          sqrtTwoRealizeC m P ξ)‖ ≤ C * t ^ (k + 1) := by
  have hν := fourierBesselIndex_ge hm
  have hν1 : -1 / 2 ≤ fourierBesselIndex m + 1 := by linarith
  have hm1 : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · obtain ⟨C₁, hC₁, h₁⟩ := norm_integral_besselProfile_sub_sum_le hν (n + 1) ξ
      (hasTemperateGrowth_sqrtTwoRealizeC P)
    obtain ⟨C₂, hC₂, h₂⟩ := norm_integral_besselProfile_sub_sum_le hν1 n ξ
      (hasTemperateGrowth_wedgeSqrtTwoRealizeC P ξ)
    refine ⟨C₁ + C₂ / ((m : ℝ) - 1), fun t ht0 ht1 => ?_⟩
    have e1 : ∑ j ∈ range (n + 1), (besselProfileCoeff (fourierBesselIndex m) j * t ^ (2 * j)) •
        ∫ x, (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) • sqrtTwoRealizeC m P x =
        (besselProfileCoeff (fourierBesselIndex m) n * t ^ (2 * n)) •
          (((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ)) •
            sqrtTwoRealizeC m P ξ) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
        rw [integral_wedgeNormSq_pow_mul_gaussian_smul_eq_zero hP ξ
          (by have := Finset.mem_range.1 hj; omega), smul_zero], zero_add,
        integral_wedgeNormSq_pow_mul_gaussian_smul_even hP]
    have e2 : ∑ j ∈ range n, (besselProfileCoeff (fourierBesselIndex m + 1) j * t ^ (2 * j)) •
        ∫ x, (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [integral_wedgeNormSq_pow_mul_gaussian_smul_wedge_eq_zero hP ξ
          (by have := Finset.mem_range.1 hj; omega), smul_zero]
    have h₁ := h₁ t
    have h₂ := h₂ t
    rw [e1] at h₁
    rw [e2, sub_zero] at h₂
    rw [integral_fourierBesselKernel_cliffordHermiteFunction_zero hm,
      fourierBesselEigenBase_even_mul hm n]
    set A := ∫ x, (besselProfile (fourierBesselIndex m) (t ^ 2 * wedgeNormSq x ξ) *
        Real.exp (-‖x‖ ^ 2 / 2)) •
      sqrtTwoRealizeC m P x
    set B := ∫ x, (besselProfile (fourierBesselIndex m + 1) (t ^ 2 * wedgeNormSq x ξ) *
      Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x
    have key : A + (t / ((m : ℝ) - 1)) • B - t ^ (2 * n) •
        ((besselProfileCoeff (fourierBesselIndex m) n * ((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) *
          ((2 * n).factorial : ℝ))) • sqrtTwoRealizeC m P ξ) =
        (A - (besselProfileCoeff (fourierBesselIndex m) n * t ^ (2 * n)) •
          (((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ)) •
            sqrtTwoRealizeC m P ξ)) + (t / ((m : ℝ) - 1)) • B := by module
    have hpow : t ^ (2 * (n + 1)) ≤ t ^ (2 * n + 1) :=
      pow_le_pow_of_le_one ht0.le ht1 (by omega)
    rw [key]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C₁ * t ^ (2 * (n + 1)) + t / ((m : ℝ) - 1) * (C₂ * t ^ (2 * n)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0.le hm1.le)]
        gcongr
      _ ≤ C₁ * t ^ (2 * n + 1) + t / ((m : ℝ) - 1) * (C₂ * t ^ (2 * n)) := by gcongr
      _ = _ := by field_simp; ring
  · obtain ⟨C₁, hC₁, h₁⟩ := norm_integral_besselProfile_sub_sum_le hν (n + 1) ξ
      (hasTemperateGrowth_sqrtTwoRealizeC P)
    obtain ⟨C₂, hC₂, h₂⟩ := norm_integral_besselProfile_sub_sum_le hν1 (n + 1) ξ
      (hasTemperateGrowth_wedgeSqrtTwoRealizeC P ξ)
    refine ⟨C₁ + C₂ / ((m : ℝ) - 1), fun t ht0 ht1 => ?_⟩
    have e1 : ∑ j ∈ range (n + 1), (besselProfileCoeff (fourierBesselIndex m) j * t ^ (2 * j)) •
        ∫ x, (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) • sqrtTwoRealizeC m P x = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [integral_wedgeNormSq_pow_mul_gaussian_smul_eq_zero hP ξ
          (by have := Finset.mem_range.1 hj; omega), smul_zero]
    have e2 : ∑ j ∈ range (n + 1), (besselProfileCoeff (fourierBesselIndex m + 1) j * t ^ (2 * j)) •
        ∫ x, (wedgeNormSq x ξ ^ j * Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x =
        (besselProfileCoeff (fourierBesselIndex m + 1) n * t ^ (2 * n)) •
          (((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ) *
            -((2 * n + 1 : ℕ) : ℝ)) • sqrtTwoRealizeC m P ξ) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
        rw [integral_wedgeNormSq_pow_mul_gaussian_smul_wedge_eq_zero hP ξ
          (by have := Finset.mem_range.1 hj; omega), smul_zero], zero_add,
        integral_wedgeNormSq_pow_mul_gaussian_smul_wedge_odd hP]
    have h₁ := h₁ t
    have h₂ := h₂ t
    rw [e1, sub_zero] at h₁
    rw [e2] at h₂
    rw [integral_fourierBesselKernel_cliffordHermiteFunction_zero hm,
      fourierBesselEigenBase_odd_mul hm n]
    set A := ∫ x, (besselProfile (fourierBesselIndex m) (t ^ 2 * wedgeNormSq x ξ) *
        Real.exp (-‖x‖ ^ 2 / 2)) •
      sqrtTwoRealizeC m P x
    set B := ∫ x, (besselProfile (fourierBesselIndex m + 1) (t ^ 2 * wedgeNormSq x ξ) *
      Real.exp (-‖x‖ ^ 2 / 2)) • wedgeSqrtTwoRealizeC m P ξ x
    have key : A + (t / ((m : ℝ) - 1)) • B - t ^ (2 * n + 1) •
        ((besselProfileCoeff (fourierBesselIndex m + 1) n / ((m : ℝ) - 1) *
          ((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ) *
            -((2 * n + 1 : ℕ) : ℝ))) • sqrtTwoRealizeC m P ξ) =
        A + (t / ((m : ℝ) - 1)) • (B - (besselProfileCoeff (fourierBesselIndex m + 1) n *
            t ^ (2 * n)) •
          (((-1) ^ n * (2 * π) ^ ((m : ℝ) / 2) * ((2 * n).factorial : ℝ) *
            -((2 * n + 1 : ℕ) : ℝ)) • sqrtTwoRealizeC m P ξ)) := by module
    rw [key, show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C₁ * t ^ (2 * (n + 1)) + t / ((m : ℝ) - 1) * (C₂ * t ^ (2 * (n + 1))) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0.le hm1.le)]
        gcongr
      _ ≤ C₁ * t ^ (2 * (n + 1)) + 1 / ((m : ℝ) - 1) * (C₂ * t ^ (2 * (n + 1))) := by gcongr
      _ = _ := by field_simp

/-! ## The eigenvalue of `φ_{0,P}` -/

/-- `(2π)^{m/2} (2π)^{−m/2} = 1`. -/
theorem two_pi_rpow_mul_fourierBesselConst :
    (2 * π) ^ ((m : ℝ) / 2) * fourierBesselConst m = 1 := by
  rw [fourierBesselConst, Real.rpow_neg (by positivity), mul_inv_cancel₀ (by positivity)]

/-- **`v(ξ) = μ_k P(√2 ξ)`**: by homogeneity `𝓕_bes φ_0 (tξ) = e^{−t²|ξ|²/2} tᵏ v(ξ)`, and the
kernel integral is `tᵏ μ_k (2π)^{m/2} P(√2 ξ) + O(t^{k+1})`; let `t → 0⁺`. -/
theorem fourierBesselExpHalf_eq (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    fourierBesselExpHalf m hm P ξ = fourierBesselEigenBase m k • sqrtTwoRealizeC m P ξ := by
  obtain ⟨C, hC⟩ := norm_integral_fourierBesselKernel_sub_le hm hP ξ
  set c := (2 * π) ^ ((m : ℝ) / 2) with hc_def
  have hc : 0 < c := by positivity
  set v := fourierBesselExpHalf m hm P ξ
  set M := (fourierBesselEigenBase m k * c) • sqrtTwoRealizeC m P ξ
  have hI : ∀ t : ℝ, 0 < t → ∫ x, cliffordCoordMul (fourierBesselKernel m (x, t • ξ))
      (cliffordHermiteFunction m 0 P x) = (c * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) * t ^ k) • v := by
    intro t ht
    have hg := fourierBesselC_zero_smul hm hP ht ξ
    rw [fourierBesselC_apply, fourierBessel] at hg
    calc _ = (c * fourierBesselConst m) • ∫ x, cliffordCoordMul (fourierBesselKernel m (x, t • ξ))
          (cliffordHermiteFunction m 0 P x) := by
          rw [hc_def, two_pi_rpow_mul_fourierBesselConst, one_smul]
      _ = _ := by rw [mul_smul, hg, smul_smul, mul_assoc]
  set h : ℝ → ℝ := fun t => ‖(c * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) • v - M‖ with hh
  have hb : ∀ t : ℝ, 0 < t → t ≤ 1 → h t ≤ C * t := by
    intro t ht0 ht1
    have h1 := hC t ht0 ht1
    rw [hI t ht0, show (c * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) * t ^ k) • v - t ^ k • M =
      t ^ k • ((c * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) • v - M) by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (pow_pos ht0 k)] at h1
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) (pow_pos ht0 k)
    ring
  have hcont : Continuous h := by fun_prop
  have hlim : h 0 ≤ C * 0 :=
    le_of_tendsto_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
      (((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using hb t ht.1 ht.2.le)
  have h0 : c • v = c • (fourierBesselEigenBase m k • sqrtTwoRealizeC m P ξ) := by
    have : h 0 = 0 := le_antisymm (by simpa using hlim) (norm_nonneg _)
    simp only [hh, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
      zero_div, Real.exp_zero, mul_one, norm_eq_zero, sub_eq_zero] at this
    rw [this, smul_smul, mul_comm]
  exact smul_right_injective _ hc.ne' h0

/-- **`𝓕_bes φ_{0,P} = μ_k φ_{0,P}`**, `P` homogeneous monogenic of degree `k`. -/
theorem fourierBesselC_cliffordHermiteFunction_zero (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    fourierBesselC hm (cliffordHermiteFunction m 0 P) =
      ((fourierBesselEigenBase m k : ℝ) : ℂ) • toSmoothC (cliffordHermiteFunction m 0 P) :=
  cliffordSmoothFun.ext fun ξ => by
    rw [fourierBesselC_zero_eq_exp_smul, fourierBesselExpHalf_eq hm hP,
      cliffordSmoothFun.smul_apply, toSmoothC_apply, cliffordHermiteFunction_zero_apply,
      Complex.coe_smul, smul_comm]

/-! ## The spectrum -/

/-- **The Fourier–Bessel spectrum of the Clifford–Hermite functions** [BDeSS10, p. 722]:
`𝓕_bes φ_{s,P} = μ_{s,k} φ_{s,P}` for `P` homogeneous monogenic of degree `k`, with
`μ_{s,k} = fourierBesselEigenBase m k · fourierBesselSign s k`. -/
theorem fourierBesselC_cliffordHermiteFunction (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m s P) =
      ((fourierBesselEigen m s k : ℝ) : ℂ) • toSmoothC (cliffordHermiteFunction m s P) := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  induction s with
  | zero =>
    rw [fourierBesselEigen, fourierBesselSign_zero, mul_one]
    exact fourierBesselC_cliffordHermiteFunction_zero hm hP
  | succ s ih =>
    rw [fourierBesselC_cliffordHermiteFunction_succ hm
      (schwartzReflect_cliffordHermiteFunction hPh s) ih, fourierBesselEigen, fourierBesselEigen,
      fourierBesselSign_succ]
    push_cast
    ring_nf

/-- `ε(2p, k) = (−1)ᵖ`. -/
theorem fourierBesselSign_two_mul (p k : ℕ) : fourierBesselSign (2 * p) k = (-1) ^ p := by
  have h : 2 * p / 2 = p := by omega
  have ho : ¬Odd (2 * p) := Nat.not_odd_iff_even.2 (even_two_mul p)
  simp [fourierBesselSign, h, ho]

/-- `ε(2p + 1, k) = (−1)ᵖ` for even `k`. -/
theorem fourierBesselSign_two_mul_add_one_of_even (p : ℕ) {k : ℕ} (hk : Even k) :
    fourierBesselSign (2 * p + 1) k = (-1) ^ p := by
  have h : (2 * p + 1) / 2 = p := by omega
  simp [fourierBesselSign, h, Nat.not_odd_iff_even.2 hk]

/-- `ε(2p + 1, k) = (−1)^{p+1}` for odd `k`. -/
theorem fourierBesselSign_two_mul_add_one_of_odd (p : ℕ) {k : ℕ} (hk : Odd k) :
    fourierBesselSign (2 * p + 1) k = (-1) ^ (p + 1) := by
  have h : (2 * p + 1) / 2 = p := by omega
  simp [fourierBesselSign, h, hk, odd_two_mul_add_one p, pow_succ]

/-- **[BDeSS10, p. 722], `k` even, `s = 2p`**: `𝓕_bes φ_{2p,P} = (−1)ᵖ μ_k φ_{2p,P}`. -/
theorem fourierBesselC_cliffordHermiteFunction_even_even (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (_hk : Even k)
    (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p) P) =
      ((fourierBesselEigenBase m k * (-1) ^ p : ℝ) : ℂ) •
        toSmoothC (cliffordHermiteFunction m (2 * p) P) := by
  rw [fourierBesselC_cliffordHermiteFunction hm hP, fourierBesselEigen, fourierBesselSign_two_mul]

/-- **[BDeSS10, p. 722], `k` even, `s = 2p + 1`**: `𝓕_bes φ_{2p+1,P} = (−1)ᵖ μ_k φ_{2p+1,P}`. -/
theorem fourierBesselC_cliffordHermiteFunction_even_odd (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Even k)
    (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p + 1) P) =
      ((fourierBesselEigenBase m k * (-1) ^ p : ℝ) : ℂ) •
        toSmoothC (cliffordHermiteFunction m (2 * p + 1) P) := by
  rw [fourierBesselC_cliffordHermiteFunction hm hP, fourierBesselEigen,
    fourierBesselSign_two_mul_add_one_of_even p hk]

/-- **[BDeSS10, p. 722], `k` odd, `s = 2p`**: `𝓕_bes φ_{2p,P} = (−1)ᵖ μ_k φ_{2p,P}`. -/
theorem fourierBesselC_cliffordHermiteFunction_odd_even (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (_hk : Odd k)
    (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p) P) =
      ((fourierBesselEigenBase m k * (-1) ^ p : ℝ) : ℂ) •
        toSmoothC (cliffordHermiteFunction m (2 * p) P) := by
  rw [fourierBesselC_cliffordHermiteFunction hm hP, fourierBesselEigen, fourierBesselSign_two_mul]

/-- **[BDeSS10, p. 722], `k` odd, `s = 2p + 1`**: `𝓕_bes φ_{2p+1,P} = (−1)^{p+1} μ_k φ_{2p+1,P}`. -/
theorem fourierBesselC_cliffordHermiteFunction_odd_odd (hm : 2 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Odd k)
    (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p + 1) P) =
      ((fourierBesselEigenBase m k * (-1) ^ (p + 1) : ℝ) : ℂ) •
        toSmoothC (cliffordHermiteFunction m (2 * p + 1) P) := by
  rw [fourierBesselC_cliffordHermiteFunction hm hP, fourierBesselEigen,
    fourierBesselSign_two_mul_add_one_of_odd p hk]

end CliffordAnalysis
