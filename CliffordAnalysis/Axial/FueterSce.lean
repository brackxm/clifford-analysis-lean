/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Axial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The Fueter–Sce theorem for smooth axial functions

Sce's form of Fueter's theorem [DDG23, (1.2), p. 2, and Theorem 3.2, p. 8] for smooth data: for
odd `n = 2m + 1` and an intrinsic holomorphic `α + iβ` given through coefficients `a`, `b` as in
`Axial/Basic.lean`, `α(x₀, r) = a(x₀, r²)`, `β(x₀, r) = r b(x₀, r²)`, the function
`Δ_{n+1}ᵐ (α + ωβ) = Δ_{n+1}ᵐ (a(x₀, |x|²) + x b(x₀, |x|²))` is monogenic on all of `ℝ^{n+1}`,
the axis included (`smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial`), and axial again, in
closed form: `Δ_{n+1}ᵐ F = 4ᵐ m! (∂_sᵐ a + x ∂_sᵐ b)`
(`smoothCKLaplacian_iterate_smoothAxial_odd`).  This is the analytic form of
`ckDirac_ckLaplacian_iterate_ckPosition_pow`, which it implies (`Axial/RealizationIntertwining.lean`).

## The argument

It is Sce's recursion, run on the coefficient pair `(a, b)` rather than on a coefficient array.
With `∂₀`, `∂_s` the partial derivatives of functions of `(x₀, s)` (`axialTimeDeriv`,
`axialRadialDeriv`):

* On axial functions `Δ_{n+1}` acts through the radial Laplacians
  `L_ν g = ∂₀²g + 2ν ∂_s g + 4s ∂_s²g` (`axialRadialLaplacian`) — the Laplacian of `ℝ^{1+ν}` on
  functions of `(x₀, |x|²)` — as `Δ F = L_n a + x L_{n+2} b`
  (`smoothCKLaplacian_smoothAxial_eq_axialRadialLaplacian`), hence
  `Δʲ F = L_nʲ a + x L_{n+2}ʲ b` (`smoothCKLaplacian_iterate_smoothAxial`).
* The *axial Cauchy–Riemann system of weight `ν`* (`AxialCauchyRiemann`) is
  `∂₀a = ν b + 2s ∂_s b`, `∂₀b = −2 ∂_s a`.  Weight `1` is the system of `axial_cauchyRiemann`,
  `α + iβ` holomorphic; weight `n` says exactly that `F` is monogenic in `ℝ^{n+1}`: in general
  `(∂₀ + D) F = (ν − n) b` (`smoothCKDirac_smoothAxial_of_axialCauchyRiemann`).
* Sce's operator `ℓ = (1/r) ∂_r` is `2 ∂_s` on functions of `s = r²`.  It raises the weight by
  two (`AxialCauchyRiemann.radialShift`, Clairaut on `ℝ²` for `∂₀ ∂_s = ∂_s ∂₀`,
  `axialTimeDeriv_axialRadialDeriv`), and on a pair of weight `c` the radial Laplacians are first
  order: `L_ν a = 2(ν − c) ∂_s a`, `L_ν b = 2(ν − c − 2) ∂_s b`
  (`axialRadialLaplacian_fst_of_axialCauchyRiemann`,
  `axialRadialLaplacian_snd_of_axialCauchyRiemann`).  Iterating,
  `L_νʲ a = ∏_{t<j} 2(ν − c − 2t) · ∂_sʲ a` and `L_νʲ b = ∏_{t<j} 2(ν − c − 2 − 2t) · ∂_sʲ b`
  (`axialRadialLaplacian_iterate_fst`, `axialRadialLaplacian_iterate_snd`).
* So `Δʲ F = ∏_{t<j} 2(n − 1 − 2t) · (∂_sʲ a + x ∂_sʲ b)` for holomorphic `α + iβ`
  (`smoothCKLaplacian_iterate_smoothAxial_of_axialCauchyRiemann`), and `(∂_sᵐ a, ∂_sᵐ b)` has
  weight `1 + 2m = n`: `Δᵐ F` is monogenic.

The polynomial proof commutes `D` past `Δᵐ` and kills `D F = −(n − 1) b` by `L_nᵐ b = 0`.  That
statement holds here too (`axialRadialLaplacian_iterate_snd_self`,
`smoothCKLaplacian_iterate_smoothAxial_scalar`): the scalar axial function `b(x₀, |x|²)` is
annihilated by `Δ_{n+1}ᵐ`, `m ≥ 1`.  Its first step `L_ν b = 2(ν − 3) ∂_s b` is
`sceLaplacian_sceSeed`, `L_ν(β/Y) = (2 − 2ν) ℓ(β/Y)`, read with the polynomial file's `ν` for
`(ν − 1)/2` and `ℓ = −2 ∂_s` there (`Y² = x² = −s`); the intertwining `ℓ L_ν = L_{ν+1} ℓ`
(`sceShift_sceLaplacian`) is the weight shift above.  The main theorem does not route through
`D Δ = Δ D`: the closed form carries the monogenicity itself.

## Scope

All of `ℝ^{n+1}`, coefficients `C^∞` on `ℝ × ℝ` and the Cauchy–Riemann system on all of
`ℝ × ℝ` (for `s < 0` it is a condition on an extension of the data, which the functions of
`s = |x|² ≥ 0` never see).  The entry point from `f` itself — that every intrinsic holomorphic
`α + iβ` is `a(x₀, r²) + i r b(x₀, r²)` with smooth `a`, `b` (Whitney) — is not formalized.
`Axial/FueterSceLocal.lean` has axially symmetric open sets, `Axial/Sommen.lean` Sommen's.
The even-dimensional case (Qian, a Fourier multiplier) is not formalized.
-/

open scoped BigOperators ContDiff

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Calculus of the coefficients -/

/-- `∂₀` keeps coefficients `C^∞`. -/
theorem contDiff_axialTimeDeriv_smooth {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (axialTimeDeriv g) :=
  contDiff_axialTimeDeriv hg (by simp)

/-- `∂_s` keeps coefficients `C^∞`. -/
theorem contDiff_axialRadialDeriv_smooth {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (axialRadialDeriv g) :=
  contDiff_axialRadialDeriv hg (by simp)

/-- `∂_sʲ` keeps coefficients `C^∞`. -/
theorem contDiff_axialRadialDeriv_iterate {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    ContDiff ℝ ∞ (axialRadialDeriv^[j] g) := by
  induction j with
  | zero => exact hg
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_axialRadialDeriv_smooth ih

/-- `∂₀ ∂_s g` as a second Fréchet derivative. -/
private theorem axialTimeDeriv_axialRadialDeriv_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (q : ℝ × ℝ) :
    axialTimeDeriv (axialRadialDeriv g) q = fderiv ℝ (fderiv ℝ g) q (1, 0) (0, 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) q
  unfold axialTimeDeriv axialRadialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- `∂_s ∂₀ g` as a second Fréchet derivative. -/
private theorem axialRadialDeriv_axialTimeDeriv_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (q : ℝ × ℝ) :
    axialRadialDeriv (axialTimeDeriv g) q = fderiv ℝ (fderiv ℝ g) q (0, 1) (1, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) q
  unfold axialTimeDeriv axialRadialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- **Clairaut on `ℝ²`**: `∂₀ ∂_s g = ∂_s ∂₀ g` for `C²` coefficients. -/
theorem axialTimeDeriv_axialRadialDeriv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    axialTimeDeriv (axialRadialDeriv g) = axialRadialDeriv (axialTimeDeriv g) := by
  funext q
  rw [axialTimeDeriv_axialRadialDeriv_apply hg, axialRadialDeriv_axialTimeDeriv_apply hg]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- `∂₀(K g) = K ∂₀g`. -/
theorem axialTimeDeriv_const_mul {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (K : ℝ) :
    axialTimeDeriv (fun q => K * g q) = fun q => K * axialTimeDeriv g q := by
  funext ⟨t, s⟩
  exact axialTimeDeriv_eq_of_hasDerivAt ((hg _).const_mul K)
    ((hasDerivAt_axialTimeDeriv (hg _)).const_mul K)

/-- `∂_s(K g) = K ∂_s g`. -/
theorem axialRadialDeriv_const_mul {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (K : ℝ) :
    axialRadialDeriv (fun q => K * g q) = fun q => K * axialRadialDeriv g q := by
  funext ⟨t, s⟩
  exact axialRadialDeriv_eq_of_hasDerivAt ((hg _).const_mul K)
    ((hasDerivAt_axialRadialDeriv (hg _)).const_mul K)

/-- `∂₀(−2g) = −2 ∂₀g`, in the form of the second Cauchy–Riemann equation. -/
theorem axialTimeDeriv_neg_two_mul {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) :
    axialTimeDeriv (fun q => -(2 * g q)) = fun q => -(2 * axialTimeDeriv g q) := by
  have h := axialTimeDeriv_const_mul hg (-2)
  simp only [neg_mul] at h
  exact h

/-- `∂_s(−2g) = −2 ∂_s g`. -/
theorem axialRadialDeriv_neg_two_mul {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) :
    axialRadialDeriv (fun q => -(2 * g q)) = fun q => -(2 * axialRadialDeriv g q) := by
  have h := axialRadialDeriv_const_mul hg (-2)
  simp only [neg_mul] at h
  exact h

private theorem axialTimeDeriv_zero_fun :
    axialTimeDeriv (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext q
  simp [axialTimeDeriv]

private theorem axialRadialDeriv_zero_fun :
    axialRadialDeriv (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext q
  simp [axialRadialDeriv]

private theorem differentiable_weighted {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (ν : ℝ) :
    Differentiable ℝ (fun q : ℝ × ℝ => ν * f q + 2 * q.2 * g q) :=
  ((differentiable_const _).mul hf).add (((differentiable_const _).mul differentiable_snd).mul hg)

/-- `∂₀(ν f + 2s g) = ν ∂₀f + 2s ∂₀g`. -/
theorem axialTimeDeriv_weighted {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (ν : ℝ) :
    axialTimeDeriv (fun q => ν * f q + 2 * q.2 * g q) =
      fun q => ν * axialTimeDeriv f q + 2 * q.2 * axialTimeDeriv g q := by
  funext ⟨t, s⟩
  exact axialTimeDeriv_eq_of_hasDerivAt (differentiable_weighted hf hg ν _)
    (((hasDerivAt_axialTimeDeriv (hf _)).const_mul ν).add
      ((hasDerivAt_axialTimeDeriv (hg _)).const_mul (2 * s)))

/-- `∂_s(ν f + 2s g) = ν ∂_s f + 2g + 2s ∂_s g`. -/
theorem axialRadialDeriv_weighted {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (ν : ℝ) :
    axialRadialDeriv (fun q => ν * f q + 2 * q.2 * g q) =
      fun q => ν * axialRadialDeriv f q + 2 * g q + 2 * q.2 * axialRadialDeriv g q := by
  funext ⟨t, s⟩
  refine axialRadialDeriv_eq_of_hasDerivAt (differentiable_weighted hf hg ν _) ?_
  have h := ((hasDerivAt_axialRadialDeriv (hf (t, s))).const_mul ν).add
    (((hasDerivAt_id s).const_mul (2 : ℝ)).mul (hasDerivAt_axialRadialDeriv (hg (t, s))))
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-! ### The radial Laplacians -/

/-- **The radial Laplacian** `L_ν g = ∂₀²g + 2ν ∂_s g + 4s ∂_s²g` on coefficients `g(x₀, s)`: for
`ν ∈ ℕ` the Laplacian of `ℝ^{1+ν}` on `g(x₀, |x|²)`.  The analytic counterpart of `sceLaplacian`
(whose index is `(ν − 1)/2`). -/
def axialRadialLaplacian (ν : ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => axialTimeDeriv (axialTimeDeriv g) q + 2 * ν * axialRadialDeriv g q +
    4 * q.2 * axialRadialDeriv (axialRadialDeriv g) q

/-- `L_ν` keeps coefficients `C^∞`. -/
theorem contDiff_axialRadialLaplacian {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ν : ℝ) :
    ContDiff ℝ ∞ (axialRadialLaplacian ν g) :=
  ((contDiff_axialTimeDeriv_smooth (contDiff_axialTimeDeriv_smooth hg)).add
    (contDiff_const.mul (contDiff_axialRadialDeriv_smooth hg))).add
    ((contDiff_const.mul contDiff_snd).mul
      (contDiff_axialRadialDeriv_smooth (contDiff_axialRadialDeriv_smooth hg)))

/-- `L_νʲ` keeps coefficients `C^∞`. -/
theorem contDiff_axialRadialLaplacian_iterate {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ν : ℝ)
    (j : ℕ) : ContDiff ℝ ∞ ((axialRadialLaplacian ν)^[j] g) := by
  induction j with
  | zero => exact hg
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_axialRadialLaplacian ih ν

/-- `L_ν (K g) = K L_ν g`. -/
theorem axialRadialLaplacian_const_mul {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (ν K : ℝ) :
    axialRadialLaplacian ν (fun q => K * g q) = fun q => K * axialRadialLaplacian ν g q := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hT : Differentiable ℝ (axialTimeDeriv g) :=
    (contDiff_axialTimeDeriv (m := 1) hg (by norm_num)).differentiable (by norm_num)
  have hR : Differentiable ℝ (axialRadialDeriv g) :=
    (contDiff_axialRadialDeriv (m := 1) hg (by norm_num)).differentiable (by norm_num)
  funext q
  simp only [axialRadialLaplacian, axialTimeDeriv_const_mul hg1, axialRadialDeriv_const_mul hg1,
    axialTimeDeriv_const_mul hT, axialRadialDeriv_const_mul hR]
  ring

/-- **`Δ_{n+1} F = L_n a + x L_{n+2} b`**: `smoothCKLaplacian_smoothAxial` through the radial
Laplacians. -/
theorem smoothCKLaplacian_smoothAxial_eq_axialRadialLaplacian {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    smoothCKLaplacian (smoothAxial n a b) =
      smoothAxial n (axialRadialLaplacian n a) (axialRadialLaplacian (n + 2) b) := by
  rw [smoothCKLaplacian_smoothAxial ha hb]
  funext p
  simp only [smoothAxial, axialRadialLaplacian]
  congr 3
  ring

/-- **`Δ_{n+1}ʲ F = L_nʲ a + x L_{n+2}ʲ b`** for smooth coefficients, the analytic form of
`ckLaplacian_iterate_ckAxialSum`. -/
theorem smoothCKLaplacian_iterate_smoothAxial {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (j : ℕ) :
    smoothCKLaplacian^[j] (smoothAxial n a b) =
      smoothAxial n ((axialRadialLaplacian n)^[j] a) ((axialRadialLaplacian (n + 2))^[j] b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply',
        smoothCKLaplacian_smoothAxial_eq_axialRadialLaplacian
          ((contDiff_axialRadialLaplacian_iterate ha _ j).of_le (by simp))
          ((contDiff_axialRadialLaplacian_iterate hb _ j).of_le (by simp))]

/-! ### The axial Cauchy–Riemann system of weight `ν` -/

/-- **The axial Cauchy–Riemann system of weight `ν`**: `∂₀a = ν b + 2s ∂_s b`,
`∂₀b = −2 ∂_s a`.  Weight `1` is the system of `axial_cauchyRiemann` (`α + iβ` holomorphic);
weight `n` makes `a(x₀, |x|²) + x b(x₀, |x|²)` monogenic in `ℝ^{n+1}`
(`smoothCKDirac_smoothAxial_of_axialCauchyRiemann`). -/
def AxialCauchyRiemann (ν : ℝ) (a b : ℝ × ℝ → ℝ) : Prop :=
  (∀ q, axialTimeDeriv a q = ν * b q + 2 * q.2 * axialRadialDeriv b q) ∧
    ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)

/-- The hypotheses of `axial_cauchyRiemann` are the system of weight `1`. -/
theorem axialCauchyRiemann_one {a b : ℝ × ℝ → ℝ}
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    AxialCauchyRiemann 1 a b :=
  ⟨fun q => by rw [h₀, one_mul], h₁⟩

/-- The system is linear: `(K a, K b)` has the weight of `(a, b)`. -/
theorem AxialCauchyRiemann.const_mul {ν : ℝ} {a b : ℝ × ℝ → ℝ} (h : AxialCauchyRiemann ν a b)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (K : ℝ) :
    AxialCauchyRiemann ν (fun q => K * a q) (fun q => K * b q) := by
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [axialTimeDeriv_const_mul ha, axialRadialDeriv_const_mul hb]
    beta_reduce
    rw [h.1]
    ring
  · rw [axialTimeDeriv_const_mul hb, axialRadialDeriv_const_mul ha]
    beta_reduce
    rw [h.2]
    ring

/-- **`(∂₀ + D) F = (ν − n) b`** for coefficients of weight `ν`. -/
theorem smoothCKDirac_smoothAxial_of_axialCauchyRiemann {ν : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann ν a b) (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    smoothCKDirac (smoothAxial n a b) =
      smoothAxial n (fun q => (ν - n) * b q) (fun _ => 0) := by
  rw [smoothCKDirac_smoothAxial ha hb]
  funext p
  simp only [smoothAxial, h.1, h.2]
  congr 2 <;> ring

/-- **Weight `n` is monogenicity in `ℝ^{n+1}`.** -/
theorem smoothCKDirac_smoothAxial_eq_zero_of_axialCauchyRiemann {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann n a b) (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    smoothCKDirac (smoothAxial n a b) = 0 := by
  rw [smoothCKDirac_smoothAxial_of_axialCauchyRiemann h ha hb]
  funext p
  simp [smoothAxial]

/-- **Sce's operator raises the weight by two**: if `(a, b)` has weight `ν`, then `(∂_s a, ∂_s b)`
has weight `ν + 2`.  With `ℓ = (1/r) ∂_r = 2 ∂_s`, the analytic form of `sceShift_sceLaplacian`. -/
theorem AxialCauchyRiemann.radialShift {ν : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann ν a b) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    AxialCauchyRiemann (ν + 2) (axialRadialDeriv a) (axialRadialDeriv b) := by
  have hb1 : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hRa : Differentiable ℝ (axialRadialDeriv a) :=
    (contDiff_axialRadialDeriv (m := 1) ha (by norm_num)).differentiable (by norm_num)
  have hRb : Differentiable ℝ (axialRadialDeriv b) :=
    (contDiff_axialRadialDeriv (m := 1) hb (by norm_num)).differentiable (by norm_num)
  have hTa : axialTimeDeriv a = fun q => ν * b q + 2 * q.2 * axialRadialDeriv b q := funext h.1
  have hTb : axialTimeDeriv b = fun q => -(2 * axialRadialDeriv a q) := funext h.2
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [axialTimeDeriv_axialRadialDeriv ha, hTa, axialRadialDeriv_weighted hb1 hRb]
    ring
  · rw [axialTimeDeriv_axialRadialDeriv hb, hTb, axialRadialDeriv_neg_two_mul hRa]

/-- `(∂_sʲ a, ∂_sʲ b)` has weight `ν + 2j`. -/
theorem AxialCauchyRiemann.radialShift_iterate {ν : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann ν a b) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : ℕ) :
    AxialCauchyRiemann (ν + 2 * j) (axialRadialDeriv^[j] a) (axialRadialDeriv^[j] b) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h' := ih.radialShift ((contDiff_axialRadialDeriv_iterate ha j).of_le (by simp))
        ((contDiff_axialRadialDeriv_iterate hb j).of_le (by simp))
      convert h' using 1
      push_cast
      ring

/-! ### Sce's recursion -/

/-- **`L_ν a = 2(ν − c) ∂_s a`** for a pair of weight `c`. -/
theorem axialRadialLaplacian_fst_of_axialCauchyRiemann {c : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann c a b) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (ν : ℝ) :
    axialRadialLaplacian ν a = fun q => 2 * (ν - c) * axialRadialDeriv a q := by
  have hb1 : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hRb : Differentiable ℝ (axialRadialDeriv b) :=
    (contDiff_axialRadialDeriv (m := 1) hb (by norm_num)).differentiable (by norm_num)
  have hTa : axialTimeDeriv a = fun q => c * b q + 2 * q.2 * axialRadialDeriv b q := funext h.1
  have h' := h.radialShift ha hb
  funext q
  simp only [axialRadialLaplacian]
  rw [hTa, axialTimeDeriv_weighted hb1 hRb]
  beta_reduce
  rw [h.2, h'.2]
  ring

/-- **`L_ν b = 2(ν − c − 2) ∂_s b`** for a pair of weight `c`; for `c = 1`,
`L_ν b = 2(ν − 3) ∂_s b`, the analytic form of `sceLaplacian_sceSeed`. -/
theorem axialRadialLaplacian_snd_of_axialCauchyRiemann {c : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann c a b) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (ν : ℝ) :
    axialRadialLaplacian ν b = fun q => 2 * (ν - c - 2) * axialRadialDeriv b q := by
  have hRa : Differentiable ℝ (axialRadialDeriv a) :=
    (contDiff_axialRadialDeriv (m := 1) ha (by norm_num)).differentiable (by norm_num)
  have hTb : axialTimeDeriv b = fun q => -(2 * axialRadialDeriv a q) := funext h.2
  have h' := h.radialShift ha hb
  funext q
  simp only [axialRadialLaplacian]
  rw [hTb, axialTimeDeriv_neg_two_mul hRa]
  beta_reduce
  rw [h'.1]
  ring

/-- **Sce's recursion on the first coefficient**: for a smooth pair of weight `c`,
`L_νʲ a = ∏_{t<j} 2(ν − c − 2t) · ∂_sʲ a`. -/
theorem axialRadialLaplacian_iterate_fst {c : ℝ} {a b : ℝ × ℝ → ℝ} (h : AxialCauchyRiemann c a b)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ν : ℝ) (j : ℕ) :
    (axialRadialLaplacian ν)^[j] a =
      fun q => (∏ t ∈ Finset.range j, 2 * (ν - c - 2 * t)) * axialRadialDeriv^[j] a q := by
  induction j with
  | zero => funext q; simp
  | succ j ih =>
      have hA : ContDiff ℝ 2 (axialRadialDeriv^[j] a) :=
        (contDiff_axialRadialDeriv_iterate ha j).of_le (by simp)
      have hB : ContDiff ℝ 2 (axialRadialDeriv^[j] b) :=
        (contDiff_axialRadialDeriv_iterate hb j).of_le (by simp)
      rw [Function.iterate_succ_apply', ih, axialRadialLaplacian_const_mul hA,
        axialRadialLaplacian_fst_of_axialCauchyRiemann (h.radialShift_iterate ha hb j) hA hB,
        Function.iterate_succ_apply']
      funext q
      rw [Finset.prod_range_succ]
      ring

/-- **Sce's recursion on the second coefficient**: for a smooth pair of weight `c`,
`L_νʲ b = ∏_{t<j} 2(ν − c − 2 − 2t) · ∂_sʲ b`, the analytic form of
`sceLaplacian_iterate_sceSeed`. -/
theorem axialRadialLaplacian_iterate_snd {c : ℝ} {a b : ℝ × ℝ → ℝ} (h : AxialCauchyRiemann c a b)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ν : ℝ) (j : ℕ) :
    (axialRadialLaplacian ν)^[j] b =
      fun q => (∏ t ∈ Finset.range j, 2 * (ν - c - 2 - 2 * t)) * axialRadialDeriv^[j] b q := by
  induction j with
  | zero => funext q; simp
  | succ j ih =>
      have hA : ContDiff ℝ 2 (axialRadialDeriv^[j] a) :=
        (contDiff_axialRadialDeriv_iterate ha j).of_le (by simp)
      have hB : ContDiff ℝ 2 (axialRadialDeriv^[j] b) :=
        (contDiff_axialRadialDeriv_iterate hb j).of_le (by simp)
      rw [Function.iterate_succ_apply', ih, axialRadialLaplacian_const_mul hB,
        axialRadialLaplacian_snd_of_axialCauchyRiemann (h.radialShift_iterate ha hb j) hA hB,
        Function.iterate_succ_apply']
      funext q
      rw [Finset.prod_range_succ]
      ring

/-- **The recursion stops at `m` steps**: for holomorphic `α + iβ` and `m ≥ 1`,
`L_{2m+1}ᵐ b = 0`, because the factor `t = m − 1` is `2(2m + 1 − 3 − 2(m − 1)) = 0`.  The analytic
form of `sceLaplacian_iterate_sceSeed_self`. -/
theorem axialRadialLaplacian_iterate_snd_self {m : ℕ} (hm : m ≠ 0) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    (axialRadialLaplacian (2 * m + 1 : ℕ))^[m] b = fun _ => 0 := by
  rw [axialRadialLaplacian_iterate_snd (axialCauchyRiemann_one h₀ h₁) ha hb]
  funext q
  rw [Finset.prod_eq_zero (i := m - 1) (Finset.mem_range.mpr (by omega))
    (by push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm)]; ring), zero_mul]

/-- **`Δ_{n+1}ᵐ` annihilates the scalar axial function `b(x₀, |x|²)`**, `n = 2m + 1`, `m ≥ 1`,
for `b` the second coefficient of a holomorphic `α + iβ`: `b(x₀, r²) = β(x₀, r)/r` is the
function `β/Y` of `CK/FueterSce.lean` up to the sign of `Y`. -/
theorem smoothCKLaplacian_iterate_smoothAxial_scalar {m : ℕ} (hm : m ≠ 0) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) b (fun _ => 0)) = 0 := by
  have hzero : ∀ j : ℕ, (axialRadialLaplacian ((2 * m + 1 : ℕ) + 2))^[j] (fun _ => (0 : ℝ)) =
      fun _ => 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        funext q
        simp [axialRadialLaplacian, axialTimeDeriv_zero_fun, axialRadialDeriv_zero_fun]
  rw [smoothCKLaplacian_iterate_smoothAxial hb contDiff_const, hzero,
    axialRadialLaplacian_iterate_snd_self hm ha hb h₀ h₁]
  funext p
  simp [smoothAxial]

/-! ### The Fueter–Sce theorem -/

/-- **`Δ_{n+1}ʲ F = ∏_{t<j} 2(n − c − 2t) · (∂_sʲ a + x ∂_sʲ b)`** for a smooth pair of weight
`c`: the Laplacian powers of an axial function with Cauchy–Riemann coefficients are axial, with
coefficients Sce's `ℓʲ a`, `ℓʲ b` up to a constant. -/
theorem smoothCKLaplacian_iterate_smoothAxial_of_axialCauchyRiemann {c : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann c a b) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : ℕ) :
    smoothCKLaplacian^[j] (smoothAxial n a b) =
      smoothAxial n
        (fun q => (∏ t ∈ Finset.range j, 2 * ((n : ℝ) - c - 2 * t)) * axialRadialDeriv^[j] a q)
        (fun q => (∏ t ∈ Finset.range j, 2 * ((n : ℝ) - c - 2 * t)) *
          axialRadialDeriv^[j] b q) := by
  rw [smoothCKLaplacian_iterate_smoothAxial ha hb, axialRadialLaplacian_iterate_fst h ha hb,
    axialRadialLaplacian_iterate_snd h ha hb]
  have hprod : ∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 - c - 2 - 2 * t) =
      ∏ t ∈ Finset.range j, 2 * ((n : ℝ) - c - 2 * t) :=
    Finset.prod_congr rfl fun t _ => by ring
  rw [hprod]

/-- `∏_{t<m} 2(2m − 2t) = 4ᵐ m!`. -/
private theorem prod_range_two_mul_two_mul_sub (m : ℕ) :
    ∏ t ∈ Finset.range m, 2 * (((2 * m + 1 : ℕ) : ℝ) - 1 - 2 * t) = 4 ^ m * m.factorial := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    show (4 : ℝ) ^ m = ∏ _i ∈ Finset.range m, (4 : ℝ) by simp,
    ← Finset.prod_mul_distrib, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The Fueter–Sce function in closed form**: for `n = 2m + 1` and holomorphic `α + iβ`,
`Δ_{n+1}ᵐ (a(x₀, |x|²) + x b(x₀, |x|²)) = 4ᵐ m! (∂_sᵐ a(x₀, |x|²) + x ∂_sᵐ b(x₀, |x|²))`; with
`ℓ = (1/r) ∂_r = 2∂_s`, this is `2ᵐ m! (ℓᵐ α + ω r ℓᵐ(β/r))`. -/
theorem smoothCKLaplacian_iterate_smoothAxial_odd (m : ℕ) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b) =
      smoothAxial (2 * m + 1)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] a q)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] b q) := by
  rw [smoothCKLaplacian_iterate_smoothAxial_of_axialCauchyRiemann (axialCauchyRiemann_one h₀ h₁)
    ha hb, prod_range_two_mul_two_mul_sub]

/-- **The Fueter–Sce theorem for smooth axial functions** [DDG23, (1.2), p. 2, and Theorem 3.2,
p. 8], for odd `n = 2m + 1`: if `a`, `b` are smooth and satisfy the axial Cauchy–Riemann
equations of `axial_cauchyRiemann` — `α(x₀, r) + iβ(x₀, r) = a(x₀, r²) + i r b(x₀, r²)` is
holomorphic in `x₀ + ir` — then `Δ_{n+1}ᵐ (a(x₀, |x|²) + x b(x₀, |x|²))`, off the axis
`Δ_{n+1}^{(n−1)/2} (α + ωβ)`, is monogenic on all of `ℝ^{n+1}`. -/
theorem smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial (m : ℕ) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    smoothCKDirac (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b)) = 0 := by
  have h := axialCauchyRiemann_one h₀ h₁
  have hA := contDiff_axialRadialDeriv_iterate ha m
  have hB := contDiff_axialRadialDeriv_iterate hb m
  have hA1 : Differentiable ℝ (axialRadialDeriv^[m] a) := hA.differentiable (by simp)
  have hB1 : Differentiable ℝ (axialRadialDeriv^[m] b) := hB.differentiable (by simp)
  rw [smoothCKLaplacian_iterate_smoothAxial_of_axialCauchyRiemann h ha hb]
  set K := ∏ t ∈ Finset.range m, 2 * (((2 * m + 1 : ℕ) : ℝ) - 1 - 2 * t)
  have hw : AxialCauchyRiemann ((2 * m + 1 : ℕ) : ℝ) (fun q => K * axialRadialDeriv^[m] a q)
      (fun q => K * axialRadialDeriv^[m] b q) := by
    have h' := (h.radialShift_iterate ha hb m).const_mul hA1 hB1 K
    convert h' using 1
    push_cast
    ring
  exact smoothCKDirac_smoothAxial_eq_zero_of_axialCauchyRiemann hw
    ((differentiable_const K).mul hA1) ((differentiable_const K).mul hB1)

end CliffordAnalysis
