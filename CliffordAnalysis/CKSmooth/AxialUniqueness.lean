/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Harmonic
public import CliffordAnalysis.Polynomial.HarmonicScalarPart
public import Mathlib.Analysis.Analytic.Order

/-!
# Calculus for the axial uniqueness theorems

The one-variable and two-variable calculus behind the uniqueness of axial monogenic functions
from their values on the axis, `eqOn_zero_of_smoothAxialMul_axis` and its case `k = 0`,
`eqOn_zero_of_smoothAxial_axis` [DDG23, Theorem 2.10, p. 7] (`CKSmooth/AxialUniquenessDegree.lean`):

* derivatives in the second variable `r`: Leibniz for `r f` (`axialRadialDeriv_iterate_snd_mul`),
  Clairaut (`axialTimeDeriv_axialRadialDeriv_iterate`), linearity
  (`axialRadialDeriv_iterate_add`, `axialRadialDeriv_iterate_const_mul`) and the values on a
  slice (`iteratedDeriv_slice`);
* an analytic function of one variable with all derivatives zero at a point vanishes near it
  (`eqOn_zero_of_iteratedDeriv_eq_zero`);
* an axial function only sees the germs of its coefficients (`smoothAxial_eventuallyEq`);
* the axial Cauchy–Riemann system on `s > 0` extends to `s ≥ 0` by continuity
  (`axialCauchyRiemann_of_pos`);
* the coefficients `a(t, r²)`, `b(t, r²)` in `r` with `r² = s` (`axialRadialDeriv_comp_sq`,
  `axialTimeDeriv_comp_sq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### Derivatives in the second variable -/

section Calculus

variable {W : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}

theorem axialRadialDeriv_iterate_eqOn (hW : IsOpen W) (h : EqOn f g W) (k : ℕ) :
    EqOn (axialRadialDeriv^[k] f) (axialRadialDeriv^[k] g) W := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact axialRadialDeriv_eqOn hW ih

theorem axialRadialDeriv_add_apply {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) :
    axialRadialDeriv (fun q => f q + g q) q = axialRadialDeriv f q + axialRadialDeriv g q := by
  simp only [axialRadialDeriv]
  rw [fderiv_fun_add hf hg]
  rfl

/-- `∂_r (r f) = f + r ∂_r f`. -/
theorem axialRadialDeriv_snd_mul_apply {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    axialRadialDeriv (fun q => q.2 * f q) q = f q + q.2 * axialRadialDeriv f q := by
  simp only [axialRadialDeriv]
  rw [fderiv_fun_mul (differentiableAt_snd) hf]
  simp [fderiv_snd]
  ring

/-- **Leibniz** for `r f`: `∂_r^{k+1}(r f) = r ∂_r^{k+1} f + (k + 1) ∂_r^k f` on an open set where
`f` is smooth. -/
theorem axialRadialDeriv_iterate_snd_mul (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (k : ℕ) :
    EqOn (axialRadialDeriv^[k + 1] fun q => q.2 * f q)
      (fun q => q.2 * axialRadialDeriv^[k + 1] f q + (k + 1) * axialRadialDeriv^[k] f q) W := by
  have hd : ∀ j, ∀ q ∈ W, DifferentiableAt ℝ (axialRadialDeriv^[j] f) q := fun j q hq =>
    ((contDiffOn_axialRadialDeriv_iterate_of_isOpen hf hW j).contDiffAt
      (hW.mem_nhds hq)).differentiableAt (by simp)
  induction k with
  | zero =>
    intro q hq
    simp only [Function.iterate_one, Function.iterate_zero, id, Nat.cast_zero, zero_add, one_mul]
    rw [axialRadialDeriv_snd_mul_apply (f := f) (by simpa using hd 0 q hq)]
    ring
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', axialRadialDeriv_eqOn hW ih hq]
    have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.2 * axialRadialDeriv^[k + 1] f q) q :=
      differentiableAt_snd.mul (hd _ q hq)
    have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((k : ℝ) + 1) * axialRadialDeriv^[k] f q) q :=
      (hd k q hq).const_mul _
    rw [axialRadialDeriv_add_apply h1 h2, axialRadialDeriv_snd_mul_apply (hd _ q hq),
      axialRadialDeriv_const_mul_apply (hd k q hq), ← Function.iterate_succ_apply' axialRadialDeriv,
      ← Function.iterate_succ_apply' axialRadialDeriv]
    push_cast
    ring

/-- **Clairaut**: `∂_t ∂_r^k f = ∂_r^k ∂_t f` on an open set where `f` is smooth. -/
theorem axialTimeDeriv_axialRadialDeriv_iterate (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (k : ℕ) :
    EqOn (axialTimeDeriv (axialRadialDeriv^[k] f)) (axialRadialDeriv^[k] (axialTimeDeriv f)) W := by
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      axialTimeDeriv_axialRadialDeriv_apply_of_contDiffAt
        (((contDiffOn_axialRadialDeriv_iterate_of_isOpen hf hW k).contDiffAt
          (hW.mem_nhds hq)).of_le (by simp))]
    exact axialRadialDeriv_eqOn hW ih hq

/-- `∂_t g = 0` on the axis where `g` vanishes on the axis. -/
theorem axialTimeDeriv_eq_zero_of_axis (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (h0 : ∀ t, (t, (0 : ℝ)) ∈ W → g (t, 0) = 0) {t : ℝ} (ht : (t, (0 : ℝ)) ∈ W) :
    axialTimeDeriv g (t, 0) = 0 := by
  have hd : DifferentiableAt ℝ g (t, 0) :=
    (hg.contDiffAt (hW.mem_nhds ht)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => g (s, 0)) (fderiv ℝ g (t, 0) ((1 : ℝ), (0 : ℝ))) t := by
    have h1 : HasDerivAt (fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
    exact hd.hasFDerivAt.comp_hasDerivAt t h1
  have hO : IsOpen {s : ℝ | (s, (0 : ℝ)) ∈ W} := hW.preimage (continuous_id.prodMk continuous_const)
  have hev : (fun s : ℝ => g (s, 0)) =ᶠ[𝓝 t] fun _ => 0 :=
    Filter.eventually_of_mem (hO.mem_nhds ht) fun s hs => h0 s hs
  rw [axialTimeDeriv, ← hline.deriv, hev.deriv_eq]
  simp

/-- The `k`-th derivative along `r ↦ (t, r)` is `∂_r^k`. -/
theorem iteratedDeriv_slice (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (k : ℕ) {t r : ℝ}
    (hq : (t, r) ∈ W) : iteratedDeriv k (fun s => f (t, s)) r = axialRadialDeriv^[k] f (t, r) := by
  induction k generalizing f r with
  | zero => simp
  | succ k ih =>
    have hO : IsOpen {s : ℝ | (t, s) ∈ W} := hW.preimage (continuous_const.prodMk continuous_id)
    have hderiv : EqOn (deriv fun s => f (t, s)) (fun s => axialRadialDeriv f (t, s)) {s | (t, s) ∈ W} :=
      fun s hs => by
        have hd : DifferentiableAt ℝ f (t, s) :=
          (hf.contDiffAt (hW.mem_nhds hs)).differentiableAt (by simp)
        have h1 : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
          (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
        exact (hd.hasFDerivAt.comp_hasDerivAt s h1).deriv
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq k
      (Filter.eventually_of_mem (hO.mem_nhds hq) hderiv),
      ih (contDiffOn_axialRadialDeriv_of_isOpen hf hW) hq, ← Function.iterate_succ_apply]

theorem axialRadialDeriv_iterate_add (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hg : ContDiffOn ℝ ∞ g W) (k : ℕ) :
    EqOn (axialRadialDeriv^[k] fun q => f q + g q)
      (fun q => axialRadialDeriv^[k] f q + axialRadialDeriv^[k] g q) W := by
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', axialRadialDeriv_eqOn hW ih hq,
      axialRadialDeriv_add_apply
        (((contDiffOn_axialRadialDeriv_iterate_of_isOpen hf hW k).contDiffAt
          (hW.mem_nhds hq)).differentiableAt (by simp))
        (((contDiffOn_axialRadialDeriv_iterate_of_isOpen hg hW k).contDiffAt
          (hW.mem_nhds hq)).differentiableAt (by simp)),
      ← Function.iterate_succ_apply' axialRadialDeriv, ← Function.iterate_succ_apply' axialRadialDeriv]

theorem axialRadialDeriv_iterate_const_mul (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (K : ℝ)
    (k : ℕ) :
    EqOn (axialRadialDeriv^[k] fun q => K * f q) (fun q => K * axialRadialDeriv^[k] f q) W := by
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', axialRadialDeriv_eqOn hW ih hq,
      axialRadialDeriv_const_mul_apply
        (((contDiffOn_axialRadialDeriv_iterate_of_isOpen hf hW k).contDiffAt
          (hW.mem_nhds hq)).differentiableAt (by simp)),
      ← Function.iterate_succ_apply' axialRadialDeriv]

/-- An analytic function on an interval about `0` with all derivatives zero at `0` vanishes there. -/
theorem eqOn_zero_of_iteratedDeriv_eq_zero {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ : AnalyticOnNhd ℝ φ (Ioo (-δ) δ)) (h : ∀ k, iteratedDeriv k φ 0 = 0) :
    EqOn φ 0 (Ioo (-δ) δ) := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have htop : analyticOrderAt φ 0 = ⊤ := ENat.eq_top_iff_forall_ge.2 fun m =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hφ 0 h0)).2 fun i _ => h i
  exact hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0
    ((analyticOrderAt_eq_top.1 htop).mono fun z hz => by simpa using hz)

end Calculus

/-! ### Axial functions only see the germs of their coefficients -/

theorem smoothAxial_eventuallyEq {a b a' b' : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (ha : a =ᶠ[𝓝 (p.1, euclideanSqNorm p.2)] a') (hb : b =ᶠ[𝓝 (p.1, euclideanSqNorm p.2)] b') :
    smoothAxial n a b =ᶠ[𝓝 p] smoothAxial n a' b' := by
  have ht : Filter.Tendsto (fun p : ℝ × EuclideanPoint n => (p.1, euclideanSqNorm p.2)) (𝓝 p)
      (𝓝 (p.1, euclideanSqNorm p.2)) :=
    (contDiff_axialPoint (n := n)).continuous.tendsto p
  filter_upwards [ht.eventually ha, ht.eventually hb] with p' h1 h2
  simp only [smoothAxial, h1, h2]

/-! ### The coefficients on a slice -/

section Slice

variable {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}

/-- `∂_r` along the slice. -/
theorem hasDerivAt_slice_snd {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    HasDerivAt (fun s => g (q.1, s)) (axialRadialDeriv g q) q.2 := by
  have h1 : HasDerivAt (fun s : ℝ => ((q.1, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact hg.hasFDerivAt.comp_hasDerivAt q.2 h1

theorem hasDerivAt_slice_fst {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    HasDerivAt (fun t => g (t, q.2)) (axialTimeDeriv g q) q.1 := by
  have h1 : HasDerivAt (fun t : ℝ => ((t, q.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact hg.hasFDerivAt.comp_hasDerivAt q.1 h1

/-- `∂_r a(t, r²) = 2r ∂_s a(t, r²)`. -/
theorem axialRadialDeriv_comp_sq {q : ℝ × ℝ} (hd : DifferentiableAt ℝ a (q.1, q.2 ^ 2)) :
    axialRadialDeriv (fun q => a (q.1, q.2 ^ 2)) q = 2 * q.2 * axialRadialDeriv a (q.1, q.2 ^ 2) := by
  have hφ : DifferentiableAt ℝ (fun q : ℝ × ℝ => a (q.1, q.2 ^ 2)) q :=
    hd.comp q (differentiableAt_fst.prodMk (differentiableAt_snd.pow 2))
  have h1 := hasDerivAt_slice_snd hφ
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * q.2) q.2 := by simpa using hasDerivAt_pow 2 q.2
  have hs : HasDerivAt (fun s' : ℝ => a (q.1, s')) (axialRadialDeriv a (q.1, q.2 ^ 2)) (q.2 ^ 2) :=
    hasDerivAt_slice_snd (q := (q.1, q.2 ^ 2)) hd
  rw [h1.unique (HasDerivAt.comp (h := fun x : ℝ => x ^ 2) q.2 hs hp)]
  ring

/-- `∂_t a(t, r²) = (∂_t a)(t, r²)`. -/
theorem axialTimeDeriv_comp_sq {q : ℝ × ℝ} (hd : DifferentiableAt ℝ a (q.1, q.2 ^ 2)) :
    axialTimeDeriv (fun q => a (q.1, q.2 ^ 2)) q = axialTimeDeriv a (q.1, q.2 ^ 2) := by
  have hφ : DifferentiableAt ℝ (fun q : ℝ × ℝ => a (q.1, q.2 ^ 2)) q :=
    hd.comp q (differentiableAt_fst.prodMk (differentiableAt_snd.pow 2))
  exact (hasDerivAt_slice_fst hφ).unique (hasDerivAt_slice_fst (q := (q.1, q.2 ^ 2)) hd)

end Slice

/-! ### The axial Cauchy–Riemann system on the axis, by continuity -/

/-- **The axial Cauchy–Riemann system of weight `w` extends from `s > 0` to `s ≥ 0`**: for `a`,
`b` smooth on the open `U`, if `∂₀ a = w b + 2s ∂_s b` and `∂₀ b = −2 ∂_s a` at the points of `U`
with `s > 0`, they hold at the points of `U` with `s ≥ 0`, by continuity. -/
theorem axialCauchyRiemann_of_pos {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (w : ℝ)
    (hpos : ∀ q ∈ U, 0 < q.2 → axialTimeDeriv a q - w * b q - 2 * q.2 * axialRadialDeriv b q = 0 ∧
      axialTimeDeriv b q + 2 * axialRadialDeriv a q = 0)
    {q : ℝ × ℝ} (hq : q ∈ U) (hs : 0 ≤ q.2) :
    axialTimeDeriv a q - w * b q - 2 * q.2 * axialRadialDeriv b q = 0 ∧
      axialTimeDeriv b q + 2 * axialRadialDeriv a q = 0 := by
  rcases hs.lt_or_eq with hs' | hs'
  · exact hpos q hq hs'
  have hcont₁ : ContinuousOn
      (fun q : ℝ × ℝ => axialTimeDeriv a q - w * b q - 2 * q.2 * axialRadialDeriv b q) U :=
    ((contDiffOn_axialTimeDeriv_of_isOpen ha hU).continuousOn.sub
      (continuousOn_const.mul hb.continuousOn)).sub
      ((continuousOn_const.mul continuous_snd.continuousOn).mul
        (contDiffOn_axialRadialDeriv_of_isOpen hb hU).continuousOn)
  have hcont₂ : ContinuousOn (fun q : ℝ × ℝ => axialTimeDeriv b q + 2 * axialRadialDeriv a q) U :=
    (contDiffOn_axialTimeDeriv_of_isOpen hb hU).continuousOn.add
      (continuousOn_const.mul (contDiffOn_axialRadialDeriv_of_isOpen ha hU).continuousOn)
  have hcl : q ∈ closure (U ∩ {q : ℝ × ℝ | 0 < q.2}) := by
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hN (hU.mem_nhds hq))
    have hmem : (q.1, q.2 + ε / 2) ∈ Metric.ball q ε := by
      simp [Prod.dist_eq, abs_of_pos hε, half_lt_self hε, hε]
    refine ⟨(q.1, q.2 + ε / 2), (hball hmem).1, (hball hmem).2, ?_⟩
    show 0 < q.2 + ε / 2
    linarith
  have hzero : ∀ V : ℝ × ℝ → ℝ, ContinuousOn V U → (∀ q ∈ U, 0 < q.2 → V q = 0) → V q = 0 :=
    fun V hV hVz => by
      have h := ((hV.continuousAt (hU.mem_nhds hq)).continuousWithinAt
        (s := U ∩ {q : ℝ × ℝ | 0 < q.2})).mem_closure_image hcl
      have hsub : V '' (U ∩ {q : ℝ × ℝ | 0 < q.2}) ⊆ {0} := by
        rintro _ ⟨q', hq', rfl⟩
        exact hVz q' hq'.1 hq'.2
      simpa using closure_mono hsub h
  exact ⟨hzero _ hcont₁ fun q hq hs => (hpos q hq hs).1,
    hzero _ hcont₂ fun q hq hs => (hpos q hq hs).2⟩

end CliffordAnalysis
