/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CKSmooth.Harmonic
import CliffordAnalysis.Polynomial.HarmonicScalarPart
import Mathlib.Analysis.Analytic.Order

/-!
# An axial monogenic function vanishing on the axis vanishes

[DDG23, Theorem 2.10, p. 7, used in the proof of Theorem 4.2, p. 10, and in §4.2, pp. 10–12]: an
axially monogenic function is
completely determined by its restriction to the real axis. For `F = a(x₀, |x|²) + x b(x₀, |x|²)`
with `a`, `b` smooth on an open `U` of the coefficient plane, monogenic on the connected axially
symmetric set `axialDomain n U` meeting the axis, `F(x₀, 0) = a(x₀, 0) = 0` forces `F = 0`
(`eqOn_zero_of_smoothAxial_axis`), for every `n ≥ 1` — the source uses it for odd `m` in
Theorem 4.2 and for every `m` in §4.2.

## The argument

The source cites the generalized CK extension [14]. Here:

* monogenicity gives the axial Cauchy–Riemann system `∂₀ a = n b + 2s ∂_s b`, `∂₀ b = −2 ∂_s a` on
  `s ≥ 0`, by the independence of `1` and `x ≠ 0` and continuity at `s = 0`
  (`axialCauchyRiemann_of_smoothCKMonogenicOnNhd`);
* in `r` with `r² = s`, `α(t, r) = a(t, r²)` and `γ(t, r) = b(t, r²)` satisfy
  `∂_r α = −r ∂_t γ` and `∂_t α = n γ + r ∂_r γ` for all `r`, and, with Leibniz for `r f`
  (`axialRadialDeriv_iterate_snd_mul`) and Clairaut (`axialTimeDeriv_axialRadialDeriv_iterate`), every
  `∂_r^k α` and `∂_r^k γ` vanishes on the axis, by induction from `α(t, 0) = 0`:
  `(n + k) ∂_r^k γ = ∂_t ∂_r^k α` and `∂_r^{k+1} α = −k ∂_t ∂_r^{k−1} γ` there;
* `F` is analytic (its coordinates are harmonic), so `r ↦ [F(t, r e₁)]₀ = α(t, r)` and
  `r ↦ [e₁ F(t, r e₁)]₀ = −r γ(t, r)` are analytic with all derivatives zero at `r = 0`
  (`eqOn_zero_of_iteratedDeriv_eq_zero`), hence zero on a box about the axis point, and `F = 0`
  near it; the identity theorem for monogenic functions does the rest
  (`eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq`).

See the reference key in `references.md`.
-/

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

/-! ### The axial Cauchy–Riemann system from monogenicity -/

/-- `[x]₀ = 0`. -/
theorem cliffordScalarCoord_ι (x : EuclideanPoint n) : cliffordScalarCoord n (ιₙ x) = 0 := by
  rw [ι_eq_sum_smul_generator, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul, show ιₙ (standardBasisVector i) = euclideanCliffordGenerator i from rfl,
      cliffordScalarCoord_euclideanCliffordGenerator, smul_zero]

/-- `c + d x = 0` with `x ≠ 0` forces `c = d = 0`. -/
theorem eq_zero_of_smul_one_add_smul_ι {c d : ℝ} {x : EuclideanPoint n} (hx : x ≠ 0)
    (h : c • (1 : EuclideanCliffordAlgebra n) + d • ιₙ x = 0) : c = 0 ∧ d = 0 := by
  have hs := cliffordScalarCoord_ι x
  have hc : c = 0 := by
    have := congrArg (cliffordScalarCoord n) h
    rwa [map_add, map_smul, map_smul, cliffordScalarCoord_one, hs, smul_zero, add_zero, smul_eq_mul,
      mul_one, map_zero] at this
  refine ⟨hc, ?_⟩
  rw [hc, zero_smul, zero_add] at h
  have h2 := congrArg (fun v => cliffordScalarCoord n (ιₙ x * v)) h
  simp only [mul_smul_comm, ι_mul_ι_self, smul_smul, map_smul, cliffordScalarCoord_one, mul_zero,
    map_zero, smul_eq_mul, mul_one] at h2
  have hpos : 0 < euclideanSqNorm x := by
    rcases (Function.ne_iff.1 hx) with ⟨i, hi⟩
    simp only [euclideanSqNorm, euclideanNormSq]
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  nlinarith [sq_nonneg d]

theorem smoothAxial_eventuallyEq {a b a' b' : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (ha : a =ᶠ[𝓝 (p.1, euclideanSqNorm p.2)] a') (hb : b =ᶠ[𝓝 (p.1, euclideanSqNorm p.2)] b') :
    smoothAxial n a b =ᶠ[𝓝 p] smoothAxial n a' b' := by
  have ht : Filter.Tendsto (fun p : ℝ × EuclideanPoint n => (p.1, euclideanSqNorm p.2)) (𝓝 p)
      (𝓝 (p.1, euclideanSqNorm p.2)) :=
    (contDiff_axialPoint (n := n)).continuous.tendsto p
  filter_upwards [ht.eventually ha, ht.eventually hb] with p' h1 h2
  simp only [smoothAxial, h1, h2]

/-- **Monogenicity gives the axial Cauchy–Riemann system on `s ≥ 0`**: for `F = a(x₀, |x|²) +
x b(x₀, |x|²)` monogenic on `axialDomain n U`, `∂₀ a = n b + 2s ∂_s b` and `∂₀ b = −2 ∂_s a` at the
points of `U` with `s ≥ 0`, by the independence of `1` and `x ≠ 0` and continuity at `s = 0`. -/
theorem axialCauchyRiemann_of_smoothCKMonogenicOnNhd (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hF : SmoothCKMonogenicOnNhd (smoothAxial n a b) (axialDomain n U)) {q : ℝ × ℝ} (hq : q ∈ U)
    (hs : 0 ≤ q.2) :
    axialTimeDeriv a q - n * b q - 2 * q.2 * axialRadialDeriv b q = 0 ∧
      axialTimeDeriv b q + 2 * axialRadialDeriv a q = 0 := by
  set V₁ : ℝ × ℝ → ℝ := fun q => axialTimeDeriv a q - n * b q - 2 * q.2 * axialRadialDeriv b q
  set V₂ : ℝ × ℝ → ℝ := fun q => axialTimeDeriv b q + 2 * axialRadialDeriv a q
  have hpos : ∀ q ∈ U, 0 < q.2 → V₁ q = 0 ∧ V₂ q = 0 := by
    intro q hq hs
    set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
    set x : EuclideanPoint n := Real.sqrt q.2 • e
    have hxsq : euclideanSqNorm x = q.2 := by
      simp only [euclideanSqNorm, euclideanNormSq, x, e, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj])
        (by simp)]
      simp [Real.sq_sqrt hs.le]
    have hx0 : x ≠ 0 := by
      intro h0
      have := congrArg euclideanSqNorm h0
      rw [hxsq] at this
      simp [euclideanSqNorm, euclideanNormSq] at this
      linarith
    have hp : (q.1, x) ∈ axialDomain n U := by
      rw [mem_axialDomain]; simpa [hxsq] using hq
    have hD := (hF _ hp).2
    obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn ha hU hq
    obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hb hU hq
    have hq' : ((q.1, x).1, euclideanSqNorm (q.1, x).2) = q := by simp [hxsq]
    rw [← hq'] at haa' hbb'
    rw [smoothCKDirac_congr_of_eventuallyEq (smoothAxial_eventuallyEq haa' hbb'),
      smoothCKDirac_smoothAxial (ha'.differentiable (by simp)) (hb'.differentiable (by simp))] at hD
    simp only [smoothAxial] at hD
    rw [hq'] at hD haa' hbb'
    obtain ⟨h1, h2⟩ := eq_zero_of_smul_one_add_smul_ι hx0 hD
    rw [hxsq] at h1
    refine ⟨?_, ?_⟩
    · simp only [V₁]
      rw [(axialTimeDeriv_eventuallyEq haa').eq_of_nhds, hbb'.eq_of_nhds,
        (axialRadialDeriv_eventuallyEq hbb').eq_of_nhds]
      exact h1
    · simp only [V₂]
      rw [(axialTimeDeriv_eventuallyEq hbb').eq_of_nhds, (axialRadialDeriv_eventuallyEq haa').eq_of_nhds]
      exact h2
  rcases hs.lt_or_eq with hs' | hs'
  · exact hpos q hq hs'
  -- the boundary `s = 0`, by continuity
  have hcont₁ : ContinuousOn V₁ U :=
    ((contDiffOn_axialTimeDeriv_of_isOpen ha hU).continuousOn.sub
      (continuousOn_const.mul hb.continuousOn)).sub
      ((continuousOn_const.mul continuous_snd.continuousOn).mul
        (contDiffOn_axialRadialDeriv_of_isOpen hb hU).continuousOn)
  have hcont₂ : ContinuousOn V₂ U :=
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
  exact ⟨hzero V₁ hcont₁ fun q hq hs => (hpos q hq hs).1,
    hzero V₂ hcont₂ fun q hq hs => (hpos q hq hs).2⟩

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

/-! ### Vanishing on the axis -/

/-- **An axial monogenic function vanishing on the axis vanishes** ([DDG23, Theorem 2.10, p. 7],
used in the proof of Theorem 4.2, p. 10), `n ≥ 1`: if `F = a(x₀, |x|²) + x b(x₀, |x|²)`, `a`, `b`
smooth on an open `U`, is monogenic on the connected `axialDomain n U`, which meets the axis, and
`F(x₀, 0) = a(x₀, 0) = 0` there, then `F = 0`. -/
theorem eqOn_zero_of_smoothAxial_axis (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hF : SmoothCKMonogenicOnNhd (smoothAxial n a b) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → a (t, 0) = 0) :
    EqOn (smoothAxial n a b) 0 (axialDomain n U) := by
  -- the coefficients in `(t, r)`, `r² = s`
  set W : Set (ℝ × ℝ) := {q | (q.1, q.2 ^ 2) ∈ U} with hWdef
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ) := by fun_prop
  have hW : IsOpen W := hU.preimage hm.continuous
  set α : ℝ × ℝ → ℝ := fun q => a (q.1, q.2 ^ 2) with hαdef
  set γ : ℝ × ℝ → ℝ := fun q => b (q.1, q.2 ^ 2) with hγdef
  have hαs : ContDiffOn ℝ ∞ α W := ha.comp hm.contDiffOn fun q hq => hq
  have hγs : ContDiffOn ℝ ∞ γ W := hb.comp hm.contDiffOn fun q hq => hq
  have hda : ∀ q ∈ W, DifferentiableAt ℝ a (q.1, q.2 ^ 2) := fun q hq =>
    (ha.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hdb : ∀ q ∈ W, DifferentiableAt ℝ b (q.1, q.2 ^ 2) := fun q hq =>
    (hb.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hCR : ∀ q ∈ W, _ := fun q hq => axialCauchyRiemann_of_smoothCKMonogenicOnNhd hn hU ha hb hF
    (q := (q.1, q.2 ^ 2)) hq (sq_nonneg _)
  -- the system in `(t, r)`
  have hsys₁ : ∀ q ∈ W, axialRadialDeriv α q = q.2 * ((-1) * axialTimeDeriv γ q) := fun q hq => by
    rw [hαdef, hγdef, axialRadialDeriv_comp_sq (hda q hq), axialTimeDeriv_comp_sq (hdb q hq)]
    have := (hCR q hq).2
    linear_combination q.2 * this
  have hsys₂ : ∀ q ∈ W, axialTimeDeriv α q = (n : ℝ) * γ q + q.2 * axialRadialDeriv γ q :=
    fun q hq => by
      rw [hαdef, hγdef, axialRadialDeriv_comp_sq (hdb q hq), axialTimeDeriv_comp_sq (hda q hq)]
      have := (hCR q hq).1
      linear_combination this
  have hW0 : ∀ t, (t, (0 : ℝ)) ∈ W ↔ (t, (0 : ℝ)) ∈ U := fun t => by simp [hWdef]
  -- every `r`-derivative vanishes on the axis
  have hvan : ∀ k, ∀ t, (t, (0 : ℝ)) ∈ W →
      axialRadialDeriv^[k] α (t, 0) = 0 ∧ axialRadialDeriv^[k] γ (t, 0) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hαk : ∀ t, (t, (0 : ℝ)) ∈ W → axialRadialDeriv^[k] α (t, 0) = 0 := by
        intro t ht
        rcases k with _ | j
        · simpa [hαdef] using h0 t ((hW0 t).1 ht)
        rw [Function.iterate_succ_apply, axialRadialDeriv_iterate_eqOn hW hsys₁ j ht]
        rcases j with _ | i
        · simp
        have hg : ContDiffOn ℝ ∞ (fun q => (-1 : ℝ) * axialTimeDeriv γ q) W :=
          contDiffOn_const.mul (contDiffOn_axialTimeDeriv_of_isOpen hγs hW)
        rw [axialRadialDeriv_iterate_snd_mul hW hg i ht]
        dsimp only
        rw [axialRadialDeriv_iterate_const_mul hW (contDiffOn_axialTimeDeriv_of_isOpen hγs hW) _ i ht]
        dsimp only
        rw [← axialTimeDeriv_axialRadialDeriv_iterate hW hγs i ht,
          axialTimeDeriv_eq_zero_of_axis hW (contDiffOn_axialRadialDeriv_iterate_of_isOpen hγs hW i)
            (fun t' ht' => (ih i (by omega) t' ht').2) ht]
        simp
      refine fun t ht => ⟨hαk t ht, ?_⟩
      have hT := axialTimeDeriv_eq_zero_of_axis hW (contDiffOn_axialRadialDeriv_iterate_of_isOpen hαs hW k)
        hαk ht
      rw [axialTimeDeriv_axialRadialDeriv_iterate hW hαs k ht,
        axialRadialDeriv_iterate_eqOn hW hsys₂ k ht] at hT
      have hRγ := contDiffOn_axialRadialDeriv_of_isOpen hγs hW
      rw [axialRadialDeriv_iterate_add hW (contDiffOn_const.mul hγs)
        (contDiffOn_snd.mul hRγ) k ht] at hT
      try dsimp only at hT
      rw [axialRadialDeriv_iterate_const_mul hW hγs _ k ht] at hT
      try dsimp only at hT
      have hpos : (0 : ℝ) < n + k := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      rcases k with _ | j
      · simp only [Function.iterate_zero, id, zero_mul, add_zero] at hT
        have := (mul_eq_zero.1 hT).resolve_left (by positivity)
        simpa using this
      · rw [axialRadialDeriv_iterate_snd_mul hW hRγ j ht] at hT
        dsimp only at hT
        simp only [zero_mul, zero_add] at hT
        have h' : ((n : ℝ) + (j + 1)) * axialRadialDeriv^[j + 1] γ (t, 0) = 0 := by
          rw [Function.iterate_succ_apply] at hT ⊢
          linear_combination hT
        push_cast at hpos
        exact (mul_eq_zero.1 h').resolve_left hpos.ne'
  -- `F` is analytic
  have hΩo : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  have hAn : AnalyticOnNhd ℝ (ckCoordinates (smoothAxial n a b) ∘ ckSpaceEquiv n)
      (ckSpaceEquiv n ⁻¹' axialDomain n U) :=
    analyticOnNhd_of_harmonicOnNhd_pi (by omega) (hΩo.preimage (ckSpaceEquiv n).continuous)
      (harmonicOnNhd_ckCoordinates_comp hΩo hF)
  -- a box about `(t₀, 0)`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ ht₀
  set δ := min (ε / 2) 1 with hδdef
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  have hbox : ∀ t r : ℝ, |t - t₀| < δ → |r| < δ → (t, r ^ 2) ∈ U := fun t r ht hr => by
    refine hball ?_
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδ2 : δ ≤ ε / 2 := min_le_left _ _
    have hr2 : r ^ 2 < ε := by
      have : r ^ 2 < δ ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hr (abs_nonneg r) (by norm_num)
      nlinarith
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg r)]
    exact max_lt (by linarith) hr2
  set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1 with hedef
  have hesq : ∀ r : ℝ, euclideanSqNorm (r • e) = r ^ 2 := fun r => by
    simp only [euclideanSqNorm, euclideanNormSq, hedef, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hee : ιₙ e * ιₙ e = -1 := by
    rw [ι_mul_ι_self, show euclideanSqNorm e = 1 by simpa using hesq 1]
    simp
  have hFre : ∀ t r : ℝ, smoothAxial n a b (t, r • e) =
      α (t, r) • (1 : EuclideanCliffordAlgebra n) + (r * γ (t, r)) • ιₙ e := fun t r => by
    simp only [smoothAxial, hesq, map_smul, smul_smul, hαdef, hγdef]
    ring_nf
  -- the two scalar functions along the slice
  have hslice : ∀ t : ℝ, |t - t₀| < δ → EqOn (fun r => α (t, r)) 0 (Ioo (-δ) δ) ∧
      EqOn (fun r => r * γ (t, r)) 0 (Ioo (-δ) δ) := by
    intro t ht
    have htW : (t, (0 : ℝ)) ∈ W := by simpa [hWdef] using hbox t 0 ht (by simpa using hδ)
    have hmemΩ : ∀ r ∈ Ioo (-δ) δ, ((t, r • e) : ℝ × EuclideanPoint n) ∈ axialDomain n U :=
      fun r hr => by
        rw [mem_axialDomain]
        simpa [hesq] using hbox t r ht (abs_lt.2 ⟨hr.1, hr.2⟩)
    set ℓ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun r =>
      (ckSpaceEquiv n).symm (t, 0) + r • (ckSpaceEquiv n).symm (0, e) with hℓdef
    have hℓ : ∀ r, ckSpaceEquiv n (ℓ r) = (t, r • e) := fun r => by
      simp only [hℓdef, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      simp
    have hanal : ∀ L : EuclideanCliffordCoordinates n →L[ℝ] ℝ,
        AnalyticOnNhd ℝ (fun r => L (euclideanCliffordCoordinateEquiv n
          (smoothAxial n a b (t, r • e)))) (Ioo (-δ) δ) := fun L r hr => by
      have h1 : AnalyticAt ℝ ℓ r := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have h2 := hAn (ℓ r) (by simpa [hℓ] using hmemΩ r hr)
      have h3 := (L.analyticAt _).comp (h2.comp h1)
      refine h3.congr (Filter.Eventually.of_forall fun r' => ?_)
      simp [Function.comp_apply, hℓ, ckCoordinates]
    -- the scalar part is `α(t, ·)`
    set L₁ : EuclideanCliffordCoordinates n →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        ((cliffordScalarCoord n).comp (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)
    set L₂ : EuclideanCliffordCoordinates n →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        (((cliffordScalarCoord n).comp (LinearMap.mulLeft ℝ (ιₙ e))).comp
          (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)
    have hL₁ : (fun r => L₁ (euclideanCliffordCoordinateEquiv n (smoothAxial n a b (t, r • e)))) =
        fun r => α (t, r) := funext fun r => by
      simp [L₁, hFre, cliffordScalarCoord_one, cliffordScalarCoord_ι]
    have hL₂ : (fun r => L₂ (euclideanCliffordCoordinateEquiv n (smoothAxial n a b (t, r • e)))) =
        fun r => (-1) * (r * γ (t, r)) := funext fun r => by
      simp only [L₂, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply, hFre,
        mul_one, hee, map_add, map_smul, cliffordScalarCoord_ι, map_neg, cliffordScalarCoord_one,
        smul_eq_mul]
      ring
    have hgs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (-1) * (q.2 * γ q)) W :=
      contDiffOn_const.mul (contDiffOn_snd.mul hγs)
    refine ⟨?_, ?_⟩
    · have h := eqOn_zero_of_iteratedDeriv_eq_zero hδ (hL₁ ▸ hanal L₁) fun k => by
        rw [iteratedDeriv_slice hW hαs k htW]
        exact (hvan k t htW).1
      exact h
    · have h := eqOn_zero_of_iteratedDeriv_eq_zero hδ (hL₂ ▸ hanal L₂) fun k => by
        rw [show (fun r => (-1) * (r * γ (t, r))) = fun r => (fun q : ℝ × ℝ => (-1) * (q.2 * γ q)) (t, r)
          from rfl, iteratedDeriv_slice hW hgs k htW,
          axialRadialDeriv_iterate_const_mul hW (contDiffOn_snd.mul hγs) _ k htW]
        dsimp only
        rcases k with _ | j
        · simp
        · rw [axialRadialDeriv_iterate_snd_mul hW hγs j htW]
          dsimp only
          rw [(hvan j t htW).2]
          simp
      intro r hr
      have := h hr
      simp only [Pi.zero_apply] at this ⊢
      linarith
  -- `F = 0` near `(t₀, 0)`
  have hloc : smoothAxial n a b =ᶠ[𝓝 ((t₀, 0) : ℝ × EuclideanPoint n)] fun _ => 0 := by
    have hN : IsOpen {p : ℝ × EuclideanPoint n | |p.1 - t₀| < δ ∧ euclideanSqNorm p.2 < δ ^ 2} :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
        (isOpen_lt ((show Continuous fun x : EuclideanPoint n => euclideanSqNorm x from
          continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).comp continuous_snd)
          continuous_const)
    refine Filter.eventually_of_mem (hN.mem_nhds ⟨by simpa using hδ, by
      simpa [euclideanSqNorm, euclideanNormSq] using pow_pos hδ 2⟩) fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := hp
    set r := Real.sqrt (euclideanSqNorm p.2)
    have hr2 : r ^ 2 = euclideanSqNorm p.2 := Real.sq_sqrt (euclideanSqNorm_nonneg _)
    have hr : r ∈ Ioo (-δ) δ := by
      refine ⟨by linarith [Real.sqrt_nonneg (euclideanSqNorm p.2)], ?_⟩
      rw [Real.sqrt_lt' hδ]; exact hp2
    obtain ⟨hα0, hγ0⟩ := hslice p.1 hp1
    have ha0 : a (p.1, euclideanSqNorm p.2) = 0 := by
      have := hα0 hr; simpa [hαdef, hr2] using this
    have hb0 : b (p.1, euclideanSqNorm p.2) • ιₙ p.2 = 0 := by
      by_cases hz : p.2 = 0
      · simp [hz]
      · have hrpos : r ≠ 0 := by
          intro h0
          rw [h0] at hr2
          have : euclideanSqNorm p.2 = 0 := by rw [← hr2]; ring
          exact hz (by simpa [euclideanSqNorm, euclideanNormSq, Finset.sum_eq_zero_iff_of_nonneg,
            sq_nonneg, funext_iff] using this)
        have := hγ0 hr
        simp only [Pi.zero_apply, hγdef, hr2] at this
        rw [(mul_eq_zero.1 this).resolve_left hrpos, zero_smul]
    simp [smoothAxial, ha0, hb0]
  intro p hp
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq hn hΩo hUc hF smoothCKMonogenicOnNhd_zero
    (p₀ := ((t₀, 0) : ℝ × EuclideanPoint n))
    (by rw [mem_axialDomain]; simpa [euclideanSqNorm, euclideanNormSq] using ht₀) hloc hp

end CliffordAnalysis
