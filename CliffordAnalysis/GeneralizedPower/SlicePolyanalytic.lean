/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SliceRadon
public import CliffordAnalysis.CKSmooth.PolyanalyticMonogenic

/-!
# Slice polyanalytic functions and the global operator

[DDG23b, Definition 7.1, Proposition 7.2, Definition 7.6 and Remark 7.7, pp. 27–28; p. 30]. On the
slice `ℂ_ω = {u + vω}` of `ℝ^{n+1}`, `ω` a unit vector, the slice Cauchy–Riemann operator is
`∂ᵤ + ω∂ᵥ` (`sliceCauchyRiemann`, in coordinates). A **slice function** is `α(u, v) + ω β(u, v)` on
every slice, `α` even and `β` odd in `v` (`IsSliceFunctionOn`); it is **slice polyanalytic of
order `M + 1`** when it is moreover `C^{M+1}` and `(∂ᵤ + ω∂ᵥ)^{M+1} f(u + vω) = 0`
(`IsSlicePolyanalyticOn`, Definition 7.1).

* `isSlicePolyanalyticOn_iff`, `eqOn_of_sum_ckParavectorConj_pow_mul_eq` — **the polyanalytic
  decomposition** (Proposition 7.2): on an axially symmetric slice domain `Ω_D`,
  `f = ∑_{k≤M} x̄ᵏ fₖ` with unique slice monogenic `fₖ`.
* `globalOperator` — **the global operator** `V f = ∂₀ f + (x/|x|²) ∑ₗ xₗ ∂ₗ f` (Definition 7.6),
  local (`globalOperator_congr_of_eventuallyEq`), equal off the axis to `∂ᵤ + ω∂ᵥ` on the slice
  through the point (`coord_globalOperator_slicePoint`); its kernel consists of slice monogenic
  functions (`isSliceMonogenicOn_of_globalOperator_eq_zero`, Remark 7.7).
* `globalOperator_ckParavectorConj_pow_mul` — `V (x̄ᵏ f) = 2k x̄^{k−1} f` for slice monogenic `f`
  (the source's [10, Proposition 3.4], used on p. 30), whence `Vᴹ (∑_{k≤M} x̄ᵏ fₖ) = 2ᴹ M! f_M`
  (`eqOn_globalOperator_iterate_sum_ckParavectorConj_pow_mul`) and `Vᴹ (x̄ᵏ xʲ) = 2ᴹ M! δ_{M,k} xʲ`
  for `k ≤ M` (`eqOn_globalOperator_iterate_ckParavectorConj_pow_mul_ckParavector_pow`), off the
  axis.

The decomposition is proved once for a Cauchy–Riemann operator `∂ᵤ + J∂ᵥ`, `J² = −1`, on maps
`ℂ → E` (`cauchyRiemannOp`), with the complex scalars acting through `J` (`crSmul`): the Leibniz
rule `(∂ᵤ + J∂ᵥ)(c g) = (2∂_z̄ c) g + c (∂ᵤ + J∂ᵥ) g` (`cauchyRiemannOp_crSmul`) gives
`(∂ᵤ + J∂ᵥ)ʲ (∑ₖ z̄ᵏ cₖ) = ∑ₖ 2ʲ k!/(k − j)! z̄^{k−j} cₖ` (`eqOn_cauchyRiemannOp_iterate_sum`),
hence uniqueness (`eqOn_zero_of_sum_conj_pow`); the components are
`gₖ = ∑ᵢ (1/2)ᵏ (−1/2)ⁱ/(i! k!) z̄ⁱ (∂ᵤ + J∂ᵥ)^{k+i} g`, the analogue of [DDG23b, (7.1)], with
`(∂ᵤ + J∂ᵥ) gₖ = 0` by telescoping and `∑ₖ z̄ᵏ gₖ = g` by the binomial theorem. On each slice
`J` is left multiplication by `ω`; for the existence half it is `(a, b) ↦ (−b, a)` on the stem
`(α, β)` of `f` (`slicePairMap`), whose components stay even/odd and give the `fₖ` as slice
functions (`sliceStem`). The source's `S^{n−1}` is nonempty: Proposition 7.2 assumes `n ≥ 1`,
without which every function would be slice monogenic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set Finset

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The Cauchy–Riemann operator `∂ᵤ + J ∂ᵥ` and its polyanalytic decomposition -/

section CauchyRiemannOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E}

/-- The Cauchy–Riemann operator `g ↦ ∂ᵤ g + J ∂ᵥ g` on maps `ℂ → E`, `z = u + iv`. -/
def cauchyRiemannOp (J : E →L[ℝ] E) (g : ℂ → E) : ℂ → E :=
  fun z => fderiv ℝ g z 1 + J (fderiv ℝ g z I)

/-- The Cauchy–Riemann system is `(∂ᵤ + J∂ᵥ) g = 0` at a point of differentiability. -/
theorem isCauchyRiemannAt_iff {g : ℂ → E} {z : ℂ} :
    IsCauchyRiemannAt J g z ↔ DifferentiableAt ℝ g z ∧ cauchyRiemannOp J g z = 0 :=
  Iff.rfl

/-- A solution of the Cauchy–Riemann system is annihilated by `∂ᵤ + J∂ᵥ`. -/
theorem IsCauchyRiemannAt.cauchyRiemannOp_eq_zero {g : ℂ → E} {z : ℂ}
    (hg : IsCauchyRiemannAt J g z) : cauchyRiemannOp J g z = 0 :=
  hg.2

/-- `∂ᵤ + J ∂ᵥ` only sees the germ. -/
theorem cauchyRiemannOp_congr_of_eventuallyEq {g h : ℂ → E} {z : ℂ} (hgh : g =ᶠ[𝓝 z] h) :
    cauchyRiemannOp J g z = cauchyRiemannOp J h z := by
  simp only [cauchyRiemannOp, hgh.fderiv_eq]

/-- `∂ᵤ + J ∂ᵥ` costs one derivative. -/
theorem contDiffOn_cauchyRiemannOp {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U) {k : ℕ}
    (hg : ContDiffOn ℝ (k + 1 : ℕ) g U) : ContDiffOn ℝ k (cauchyRiemannOp J g) U := by
  have hd := hg.fderiv_of_isOpen hU (m := (k : WithTop ℕ∞)) (by push_cast; exact le_rfl)
  exact ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).contDiff.comp_contDiffOn hd).add
    (J.contDiff.comp_contDiffOn ((ContinuousLinearMap.apply ℝ E I).contDiff.comp_contDiffOn hd))

/-- `(∂ᵤ + J∂ᵥ)ʳ g` is `C^{N−r}` on an open set where `g` is `C^N`. -/
theorem contDiffOn_cauchyRiemannOp_iterate {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U) {N : ℕ}
    (hg : ContDiffOn ℝ N g U) {r : ℕ} (hr : r ≤ N) :
    ContDiffOn ℝ (N - r : ℕ) ((cauchyRiemannOp J)^[r] g) U := by
  induction r with
  | zero => simpa using hg
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h := ih (by omega)
    rw [show N - r = N - (r + 1) + 1 by omega] at h
    exact contDiffOn_cauchyRiemannOp hU h

/-- `∂ᵤ + J∂ᵥ` is additive at a point where the summands are differentiable. -/
theorem cauchyRiemannOp_finset_sum {ι : Type*} (s : Finset ι) {G : ι → ℂ → E} {z : ℂ}
    (hG : ∀ i ∈ s, DifferentiableAt ℝ (G i) z) :
    cauchyRiemannOp J (fun w => ∑ i ∈ s, G i w) z = ∑ i ∈ s, cauchyRiemannOp J (G i) z := by
  simp only [cauchyRiemannOp, fderiv_fun_sum hG, FunLike.coe_sum, Finset.sum_apply,
    map_sum, Finset.sum_add_distrib]

/-- The complex scalars acting through `J`: `(a + ib) · e = a e + b J e`. -/
def crSmul (J : E →L[ℝ] E) (c : ℂ) : E →L[ℝ] E :=
  c.re • ContinuousLinearMap.id ℝ E + c.im • J

/-- `(a + ib) · e = a e + b J e`. -/
theorem crSmul_apply (c : ℂ) (e : E) : crSmul J c e = c.re • e + c.im • J e := by
  simp [crSmul]

/-- The action is additive in the scalar. -/
theorem crSmul_add (c d : ℂ) (e : E) : crSmul J (c + d) e = crSmul J c e + crSmul J d e := by
  simp only [crSmul_apply, add_re, add_im, add_smul]
  abel

/-- `0 · e = 0`. -/
theorem crSmul_zero (e : E) : crSmul J 0 e = 0 := by
  simp [crSmul_apply]

/-- Real scalars act as themselves. -/
theorem crSmul_ofReal (r : ℝ) (e : E) : crSmul J (r : ℂ) e = r • e := by
  simp [crSmul_apply]

/-- `1 · e = e`. -/
theorem crSmul_one (e : E) : crSmul J 1 e = e := by
  simpa using crSmul_ofReal (J := J) 1 e

/-- The action is additive in the scalar, for finite sums. -/
theorem crSmul_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (e : E) :
    crSmul J (∑ i ∈ s, c i) e = ∑ i ∈ s, crSmul J (c i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crSmul_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, crSmul_add, ih]

/-- For `J² = −1` the action is multiplicative: `(cd) · e = c · (d · e)`. -/
theorem crSmul_mul (hJ : ∀ e, J (J e) = -e) (c d : ℂ) (e : E) :
    crSmul J (c * d) e = crSmul J c (crSmul J d e) := by
  simp only [crSmul_apply, mul_re, mul_im, map_add, map_smul, hJ]
  module

/-- `J` commutes with the action. -/
theorem crSmul_comm (c : ℂ) (e : E) : J (crSmul J c e) = crSmul J c (J e) := by
  simp only [crSmul_apply, map_add, map_smul]

/-- For `J² = −1` a nonzero scalar acts injectively. -/
theorem eq_zero_of_crSmul_eq_zero (hJ : ∀ e, J (J e) = -e) {c : ℂ} (hc : c ≠ 0) {e : E}
    (h : crSmul J c e = 0) : e = 0 := by
  have h' := congrArg (crSmul J c⁻¹) h
  rwa [← crSmul_mul hJ, inv_mul_cancel₀ hc, crSmul_one, map_zero] at h'

/-- **The Leibniz rule for `∂ᵤ + J ∂ᵥ`**: `(∂ᵤ + J∂ᵥ)(c g) = (2∂_z̄ c) g + c (∂ᵤ + J∂ᵥ) g`, with
`2∂_z̄ c = ∂ᵤc + i∂ᵥc` and the complex scalars acting through `J`. -/
theorem cauchyRiemannOp_crSmul (hJ : ∀ e, J (J e) = -e) {c : ℂ → ℂ} {g : ℂ → E} {z : ℂ}
    (hc : DifferentiableAt ℝ c z) (hg : DifferentiableAt ℝ g z) :
    cauchyRiemannOp J (fun w => crSmul J (c w) (g w)) z =
      crSmul J (fderiv ℝ c z 1 + I * fderiv ℝ c z I) (g z) +
        crSmul J (c z) (cauchyRiemannOp J g z) := by
  have hre : HasFDerivAt (fun w => (c w).re) (reCLM.comp (fderiv ℝ c z)) z :=
    reCLM.hasFDerivAt.comp z hc.hasFDerivAt
  have him : HasFDerivAt (fun w => (c w).im) (imCLM.comp (fderiv ℝ c z)) z :=
    imCLM.hasFDerivAt.comp z hc.hasFDerivAt
  have h := (hre.smul hg.hasFDerivAt).add (him.smul (J.hasFDerivAt.comp z hg.hasFDerivAt))
  have hfun : (fun w => crSmul J (c w) (g w)) =
      ((fun w => (c w).re) • g) + ((fun w => (c w).im) • (⇑J ∘ g)) := by
    funext w
    simp [crSmul_apply]
  rw [hfun]
  unfold cauchyRiemannOp
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, crSmul_apply, add_re, add_im,
    mul_re, mul_im, I_re, I_im, map_add, map_smul, hJ, Function.comp_apply]
  module

/-- `2∂_z̄ (a z̄ᵏ) = 2k a z̄^{k−1}`. -/
theorem fderiv_const_mul_conj_pow (a : ℂ) (k : ℕ) (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ => a * conj w ^ k) z ∧
      fderiv ℝ (fun w : ℂ => a * conj w ^ k) z 1 + I * fderiv ℝ (fun w : ℂ => a * conj w ^ k) z I =
        a * (2 * k) * conj z ^ (k - 1) := by
  have h1 : HasDerivAt (fun u : ℂ => a * u ^ k) (a * (k * conj z ^ (k - 1))) (conj z) :=
    (hasDerivAt_pow k _).const_mul a
  have h2 := (h1.hasFDerivAt.restrictScalars ℝ).comp z Complex.conjCLE.hasFDerivAt
  refine ⟨h2.differentiableAt, ?_⟩
  rw [show (fun w : ℂ => a * conj w ^ k) = (fun u : ℂ => a * u ^ k) ∘ ⇑(starRingEnd ℂ) from rfl,
    h2.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring_nf
  rw [I_sq]
  ring

/-- `2∂_z̄ c = 0` for holomorphic `c`. -/
theorem fderiv_add_I_mul_fderiv_eq_zero {c : ℂ → ℂ} {z : ℂ} (hc : DifferentiableAt ℂ c z) :
    fderiv ℝ c z 1 + I * fderiv ℝ c z I = 0 := by
  rw [hc.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have h : fderiv ℂ c z I = I * fderiv ℂ c z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h, ← mul_assoc, I_mul_I]
  ring

/-- `(−c) · e = −(c · e)`. -/
theorem crSmul_neg (c : ℂ) (e : E) : crSmul J (-c) e = -crSmul J c e := by
  simp only [crSmul_apply, neg_re, neg_im, neg_smul]
  abel

/-- `c g` is differentiable with `c` and `g`. -/
theorem differentiableAt_crSmul {c : ℂ → ℂ} {g : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hg : DifferentiableAt ℝ g z) : DifferentiableAt ℝ (fun w => crSmul J (c w) (g w)) z := by
  have hfun : (fun w => crSmul J (c w) (g w)) =
      fun w => (c w).re • g w + (c w).im • J (g w) := by
    funext w
    simp [crSmul_apply]
  rw [hfun]
  exact ((reCLM.differentiableAt.comp z hc).smul hg).add
    ((imCLM.differentiableAt.comp z hc).smul (J.differentiableAt.comp z hg))

/-- `∂ᵤ + J∂ᵥ` annihilates the constants. -/
theorem cauchyRiemannOp_const (e : E) (z : ℂ) : cauchyRiemannOp J (fun _ => e) z = 0 := by
  simp [cauchyRiemannOp]

/-- **`(∂ᵤ + J∂ᵥ)ʲ (∑ₖ z̄ᵏ cₖ) = ∑ₖ 2ʲ k!/(k − j)! z̄^{k−j} cₖ`** on an open set where the `cₖ`
satisfy the Cauchy–Riemann system. -/
theorem eqOn_cauchyRiemannOp_iterate_sum (hJ : ∀ e, J (J e) = -e) {U : Set ℂ} (hU : IsOpen U)
    (s : Finset ℕ) {c : ℕ → ℂ → E} (hc : ∀ k ∈ s, ∀ z ∈ U, IsCauchyRiemannAt J (c k) z) (j : ℕ) :
    EqOn ((cauchyRiemannOp J)^[j] fun w => ∑ k ∈ s, crSmul J (conj w ^ k) (c k w))
      (fun w => ∑ k ∈ s,
        crSmul J (((2 ^ j * k.descFactorial j : ℕ) : ℂ) * conj w ^ (k - j)) (c k w)) U := by
  induction j with
  | zero => intro z _; simp
  | succ j ih =>
    intro z hz
    rw [Function.iterate_succ_apply',
      cauchyRiemannOp_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hU.mem_nhds hz)),
      cauchyRiemannOp_finset_sum s fun k hk =>
        differentiableAt_crSmul (fderiv_const_mul_conj_pow _ _ z).1 (hc k hk z hz).1]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hdc, hval⟩ :=
      fderiv_const_mul_conj_pow (((2 ^ j * k.descFactorial j : ℕ) : ℂ)) (k - j) z
    rw [cauchyRiemannOp_crSmul hJ hdc (hc k hk z hz).1, hval,
      (hc k hk z hz).cauchyRiemannOp_eq_zero, map_zero, add_zero,
      Nat.descFactorial_succ, Nat.sub_sub]
    congr 2
    push_cast
    ring

/-- **The components are unique**: if `∑_{k<N} z̄ᵏ cₖ = 0` on an open set where the `cₖ` satisfy
the Cauchy–Riemann system, every `cₖ` vanishes there. -/
theorem eqOn_zero_of_sum_conj_pow (hJ : ∀ e, J (J e) = -e) {U : Set ℂ} (hU : IsOpen U) :
    ∀ (N : ℕ) {c : ℕ → ℂ → E}, (∀ k < N, ∀ z ∈ U, IsCauchyRiemannAt J (c k) z) →
      EqOn (fun w => ∑ k ∈ range N, crSmul J (conj w ^ k) (c k w)) 0 U →
        ∀ k < N, EqOn (c k) 0 U := by
  intro N
  induction N with
  | zero => intro c _ _ k hk; omega
  | succ N ih =>
    intro c hc h
    have hD := eqOn_cauchyRiemannOp_iterate_sum hJ hU (range (N + 1))
      (fun k hk => hc k (Finset.mem_range.1 hk)) 1
    set c' : ℕ → ℂ → E := fun k w => crSmul J ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) (c (k + 1) w)
    have hc' : ∀ k < N, ∀ z ∈ U, IsCauchyRiemannAt J (c' k) z := fun k hk z hz =>
      (hc (k + 1) (by omega) z hz).comp_clm (fun e => (crSmul_comm _ e).symm)
    have hsum : EqOn (fun w => ∑ k ∈ range N, crSmul J (conj w ^ k) (c' k w)) 0 U := by
      intro z hz
      have e := hD hz
      rw [Function.iterate_one, cauchyRiemannOp_congr_of_eventuallyEq
        (h.eventuallyEq_of_mem (hU.mem_nhds hz))] at e
      have e0 : cauchyRiemannOp J (0 : ℂ → E) z = 0 := cauchyRiemannOp_const 0 z
      rw [e0] at e
      beta_reduce at e
      rw [Finset.sum_range_succ'] at e
      simp only [Nat.descFactorial_one, Nat.zero_sub, Nat.cast_zero,
        mul_zero, zero_mul, crSmul_zero, add_zero] at e
      rw [Pi.zero_apply, e]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c', ← crSmul_mul hJ, Nat.add_sub_cancel]
      congr 2
      push_cast
      ring
    have hzero := ih hc' hsum
    have hsucc : ∀ k < N, EqOn (c (k + 1)) 0 U := fun k hk z hz =>
      eq_zero_of_crSmul_eq_zero hJ (by norm_cast) (hzero k hk hz)
    intro k hk
    rcases k with _ | k
    · intro z hz
      have e := h hz
      beta_reduce at e
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k hk =>
        by rw [hsucc k (Finset.mem_range.1 hk) hz, Pi.zero_apply, map_zero]] at e
      simpa [crSmul_one] using e
    · exact hsucc k (by omega)

/-- The weight of `(∂ᵤ + J∂ᵥ)^{k+i} g` in the `k`-th component, `(1/2)ᵏ (−1/2)ⁱ/(i! k!)`. -/
private def crWeight (k i : ℕ) : ℂ := (((1 / 2 : ℝ) ^ k * polyanalyticWeight k i (1 / 2) : ℝ) : ℂ)

private theorem crWeight_succ (k i : ℕ) :
    crWeight k (i + 1) * (2 * ((i + 1 : ℕ) : ℂ)) = -crWeight k i := by
  simp only [crWeight, polyanalyticWeight, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The `k`-th component of the polyanalytic decomposition,
`∑ᵢ (1/2)ᵏ (−1/2)ⁱ/(i! k!) z̄ⁱ (∂ᵤ + J∂ᵥ)^{k+i} g`. -/
private def crComponent (J : E →L[ℝ] E) (M : ℕ) (g : ℂ → E) (k : ℕ) : ℂ → E :=
  fun w => ∑ i ∈ range (M + 1 - k),
    crSmul J (crWeight k i * conj w ^ i) ((cauchyRiemannOp J)^[k + i] g w)

/-- **The polyanalytic decomposition**: a map with `C^{M+1}` coordinates on an open set `U` with
`(∂ᵤ + J∂ᵥ)^{M+1} g = 0` there is `∑_{k≤M} z̄ᵏ gₖ` with `gₖ` satisfying the Cauchy–Riemann
system on `U`. -/
private theorem crComponent_spec (hJ : ∀ e, J (J e) = -e) {U : Set ℂ} (hU : IsOpen U) {M : ℕ}
    {g : ℂ → E} (hg : ContDiffOn ℝ (M + 1 : ℕ) g U)
    (h0 : ∀ z ∈ U, (cauchyRiemannOp J)^[M + 1] g z = 0) :
    (∀ k ≤ M, ∀ z ∈ U, IsCauchyRiemannAt J (crComponent J M g k) z) ∧
      EqOn g (fun w => ∑ k ∈ range (M + 1), crSmul J (conj w ^ k) (crComponent J M g k w)) U := by
  have hC1 : ∀ r ≤ M, ContDiffOn ℝ 1 ((cauchyRiemannOp J)^[r] g) U := fun r hr =>
    (contDiffOn_cauchyRiemannOp_iterate hU hg (by omega : r ≤ M + 1)).of_le
      (by exact_mod_cast (show 1 ≤ M + 1 - r by omega))
  have hdiff : ∀ r ≤ M, ∀ z ∈ U, DifferentiableAt ℝ ((cauchyRiemannOp J)^[r] g) z :=
    fun r hr z hz => ((hC1 r hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  refine ⟨fun k hk z hz => ?_, fun z hz => ?_⟩
  · have hd : ∀ i ∈ range (M + 1 - k), DifferentiableAt ℝ (fun w =>
        crSmul J (crWeight k i * conj w ^ i) ((cauchyRiemannOp J)^[k + i] g w)) z :=
      fun i hi => differentiableAt_crSmul (fderiv_const_mul_conj_pow _ _ z).1
        (hdiff (k + i) (by have := Finset.mem_range.1 hi; omega) z hz)
    refine ⟨DifferentiableAt.fun_sum hd, ?_⟩
    change cauchyRiemannOp J (crComponent J M g k) z = 0
    unfold crComponent
    rw [cauchyRiemannOp_finset_sum _ hd, Finset.sum_congr rfl fun i hi => cauchyRiemannOp_crSmul hJ
      (fderiv_const_mul_conj_pow _ _ z).1
      (hdiff (k + i) (by have := Finset.mem_range.1 hi; omega) z hz)]
    simp only [fun i => (fderiv_const_mul_conj_pow (crWeight k i) i z).2]
    rw [Finset.sum_add_distrib, show M + 1 - k = M - k + 1 by omega, Finset.sum_range_succ',
      Finset.sum_range_succ (fun i => crSmul J (crWeight k i * conj z ^ i)
        (cauchyRiemannOp J ((cauchyRiemannOp J)^[k + i] g) z))]
    simp only [← Function.iterate_succ_apply' (cauchyRiemannOp J), Nat.cast_zero, mul_zero,
      zero_mul, crSmul_zero, add_zero]
    rw [show (k + (M - k)).succ = M + 1 by omega, h0 z hz, map_zero, add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Nat.add_sub_cancel, show k + (i + 1) = (k + i).succ by omega,
      crWeight_succ, neg_mul, crSmul_neg, neg_add_cancel]
  · -- the sum of the components, by the binomial theorem
    beta_reduce
    have e1 : ∑ k ∈ range (M + 1), crSmul J (conj z ^ k) (crComponent J M g k z) =
        ∑ k ∈ range (M + 1), ∑ i ∈ range (M + 1 - k),
          crSmul J (crWeight k i * conj z ^ (k + i)) ((cauchyRiemannOp J)^[k + i] g z) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [crComponent, map_sum, ← crSmul_mul hJ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]
      ring_nf
    have e2 : ∀ r ∈ range (M + 1), ∑ k ∈ range (r + 1),
        crSmul J (crWeight k (r - k) * conj z ^ (k + (r - k)))
          ((cauchyRiemannOp J)^[k + (r - k)] g z) =
        crSmul J ((if r = 0 then (1 : ℂ) else 0) * conj z ^ r) ((cauchyRiemannOp J)^[r] g z) := by
      intro r _
      have hw : ∑ k ∈ range (r + 1), crWeight k (r - k) = if r = 0 then (1 : ℂ) else 0 := by
        have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_pow_mul_polyanalyticWeight (1 / 2) r)
        simp only [ofReal_sum] at h
        rw [show (if r = 0 then (1 : ℂ) else 0) = ((if r = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) by
          split_ifs <;> simp, ← h]
        rfl
      rw [← hw, Finset.sum_mul, crSmul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show k + (r - k) = r by have := Finset.mem_range.1 hk; omega]
    rw [e1, ← Finset.sum_range_diag_flip, Finset.sum_congr rfl e2, Finset.sum_range_succ']
    simp [crSmul_zero, crSmul_one]

section TwoSpaces

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {J' : E' →L[ℝ] E'}
  {L : E →L[ℝ] E'}

/-- A real linear map intertwining `J` and `J′` intertwines the Cauchy–Riemann operators. -/
theorem cauchyRiemannOp_comp_clm (hL : ∀ e, L (J e) = J' (L e)) {G : ℂ → E} {z : ℂ}
    (hG : DifferentiableAt ℝ G z) :
    cauchyRiemannOp J' (fun w => L (G w)) z = L (cauchyRiemannOp J G z) := by
  have h := (L.hasFDerivAt.comp z hG.hasFDerivAt).fderiv
  rw [show (fun w => L (G w)) = ⇑L ∘ G from rfl]
  simp only [cauchyRiemannOp, h, ContinuousLinearMap.coe_comp, Function.comp_apply, map_add, hL]

/-- A real linear map intertwining `J` and `J′` keeps the Cauchy–Riemann system. -/
theorem IsCauchyRiemannAt.comp_clm' (hL : ∀ e, L (J e) = J' (L e)) {G : ℂ → E} {z : ℂ}
    (hG : IsCauchyRiemannAt J G z) : IsCauchyRiemannAt J' (fun w => L (G w)) z :=
  ⟨L.differentiableAt.comp z hG.1, by
    change cauchyRiemannOp J' _ z = 0
    rw [cauchyRiemannOp_comp_clm hL hG.1, hG.cauchyRiemannOp_eq_zero, map_zero]⟩

/-- A real linear map intertwining `J` and `J′` intertwines the actions of `ℂ`. -/
theorem crSmul_comp_clm (hL : ∀ e, L (J e) = J' (L e)) (c : ℂ) (e : E) :
    L (crSmul J c e) = crSmul J' c (L e) := by
  simp only [crSmul_apply, map_add, map_smul, hL]

end TwoSpaces

/-- An involution anticommuting with `J`, composed with the conjugation of `ℂ`, keeps the
Cauchy–Riemann operator. -/
theorem cauchyRiemannOp_comp_conj {σ : E →L[ℝ] E} (hσ : ∀ e, σ (J e) = -J (σ e)) {G : ℂ → E}
    {z : ℂ} (hG : DifferentiableAt ℝ G (conj z)) :
    cauchyRiemannOp J (fun w => σ (G (conj w))) z = σ (cauchyRiemannOp J G (conj z)) := by
  have h := (σ.hasFDerivAt.comp z (hasFDerivAt_comp_conj hG.hasFDerivAt)).fderiv
  rw [show (fun w => σ (G (conj w))) = ⇑σ ∘ fun w => G (conj w) from rfl]
  simp only [cauchyRiemannOp, h, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I, map_neg,
    map_add, hσ]

/-- An involution anticommuting with `J` conjugates the action of `ℂ`. -/
theorem crSmul_comp_conj {σ : E →L[ℝ] E} (hσ : ∀ e, σ (J e) = -J (σ e)) (c : ℂ) (e : E) :
    σ (crSmul J c e) = crSmul J (conj c) (σ e) := by
  simp only [crSmul_apply, map_add, map_smul, hσ, conj_re, conj_im, smul_neg, neg_smul]

end CauchyRiemannOperator

/-! ## Slice functions -/

section Slice

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The slice Cauchy–Riemann operator** `∂ᵤ + ω ∂ᵥ` on the slice `ℂ_ω`, in coordinates
[DDG23b, Definition 7.1, p. 27]. -/
abbrev sliceCauchyRiemann (ω : unitSphere n) :
    (ℂ → EuclideanCliffordCoordinates n) → ℂ → EuclideanCliffordCoordinates n :=
  cauchyRiemannOp (cliffordCoordMulLeft (sliceUnit ω))

/-- **Slice functions** [DDG23b, Definition 7.1, p. 27]: on every slice in `Ω`,
`f(u + vω) = α(u, v) + ω β(u, v)` with `α` even and `β` odd in `v`, independent of `ω`. -/
def IsSliceFunctionOn (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∃ α β : ℂ → EuclideanCliffordAlgebra n, (∀ z, α (conj z) = α z) ∧ (∀ z, β (conj z) = -β z) ∧
    ∀ ω z, slicePoint ω z ∈ Ω → f (slicePoint ω z) = α z + sliceUnit ω * β z

/-- **Slice polyanalytic functions of order `M + 1`** [DDG23b, Definition 7.1, p. 27]: slice
functions with `C^{M+1}` coordinates on `Ω` and `(∂ᵤ + ω∂ᵥ)^{M+1} f(u + vω) = 0` on every slice. -/
def IsSlicePolyanalyticOn (M : ℕ) (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ContDiffOn ℝ (M + 1 : ℕ) (ckCoordinates f) Ω ∧ IsSliceFunctionOn f Ω ∧
    ∀ ω z, slicePoint ω z ∈ Ω → (sliceCauchyRiemann ω)^[M + 1] (sliceCoord f ω) z = 0

/-- On the slice `ℂ_ω` the complex scalars act by left multiplication with `ψ_ω(c) = a + bω`. -/
theorem crSmul_sliceUnit (ω : unitSphere n) (c : ℂ) (e : EuclideanCliffordCoordinates n) :
    crSmul (cliffordCoordMulLeft (sliceUnit ω)) c e = 𝔈 (sliceHom ω c * (𝔈).symm e) := by
  rw [crSmul_apply, sliceHom_apply, add_mul, map_add, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,
    one_mul, map_smul, LinearEquiv.apply_symm_apply, smul_mul_assoc, map_smul,
    cliffordCoordMulLeft_eq]

/-- `x̄ = ψ_ω(z̄)` on the slice `ℂ_ω`. -/
theorem ckParavectorConj_slicePoint (ω : unitSphere n) (z : ℂ) :
    ckParavectorConj (slicePoint ω z) = sliceHom ω (conj z) := by
  simp [ckParavectorConj, slicePoint, sliceHom_apply, map_smul, sub_eq_add_neg, neg_smul]

/-- `x = ψ_ω(z)` on the slice `ℂ_ω`. -/
theorem ckParavector_slicePoint (ω : unitSphere n) (z : ℂ) :
    ckParavector (slicePoint ω z) = sliceHom ω z :=
  paravector_slicePoint ω z

/-- Left multiplication by `x̄ᵏ` on the slice `ℂ_ω` is the action of `z̄ᵏ`. -/
theorem coord_ckParavectorConj_pow_mul_slicePoint (ω : unitSphere n) (k : ℕ) (w : ℂ)
    (a : EuclideanCliffordAlgebra n) :
    𝔈 (ckParavectorConj (slicePoint ω w) ^ k * a) =
      crSmul (cliffordCoordMulLeft (sliceUnit ω)) (conj w ^ k) (𝔈 a) := by
  rw [crSmul_sliceUnit, LinearEquiv.symm_apply_apply, ckParavectorConj_slicePoint, map_pow]

/-- The slice restriction of `x̄ᵏ f` is `z̄ᵏ` acting on that of `f`. -/
theorem sliceCoord_ckParavectorConj_pow_mul (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (ω : unitSphere n) (k : ℕ) (w : ℂ) :
    sliceCoord (fun q => ckParavectorConj q ^ k * f q) ω w =
      crSmul (cliffordCoordMulLeft (sliceUnit ω)) (conj w ^ k) (sliceCoord f ω w) := by
  rw [crSmul_sliceUnit, sliceCoord, sliceCoord, LinearEquiv.symm_apply_apply,
    ckParavectorConj_slicePoint, map_pow]

/-- The opposite unit vector. -/
def negUnitSphere (ω : unitSphere n) : unitSphere n :=
  ⟨-ω.1, by simp⟩

/-- The unit of the opposite slice is `−ω`. -/
theorem sliceUnit_negUnitSphere (ω : unitSphere n) :
    sliceUnit (negUnitSphere ω) = -sliceUnit ω := by
  simp [sliceUnit, negUnitSphere, spherePoint, map_neg]

/-- A unit vector of `ℝⁿ`, `n ≥ 1`. -/
theorem nonempty_unitSphere (hn : n ≠ 0) : Nonempty (unitSphere n) :=
  ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by simp⟩⟩

/-- **A slice function is its representation formula**: on `Ω_D`, `D` symmetric under
conjugation, `f(u + vω) = α(u, v) + ω β(u, v)` with `α`, `β` built from any slice `ℂ_{ω₀}`. -/
theorem IsSliceFunctionOn.eq_sliceEven_add_sliceOdd {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceFunctionOn f (axialSliceDomain D)) (ω₀ ω : unitSphere n) {z : ℂ} (hz : z ∈ D) :
    f (slicePoint ω z) = sliceEven f ω₀ z + sliceUnit ω * sliceOdd f ω₀ z := by
  obtain ⟨α, β, hα, hβ, hf⟩ := hf
  have hm : ∀ (ω : unitSphere n) w, w ∈ D → slicePoint ω w ∈ axialSliceDomain D := fun ω w hw =>
    (slicePoint_mem_axialSliceDomain_iff hsymm ω w).2 hw
  have h₁ := hf ω₀ z (hm ω₀ z hz)
  have h₂ := hf ω₀ _ (hm ω₀ _ (hsymm z hz))
  rw [hα, hβ, mul_neg] at h₂
  rw [hf ω z (hm ω z hz), sliceEven, sliceOdd, h₁, h₂]
  have e1 : (1 / 2 : ℝ) • (α z + sliceUnit ω₀ * β z + (α z + -(sliceUnit ω₀ * β z))) = α z := by
    module
  have e2 : (1 / 2 : ℝ) • (sliceUnit ω₀ * (α z + -(sliceUnit ω₀ * β z) -
      (α z + sliceUnit ω₀ * β z))) = β z := by
    rw [show α z + -(sliceUnit ω₀ * β z) - (α z + sliceUnit ω₀ * β z) =
      (-2 : ℝ) • (sliceUnit ω₀ * β z) by module, mul_smul_comm, ← mul_assoc, sliceUnit_mul_self,
      smul_smul]
    norm_num
  rw [e1, e2]

/-! ### Stems: pairs `(α, β)` with the complex structure `(a, b) ↦ (−b, a)` -/

/-- The conjugation `(a, b) ↦ (a, −b)` of a stem. -/
def pairConj (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.fst ℝ E E).prod (-ContinuousLinearMap.snd ℝ E E)

/-- The conjugation of a stem, pointwise. -/
theorem pairConj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E × E) :
    pairConj E e = (e.1, -e.2) :=
  rfl

/-- `(a, b) ↦ (−b, a)` squares to `−1`. -/
theorem pairComplexStructure_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E × E) : pairComplexStructure E (pairComplexStructure E e) = -e := by
  ext <;> simp [pairComplexStructure_apply]

/-- The conjugation of stems anticommutes with `(a, b) ↦ (−b, a)`. -/
theorem pairConj_pairComplexStructure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E × E) :
    pairConj E (pairComplexStructure E e) = -pairComplexStructure E (pairConj E e) := by
  ext <;> simp [pairComplexStructure_apply, pairConj_apply]

/-- The value `a + ω b` on the slice `ℂ_ω` of a stem `(a, b)`, in coordinates. -/
def slicePairMap (ω : unitSphere n) :
    (EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n) →L[ℝ]
      EuclideanCliffordCoordinates n :=
  ContinuousLinearMap.fst ℝ _ _ + (cliffordCoordMulLeft (sliceUnit ω)).comp
    (ContinuousLinearMap.snd ℝ _ _)

/-- The value `a + ω b`, pointwise. -/
theorem slicePairMap_apply (ω : unitSphere n)
    (e : EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n) :
    slicePairMap ω e = e.1 + cliffordCoordMulLeft (sliceUnit ω) e.2 :=
  rfl

/-- `(a, b) ↦ a + ω b` intertwines `(a, b) ↦ (−b, a)` with left multiplication by `ω`. -/
theorem slicePairMap_pairComplexStructure (ω : unitSphere n)
    (e : EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n) :
    slicePairMap ω (pairComplexStructure _ e) =
      cliffordCoordMulLeft (sliceUnit ω) (slicePairMap ω e) := by
  simp only [slicePairMap_apply, pairComplexStructure_apply, map_add,
    cliffordCoordMulLeft_sliceUnit_sq]
  abel

/-- **The slice function of a stem** `G = (α, β)`: `α(x₀, |x|) + (x/|x|) β(x₀, |x|)`, read at
`x₀ + i|x|`. -/
def sliceStem (G : ℂ → EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (G ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).1 +
    (euclideanNorm p.2)⁻¹ • (ιₙ p.2 * (𝔈).symm (G ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).2)

/-- On the slice `ℂ_ω`, the slice function of a stem with `G(z̄) = Ḡ(z)` is `α + ω β`. -/
theorem sliceStem_slicePoint {D : Set ℂ}
    {G : ℂ → EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n}
    (hG : ∀ z ∈ D, G (conj z) = pairConj _ (G z)) (ω : unitSphere n) {z : ℂ} (hz : z ∈ D) :
    𝔈 (sliceStem G (slicePoint ω z)) = slicePairMap ω (G z) := by
  suffices h : sliceStem G (slicePoint ω z) =
      (𝔈).symm (G z).1 + sliceUnit ω * (𝔈).symm (G z).2 by
    rw [h, map_add, LinearEquiv.apply_symm_apply, slicePairMap_apply, cliffordCoordMulLeft_eq]
  have hnorm := euclideanNorm_smul_spherePoint z.im ω
  have hι : ιₙ (z.im • spherePoint ω) = z.im • sliceUnit ω := map_smul _ _ _
  simp only [sliceStem, slicePoint, hnorm, hι, smul_mul_assoc, smul_smul]
  rcases lt_trichotomy z.im 0 with h | h | h
  · have hz' : ((z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I) = conj z := by
      apply Complex.ext <;> simp [abs_of_neg h]
    have hv : |z.im|⁻¹ * z.im = -1 := by
      rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ h.ne]
    rw [hz', hG z hz, pairConj_apply, hv, map_neg, mul_neg, neg_one_smul, neg_neg]
  · have hc : conj z = z := Complex.conj_eq_iff_im.2 h
    have h2 : (G z).2 = 0 := by
      have e := congrArg Prod.snd (hG z hz)
      rw [hc, pairConj_apply] at e
      exact self_eq_neg.1 e
    have hz' : ((z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I) = z := by
      apply Complex.ext <;> simp [h]
    rw [hz', h2, h, abs_zero, inv_zero, zero_mul, zero_smul, map_zero, mul_zero]
  · have hz' : ((z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I) = z := by
      rw [abs_of_pos h]
      exact Complex.re_add_im z
    have hv : |z.im|⁻¹ * z.im = 1 := by
      rw [abs_of_pos h]
      field_simp
    rw [hz', hv, one_smul]

/-! ### Slice functions built from slice monogenic functions -/

/-- The powers of the conjugate paravector `x̄` have smooth coordinates. -/
theorem contDiff_ckCoordinates_ckParavectorConj_pow (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (ckCoordinates fun q : ℝ × EuclideanPoint n => ckParavectorConj q ^ k) := by
  set L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap
      ((𝔈).toLinearMap ∘ₗ ιₙ ∘ₗ LinearMap.snd ℝ ℝ (EuclideanPoint n))
  have h1 : ckCoordinates (fun q : ℝ × EuclideanPoint n => ckParavectorConj q) =
      fun q => q.1 • 𝔈 1 - L q := by
    funext q
    simp [ckCoordinates, ckParavectorConj, L, Algebra.algebraMap_eq_smul_one]
  have hx : ContDiff ℝ (⊤ : ℕ∞)
      (ckCoordinates fun q : ℝ × EuclideanPoint n => ckParavectorConj q) := by
    rw [h1]
    exact (contDiff_fst.smul contDiff_const).sub L.contDiff
  induction k with
  | zero =>
    simp only [pow_zero]
    exact contDiff_const
  | succ k ih =>
    simp only [pow_succ]
    exact contDiff_iff_contDiffAt.2 fun q =>
      contDiffAt_ckCoordinates_mul ih.contDiffAt hx.contDiffAt

/-- **Slice monogenic functions are slice functions** [DDG23, Theorem 2.4, p. 5]. -/
theorem IsSliceMonogenicOn.isSliceFunctionOn {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) :
    IsSliceFunctionOn f (axialSliceDomain D) := by
  rcases isEmpty_or_nonempty (unitSphere n) with h | ⟨⟨ω₀⟩⟩
  · exact ⟨0, 0, by simp, by simp, fun ω => (h.false ω).elim⟩
  · exact ⟨sliceEven f ω₀, sliceOdd f ω₀, sliceEven_conj f ω₀, sliceOdd_conj f ω₀,
      fun ω z hz => eq_sliceEven_add_sliceOdd hD hc hsymm hx₀ hf ω₀ ω
        ((slicePoint_mem_axialSliceDomain_iff hsymm ω z).1 hz)⟩

/-- `x̄ᵏ f` is a slice function with `f`. -/
theorem IsSliceFunctionOn.ckParavectorConj_pow_mul
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hf : IsSliceFunctionOn f Ω) (k : ℕ) :
    IsSliceFunctionOn (fun q => ckParavectorConj q ^ k * f q) Ω := by
  obtain ⟨α, β, hα, hβ, hf⟩ := hf
  have hre : ∀ z : ℂ, (conj (conj z) ^ k).re = (conj z ^ k).re := fun z => by
    rw [Complex.conj_conj, ← Complex.conj_re (z ^ k), map_pow]
  have him : ∀ z : ℂ, (conj (conj z) ^ k).im = -(conj z ^ k).im := fun z => by
    rw [Complex.conj_conj, ← map_pow, Complex.conj_im, neg_neg]
  refine ⟨fun z => (conj z ^ k).re • α z - (conj z ^ k).im • β z,
    fun z => (conj z ^ k).re • β z + (conj z ^ k).im • α z, fun z => ?_, fun z => ?_,
    fun ω z hz => ?_⟩
  · simp only [hre, him, hα, hβ]
    module
  · simp only [hre, him, hα, hβ]
    module
  · simp only
    rw [ckParavectorConj_slicePoint, ← map_pow, sliceHom_apply, hf ω z hz,
      Algebra.algebraMap_eq_smul_one]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, ← mul_assoc,
      sliceUnit_mul_self, neg_one_mul]
    module

/-- Being a slice function only depends on the values on the set. -/
theorem IsSliceFunctionOn.congr {f g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hg : IsSliceFunctionOn g Ω) (h : EqOn f g Ω) :
    IsSliceFunctionOn f Ω := by
  obtain ⟨α, β, hα, hβ, hg⟩ := hg
  exact ⟨α, β, hα, hβ, fun ω z hz => (h hz).trans (hg ω z hz)⟩

/-- Finite sums of slice functions are slice functions. -/
theorem isSliceFunctionOn_sum {ι : Type*} [Fintype ι]
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (h : ∀ i, IsSliceFunctionOn (G i) Ω) : IsSliceFunctionOn (fun q => ∑ i, G i q) Ω := by
  choose α β hα hβ hG using h
  refine ⟨fun z => ∑ i, α i z, fun z => ∑ i, β i z, fun z => by simp [hα], fun z => by simp [hβ],
    fun ω z hz => ?_⟩
  simp only [hG _ ω z hz, Finset.sum_add_distrib, Finset.mul_sum]

/-! ### The polyanalytic decomposition -/

/-- On the opposite slice a stem `(a, b)` takes the value `a − ω b`. -/
theorem slicePairMap_negUnitSphere (ω : unitSphere n)
    (e : EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n) :
    slicePairMap (negUnitSphere ω) e = e.1 - cliffordCoordMulLeft (sliceUnit ω) e.2 := by
  rw [slicePairMap_apply, sliceUnit_negUnitSphere, cliffordCoordMulLeft_eq, cliffordCoordMulLeft_eq,
    neg_mul, map_neg, sub_eq_add_neg]

/-- The slice `ℂ_ω`, `u + iv ↦ (u, v ω)`, is smooth. -/
theorem contDiff_slicePoint (ω : unitSphere n) : ContDiff ℝ (⊤ : ℕ∞) (slicePoint (n := n) ω) :=
  reCLM.contDiff.prodMk (imCLM.contDiff.smul contDiff_const)

/-- The existence half of Proposition 7.2: the components are the slice functions of the
components of the stem `(α, β)`, decomposed by `crComponent_spec` for `(a, b) ↦ (−b, a)`. -/
private theorem exists_sum_of_isSlicePolyanalyticOn (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {M : ℕ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSlicePolyanalyticOn M f (axialSliceDomain D)) :
    ∃ fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D)) ∧
        EqOn f (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
          (axialSliceDomain D) := by
  obtain ⟨ω₀⟩ := nonempty_unitSphere hn
  set E := EuclideanCliffordCoordinates n
  set P := pairComplexStructure E
  set J₀ := cliffordCoordMulLeft (sliceUnit ω₀)
  set g₀ := sliceCoord f ω₀
  set F : ℂ → E × E := fun z => (crEven g₀ z, crOdd J₀ g₀ z) with hFdef
  have hmem : ∀ (ω : unitSphere n) w, slicePoint ω w ∈ axialSliceDomain D ↔ w ∈ D :=
    fun ω w => slicePoint_mem_axialSliceDomain_iff hsymm ω w
  -- the stem
  have hF1 : ∀ ω, ∀ z ∈ D, sliceCoord f ω z = slicePairMap ω (F z) := by
    intro ω z hz
    rw [sliceCoord, hf.2.1.eq_sliceEven_add_sliceOdd hsymm ω₀ ω hz, map_add, slicePairMap_apply,
      coord_sliceEven, ← cliffordCoordMulLeft_apply, coord_sliceOdd]
  have hg₀ : ContDiffOn ℝ (M + 1 : ℕ) g₀ D :=
    hf.1.comp ((contDiff_slicePoint ω₀).of_le (by exact_mod_cast le_top)).contDiffOn
      fun w hw => (hmem ω₀ w).2 hw
  have hg₀c : ContDiffOn ℝ (M + 1 : ℕ) (fun w => g₀ (conj w)) D :=
    hg₀.comp Complex.conjCLE.contDiff.contDiffOn fun w hw => hsymm w hw
  have hFC : ContDiffOn ℝ (M + 1 : ℕ) F D :=
    ((hg₀.add hg₀c).const_smul (1 / 2 : ℝ)).prodMk
      ((J₀.contDiff.comp_contDiffOn (hg₀c.sub hg₀)).const_smul (1 / 2 : ℝ))
  have hdiff : ∀ j ≤ M, ∀ z ∈ D, DifferentiableAt ℝ ((cauchyRiemannOp P)^[j] F) z :=
    fun j hj z hz => (((contDiffOn_cauchyRiemannOp_iterate hD hFC (by omega : j ≤ M + 1)).of_le
      (by exact_mod_cast (show 1 ≤ M + 1 - j by omega))).contDiffAt
        (hD.mem_nhds hz)).differentiableAt one_ne_zero
  have hF3 : ∀ j ≤ M + 1, ∀ ω, ∀ z ∈ D, (sliceCauchyRiemann ω)^[j] (sliceCoord f ω) z =
      slicePairMap ω ((cauchyRiemannOp P)^[j] F z) := by
    intro j
    induction j with
    | zero => exact fun _ ω z hz => hF1 ω z hz
    | succ j ih =>
      intro hj ω z hz
      have hev : (sliceCauchyRiemann ω)^[j] (sliceCoord f ω) =ᶠ[𝓝 z]
          fun w => slicePairMap ω ((cauchyRiemannOp P)^[j] F w) := by
        filter_upwards [hD.mem_nhds hz] with w hw
        exact ih (by omega) ω w hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (cauchyRiemannOp_congr_of_eventuallyEq hev).trans
        (cauchyRiemannOp_comp_clm (slicePairMap_pairComplexStructure ω) (hdiff j (by omega) z hz))
  have hF0 : ∀ z ∈ D, (cauchyRiemannOp P)^[M + 1] F z = 0 := by
    intro z hz
    have h₁ := (hF3 (M + 1) le_rfl ω₀ z hz).symm.trans (hf.2.2 ω₀ z ((hmem ω₀ z).2 hz))
    have h₂ := (hF3 (M + 1) le_rfl (negUnitSphere ω₀) z hz).symm.trans
      (hf.2.2 (negUnitSphere ω₀) z ((hmem _ z).2 hz))
    rw [slicePairMap_apply] at h₁
    rw [slicePairMap_negUnitSphere] at h₂
    set X := (cauchyRiemannOp P)^[M + 1] F z
    have hb : cliffordCoordMulLeft (sliceUnit ω₀) X.2 = 0 := by
      have := congrArg (· - X.1) (h₁.trans h₂.symm)
      simp only [add_sub_cancel_left, sub_sub_cancel_left] at this
      exact self_eq_neg.1 this
    have ha : X.1 = 0 := by rw [hb, add_zero] at h₁; exact h₁
    have hb' : X.2 = 0 := by
      have := congrArg (cliffordCoordMulLeft (sliceUnit ω₀)) hb
      rwa [cliffordCoordMulLeft_sliceUnit_sq, map_zero, neg_eq_zero] at this
    exact Prod.ext ha hb'
  obtain ⟨hcr, hsum⟩ := crComponent_spec pairComplexStructure_sq hD hFC hF0
  -- the symmetry of the components
  have hFs : ∀ z, F (conj z) = pairConj E (F z) := fun z => by
    simp only [hFdef, pairConj_apply, crEven, crOdd, Complex.conj_conj]
    refine Prod.ext (by simp only; rw [add_comm]) ?_
    simp only [← smul_neg, ← map_neg, neg_sub]
  have hσσ : ∀ e : E × E, pairConj E (pairConj E e) = e := fun e => by
    simp [pairConj_apply]
  have hiter : ∀ j ≤ M, ∀ z ∈ D,
      (cauchyRiemannOp P)^[j] F (conj z) = pairConj E ((cauchyRiemannOp P)^[j] F z) := by
    intro j
    induction j with
    | zero => exact fun _ z _ => hFs z
    | succ j ih =>
      intro hj z hz
      set G := (cauchyRiemannOp P)^[j] F
      have hev : G =ᶠ[𝓝 z] fun w => pairConj E (G (conj w)) := by
        filter_upwards [hD.mem_nhds hz] with w hw
        rw [ih (by omega) w hw, hσσ]
      have h := (cauchyRiemannOp_congr_of_eventuallyEq hev).trans
        (cauchyRiemannOp_comp_conj pairConj_pairComplexStructure
          (hdiff j (by omega) _ (hsymm z hz)))
      have h' := congrArg (pairConj E) h
      rw [hσσ] at h'
      rw [Function.iterate_succ_apply']
      exact h'.symm
  have hcs : ∀ k ≤ M, ∀ z ∈ D, crComponent P M F k (conj z) =
      pairConj E (crComponent P M F k z) := by
    intro k hk z hz
    simp only [crComponent, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [hiter (k + i) (by omega) z hz, crSmul_comp_conj pairConj_pairComplexStructure, map_mul,
      map_pow, Complex.conj_conj, crWeight, Complex.conj_ofReal]
  have hstem : ∀ k ≤ M, ∀ ω, ∀ z ∈ D,
      𝔈 (sliceStem (crComponent P M F k) (slicePoint ω z)) =
        slicePairMap ω (crComponent P M F k z) :=
    fun k hk ω z hz => sliceStem_slicePoint (hcs k hk) ω hz
  refine ⟨fun k => sliceStem (crComponent P M F k), fun k ω z hz => ?_, fun p hp => ?_⟩
  · have hzD := (hmem ω z).1 hz
    refine ((hcr k (Nat.lt_succ_iff.1 k.2) z hzD).comp_clm'
      (slicePairMap_pairComplexStructure ω)).congr_of_eventuallyEq ?_
    filter_upwards [hD.mem_nhds hzD] with w hw
    exact (hstem k (Nat.lt_succ_iff.1 k.2) ω w hw).symm
  · obtain ⟨ω, hω⟩ := exists_slicePoint_eq_of_unitSphere ω₀ p
    have hz : (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I ∈ D := hp
    apply (𝔈).injective
    rw [← hω]
    change sliceCoord f ω _ = _
    rw [hF1 ω _ hz, hsum hz, map_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [crSmul_comp_clm (slicePairMap_pairComplexStructure ω),
      ← hstem k (Nat.lt_succ_iff.1 k.2) ω _ hz, crSmul_sliceUnit, LinearEquiv.symm_apply_apply,
      ckParavectorConj_slicePoint, map_pow]

/-- The other half of Proposition 7.2: `∑_{k≤M} x̄ᵏ fₖ`, `fₖ` slice monogenic, is slice
polyanalytic of order `M + 1`. -/
private theorem isSlicePolyanalyticOn_of_sum (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {M : ℕ} {fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D))
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : EqOn f (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
      (axialSliceDomain D)) :
    IsSlicePolyanalyticOn M f (axialSliceDomain D) := by
  obtain ⟨ω₀⟩ := nonempty_unitSphere hn
  have hΩ : IsOpen (axialSliceDomain (n := n) D) := isOpen_axialSliceDomain hD hsymm
  refine ⟨?_, (isSliceFunctionOn_sum fun k =>
    ((hfs k).isSliceFunctionOn hD hc hsymm hx₀).ckParavectorConj_pow_mul k).congr hf,
    fun ω z hz => ?_⟩
  · have hsm : ∀ k : Fin (M + 1), ContDiffOn ℝ (⊤ : ℕ∞)
        (ckCoordinates fun q => ckParavectorConj q ^ (k : ℕ) * fs k q) (axialSliceDomain D) :=
      fun k q hq => (contDiffAt_ckCoordinates_mul
        (contDiff_ckCoordinates_ckParavectorConj_pow k).contDiffAt
        ((contDiffOn_ckCoordinates_of_isSliceMonogenicOn hD hc hsymm hx₀ (hfs k) ω₀).contDiffAt
          (hΩ.mem_nhds hq))).contDiffWithinAt
    have hcoord : ckCoordinates
        (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p) =
        fun p => ∑ k : Fin (M + 1),
          ckCoordinates (fun q => ckParavectorConj q ^ (k : ℕ) * fs k q) p := by
      funext p
      simp [ckCoordinates, map_sum]
    have hs := ContDiffOn.sum (s := Finset.univ) fun k _ => hsm k
    rw [← hcoord] at hs
    exact (hs.of_le (by exact_mod_cast le_top)).congr fun q hq => by
      simp only [ckCoordinates, hf hq]
  · have hzD := (slicePoint_mem_axialSliceDomain_iff hsymm ω z).1 hz
    set J := cliffordCoordMulLeft (sliceUnit ω)
    have hcr : ∀ k ∈ range (M + 1), ∀ w ∈ D,
        IsCauchyRiemannAt J (sliceCoord (finExtend fs k) ω) w := fun k hk w hw => by
      rw [finExtend_of_lt fs (Finset.mem_range.1 hk)]
      exact hfs _ ω w ((slicePoint_mem_axialSliceDomain_iff hsymm ω w).2 hw)
    have heq : EqOn (sliceCoord f ω) (fun w => ∑ k ∈ range (M + 1),
        crSmul J (conj w ^ k) (sliceCoord (finExtend fs k) ω w)) D := by
      intro w hw
      rw [sliceCoord, hf ((slicePoint_mem_axialSliceDomain_iff hsymm ω w).2 hw), map_sum]
      beta_reduce
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [finExtend_of_lt fs k.2, ← sliceCoord_ckParavectorConj_pow_mul]
      rfl
    rw [eqOn_iterate_of_eventuallyEq (T := sliceCauchyRiemann ω)
      (fun F G p h => cauchyRiemannOp_congr_of_eventuallyEq h) hD heq (M + 1) hzD,
      eqOn_cauchyRiemannOp_iterate_sum (cliffordCoordMulLeft_sliceUnit_sq ω) hD _ hcr (M + 1) hzD]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hk), mul_zero, Nat.cast_zero,
      zero_mul, crSmul_zero]

/-- **The polyanalytic decomposition** [DDG23b, Proposition 7.2, p. 27]: on an axially symmetric
slice domain `Ω_D`, `f` is slice polyanalytic of order `M + 1` if and only if
`f = ∑_{k≤M} x̄ᵏ fₖ` there with `f₀, …, f_M` slice monogenic. -/
theorem isSlicePolyanalyticOn_iff (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {M : ℕ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} :
    IsSlicePolyanalyticOn M f (axialSliceDomain D) ↔
      ∃ fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D)) ∧
          EqOn f (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
            (axialSliceDomain D) :=
  ⟨exists_sum_of_isSlicePolyanalyticOn hn hD hsymm,
    fun ⟨_, hfs, hf⟩ => isSlicePolyanalyticOn_of_sum hn hD hc hsymm hx₀ hfs hf⟩

/-- **The slice monogenic components are unique** [DDG23b, Proposition 7.2, p. 27]: two
decompositions `∑_{k≤M} x̄ᵏ fₖ = ∑_{k≤M} x̄ᵏ gₖ` on `Ω_D` have `fₖ = gₖ` there. -/
theorem eqOn_of_sum_ckParavectorConj_pow_mul_eq (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {M : ℕ}
    {fs gs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D))
    (hgs : ∀ k, IsSliceMonogenicOn (gs k) (axialSliceDomain D))
    (h : EqOn (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
      (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * gs k p) (axialSliceDomain D))
    (k : Fin (M + 1)) : EqOn (fs k) (gs k) (axialSliceDomain D) := by
  obtain ⟨ω₀⟩ := nonempty_unitSphere hn
  intro p hp
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq_of_unitSphere ω₀ p
  have hz : (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I ∈ D := hp
  set J := cliffordCoordMulLeft (sliceUnit ω)
  have hmem := fun w => slicePoint_mem_axialSliceDomain_iff (n := n) hsymm ω w
  have hz0 := eqOn_zero_of_sum_conj_pow (cliffordCoordMulLeft_sliceUnit_sq ω) hD (M + 1)
    (c := fun k w => sliceCoord (finExtend fs k) ω w - sliceCoord (finExtend gs k) ω w)
    (fun k hk w hw => by
      simp only [finExtend_of_lt fs hk, finExtend_of_lt gs hk]
      exact (hfs _ ω w ((hmem w).2 hw)).sub (hgs _ ω w ((hmem w).2 hw)))
    (fun w hw => by
      have e := congrArg 𝔈 (h ((hmem w).2 hw))
      beta_reduce at e
      simp only [map_sum, coord_ckParavectorConj_pow_mul_slicePoint] at e
      simp only [Pi.zero_apply, map_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      simp only [finExtend_of_lt fs (Fin.is_lt _), finExtend_of_lt gs (Fin.is_lt _), Fin.eta,
        sliceCoord]
      exact e) k k.2 hz
  apply (𝔈).injective
  rw [← hω]
  simpa [finExtend_of_lt fs k.2, finExtend_of_lt gs k.2, sliceCoord, sub_eq_zero] using hz0

/-! ## The global operator -/

/-- **The global operator** [DDG23b, Definition 7.6, p. 28]:
`V f = ∂₀ f + (x/|x|²) ∑ₗ xₗ ∂ₗ f`. The source defines it on `Ω ∖ ℝ`; the statements below use it
only off the axis. -/
def globalOperator (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => smoothCKTimeDerivative f p + (euclideanNormSq p.2)⁻¹ •
    (ιₙ p.2 * (𝔈).symm (fderiv ℝ (fun y => 𝔈 (f (p.1, y))) p.2 p.2))

/-- **`V` is local**: it only sees the germ. -/
theorem globalOperator_congr_of_eventuallyEq
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (h : F =ᶠ[𝓝 p] G) : globalOperator F p = globalOperator G p := by
  have hs : (fun y => 𝔈 (F (p.1, y))) =ᶠ[𝓝 p.2] fun y => 𝔈 (G (p.1, y)) := by
    have ht : Tendsto (fun y : EuclideanPoint n => ((p.1, y) : ℝ × EuclideanPoint n)) (𝓝 p.2)
        (𝓝 p) := by
      simpa using ((continuous_const.prodMk continuous_id).tendsto p.2 :
        Tendsto (fun y : EuclideanPoint n => ((p.1, y) : ℝ × EuclideanPoint n)) (𝓝 p.2)
          (𝓝 (p.1, p.2)))
    filter_upwards [ht.eventually h] with y hy
    rw [hy]
  rw [globalOperator, globalOperator, smoothCKTimeDerivative_congr_of_eventuallyEq h, hs.fderiv_eq]

/-- `V` in coordinates: `∂₀ F + |x|⁻² x (x · ∇) F`, a continuous linear function of the
derivative. -/
theorem coord_globalOperator {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    𝔈 (globalOperator F p) = fderiv ℝ (ckCoordinates F) p ((1 : ℝ), (0 : EuclideanPoint n)) +
      (euclideanNormSq p.2)⁻¹ •
        cliffordCoordMulLeft (ιₙ p.2) (fderiv ℝ (ckCoordinates F) p ((0 : ℝ), p.2)) := by
  have hc := hF.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have hs : fderiv ℝ (fun y => 𝔈 (F (p.1, y))) p.2 =
      (fderiv ℝ (ckCoordinates F) p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) :=
    hc.fderiv
  rw [globalOperator, map_add, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF, map_smul,
    hs, cliffordCoordMulLeft_eq]
  rfl

/-- `V (r F) = r V F`, `r` real, where `F` is differentiable. -/
theorem globalOperator_const_smul {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p) (c : ℝ) :
    globalOperator (fun q => c • F q) p = c • globalOperator F p := by
  have he : ckCoordinates (fun q => c • F q) = c • ckCoordinates F := by
    funext q
    simp [ckCoordinates]
  have hd : DifferentiableAt ℝ (ckCoordinates fun q => c • F q) p := by
    rw [he]
    exact hF.const_smul c
  apply (𝔈).injective
  rw [coord_globalOperator hd, map_smul, coord_globalOperator hF, he, fderiv_const_smul hF]
  simp only [smul_apply, map_smul, smul_add]
  rw [smul_comm c]

/-- `V` is additive at a point where the summands are differentiable. -/
theorem globalOperator_finset_sum {ι : Type*} (s : Finset ι)
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hG : ∀ i ∈ s, DifferentiableAt ℝ (ckCoordinates (G i)) p) :
    globalOperator (fun q => ∑ i ∈ s, G i q) p = ∑ i ∈ s, globalOperator (G i) p := by
  have he : ckCoordinates (fun q => ∑ i ∈ s, G i q) = fun q => ∑ i ∈ s, ckCoordinates (G i) q := by
    funext q
    simp [ckCoordinates, map_sum]
  have hd : DifferentiableAt ℝ (ckCoordinates fun q => ∑ i ∈ s, G i q) p := by
    rw [he]
    exact DifferentiableAt.fun_sum hG
  apply (𝔈).injective
  rw [coord_globalOperator hd, map_sum, he, fderiv_fun_sum hG]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => (coord_globalOperator (hG i hi)).symm

/-- **`V` on a slice** [DDG23b, Remark 7.7, p. 28]: off the axis, `V f(u + vω)` is
`(∂ᵤ + ω∂ᵥ) f(u + vω)`, whichever of `±ω` carries the point. -/
theorem coord_globalOperator_slicePoint {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (ω : unitSphere n) {z : ℂ} (hF : DifferentiableAt ℝ (ckCoordinates F) (slicePoint ω z))
    (hz : z.im ≠ 0) :
    𝔈 (globalOperator F (slicePoint ω z)) = sliceCauchyRiemann ω (sliceCoord F ω) z := by
  set L : ℂ →L[ℝ] ℝ × EuclideanPoint n := reCLM.prod (imCLM.smulRight (spherePoint ω))
  have hL : HasFDerivAt (slicePoint (n := n) ω) L z := L.hasFDerivAt
  have hc := (hF.hasFDerivAt.comp z hL).fderiv
  have hsq : euclideanNormSq (z.im • spherePoint ω) = z.im ^ 2 := by
    rw [← sq_euclideanNorm, euclideanNorm_smul_spherePoint, sq_abs]
  have hv : ((0 : ℝ), z.im • spherePoint ω) = z.im • ((0 : ℝ), spherePoint ω) := by simp
  have hι : ιₙ (z.im • spherePoint ω) = z.im • sliceUnit ω := map_smul _ _ _
  have hL' : cliffordCoordMulLeft (z.im • sliceUnit ω) =
      z.im • cliffordCoordMulLeft (sliceUnit ω) :=
    ContinuousLinearMap.ext fun e => by
      simp only [cliffordCoordMulLeft_eq, smul_mul_assoc, map_smul, smul_apply]
  rw [coord_globalOperator hF]
  simp only [cauchyRiemannOp]
  rw [show sliceCoord F ω = ckCoordinates F ∘ slicePoint ω from rfl, hc]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, L, ContinuousLinearMap.prod_apply,
    reCLM_apply, imCLM_apply, ContinuousLinearMap.smulRight_apply, one_re, one_im, I_re, I_im,
    zero_smul, one_smul]
  simp only [slicePoint]
  rw [hsq, hι, hL', hv, map_smul, smul_apply, map_smul, smul_smul, smul_smul]
  congr 1
  rw [show (z.im ^ 2)⁻¹ * z.im * z.im = 1 by field_simp, one_smul]

/-- **Functions in the kernel of `V` are slice monogenic** [DDG23b, Remark 7.7, p. 28]: on an open
set, `f` with `C¹` coordinates and `V f = 0` off the axis is slice monogenic; on the axis by
continuity. -/
theorem isSliceMonogenicOn_of_globalOperator_eq_zero {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) Ω) (hV : ∀ p ∈ Ω, p.2 ≠ 0 → globalOperator f p = 0) :
    IsSliceMonogenicOn f Ω := by
  intro ω z hz
  set U : Set ℂ := slicePoint ω ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage (contDiff_slicePoint ω).continuous
  have hg : ContDiffOn ℝ 1 (sliceCoord f ω) U :=
    hf.comp ((contDiff_slicePoint ω).of_le (by exact_mod_cast le_top)).contDiffOn fun w hw => hw
  have hgd : ∀ w ∈ U, DifferentiableAt ℝ (sliceCoord f ω) w := fun w hw =>
    ((hg.contDiffAt (hU.mem_nhds hw)).differentiableAt one_ne_zero)
  have hoff : ∀ w ∈ U, w.im ≠ 0 → sliceCauchyRiemann ω (sliceCoord f ω) w = 0 := by
    intro w hw hw0
    have h2 : (slicePoint ω w).2 ≠ 0 := by
      simp only [slicePoint]
      refine smul_ne_zero hw0 fun h => ?_
      have := euclideanNorm_smul_spherePoint 1 ω
      rw [one_smul, h, abs_one] at this
      simp [euclideanNorm, euclideanNormSq] at this
    rw [← coord_globalOperator_slicePoint ω ((hf.contDiffAt (hΩ.mem_nhds hw)).differentiableAt
      one_ne_zero) hw0, hV _ hw h2, map_zero]
  refine ⟨hgd z hz, ?_⟩
  change sliceCauchyRiemann ω (sliceCoord f ω) z = 0
  rcases ne_or_eq z.im 0 with h0 | h0
  · exact hoff z hz h0
  -- on the axis, by continuity
  have hcont : ContinuousAt (sliceCauchyRiemann ω (sliceCoord f ω)) z := by
    have hfd := hg.continuousOn_fderiv_of_isOpen hU le_rfl
    have hco : ContinuousOn (sliceCauchyRiemann ω (sliceCoord f ω)) U :=
      ((ContinuousLinearMap.apply ℝ _ (1 : ℂ)).continuous.comp_continuousOn hfd).add
        ((cliffordCoordMulLeft (sliceUnit ω)).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ _ I).continuous.comp_continuousOn hfd))
    exact hco.continuousAt (hU.mem_nhds hz)
  have hline : Continuous fun t : ℝ => z + (t : ℂ) * I := by fun_prop
  have ht : Tendsto (fun t : ℝ => z + (t : ℂ) * I) (𝓝[≠] 0) (𝓝 z) := by
    simpa using (hline.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      sliceCauchyRiemann ω (sliceCoord f ω) (z + (t : ℂ) * I) = 0 := by
    have h0' : U ∈ 𝓝 (z + ((0 : ℝ) : ℂ) * I) := by simpa using hU.mem_nhds hz
    have hU' : ∀ᶠ t : ℝ in 𝓝 0, z + (t : ℂ) * I ∈ U :=
      hline.continuousAt.preimage_mem_nhds h0'
    filter_upwards [nhdsWithin_le_nhds hU', self_mem_nhdsWithin] with t htU ht0
    exact hoff _ htU (by simpa [h0] using ht0)
  exact tendsto_nhds_unique (hcont.tendsto.comp ht)
    (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm))

/-- **`V (x̄ᵏ f) = 2k x̄^{k−1} f`** [DDG23b, p. 30, citing its [10, Proposition 3.4]] for `f` slice
monogenic on `Ω`, at a point off the axis where `f` is differentiable. -/
theorem globalOperator_ckParavectorConj_pow_mul {Ω : Set (ℝ × EuclideanPoint n)}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsSliceMonogenicOn f Ω)
    (k : ℕ) {p : ℝ × EuclideanPoint n} (hp : p ∈ Ω) (hp2 : p.2 ≠ 0)
    (hfd : DifferentiableAt ℝ (ckCoordinates f) p) :
    globalOperator (fun q => ckParavectorConj q ^ k * f q) p =
      (2 * k : ℝ) • (ckParavectorConj p ^ (k - 1) * f p) := by
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq p hp2
  set z : ℂ := (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I
  have hz : z.im ≠ 0 := by
    have : 0 < euclideanNorm p.2 := by
      rw [euclideanNorm, Real.sqrt_pos]
      exact (euclideanNormSq_nonneg _).lt_of_ne' fun h => hp2 (euclideanNormSq_eq_zero_iff.1 h)
    simpa [z] using this.ne'
  have hd : DifferentiableAt ℝ (ckCoordinates fun q => ckParavectorConj q ^ k * f q) p :=
    differentiableAt_ckCoordinates_mul
      ((contDiff_ckCoordinates_ckParavectorConj_pow k).differentiable (by simp) p) hfd
  have hcr : IsCauchyRiemannAt (cliffordCoordMulLeft (sliceUnit ω)) (sliceCoord f ω) z :=
    hf ω z (by rw [hω]; exact hp)
  have hfun : sliceCoord (fun q => ckParavectorConj q ^ k * f q) ω =
      fun w => crSmul (cliffordCoordMulLeft (sliceUnit ω)) (1 * conj w ^ k) (sliceCoord f ω w) := by
    funext w
    rw [one_mul, sliceCoord_ckParavectorConj_pow_mul]
  apply (𝔈).injective
  rw [← hω] at hd ⊢
  rw [coord_globalOperator_slicePoint ω hd hz, hfun]
  simp only [sliceCauchyRiemann]
  rw [cauchyRiemannOp_crSmul (cliffordCoordMulLeft_sliceUnit_sq ω)
      (fderiv_const_mul_conj_pow 1 k z).1 hcr.1, (fderiv_const_mul_conj_pow 1 k z).2,
    hcr.cauchyRiemannOp_eq_zero, map_zero, add_zero, map_smul,
    coord_ckParavectorConj_pow_mul_slicePoint,
    show (1 : ℂ) * (2 * k) * conj z ^ (k - 1) = ((2 * k : ℝ) : ℂ) * conj z ^ (k - 1) by
      push_cast; ring,
    crSmul_mul (cliffordCoordMulLeft_sliceUnit_sq ω), crSmul_ofReal]
  rfl

/-- **`Vʲ (∑ₖ x̄ᵏ fₖ) = ∑ₖ 2ʲ k!/(k − j)! x̄^{k−j} fₖ`** on an open set off the axis where the `fₖ`
are slice monogenic and differentiable. -/
theorem eqOn_globalOperator_iterate_sum {W : Set (ℝ × EuclideanPoint n)} (hW : IsOpen W)
    (hW2 : ∀ p ∈ W, p.2 ≠ 0) (s : Finset ℕ)
    {c : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hc : ∀ k ∈ s, IsSliceMonogenicOn (c k) W)
    (hcd : ∀ k ∈ s, ∀ p ∈ W, DifferentiableAt ℝ (ckCoordinates (c k)) p) (j : ℕ) :
    EqOn (globalOperator^[j] fun q => ∑ k ∈ s, ckParavectorConj q ^ k * c k q)
      (fun q => ∑ k ∈ s, ((2 ^ j * k.descFactorial j : ℕ) : ℝ) •
        (ckParavectorConj q ^ (k - j) * c k q)) W := by
  induction j with
  | zero => intro p _; simp
  | succ j ih =>
    intro p hp
    have hd : ∀ i k, k ∈ s → DifferentiableAt ℝ
        (ckCoordinates fun q => ckParavectorConj q ^ i * c k q) p := fun i k hk =>
      differentiableAt_ckCoordinates_mul
        ((contDiff_ckCoordinates_ckParavectorConj_pow i).differentiable (by simp) p)
        (hcd k hk p hp)
    have hds : ∀ k ∈ s, DifferentiableAt ℝ (ckCoordinates fun q =>
        ((2 ^ j * k.descFactorial j : ℕ) : ℝ) • (ckParavectorConj q ^ (k - j) * c k q)) p :=
      fun k hk => by
        have he : ckCoordinates (fun q =>
            ((2 ^ j * k.descFactorial j : ℕ) : ℝ) • (ckParavectorConj q ^ (k - j) * c k q)) =
            ((2 ^ j * k.descFactorial j : ℕ) : ℝ) •
              ckCoordinates fun q => ckParavectorConj q ^ (k - j) * c k q := by
          funext q
          simp [ckCoordinates]
        rw [he]
        exact (hd (k - j) k hk).const_smul _
    rw [Function.iterate_succ_apply',
      globalOperator_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hW.mem_nhds hp)),
      globalOperator_finset_sum s hds]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [globalOperator_const_smul (hd (k - j) k hk),
      globalOperator_ckParavectorConj_pow_mul (hc k hk) (k - j) hp (hW2 p hp) (hcd k hk p hp),
      smul_smul, Nat.descFactorial_succ, Nat.sub_sub]
    congr 1
    push_cast
    ring

/-- A unit vector exists off the axis: `n ≥ 1` when `x ≠ 0`. -/
theorem ne_zero_of_snd_ne_zero {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) : n ≠ 0 := by
  rintro rfl
  exact hp (Subsingleton.elim _ _)

/-- **`V (x̄ᵏ f) = 2k x̄^{k−1} f`** [DDG23b, p. 30, citing its [10, Proposition 3.4]] for `f` slice
monogenic on an axially symmetric slice domain `Ω_D`, off the axis. -/
theorem globalOperator_ckParavectorConj_pow_mul_of_axialSliceDomain {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (k : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) (hp2 : p.2 ≠ 0) :
    globalOperator (fun q => ckParavectorConj q ^ k * f q) p =
      (2 * k : ℝ) • (ckParavectorConj p ^ (k - 1) * f p) := by
  obtain ⟨ω₀⟩ := nonempty_unitSphere (ne_zero_of_snd_ne_zero hp2)
  exact globalOperator_ckParavectorConj_pow_mul hf k hp hp2
    (((contDiffOn_ckCoordinates_of_isSliceMonogenicOn hD hc hsymm hx₀ hf ω₀).contDiffAt
      ((isOpen_axialSliceDomain hD hsymm).mem_nhds hp)).differentiableAt (by simp))

/-- **`Vᴹ (∑_{k≤M} x̄ᵏ fₖ) = 2ᴹ M! f_M`** [DDG23b, proof of Theorem 7.13, p. 30] on `Ω_D ∖ ℝ`, for
`fₖ` slice monogenic on `Ω_D`. -/
theorem eqOn_globalOperator_iterate_sum_ckParavectorConj_pow_mul {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {M : ℕ} {fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D)) :
    EqOn (globalOperator^[M] fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) * fs k q)
      (fun q => ((2 ^ M * M.factorial : ℕ) : ℝ) • fs (Fin.last M) q)
      (axialSliceDomain D ∩ {p | p.2 ≠ 0}) := by
  set W := axialSliceDomain (n := n) D ∩ {p | p.2 ≠ 0}
  have hW : IsOpen W :=
    (isOpen_axialSliceDomain hD hsymm).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hfun : (fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) * fs k q) =
      fun q => ∑ k ∈ range (M + 1), ckParavectorConj q ^ k * finExtend fs k q := by
    funext q
    rw [← Fin.sum_univ_eq_sum_range (fun k => ckParavectorConj q ^ k * finExtend fs k q)]
    simp only [finExtend_of_lt fs (Fin.is_lt _), Fin.eta]
  have hc' : ∀ k ∈ range (M + 1), IsSliceMonogenicOn (finExtend fs k) W := fun k hk ω z hz => by
    rw [finExtend_of_lt fs (Finset.mem_range.1 hk)]
    exact hfs _ ω z hz.1
  have hcd : ∀ k ∈ range (M + 1), ∀ p ∈ W, DifferentiableAt ℝ (ckCoordinates (finExtend fs k)) p :=
    fun k hk p hp => by
      obtain ⟨ω₀⟩ := nonempty_unitSphere (ne_zero_of_snd_ne_zero hp.2)
      rw [finExtend_of_lt fs (Finset.mem_range.1 hk)]
      exact ((contDiffOn_ckCoordinates_of_isSliceMonogenicOn hD hc hsymm hx₀ (hfs _) ω₀).contDiffAt
        ((isOpen_axialSliceDomain hD hsymm).mem_nhds hp.1)).differentiableAt (by simp)
  intro p hp
  rw [hfun, eqOn_globalOperator_iterate_sum hW (fun p hp => hp.2) _ hc' hcd M hp]
  beta_reduce
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hk), mul_zero, Nat.cast_zero,
        zero_smul], zero_add, Nat.descFactorial_self, Nat.sub_self, pow_zero, one_mul,
    finExtend_of_lt fs (Nat.lt_succ_self M)]
  rfl

/-- The powers of the paravector `x` have smooth coordinates. -/
theorem contDiff_ckCoordinates_ckParavector_pow (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (ckCoordinates fun q : ℝ × EuclideanPoint n => ckParavector q ^ j) := by
  set L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap
      ((𝔈).toLinearMap ∘ₗ ιₙ ∘ₗ LinearMap.snd ℝ ℝ (EuclideanPoint n))
  have h1 : ckCoordinates (fun q : ℝ × EuclideanPoint n => ckParavector q) =
      fun q => q.1 • 𝔈 1 + L q := by
    funext q
    simp [ckCoordinates, ckParavector, L, Algebra.algebraMap_eq_smul_one]
  have hx : ContDiff ℝ (⊤ : ℕ∞)
      (ckCoordinates fun q : ℝ × EuclideanPoint n => ckParavector q) := by
    rw [h1]
    exact (contDiff_fst.smul contDiff_const).add L.contDiff
  induction j with
  | zero =>
    simp only [pow_zero]
    exact contDiff_const
  | succ j ih =>
    simp only [pow_succ]
    exact contDiff_iff_contDiffAt.2 fun q =>
      contDiffAt_ckCoordinates_mul ih.contDiffAt hx.contDiffAt

/-- **The powers `xʲ` are slice monogenic** on every set. -/
theorem isSliceMonogenicOn_ckParavector_pow (j : ℕ) (Ω : Set (ℝ × EuclideanPoint n)) :
    IsSliceMonogenicOn (fun q => ckParavector q ^ j) Ω := by
  intro ω z _
  set J := cliffordCoordMulLeft (sliceUnit ω)
  have hfun : sliceCoord (fun q => ckParavector q ^ j) ω = fun w => crSmul J (w ^ j) (𝔈 1) := by
    funext w
    rw [crSmul_sliceUnit, LinearEquiv.symm_apply_apply, mul_one, sliceCoord,
      ckParavector_slicePoint, ← map_pow (sliceHom ω)]
  rw [hfun]
  have hd : DifferentiableAt ℝ (fun w : ℂ => w ^ j) z :=
    ((differentiableAt_pow (𝕜 := ℂ) j).restrictScalars ℝ)
  refine ⟨differentiableAt_crSmul hd (differentiableAt_const _), ?_⟩
  change cauchyRiemannOp J _ z = 0
  rw [cauchyRiemannOp_crSmul (cliffordCoordMulLeft_sliceUnit_sq ω) hd (differentiableAt_const _),
    fderiv_add_I_mul_fderiv_eq_zero (differentiableAt_pow (𝕜 := ℂ) j), cauchyRiemannOp_const,
    map_zero,
    crSmul_zero, add_zero]

/-- **`Vᴹ (x̄ᵏ xʲ) = 2ᴹ M! δ_{M,k} xʲ`** [DDG23b, proof of Theorem 7.13, p. 30] off the axis, for
`k ≤ M`. -/
theorem eqOn_globalOperator_iterate_ckParavectorConj_pow_mul_ckParavector_pow {M k : ℕ}
    (hk : k ≤ M) (j : ℕ) :
    EqOn (globalOperator^[M] fun q => ckParavectorConj q ^ k * ckParavector q ^ j)
      (fun q => if k = M then ((2 ^ M * M.factorial : ℕ) : ℝ) • ckParavector q ^ j else 0)
      {p : ℝ × EuclideanPoint n | p.2 ≠ 0} := by
  have hW : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have h := eqOn_globalOperator_iterate_sum hW (fun p hp => hp) {k}
    (c := fun _ q => ckParavector q ^ j) (fun _ _ => isSliceMonogenicOn_ckParavector_pow j _)
    (fun _ _ p _ => (contDiff_ckCoordinates_ckParavector_pow j).differentiable (by simp) p) M
  simp only [Finset.sum_singleton] at h
  intro p hp
  rw [h hp]
  beta_reduce
  split_ifs with hkM
  · subst hkM
    rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, one_mul]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_le_of_ne hk hkM), mul_zero, Nat.cast_zero,
      zero_smul]

end Slice

end CliffordAnalysis
