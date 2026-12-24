/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.MonogenicC1
public import CliffordAnalysis.CKSmooth.AxialUniquenessClifford

/-!
# Polyanalytic monogenic functions

[DDG23b, Definition 7.3 and Proposition 7.4, p. 27]. A function `f` of `x = x₀ + x ∈ ℝ^{n+1}` with
coordinates of class `C^M` on an open set `U` is **polyanalytic monogenic of order `M`** when
`∂^M f = 0` on `U`, `∂ = ∂₀ + D` (`IsPolyanalyticMonogenicOn`, Definition 7.3, order `m + 1`
there). Proposition 7.4, which the source recalls from Brackx (1976), is the polyanalytic
decomposition:

* `isPolyanalyticMonogenicOn_iff` — `f` is polyanalytic monogenic of order `M` on `U` if and only
  if `f = ∑_{k<M} x₀ᵏ fₖ` on `U` with `f₀, …, f_{M−1}` monogenic on `U`;
* `eqOn_of_sum_fst_pow_smul_eq` — the components are unique;
* `eqOn_polyanalyticMonogenicComponent` — **(7.1)**, they are
  `fₖ = (1/k!) ∑_{s=0}^{M−k} (−x₀)^{M−k−s}/(M−k−s)! ∂^{M−s} f` (`polyanalyticMonogenicComponent`);
  the `s = 0` term carries `∂^M f = 0`.

The tools are the Leibniz rule `∂ (u(x₀) g) = u′(x₀) g + u(x₀) ∂g` for a real function `u`
(`smoothCKDirac_fst_smul`, `smoothCKDirac_fst_pow_smul`, and the same for `∂̄ = ∂₀ − D`), whence
`∂ʲ (∑ₖ x₀ᵏ cₖ) = ∑ₖ k!/(k − j)! x₀^{k−j} cₖ` for monogenic `cₖ`
(`eqOn_smoothCKDirac_iterate_sum_fst_pow_smul`), and the loss of one derivative under `∂`
(`contDiffOn_ckCoordinates_smoothCKDirac_iterate`). The components of (7.1) satisfy `∂ fₖ = 0` by
telescoping and are `C¹`, so they are monogenic (`smoothCKMonogenicOnNhd_of_contDiffOn_one`; for
`n = 0` a `C¹` function with `∂₀ f = 0` is locally constant); their sum is `f` by the binomial
theorem. Iterates of a local operator are local (`eqOn_iterate_of_eventuallyEq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Finset
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

/-- **Iterates of a local operator are local**: if `T F p` only depends on the germ of `F` at
`p`, then `Tʲ F = Tʲ G` on an open set where `F = G`. -/
theorem eqOn_iterate_of_eventuallyEq {α β : Type*} [TopologicalSpace α]
    {T : (α → β) → α → β} (hT : ∀ F G p, F =ᶠ[𝓝 p] G → T F p = T G p) {U : Set α}
    (hU : IsOpen U) {F G : α → β} (h : EqOn F G U) (j : ℕ) : EqOn (T^[j] F) (T^[j] G) U := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hT _ _ p (ih.eventuallyEq_of_mem (hU.mem_nhds hp))

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The Leibniz rule for a factor depending on `x₀` -/

section Leibniz

variable {u : ℝ → ℝ} {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
  {p : ℝ × EuclideanPoint n}

private theorem ckCoordinates_fst_smul (u : ℝ → ℝ)
    (g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => u q.1 • g q) = fun q => u q.1 • ckCoordinates g q := by
  funext q
  simp [ckCoordinates]

private theorem differentiableAt_ckCoordinates_fst_smul (hu : DifferentiableAt ℝ u p.1)
    (hg : DifferentiableAt ℝ (ckCoordinates g) p) :
    DifferentiableAt ℝ (ckCoordinates fun q => u q.1 • g q) p := by
  rw [ckCoordinates_fst_smul]
  exact (hu.comp p differentiableAt_fst).smul hg

private theorem smoothCKTimeDerivative_fst_smul (hu : DifferentiableAt ℝ u p.1)
    (hg : DifferentiableAt ℝ (ckCoordinates g) p) :
    smoothCKTimeDerivative (fun q => u q.1 • g q) p =
      deriv u p.1 • g p + u p.1 • smoothCKTimeDerivative g p := by
  have hl : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × EuclideanPoint n))
      ((1 : ℝ), (0 : EuclideanPoint n)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 : HasDerivAt (ckCoordinates g ∘ fun t : ℝ => (t, p.2))
      (fderiv ℝ (ckCoordinates g) p (1, 0)) p.1 := hg.hasFDerivAt.comp_hasDerivAt p.1 hl
  apply (𝔈).injective
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply, map_add, map_smul]
  funext s
  have h3 := hasDerivAt_pi.1 h2 s
  simp only [Function.comp_def, ckCoordinates] at h3
  have h4 : HasDerivAt (fun t => u t * 𝔈 (g (t, p.2)) s) _ p.1 := hu.hasDerivAt.mul h3
  have e : (fun t : ℝ => (u t • 𝔈 (g (t, p.2))) s) = fun t => u t * 𝔈 (g (t, p.2)) s := rfl
  rw [e, h4.deriv]
  simp [h3.deriv]

private theorem smoothCKSpatialDirac_fst_smul (u : ℝ → ℝ)
    (hg : DifferentiableAt ℝ (ckCoordinates g) p) :
    smoothCKSpatialDirac (fun q => u q.1 • g q) p = u p.1 • smoothCKSpatialDirac g p :=
  smoothDirac_const_smul_apply (f := fun x => g (p.1, x))
    (DifferentiableAt.comp (g := ckCoordinates g) p.2 hg
      ((differentiableAt_const _).prodMk differentiableAt_id)) (u p.1)

/-- **The Leibniz rule for `∂ = ∂₀ + D`** [DDG23b, proof of Proposition 7.11, p. 29]: for a real
function `u` of `x₀`, `∂ (u g) = u′ g + u ∂g` where `u` and `g` are differentiable. -/
theorem smoothCKDirac_fst_smul (hu : DifferentiableAt ℝ u p.1)
    (hg : DifferentiableAt ℝ (ckCoordinates g) p) :
    smoothCKDirac (fun q => u q.1 • g q) p = deriv u p.1 • g p + u p.1 • smoothCKDirac g p := by
  simp only [smoothCKDirac]
  rw [smoothCKTimeDerivative_fst_smul hu hg, smoothCKSpatialDirac_fst_smul u hg, smul_add]
  abel

/-- **The Leibniz rule for `∂̄ = ∂₀ − D`**: `∂̄ (u g) = u′ g + u ∂̄g` for a real function `u` of
`x₀`. -/
theorem smoothCKConjugateDirac_fst_smul (hu : DifferentiableAt ℝ u p.1)
    (hg : DifferentiableAt ℝ (ckCoordinates g) p) :
    smoothCKConjugateDirac (fun q => u q.1 • g q) p =
      deriv u p.1 • g p + u p.1 • smoothCKConjugateDirac g p := by
  simp only [smoothCKConjugateDirac]
  rw [smoothCKTimeDerivative_fst_smul hu hg, smoothCKSpatialDirac_fst_smul u hg, smul_sub]
  abel

/-- `∂ (x₀ᵏ g) = k x₀^{k−1} g + x₀ᵏ ∂g`. -/
theorem smoothCKDirac_fst_pow_smul (k : ℕ) (hg : DifferentiableAt ℝ (ckCoordinates g) p) :
    smoothCKDirac (fun q => q.1 ^ k • g q) p =
      (k : ℝ) • (p.1 ^ (k - 1) • g p) + p.1 ^ k • smoothCKDirac g p := by
  rw [smoothCKDirac_fst_smul (u := fun t => t ^ k) (differentiableAt_pow k) hg,
    (hasDerivAt_pow k p.1).deriv, smul_smul]

/-- `∂̄ (x₀ᵏ g) = k x₀^{k−1} g + x₀ᵏ ∂̄g`. -/
theorem smoothCKConjugateDirac_fst_pow_smul (k : ℕ)
    (hg : DifferentiableAt ℝ (ckCoordinates g) p) :
    smoothCKConjugateDirac (fun q => q.1 ^ k • g q) p =
      (k : ℝ) • (p.1 ^ (k - 1) • g p) + p.1 ^ k • smoothCKConjugateDirac g p := by
  rw [smoothCKConjugateDirac_fst_smul (u := fun t => t ^ k) (differentiableAt_pow k) hg,
    (hasDerivAt_pow k p.1).deriv, smul_smul]

end Leibniz

/-! ## `∂` in coordinates and the loss of one derivative -/

/-- `∂ = ∂₀ + D` as a continuous linear map of the derivative of the coordinates. -/
private def ckDiracCLM :
    ((ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n) →L[ℝ]
      EuclideanCliffordCoordinates n :=
  ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : EuclideanPoint n)) +
    ∑ j, (cliffordCoordinateMulι j).comp
      (ContinuousLinearMap.apply ℝ _ ((0 : ℝ), standardBasisVector j))

private theorem coord_smoothCKDirac {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    𝔈 (smoothCKDirac F p) = ckDiracCLM (fderiv ℝ (ckCoordinates F) p) := by
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hF]
  simp [ckDiracCLM]

/-- **`∂` costs one derivative**: on an open set, `∂ F` has `C^k` coordinates when `F` has
`C^{k+1}` ones. -/
theorem contDiffOn_ckCoordinates_smoothCKDirac
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) {k : ℕ}
    (hF : ContDiffOn ℝ (k + 1 : ℕ) (ckCoordinates F) U) :
    ContDiffOn ℝ k (ckCoordinates (smoothCKDirac F)) U := by
  have hd := hF.fderiv_of_isOpen hU (m := (k : WithTop ℕ∞)) (by push_cast; exact le_rfl)
  refine (ckDiracCLM.contDiff.comp_contDiffOn hd).congr fun q hq => ?_
  exact coord_smoothCKDirac ((hF.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))

/-- `∂ʳ F` has `C^{M−r}` coordinates on an open set where `F` has `C^M` ones. -/
theorem contDiffOn_ckCoordinates_smoothCKDirac_iterate
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) {M : ℕ} (hF : ContDiffOn ℝ M (ckCoordinates F) U) {r : ℕ} (hr : r ≤ M) :
    ContDiffOn ℝ (M - r : ℕ) (ckCoordinates (smoothCKDirac^[r] F)) U := by
  induction r with
  | zero => simpa using hF
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h := ih (by omega)
    rw [show M - r = M - (r + 1) + 1 by omega] at h
    exact contDiffOn_ckCoordinates_smoothCKDirac hU h

/-- `∂ 0 = 0`. -/
private theorem smoothCKDirac_zero :
    smoothCKDirac (fun _ : ℝ × EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 :=
  funext fun p => (smoothCKMonogenicOnNhd_zero (Ω := univ) p (mem_univ p)).2

private theorem smoothCKDirac_iterate_zero (j : ℕ) :
    smoothCKDirac^[j] (fun _ : ℝ × EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 :=
  Function.iterate_fixed smoothCKDirac_zero j

/-- `C¹` solutions of `∂ F = 0` on an open set are monogenic there, in every dimension: for
`n ≥ 1` this is `smoothCKMonogenicOnNhd_of_contDiffOn_one`; for `n = 0`, `∂ = ∂₀` and `F` is
locally constant. -/
private theorem smoothCKMonogenicOnNhd_of_contDiffOn_one'
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)}
    (hO : IsOpen O) (hF : ContDiffOn ℝ 1 (ckCoordinates F) O)
    (hD : ∀ p ∈ O, smoothCKDirac F p = 0) : SmoothCKMonogenicOnNhd F O := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro p hp
    refine ⟨?_, hD p hp⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO p hp
    have hd : DifferentiableOn ℝ (ckCoordinates F) (Metric.ball p ε) :=
      (hF.differentiableOn one_ne_zero).mono hball
    have h0 : EqOn (fderiv ℝ (ckCoordinates F)) 0 (Metric.ball p ε) := by
      intro q hq
      have h := coord_smoothCKDirac ((hd q hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq))
      rw [hD q (hball hq), map_zero] at h
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : v = v.1 • ((1 : ℝ), (0 : EuclideanPoint 0)) :=
        Prod.ext (by simp) (Subsingleton.elim _ _)
      rw [hv, map_smul]
      simp only [ckDiracCLM, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        ContinuousLinearMap.apply_apply] at h
      rw [← h]
      simp
    have hconst : ckCoordinates F =ᶠ[𝓝 p] fun _ => ckCoordinates F p :=
      eventually_of_mem (Metric.ball_mem_nhds p hε) fun q hq =>
        Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p ε).isPreconnected hd h0 hq
          (Metric.mem_ball_self hε)
    exact contDiffAt_const.congr_of_eventuallyEq hconst
  · exact smoothCKMonogenicOnNhd_of_contDiffOn_one hn hO hF hD

/-! ## `∂ʲ` on sums `∑ₖ x₀ᵏ cₖ` with monogenic `cₖ` -/

private theorem smoothCKDirac_finset_sum {ι : Type*} (s : Finset ι)
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hG : ∀ i ∈ s, DifferentiableAt ℝ (ckCoordinates (G i)) p) :
    smoothCKDirac (fun q => ∑ i ∈ s, G i q) p = ∑ i ∈ s, smoothCKDirac (G i) p := by
  simpa only [mul_one] using
    smoothCKDirac_sum_mul_const s (fun _ => (1 : EuclideanCliffordAlgebra n)) hG

/-- **`∂ʲ (∑ₖ x₀ᵏ cₖ) = ∑ₖ k!/(k − j)! x₀^{k−j} cₖ`** on an open set where the `cₖ` are
monogenic. -/
theorem eqOn_smoothCKDirac_iterate_sum_fst_pow_smul {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) (s : Finset ℕ) {c : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hc : ∀ k ∈ s, SmoothCKMonogenicOnNhd (c k) U) (j : ℕ) :
    EqOn (smoothCKDirac^[j] fun q => ∑ k ∈ s, q.1 ^ k • c k q)
      (fun q => ∑ k ∈ s, ((k.descFactorial j : ℕ) : ℝ) • (q.1 ^ (k - j) • c k q)) U := by
  induction j with
  | zero => intro p _; simp
  | succ j ih =>
    intro p hp
    rw [Function.iterate_succ_apply',
      smoothCKDirac_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hU.mem_nhds hp))]
    have hform : (fun q => ∑ k ∈ s, ((k.descFactorial j : ℕ) : ℝ) • (q.1 ^ (k - j) • c k q)) =
        fun q => ∑ k ∈ s, (fun t : ℝ => ((k.descFactorial j : ℕ) : ℝ) * t ^ (k - j)) q.1 •
          c k q := by
      funext q
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
    have hu : ∀ k (t : ℝ), DifferentiableAt ℝ
        (fun t : ℝ => ((k.descFactorial j : ℕ) : ℝ) * t ^ (k - j)) t := fun k t => by fun_prop
    rw [hform, smoothCKDirac_finset_sum s fun k hk =>
      differentiableAt_ckCoordinates_fst_smul (hu k p.1)
        ((hc k hk p hp).1.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [smoothCKDirac_fst_smul (hu k p.1) ((hc k hk p hp).1.differentiableAt (by simp)),
      (hc k hk p hp).2, smul_zero, add_zero,
      ((hasDerivAt_pow (k - j) p.1).const_mul (((k.descFactorial j : ℕ) : ℝ))).deriv,
      Nat.descFactorial_succ, Nat.sub_sub, smul_smul]
    push_cast
    ring_nf

/-- **The monogenic components are unique**: if `∑_{k<N} x₀ᵏ cₖ = 0` on an open set where the
`cₖ` are monogenic, then every `cₖ` vanishes there. -/
private theorem eqOn_zero_of_sum_fst_pow_smul {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) :
    ∀ (N : ℕ) {c : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n},
      (∀ k < N, SmoothCKMonogenicOnNhd (c k) U) →
      EqOn (fun q => ∑ k ∈ range N, q.1 ^ k • c k q) 0 U → ∀ k < N, EqOn (c k) 0 U := by
  intro N
  induction N with
  | zero => intro c _ _ k hk; omega
  | succ N ih =>
    intro c hc h
    -- `∂` of the sum is the shifted sum
    have hD := eqOn_smoothCKDirac_iterate_sum_fst_pow_smul hU (range (N + 1))
      (fun k hk => hc k (Finset.mem_range.1 hk)) 1
    have hD0 : EqOn (smoothCKDirac^[1] fun q => ∑ k ∈ range (N + 1), q.1 ^ k • c k q) 0 U := by
      intro p hp
      rw [Function.iterate_one, smoothCKDirac_congr_of_eventuallyEq
        (h.eventuallyEq_of_mem (hU.mem_nhds hp))]
      exact congrFun smoothCKDirac_zero p
    set c' : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
      fun k q => c (k + 1) q * algebraMap ℝ (EuclideanCliffordAlgebra n) ((k : ℝ) + 1)
    have hc' : ∀ k < N, SmoothCKMonogenicOnNhd (c' k) U := fun k hk p hp =>
      (hc (k + 1) (by omega) p hp).mul_const _
    have hsum : EqOn (fun q => ∑ k ∈ range N, q.1 ^ k • c' k q) 0 U := by
      intro p hp
      have e := (hD hp).symm.trans (hD0 hp)
      beta_reduce at e ⊢
      rw [Finset.sum_range_succ'] at e
      simp only [Nat.descFactorial_one, Nat.cast_zero, zero_smul, add_zero, Pi.zero_apply] at e
      rw [Pi.zero_apply, ← e]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c', ← Algebra.commutes, ← Algebra.smul_def, smul_smul, Nat.add_sub_cancel]
      push_cast
      ring_nf
    have hzero := ih hc' hsum
    have hc0 : EqOn (c 0) 0 U := by
      intro p hp
      have e := h hp
      beta_reduce at e
      rw [Finset.sum_range_succ'] at e
      have hrest : ∑ k ∈ range N, p.1 ^ (k + 1) • c (k + 1) p = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have h1 := hzero k (Finset.mem_range.1 hk) hp
        simp only [c', Pi.zero_apply] at h1
        have hne : algebraMap ℝ (EuclideanCliffordAlgebra n) ((k : ℝ) + 1) ≠ 0 := by
          rw [Algebra.algebraMap_eq_smul_one]
          exact smul_ne_zero (by positivity) one_ne_zero
        have h2 : c (k + 1) p = 0 := by
          have h3 := congrArg (· * algebraMap ℝ (EuclideanCliffordAlgebra n) ((k : ℝ) + 1)⁻¹) h1
          simp only [zero_mul, mul_assoc, ← map_mul] at h3
          rwa [mul_inv_cancel₀ (by positivity), map_one, mul_one] at h3
        rw [h2, smul_zero]
      simpa [hrest] using e
    intro k hk
    rcases k with _ | k
    · exact hc0
    · intro p hp
      have h1 := hzero k (by omega) hp
      simp only [c', Pi.zero_apply] at h1 ⊢
      have h3 := congrArg (· * algebraMap ℝ (EuclideanCliffordAlgebra n) ((k : ℝ) + 1)⁻¹) h1
      simp only [zero_mul, mul_assoc, ← map_mul] at h3
      rwa [mul_inv_cancel₀ (by positivity), map_one, mul_one] at h3

/-! ## Polyanalytic monogenic functions -/

/-- **Polyanalytic monogenic functions of order `M`** [DDG23b, Definition 7.3, p. 27]: `f` has
coordinates of class `C^M` on `U` and `∂^M f = 0` there, `∂ = ∂₀ + D`. The source writes order
`m + 1`. -/
def IsPolyanalyticMonogenicOn (M : ℕ) (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (U : Set (ℝ × EuclideanPoint n)) : Prop :=
  ContDiffOn ℝ M (ckCoordinates f) U ∧ ∀ p ∈ U, smoothCKDirac^[M] f p = 0

/-- **The monogenic components** [DDG23b, (7.1), p. 27]:
`fₖ = (1/k!) ∑_{s=0}^{M−k} (−x₀)^{M−k−s}/(M−k−s)! ∂^{M−s} f`. -/
def polyanalyticMonogenicComponent (M : ℕ)
    (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (k : ℕ) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => (1 / (k ! : ℝ)) • ∑ s ∈ range (M - k + 1),
    ((-p.1) ^ (M - k - s) / ((M - k - s) ! : ℝ)) • smoothCKDirac^[M - s] f p

/-- The weight `(−t)ⁱ/(i! k!)` of `∂^{k+i} f` in the `k`-th component (7.1). -/
def polyanalyticWeight (k i : ℕ) (t : ℝ) : ℝ := (-t) ^ i / ((i ! : ℝ) * (k ! : ℝ))

/-- The components with the summation index `i = M − k − s`. -/
private theorem polyanalyticMonogenicComponent_eq {M k : ℕ} (hk : k ≤ M)
    (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    polyanalyticMonogenicComponent M f k = fun p => ∑ i ∈ range (M - k + 1),
      polyanalyticWeight k i p.1 • smoothCKDirac^[k + i] f p := by
  funext p
  simp only [polyanalyticMonogenicComponent, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  rw [show M - k - (M - k + 1 - 1 - s) = s by omega, show M - (M - k + 1 - 1 - s) = k + s by omega,
    polyanalyticWeight]
  congr 1
  field_simp

private theorem hasDerivAt_polyanalyticWeight (k i : ℕ) (t : ℝ) :
    HasDerivAt (polyanalyticWeight k (i + 1)) (-polyanalyticWeight k i t) t := by
  have h := ((hasDerivAt_neg t).pow (i + 1)).div_const (((i + 1) ! : ℝ) * (k ! : ℝ))
  refine h.congr_deriv ?_
  simp only [polyanalyticWeight, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- `∑_{k ≤ r} xᵏ (−x)^{r−k}/(k! (r − k)!) = δ_{r,0}`, the binomial theorem for `(x − x)ʳ`. -/
theorem sum_pow_mul_polyanalyticWeight (x : ℝ) (r : ℕ) :
    ∑ k ∈ range (r + 1), x ^ k * polyanalyticWeight k (r - k) x = if r = 0 then 1 else 0 := by
  have h := add_pow x (-x) r
  rw [add_neg_cancel] at h
  have hr : (r ! : ℝ) ≠ 0 := by positivity
  have e : ∑ k ∈ range (r + 1), x ^ k * polyanalyticWeight k (r - k) x =
      (∑ k ∈ range (r + 1), x ^ k * (-x) ^ (r - k) * (r.choose k : ℝ)) / r ! := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Nat.cast_choose ℝ hk', polyanalyticWeight]
    field_simp
  rw [e, ← h]
  rcases r with _ | r
  · simp
  · simp

/-- The pieces of the existence proof. -/
private theorem polyanalytic_exists {M : ℕ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) (hf : IsPolyanalyticMonogenicOn M f U) :
    (∀ k ≤ M, SmoothCKMonogenicOnNhd (polyanalyticMonogenicComponent M f k) U) ∧
      EqOn f (fun p => ∑ k ∈ range M, p.1 ^ k • polyanalyticMonogenicComponent M f k p) U := by
  -- `∂ʳ f = 0` on `U` for `r ≥ M`
  have hhigh : ∀ r, M ≤ r → EqOn (smoothCKDirac^[r] f) 0 U := by
    intro r hr
    have h0 : EqOn (smoothCKDirac^[M] f) (fun _ => 0) U := fun p hp => hf.2 p hp
    have h := eqOn_iterate_of_eventuallyEq (T := smoothCKDirac)
      (fun F G p h => smoothCKDirac_congr_of_eventuallyEq h) hU h0 (r - M)
    rw [smoothCKDirac_iterate_zero, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hr] at h
    exact h
  have hC1 : ∀ r, ContDiffOn ℝ 1 (ckCoordinates (smoothCKDirac^[r] f)) U := by
    intro r
    rcases lt_or_ge r M with hr | hr
    · exact (contDiffOn_ckCoordinates_smoothCKDirac_iterate hU hf.1 hr.le).of_le
        (by exact_mod_cast (show 1 ≤ M - r by omega))
    · refine (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates n))).congr fun q hq => ?_
      simp [ckCoordinates, hhigh r hr hq]
  have hdiff : ∀ r, ∀ p ∈ U, DifferentiableAt ℝ (ckCoordinates (smoothCKDirac^[r] f)) p :=
    fun r p hp => ((hC1 r).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hw : ∀ k i (t : ℝ), DifferentiableAt ℝ (polyanalyticWeight k i) t := fun k i t => by
    unfold polyanalyticWeight; fun_prop
  refine ⟨fun k hk => ?_, fun p hp => ?_⟩
  · rw [polyanalyticMonogenicComponent_eq hk]
    refine smoothCKMonogenicOnNhd_of_contDiffOn_one' hU ?_ fun p hp => ?_
    · have hc : ckCoordinates (fun p => ∑ i ∈ range (M - k + 1),
          polyanalyticWeight k i p.1 • smoothCKDirac^[k + i] f p) = fun p =>
          ∑ i ∈ range (M - k + 1), polyanalyticWeight k i p.1 •
            ckCoordinates (smoothCKDirac^[k + i] f) p := by
        funext p
        simp [ckCoordinates, map_sum]
      rw [hc]
      exact ContDiffOn.sum fun i _ =>
        (((show ContDiff ℝ 1 (polyanalyticWeight k i) by
          unfold polyanalyticWeight; fun_prop).comp_contDiffOn contDiffOn_fst).smul (hC1 (k + i)))
    · rw [smoothCKDirac_finset_sum _ fun i _ =>
        differentiableAt_ckCoordinates_fst_smul (hw k i p.1) (hdiff (k + i) p hp)]
      rw [Finset.sum_congr rfl fun i _ => smoothCKDirac_fst_smul (hw k i p.1) (hdiff (k + i) p hp),
        Finset.sum_add_distrib]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have h0 : deriv (polyanalyticWeight k 0) p.1 = 0 := by
        rw [show polyanalyticWeight k 0 = fun _ => 1 / (k ! : ℝ) by
          funext t; simp [polyanalyticWeight], deriv_const]
      simp only [(hasDerivAt_polyanalyticWeight k _ p.1).deriv, h0, zero_smul, add_zero, neg_smul,
        Finset.sum_neg_distrib, ← Function.iterate_succ_apply' smoothCKDirac, ← add_assoc]
      rw [hhigh (k + (M - k) + 1) (by omega) hp, Pi.zero_apply, smul_zero, add_zero,
        neg_add_cancel]
  · -- the sum of the components, by the binomial theorem
    have hfM : smoothCKDirac^[M] f p = 0 := hhigh M le_rfl hp
    have hM : p.1 ^ M • polyanalyticMonogenicComponent M f M p = 0 := by
      rw [polyanalyticMonogenicComponent_eq le_rfl]
      simp [hfM]
    beta_reduce
    rw [← add_zero (∑ k ∈ range M, _), ← hM, ← Finset.sum_range_succ]
    have e1 : ∑ k ∈ range (M + 1), p.1 ^ k • polyanalyticMonogenicComponent M f k p =
        ∑ k ∈ range (M + 1), ∑ i ∈ range (M + 1 - k),
          (p.1 ^ k * polyanalyticWeight k i p.1) • smoothCKDirac^[k + i] f p := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [polyanalyticMonogenicComponent_eq (by omega), Finset.smul_sum,
        show M - k + 1 = M + 1 - k by omega]
      simp only [smul_smul]
    have e2 : ∀ r ∈ range (M + 1), ∑ k ∈ range (r + 1),
        (p.1 ^ k * polyanalyticWeight k (r - k) p.1) • smoothCKDirac^[k + (r - k)] f p =
          (if r = 0 then (1 : ℝ) else 0) • smoothCKDirac^[r] f p := by
      intro r _
      rw [← sum_pow_mul_polyanalyticWeight, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show k + (r - k) = r by have := Finset.mem_range.1 hk; omega]
    rw [e1, ← Finset.sum_range_diag_flip, Finset.sum_congr rfl e2, Finset.sum_range_succ']
    simp

/-- A family of functions indexed by `Fin M`, extended by `0` to `ℕ`. -/
def finExtend {M : ℕ} (fs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (k : ℕ) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  if h : k < M then fs ⟨k, h⟩ else fun _ => 0

/-- The extension agrees with the family below `M`. -/
theorem finExtend_of_lt {M : ℕ} (fs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    {k : ℕ} (hk : k < M) : finExtend fs k = fs ⟨k, hk⟩ := by
  simp [finExtend, hk]

private theorem sum_fin_eq_sum_range {M : ℕ}
    (fs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    ∑ k : Fin M, p.1 ^ (k : ℕ) • fs k p = ∑ k ∈ range M, p.1 ^ k • finExtend fs k p := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => p.1 ^ k • finExtend fs k p) M]
  simp [finExtend]

/-- `∑_{k<M} x₀ᵏ cₖ` with monogenic `cₖ` is polyanalytic monogenic of order `M`. -/
private theorem isPolyanalyticMonogenicOn_of_sum {M : ℕ} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) {c : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hc : ∀ k < M, SmoothCKMonogenicOnNhd (c k) U)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : EqOn f (fun p => ∑ k ∈ range M, p.1 ^ k • c k p) U) :
    IsPolyanalyticMonogenicOn M f U := by
  refine ⟨?_, fun p hp => ?_⟩
  · have hcoord : ckCoordinates (fun p => ∑ k ∈ range M, p.1 ^ k • c k p) =
        fun p => ∑ k ∈ range M, p.1 ^ k • ckCoordinates (c k) p := by
      funext p
      simp [ckCoordinates, map_sum]
    have hs : ContDiffOn ℝ ∞ (ckCoordinates fun p => ∑ k ∈ range M, p.1 ^ k • c k p) U := by
      rw [hcoord]
      exact ContDiffOn.sum fun k hk => ((contDiff_fst.pow k).contDiffOn).smul
        ((smoothCKMonogenicOnNhd_iff_of_isOpen hU).1 (hc k (Finset.mem_range.1 hk))).1
    exact (hs.of_le (by exact_mod_cast le_top)).congr fun q hq => by
      simp only [ckCoordinates, hf hq]
  · rw [eqOn_iterate_of_eventuallyEq (T := smoothCKDirac)
      (fun F G p h => smoothCKDirac_congr_of_eventuallyEq h) hU hf M hp,
      eqOn_smoothCKDirac_iterate_sum_fst_pow_smul hU _
        (fun k hk => hc k (Finset.mem_range.1 hk)) M hp]
    exact Finset.sum_eq_zero fun k hk => by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hk), Nat.cast_zero, zero_smul]

/-- **The polyanalytic decomposition** [DDG23b, Proposition 7.4, p. 27]: on an open set `U`, `f`
is polyanalytic monogenic of order `M` if and only if `f = ∑_{k<M} x₀ᵏ fₖ` on `U` with
`f₀, …, f_{M−1}` monogenic on `U`. -/
theorem isPolyanalyticMonogenicOn_iff {M : ℕ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) :
    IsPolyanalyticMonogenicOn M f U ↔
      ∃ fs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ k, SmoothCKMonogenicOnNhd (fs k) U) ∧
          EqOn f (fun p => ∑ k : Fin M, p.1 ^ (k : ℕ) • fs k p) U := by
  constructor
  · intro hf
    obtain ⟨hmono, hsum⟩ := polyanalytic_exists hU hf
    refine ⟨fun k => polyanalyticMonogenicComponent M f k, fun k => hmono k k.2.le,
      fun p hp => ?_⟩
    rw [hsum hp]
    exact (Fin.sum_univ_eq_sum_range
      (fun k => p.1 ^ k • polyanalyticMonogenicComponent M f k p) M).symm
  · rintro ⟨fs, hfs, hf⟩
    refine isPolyanalyticMonogenicOn_of_sum hU (c := finExtend fs) (fun k hk => ?_)
      fun p hp => ?_
    · simpa [finExtend, hk] using hfs ⟨k, hk⟩
    · rw [hf hp]
      exact sum_fin_eq_sum_range fs p

/-- **The monogenic components are unique** [DDG23b, Proposition 7.4, p. 27]: two decompositions
`∑_{k<M} x₀ᵏ fₖ = ∑_{k<M} x₀ᵏ gₖ` on an open set, with monogenic `fₖ`, `gₖ`, have `fₖ = gₖ`
there. -/
theorem eqOn_of_sum_fst_pow_smul_eq {M : ℕ} {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    {fs gs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, SmoothCKMonogenicOnNhd (fs k) U) (hgs : ∀ k, SmoothCKMonogenicOnNhd (gs k) U)
    (h : EqOn (fun p => ∑ k : Fin M, p.1 ^ (k : ℕ) • fs k p)
      (fun p => ∑ k : Fin M, p.1 ^ (k : ℕ) • gs k p) U)
    (k : Fin M) : EqOn (fs k) (gs k) U := by
  have hz := eqOn_zero_of_sum_fst_pow_smul hU M
    (c := fun k q => finExtend fs k q - finExtend gs k q)
    (fun k hk => by simpa [finExtend, hk] using (hfs ⟨k, hk⟩).sub hU (hgs ⟨k, hk⟩))
    (fun p hp => by
      have e := h hp
      beta_reduce at e ⊢
      simp only [smul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      rw [← sum_fin_eq_sum_range, ← sum_fin_eq_sum_range, e, sub_self]) k k.2
  intro p hp
  have e := hz hp
  simp only [finExtend, k.2, dite_true, Pi.zero_apply] at e
  exact sub_eq_zero.1 e

/-- **The monogenic components** [DDG23b, (7.1), p. 27]: in a decomposition `f = ∑_{k<M} x₀ᵏ fₖ`
on an open set with monogenic `fₖ`,
`fₖ = (1/k!) ∑_{s=0}^{M−k} (−x₀)^{M−k−s}/(M−k−s)! ∂^{M−s} f` there. -/
theorem eqOn_polyanalyticMonogenicComponent {M : ℕ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) {fs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, SmoothCKMonogenicOnNhd (fs k) U)
    (hf : EqOn f (fun p => ∑ k : Fin M, p.1 ^ (k : ℕ) • fs k p) U) (k : Fin M) :
    EqOn (fs k) (polyanalyticMonogenicComponent M f k) U := by
  obtain ⟨hmono, hsum⟩ :=
    polyanalytic_exists hU ((isPolyanalyticMonogenicOn_iff hU).2 ⟨fs, hfs, hf⟩)
  refine eqOn_of_sum_fst_pow_smul_eq hU hfs (gs := fun k => polyanalyticMonogenicComponent M f k)
    (fun k => hmono k k.2.le) (fun p hp => ?_) k
  have e := (hf hp).symm.trans (hsum hp)
  beta_reduce at e ⊢
  rw [e]
  exact (Fin.sum_univ_eq_sum_range
    (fun k => p.1 ^ k • polyanalyticMonogenicComponent M f k p) M).symm

end CliffordAnalysis
