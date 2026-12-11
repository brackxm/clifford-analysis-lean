/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.CompactDbar
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The Hartogs extension theorem

Stage S2a of the `∂̄`-problem (plan item 82), its second half: **Hartogs' extension theorem**
(Hörmander, *An Introduction to Complex Analysis in Several Variables*, Theorem 2.3.2). For
`Ω ⊆ ℂⁿ` open, `n ≥ 2`, `K ⊆ Ω` compact with `Ω ∖ K` connected, every function holomorphic on
`Ω ∖ K` is the restriction of a function holomorphic on `Ω`.

Holomorphic means `DifferentiableOn ℂ` on `ℂⁿ = Fin n → ℂ`. The classical proof needs three
facts about such functions that mathlib states in one variable only; they are proved here from
the one-variable ones on complex lines, with no Osgood lemma:

* `differentiableAt_of_partialDbar_eq_zero` — **the Cauchy–Riemann equations**: a
  real-differentiable `f` with `∂̄ⱼf(z) = 0` for every `j` is complex differentiable at `z`;
  `partialDbar_eq_zero_of_differentiableAt` is the converse.
* `contDiffOn_one_of_differentiableOn` — a function complex differentiable on an open set of a proper
  complex normed space is `C¹` there: on the line `t ↦ f(z + tv)` Cauchy's estimate bounds
  `Df(z)v − Df(z₀)v` by the oscillation of `f`, small by uniform continuity.
* `eqOn_zero_of_isPreconnected` — **the identity theorem**: a function complex differentiable on
  a connected open set and `0` near one point is `0`; on a ball, from the one-variable theorem on
  the complex line through two points.

and the calculus of `∂̄ⱼ`: `partialDbar_mul` (Leibniz), `partialDbar_partialDbar_comm`
(`∂̄ₖ∂̄ⱼ = ∂̄ⱼ∂̄ₖ` on `C²`), `ContDiff.partialDbar`.

* `exists_cutoff` — `ψ` of class `C²`, `0` on an open `V ⊇ K`, `1` off a compact `C ⊆ Ω`.
* `hartogs_extension` — **Hartogs' theorem**: `(∂̄ψ)u` is a `∂̄`-closed `(0, 1)`-form of class
  `C¹` with compact support, `∂̄v = (∂̄ψ)u` with `v` of compact support
  (`exists_dbar_eq_of_hasCompactSupport`), `U = ψu − v` is holomorphic on `Ω`; `v` vanishes on the
  component of `ℂⁿ ∖ C` through a point far out, which meets `Ω` (a point of `Ω` far out if `Ω`
  is unbounded, else near a point of `Ω̄` where `Re z₀` is largest), so `U = u` near a point of
  `Ω ∖ K`, hence on `Ω ∖ K`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set Complex Bornology
open scoped ContDiff

namespace ClassicalAnalysis.SeveralComplex

/-! ## The calculus of `∂̄ⱼ` -/

section Calculus

variable {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}

theorem partialDbar_congr (h : f =ᶠ[𝓝 z] g) (j : Fin n) : partialDbar f j z = partialDbar g j z := by
  rw [partialDbar, partialDbar, h.fderiv_eq]

theorem partialDbar_eq_zero_of_eventuallyEq_const {c : ℂ} (h : f =ᶠ[𝓝 z] fun _ => c)
    (j : Fin n) : partialDbar f j z = 0 := by
  rw [partialDbar_congr h]
  simp [partialDbar]

theorem partialDbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    partialDbar (fun y => f y + g y) j z = partialDbar f j z + partialDbar g j z := by
  simp only [partialDbar, fderiv_fun_add hf hg, add_apply]
  ring

theorem partialDbar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    partialDbar (fun y => f y - g y) j z = partialDbar f j z - partialDbar g j z := by
  simp only [partialDbar, fderiv_fun_sub hf hg, sub_apply]
  ring

theorem partialDbar_neg (j : Fin n) : partialDbar (fun y => -f y) j z = -partialDbar f j z := by
  simp only [partialDbar, fderiv_fun_neg, neg_apply]
  ring

/-- **The Leibniz rule** for `∂̄ⱼ`. -/
theorem partialDbar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    partialDbar (fun y => f y * g y) j z = f z * partialDbar g j z + g z * partialDbar f j z := by
  simp only [partialDbar, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- A complex differentiable function has `∂̄ⱼf = 0`. -/
theorem partialDbar_eq_zero_of_differentiableAt (hf : DifferentiableAt ℂ f z) (j : Fin n) :
    partialDbar f j z = 0 := by
  have h : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ := hf.fderiv_restrictScalars ℝ
  rw [partialDbar, h, ← smul_single_one j I]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  linear_combination ((2 : ℂ)⁻¹ * fderiv ℂ f z (Pi.single j 1)) * I_sq

/-- **The Cauchy–Riemann equations** on `ℂⁿ`: a real-differentiable `f` with `∂̄ⱼf(z) = 0` for every
`j` is complex differentiable at `z`. -/
theorem differentiableAt_of_partialDbar_eq_zero (hf : DifferentiableAt ℝ f z)
    (h : ∀ j, partialDbar f j z = 0) : DifferentiableAt ℂ f z := by
  set L := fderiv ℝ f z
  have hLI : ∀ j, L (Pi.single j I) = I * L (Pi.single j 1) := fun j => by
    have h' := h j
    rw [partialDbar] at h'
    have h2 : L (Pi.single j 1) + I * L (Pi.single j I) = 0 :=
      (mul_eq_zero.1 h').resolve_left (by norm_num)
    linear_combination (-I) * h2 + L (Pi.single j I) * I_sq
  have hw : ∀ j (c : ℂ), L (Pi.single j c) = c * L (Pi.single j 1) := fun j c => by
    have hc : (Pi.single j c : Fin n → ℂ) =
        (c.re : ℝ) • (Pi.single j (1 : ℂ) : Fin n → ℂ) + (c.im : ℝ) • (Pi.single j I : Fin n → ℂ) := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
        exact (re_add_im c).symm
      · simp [hk]
    rw [hc, map_add, map_smul, map_smul, hLI, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← re_add_im c]
    ring
  set L' : (Fin n → ℂ) →L[ℂ] ℂ :=
    ∑ j, (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).smulRight (L (Pi.single j 1))
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := L') hf.hasFDerivAt ?_).differentiableAt
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', L', FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  conv_rhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (hw j (w j)).symm

theorem ContDiff.partialDbar {k : ℕ∞} (hf : ContDiff ℝ (k + 1) f) (j : Fin n) :
    ContDiff ℝ k (partialDbar f j) := by
  have hD := hf.fderiv_right (m := k) le_rfl
  exact contDiff_const.mul ((hD.clm_apply contDiff_const).add
    (contDiff_const.mul (hD.clm_apply contDiff_const)))

theorem fderiv_partialDbar_apply (hf : ContDiffAt ℝ 2 f z) (j : Fin n) (c : Fin n → ℂ) :
    fderiv ℝ (partialDbar f j) z c = (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z c (Pi.single j 1) +
      I * fderiv ℝ (fderiv ℝ f) z c (Pi.single j I)) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hA : ∀ a, HasFDerivAt (fun y => fderiv ℝ f y a)
      ((ContinuousLinearMap.apply ℝ ℂ a).comp (fderiv ℝ (fderiv ℝ f) z)) z := fun a =>
    (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp z hD.hasFDerivAt
  have h := (((hA (Pi.single j 1)).add ((hA (Pi.single j I)).const_mul I)).const_mul (2 : ℂ)⁻¹)
  rw [show partialDbar f j = fun y => (2 : ℂ)⁻¹ *
    (fderiv ℝ f y (Pi.single j 1) + I * fderiv ℝ f y (Pi.single j I)) from rfl,
    (show HasFDerivAt (fun y => (2 : ℂ)⁻¹ *
      (fderiv ℝ f y (Pi.single j 1) + I * fderiv ℝ f y (Pi.single j I))) _ z from h).fderiv]
  simp
  ring

/-- **`∂̄ₖ∂̄ⱼ = ∂̄ⱼ∂̄ₖ`** on functions of class `C²`. -/
theorem partialDbar_partialDbar_comm (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    partialDbar (partialDbar f j) k z = partialDbar (partialDbar f k) j z := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [partialDbar, partialDbar, fderiv_partialDbar_apply hf, fderiv_partialDbar_apply hf,
    fderiv_partialDbar_apply hf, fderiv_partialDbar_apply hf, hs (Pi.single k 1) (Pi.single j 1),
    hs (Pi.single k 1) (Pi.single j I), hs (Pi.single k I) (Pi.single j 1),
    hs (Pi.single k I) (Pi.single j I)]
  ring

end Calculus

/-! ## Holomorphic functions of several variables -/

section Holomorphic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The derivative of a function complex differentiable on an open set of a proper space is
continuous: on the line `t ↦ f(z + tv)`, Cauchy's estimate bounds `Df(z)v − Df(z₀)v` by the
oscillation of `f` on a circle. -/
theorem continuousOn_fderiv_of_differentiableOn [ProperSpace E] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : ContinuousOn (fderiv ℂ f) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, closedBall z₀ (2 * r) ⊆ U := by
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
    exact ⟨ε / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  have huc := (isCompact_closedBall z₀ (2 * r)).uniformContinuousOn_of_continuous
    (hf.continuousOn.mono hrU)
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc (ε * r / 2) (by positivity)
  refine ⟨min δ r, lt_min hδ hr, fun z _ hz => ?_⟩
  rw [dist_eq_norm] at hz ⊢
  have hzδ : ‖z - z₀‖ < δ := hz.trans_le (min_le_left _ _)
  have hzr : ‖z - z₀‖ < r := hz.trans_le (min_le_right _ _)
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0 ≤ ε / 2)
    fun v hv => ?_) (half_lt_self hε)
  have hmem : ∀ y : E, ‖y - z₀‖ < r → ∀ t : ℂ, ‖t‖ ≤ r → y + t • v ∈ closedBall z₀ (2 * r) := by
    intro y hy t ht
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y + t • v - z₀‖ = ‖(y - z₀) + t • v‖ := by congr 1; abel
      _ ≤ ‖y - z₀‖ + ‖t • v‖ := norm_add_le _ _
      _ ≤ r + r := by rw [norm_smul, hv, mul_one]; linarith
      _ = 2 * r := by ring
  have hline : ∀ y : E, ‖y - z₀‖ < r → ∀ t : ℂ, ‖t‖ ≤ r →
      HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f (y + t • v) v) t := by
    intro y hy t ht
    have hd := (hf.differentiableAt (hU.mem_nhds (hrU (hmem y hy t ht)))).hasFDerivAt
    have hℓ : HasDerivAt (fun t : ℂ => y + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    exact hd.comp_hasDerivAt t hℓ
  have hz₀r : ‖z₀ - z₀‖ < r := by simpa using hr
  set h : ℂ → F := fun t => f (z + t • v) - f (z₀ + t • v)
  have hdiff : DiffContOnCl ℂ h (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun t ht => ?_
    rw [closure_ball 0 hr.ne', mem_closedBall, dist_zero_right] at ht
    exact ((hline z hzr t ht).sub (hline z₀ hz₀r t ht)).differentiableAt.differentiableWithinAt
  have hderiv : deriv h 0 = fderiv ℂ f z v - fderiv ℂ f z₀ v := by
    rw [show h = (fun t => f (z + t • v)) - fun t => f (z₀ + t • v) from rfl]
    have := ((hline z hzr 0 (by simp [hr.le])).sub (hline z₀ hz₀r 0 (by simp [hr.le]))).deriv
    simpa using this
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := ε * r / 2) hr hdiff
    fun t ht => by
      rw [mem_sphere, dist_zero_right] at ht
      have := hδ' _ (hmem z hzr t ht.le) _ (hmem z₀ hz₀r t ht.le)
        (by rw [dist_eq_norm]; simpa using hzδ)
      rw [dist_eq_norm] at this
      exact this.le
  rw [hderiv] at hb
  calc ‖(fderiv ℂ f z - fderiv ℂ f z₀) v‖ = ‖fderiv ℂ f z v - fderiv ℂ f z₀ v‖ := rfl
    _ ≤ ε * r / 2 / r := hb
    _ = ε / 2 := by field_simp

/-- **A holomorphic function is `C¹`**: complex differentiable on an open set of a proper space
implies continuously complex differentiable there. -/
theorem contDiffOn_one_of_differentiableOn [ProperSpace E] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨hf, by simp, contDiffOn_zero.2 (continuousOn_fderiv_of_differentiableOn hU hf)⟩

variable [CompleteSpace F]

/-- The identity theorem on a ball: a function complex differentiable on a ball and `0` near a
point of it is `0` on the ball, from the one-variable theorem on the complex line through that
point and any other. -/
theorem eqOn_zero_ball_of_eventuallyEq {f : E → F} {z : E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball z r)) {w : E} (hw : w ∈ ball z r) (h : f =ᶠ[𝓝 w] 0) :
    EqOn f 0 (ball z r) := by
  intro y hy
  set ℓ : ℂ → E := fun t => w + t • (y - w)
  have hℓ : Differentiable ℂ ℓ := fun t =>
    ((differentiableAt_id (x := t)).smul_const (y - w)).const_add w
  set T := ℓ ⁻¹' ball z r
  have hT : IsOpen T := isOpen_ball.preimage hℓ.continuous
  have hTc : Convex ℝ T := by
    intro s hs t ht a b ha hb hab
    simp only [T, mem_preimage, ℓ] at hs ht ⊢
    have key : w + (a • s + b • t) • (y - w) =
        a • (w + s • (y - w)) + b • (w + t • (y - w)) := by
      calc w + (a • s + b • t) • (y - w) = (a + b) • w + (a • s + b • t) • (y - w) := by
            rw [hab, one_smul]
        _ = a • (w + s • (y - w)) + b • (w + t • (y - w)) := by
            rw [add_smul, add_smul, smul_add, smul_add, smul_assoc, smul_assoc]
            abel
    rw [key]
    exact convex_ball z r hs ht ha hb hab
  have hg : AnalyticOnNhd ℂ (f ∘ ℓ) T :=
    (hf.comp hℓ.differentiableOn (mapsTo_preimage _ _)).analyticOnNhd hT
  have h0 : (0 : ℂ) ∈ T := by simpa [T, ℓ] using hw
  have h1 : (1 : ℂ) ∈ T := by simpa [T, ℓ] using hy
  have htend : Tendsto ℓ (𝓝 0) (𝓝 w) := by simpa [ℓ] using hℓ.continuous.tendsto 0
  have hev : (f ∘ ℓ) =ᶠ[𝓝 0] 0 := htend.eventually h
  have := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hTc.isPreconnected h0 hev h1
  simpa [ℓ] using this

/-- **The identity theorem**: a function complex differentiable on a connected open set and `0`
near one of its points is `0` on it. -/
theorem eqOn_zero_of_isPreconnected {f : E → F} {U : Set E} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) {z₀ : E} (hz₀ : z₀ ∈ U)
    (h : f =ᶠ[𝓝 z₀] 0) : EqOn f 0 U := by
  set S := {z | f =ᶠ[𝓝 z] 0}
  have hS : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hsub : U ⊆ S := hUc.subset_of_closure_inter_subset hS ⟨z₀, hz₀, h⟩ fun z ⟨hzc, hzU⟩ => by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hzU
    obtain ⟨w, hwS, hwz⟩ := Metric.mem_closure_iff.1 hzc r hr
    have := eqOn_zero_ball_of_eventuallyEq (hf.mono hrU) (by rwa [mem_ball, dist_comm]) hwS
    exact eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) this
  exact fun z hz => (hsub hz).eq_of_nhds

end Holomorphic

/-! ## Hartogs' theorem -/

variable {n : ℕ}

/-- **A cutoff**: `ψ` of class `C²`, `0` on an open `V ⊇ K`, `1` off a compact `C ⊆ Ω`. -/
theorem exists_cutoff {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ψ : (Fin n → ℂ) → ℂ, ∃ V C : Set (Fin n → ℂ), ContDiff ℝ 2 ψ ∧ IsOpen V ∧ K ⊆ V ∧
      IsCompact C ∧ C ⊆ Ω ∧ V ⊆ C ∧ EqOn ψ 0 V ∧ EqOn ψ 1 Cᶜ := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨L', hL', hLL', hL'Ω⟩ := exists_compact_between hL hΩ hLΩ
  obtain ⟨φ, hφ, -, hφs, hφ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) isOpen_interior hL.isClosed hLL'
  refine ⟨fun z => 1 - (φ z : ℂ), interior L, L', contDiff_const.sub (ofRealCLM.contDiff.comp hφ),
    isOpen_interior, hKL, hL', hL'Ω, interior_subset.trans (hLL'.trans interior_subset),
    fun z hz => ?_, fun z hz => ?_⟩
  · simp [(hφ1 z).1 (interior_subset hz)]
  · have : φ z = 0 := by
      by_contra h
      have : z ∈ Function.support φ := h
      rw [hφs] at this
      exact hz (interior_subset this)
    simp [this]

/-- **Hartogs' extension theorem.** For `Ω ⊆ ℂⁿ` open, `n ≥ 2`, `K ⊆ Ω` compact with `Ω ∖ K`
connected, a function holomorphic on `Ω ∖ K` agrees there with a function holomorphic on `Ω`. -/
theorem hartogs_extension (hn : 2 ≤ n) {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hconn : IsPreconnected (Ω \ K)) {u : (Fin n → ℂ) → ℂ}
    (hu : DifferentiableOn ℂ u (Ω \ K)) :
    ∃ U : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ U Ω ∧ EqOn U u (Ω \ K) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨u, differentiableOn_empty, fun _ h => h.1.elim⟩
  obtain ⟨ψ, V, C, hψ, hV, hKV, hC, hCΩ, hVC, hψ0, hψ1⟩ := exists_cutoff hΩ hK hKΩ
  have hΩK : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
  have hu1 : ContDiffOn ℝ 1 u (Ω \ K) := (contDiffOn_one_of_differentiableOn hΩK hu).restrict_scalars ℝ
  have hCo : IsOpen Cᶜ := hC.isClosed.isOpen_compl
  have hW : IsOpen (V ∪ Cᶜ) := hV.union hCo
  have hψW : ∀ z ∈ V ∪ Cᶜ, ∀ j, partialDbar ψ j z = 0 := by
    rintro z (hz | hz) j
    · exact partialDbar_eq_zero_of_eventuallyEq_const (c := 0) (eventually_of_mem (hV.mem_nhds hz) hψ0) j
    · exact partialDbar_eq_zero_of_eventuallyEq_const (c := 1) (eventually_of_mem (hCo.mem_nhds hz) hψ1) j
  have hcover : ∀ z, z ∈ Ω \ K ∨ z ∈ V ∪ Cᶜ := fun z => by
    by_cases h1 : z ∈ K
    · exact Or.inr (Or.inl (hKV h1))
    by_cases h2 : z ∈ Ω
    · exact Or.inl ⟨h2, h1⟩
    exact Or.inr (Or.inr fun h => h2 (hCΩ h))
  have hψ' : ∀ j, ContDiff ℝ 1 (partialDbar ψ j) := fun j => ContDiff.partialDbar (k := 1) (hψ.of_le (by norm_num)) j
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  -- the `(0, 1)`-form `(∂̄ψ)u`
  set g : Fin n → (Fin n → ℂ) → ℂ := fun j z => u z * partialDbar ψ j z with hgdef
  have hgW : ∀ j, ∀ z ∈ V ∪ Cᶜ, g j =ᶠ[𝓝 z] 0 := fun j z hz =>
    eventually_of_mem (hW.mem_nhds hz) fun y hy => by simp [g, hψW y hy j]
  have hg : ∀ j, ContDiff ℝ 1 (g j) := fun j => contDiff_iff_contDiffAt.2 fun z => by
    rcases hcover z with hz | hz
    · exact (hu1.contDiffAt (hΩK.mem_nhds hz)).mul (hψ' j).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hgW j z hz)
  have hgc : ∀ j, HasCompactSupport (g j) := fun j =>
    HasCompactSupport.intro hC fun z hz => by simp [g, hψW z (Or.inr hz) j]
  have hclosed : ∀ j l z, partialDbar (g j) l z = partialDbar (g l) j z := fun j l z => by
    rcases hcover z with hz | hz
    · have hud : DifferentiableAt ℂ u z := hu.differentiableAt (hΩK.mem_nhds hz)
      simp only [g]
      rw [partialDbar_mul (hud.restrictScalars ℝ) ((hψ' j).differentiable one_ne_zero z),
        partialDbar_mul (hud.restrictScalars ℝ) ((hψ' l).differentiable one_ne_zero z),
        partialDbar_eq_zero_of_differentiableAt hud l, partialDbar_eq_zero_of_differentiableAt hud j,
        partialDbar_partialDbar_comm hψ.contDiffAt]
      simp
    · rw [partialDbar_congr (hgW j z hz), partialDbar_congr (hgW l z hz)]
      simp [partialDbar]
  -- the solution `v` with compact support
  obtain ⟨hv, hvc, hvg⟩ :=
    exists_dbar_eq_of_hasCompactSupport hn (k := 1) le_rfl hg hgc hclosed ⟨0, by omega⟩
  set v := coordCauchyTransform ⟨0, by omega⟩ (g ⟨0, by omega⟩)
  have hvd : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hvhol : DifferentiableOn ℂ v Cᶜ := fun z hz =>
    (differentiableAt_of_partialDbar_eq_zero (hvd z) fun l => by
      rw [hvg]; simp [g, hψW z (Or.inr hz) l]).differentiableWithinAt
  -- the extension
  set U : (Fin n → ℂ) → ℂ := fun z => ψ z * u z - v z
  have hUhol : DifferentiableOn ℂ U Ω := fun z hz => by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hzK : z ∈ K
    · have hloc : U =ᶠ[𝓝 z] fun y => -v y :=
        eventually_of_mem (hV.mem_nhds (hKV hzK)) fun y hy => by simp [U, hψ0 hy]
      refine differentiableAt_of_partialDbar_eq_zero
        ((hvd z).neg.congr_of_eventuallyEq hloc) fun l => ?_
      rw [partialDbar_congr hloc, partialDbar_neg, hvg]
      simp [g, hψW z (Or.inl (hKV hzK)) l]
    · have hz' : z ∈ Ω \ K := ⟨hz, hzK⟩
      have hud := (hu.differentiableAt (hΩK.mem_nhds hz')).restrictScalars ℝ
      have hud' : DifferentiableAt ℂ u z := hu.differentiableAt (hΩK.mem_nhds hz')
      have hψu : DifferentiableAt ℝ (fun y => ψ y * u y) z := (hψd z).mul hud
      refine differentiableAt_of_partialDbar_eq_zero (hψu.sub (hvd z)) fun l => ?_
      show partialDbar (fun y => ψ y * u y - v y) l z = 0
      rw [partialDbar_sub hψu (hvd z), partialDbar_mul (hψd z) hud,
        partialDbar_eq_zero_of_differentiableAt hud' l, hvg]
      simp only [g]
      ring
  -- a bound for `C` and for the support of `v`
  obtain ⟨R₁, hR₁⟩ := hC.isBounded.subset_closedBall (0 : Fin n → ℂ)
  obtain ⟨R₂, hR₂⟩ := hvc.isCompact.isBounded.subset_closedBall (0 : Fin n → ℂ)
  set R := max (max R₁ R₂) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hCR : ∀ z, R < ‖z‖ → z ∉ C := fun z hz h => by
    have := hR₁ h
    rw [mem_closedBall, dist_zero_right] at this
    have : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hvR : ∀ z, R < ‖z‖ → v z = 0 := fun z hz => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR₂ h
    rw [mem_closedBall, dist_zero_right] at this
    have : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  -- a point of `Ω` in the component of `ℂⁿ ∖ C` through a point far out
  have key : ∃ z₁ p, z₁ ∈ Ω ∧ R < ‖p‖ ∧ z₁ ∈ connectedComponentIn Cᶜ p := by
    by_cases hb : IsBounded Ω
    · set i₀ : Fin n := ⟨0, by omega⟩
      set e : Fin n → ℂ := Pi.single i₀ 1
      obtain ⟨zs, hzs, hmax⟩ := hb.isCompact_closure.exists_isMaxOn (hne.mono subset_closure)
        (Complex.continuous_re.comp (continuous_apply i₀)).continuousOn
      have hout : ∀ t : ℝ, 0 < t → zs + (t : ℂ) • e ∉ closure Ω := fun t ht h => by
        have := hmax h
        simp [e, i₀] at this
        linarith
      have hzsΩ : zs ∉ Ω := fun h => by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ zs h
        refine hout (ε / 2) (by positivity) (subset_closure (hball ?_))
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_single_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      have hzsC : zs ∉ C := fun h => hzsΩ (hCΩ h)
      obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hCo zs hzsC
      obtain ⟨z₁, hz₁Ω, hz₁⟩ := Metric.mem_closure_iff.1 hzs ε hε
      set T : ℝ := R + ‖zs‖ + 1
      set ray : ℝ → (Fin n → ℂ) := fun t => zs + (t : ℂ) • e
      have hray : Continuous ray := by fun_prop
      have hQ : IsPreconnected (ball zs ε ∪ ray '' Ici 0) :=
        (convex_ball zs ε).isPreconnected.union zs (mem_ball_self hε) ⟨0, self_mem_Ici, by simp [ray]⟩
          (isPreconnected_Ici.image _ hray.continuousOn)
      have hQC : ball zs ε ∪ ray '' Ici 0 ⊆ Cᶜ := by
        rintro _ (h | ⟨t, ht, rfl⟩)
        · exact hεC h
        · rcases (mem_Ici.1 ht).eq_or_lt with h0 | hpos
          · subst h0
            simpa [ray] using hzsC
          · exact fun hc => hout t hpos (subset_closure (hCΩ hc))
      have hTpos : 0 ≤ T := by positivity
      refine ⟨z₁, ray T, hz₁Ω, ?_, hQ.subset_connectedComponentIn (Or.inr ⟨T, hTpos, rfl⟩) hQC
        (Or.inl (by rwa [mem_ball, dist_comm]))⟩
      have h1 : ‖ray T i₀‖ ≤ ‖ray T‖ := norm_le_pi_norm _ _
      have h2 : ‖zs i₀‖ ≤ ‖zs‖ := norm_le_pi_norm _ _
      have h3 : ray T i₀ = zs i₀ + T := by simp [ray, e]
      have h4 : T - ‖zs i₀‖ ≤ ‖ray T i₀‖ := by
        rw [h3]
        have := norm_sub_norm_le (zs i₀ + T) (-zs i₀)
        rw [sub_neg_eq_add, show zs i₀ + (T : ℂ) + zs i₀ = (T : ℂ) + 2 * zs i₀ by ring] at this
        have h5 := norm_add_le (zs i₀ + (T : ℂ)) (-zs i₀)
        rw [show zs i₀ + (T : ℂ) + -zs i₀ = T by ring, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hTpos, norm_neg] at h5
        linarith
      linarith
    · obtain ⟨z₁, hz₁, hz₁R⟩ : ∃ z ∈ Ω, R < ‖z‖ := by
        by_contra! h
        exact hb ((isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := R)).subset fun z hz => by
          simpa using h z hz)
      exact ⟨z₁, z₁, hz₁, hz₁R, mem_connectedComponentIn (hCR z₁ hz₁R)⟩
  obtain ⟨z₁, p, hz₁Ω, hp, hz₁S⟩ := key
  set S := connectedComponentIn Cᶜ p
  have hSo : IsOpen S := hCo.connectedComponentIn
  have hSC : S ⊆ Cᶜ := connectedComponentIn_subset _ _
  have hpS : p ∈ S := mem_connectedComponentIn (hCR p hp)
  have hvp : v =ᶠ[𝓝 p] 0 :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hp) fun y hy => hvR y hy
  have hv0 : EqOn v 0 S :=
    eqOn_zero_of_isPreconnected hSo isPreconnected_connectedComponentIn (hvhol.mono hSC) hpS hvp
  have hUu : (fun y => U y - u y) =ᶠ[𝓝 z₁] 0 :=
    eventually_of_mem ((hSo.inter hΩ).mem_nhds ⟨hz₁S, hz₁Ω⟩) fun y ⟨hyS, _⟩ => by
      simp [U, hψ1 (hSC hyS), hv0 hyS]
  have hz₁K : z₁ ∈ Ω \ K := ⟨hz₁Ω, fun h => hSC hz₁S (hVC (hKV h))⟩
  have hdiff : DifferentiableOn ℂ (fun y => U y - u y) (Ω \ K) :=
    (hUhol.mono sdiff_subset).sub hu
  have h := eqOn_zero_of_isPreconnected hΩK hconn hdiff hz₁K hUu
  exact ⟨U, hUhol, fun y hy => sub_eq_zero.1 (h hy)⟩

end ClassicalAnalysis.SeveralComplex
