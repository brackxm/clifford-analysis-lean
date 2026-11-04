/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Subharmonic.Basic

/-!
# Hartogs' lemma on polydiscs

Hartogs' lemma with a continuous majorant, for functions below their means on closed balls
(`hartogs_of_submean`): let `φ_k` be continuous on an open `U` of a finite-dimensional real
normed space with an additive Haar measure `μ`, bounded above by `B` on `U`, with
`φ_k(z) ≤ ⨍_{B̄(z, r)} φ_k dμ` whenever `B̄(z, r) ⊆ U`, and `limsup φ_k ≤ H` pointwise on `U`,
`H` continuous on `U`.  Then `φ_k ≤ H + η` eventually, uniformly on each compact `K ⊆ U`.

The proof is the classical one by ball means.  About `z₀ ∈ K` take `B̄(z₀, 2r) ⊆ U` on which `H` is within
`ε` of `H(z₀)`, and `0 < δ < r`.  For `|z − z₀| ≤ δ`, `B̄(z, r) ⊇ P' = B̄(z₀, r − δ)` and
`φ_k − B ≤ 0`, so `|B̄_r| (φ_k(z) − B) ≤ ∫_{P'} (φ_k − B) ≤ ∫_{P'} (H − B) + ∫_{P'} (φ_k − H)⁺`;
the last integral tends to `0` by dominated convergence, free of `z`, and
`∫_{P'} (H − B) ≤ |P'| (H(z₀) + ε − B)` with `|P'|/|B̄_r| = (1 − δ/r)^D`, `D` the dimension, close
to `1` by Bernoulli's inequality.  Then compactness (`IsCompact.induction_on`).

In `ℂ^d = Fin d → ℂ` with the sup norm the closed balls are the closed polydiscs, and a function
below its disc means in each variable separately (`SeparatelySubmeanOn`) is below its polydisc
means (`le_setAverage_polydisc`), by Fubini over `ℂ^{d+1} ≃ ℂ × ℂ^d` (`piFinSuccAbove`) and
induction on `d` (`volume_real_mul_le_setIntegral_polydisc`).  So Hartogs' lemma holds for such
functions (`SeparatelySubmeanOn.hartogs`), and so for separately subharmonic functions
(`SeparatelySubharmonicOn.hartogs`), whose disc means come from `SubharmonicOn.submean_disk` on each
slice (`SeparatelySubharmonicOn.separatelySubmeanOn`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace ClassicalAnalysis

/-! ## Hartogs' lemma for functions below their ball means -/

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The measure of a closed ball, `μ(B̄(x, r)) = r^D μ(B̄(0, 1))`, in `ℝ`. -/
theorem measureReal_closedBall_eq (x : E) {r : ℝ} (hr : 0 ≤ r) :
    μ.real (closedBall x r) = r ^ Module.finrank ℝ E * μ.real (closedBall (0 : E) 1) :=
  μ.addHaar_real_closedBall' x hr

omit [BorelSpace E] in
theorem measureReal_closedBall_pos (x : E) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (closedBall x r) :=
  ENNReal.toReal_pos (measure_closedBall_pos μ x hr).ne' measure_closedBall_lt_top.ne

/-- The local step of `hartogs_of_submean`: about each point of `U`, the bound holds eventually,
uniformly on a closed ball. -/
theorem eventually_le_of_submean_local {U : Set E} {B : ℝ} {H : E → ℝ} {φ : ℕ → E → ℝ}
    (hU : IsOpen U) (hc : ∀ k, ContinuousOn (φ k) U)
    (hsub : ∀ k z r, 0 < r → closedBall z r ⊆ U → φ k z ≤ ⨍ w in closedBall z r, φ k w ∂μ)
    (hB : ∀ k, ∀ z ∈ U, φ k z ≤ B) (hH : ContinuousOn H U)
    (hlim : ∀ z ∈ U, ∀ η > 0, ∀ᶠ k in atTop, φ k z ≤ H z + η) {z₀ : E} (hz₀ : z₀ ∈ U)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∀ z ∈ closedBall z₀ δ, φ k z ≤ H z + η := by
  set ε := η / 4 with hεdef
  have hε : 0 < ε := by positivity
  -- a ball `B̄(z₀, 2r) ⊆ U` on which `H` is within `ε` of `H z₀`
  obtain ⟨r, hr, hrU, hrH⟩ : ∃ r > 0, closedBall z₀ (2 * r) ⊆ U ∧
      ∀ w ∈ closedBall z₀ (2 * r), |H w - H z₀| ≤ ε := by
    obtain ⟨ρ₁, hρ₁, hρ₁U⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
    obtain ⟨ρ₂, hρ₂, hρ₂H⟩ :=
      Metric.continuousAt_iff.1 ((hH z₀ hz₀).continuousAt (hU.mem_nhds hz₀)) ε hε
    refine ⟨min ρ₁ ρ₂ / 3, by positivity, fun w hw ↦ hρ₁U ?_, fun w hw ↦ ?_⟩
    · rw [mem_closedBall] at hw; rw [mem_ball]
      linarith [min_le_left ρ₁ ρ₂, min_le_right ρ₁ ρ₂, min_le_left ρ₁ ρ₂]
    · rw [mem_closedBall] at hw
      have := hρ₂H (x := w) (by linarith [min_le_right ρ₁ ρ₂, min_le_left ρ₁ ρ₂])
      rw [Real.dist_eq] at this
      exact this.le
  set D := Module.finrank ℝ E
  set a := H z₀ + ε - B
  -- `δ = s r`, with `(1 − (1 − s)^D) |a| ≤ ε`
  set s : ℝ := min (1 / 2) (ε / ((D + 1) * (|a| + 1))) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hsa : D * s * |a| ≤ ε := by
    have h1 : s ≤ ε / ((D + 1) * (|a| + 1)) := min_le_right _ _
    have h2 : 0 < (D + 1 : ℝ) * (|a| + 1) := by positivity
    rw [le_div_iff₀ h2] at h1
    nlinarith [abs_nonneg a, hs0.le, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  set t : ℝ := (1 - s) ^ D
  have ht1 : t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hta : (1 - t) * |a| ≤ ε := by
    have hb := one_add_mul_le_pow (a := -s) (by linarith) D
    have hb' : 1 - D * s ≤ t := by simpa [t, sub_eq_add_neg, mul_neg] using hb
    have : 1 - t ≤ D * s := by linarith
    nlinarith [abs_nonneg a]
  set δ := s * r
  have hδ : 0 < δ := by positivity
  have hδr : δ < r := by simp only [δ]; nlinarith
  set ρ := r - δ
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  set P' := closedBall z₀ ρ
  have hP'U : P' ⊆ U := (closedBall_subset_closedBall (by simp only [ρ]; linarith)).trans hrU
  have hP'c : IsCompact P' := isCompact_closedBall z₀ ρ
  set V := μ.real (closedBall z₀ r)
  have hV : 0 < V := measureReal_closedBall_pos μ z₀ hr
  have hVz : ∀ z, μ.real (closedBall z r) = V := fun z ↦ by
    simp only [V]; rw [measureReal_closedBall_eq μ z hr.le, measureReal_closedBall_eq μ z₀ hr.le]
  have hV' : μ.real P' = t * V := by
    simp only [P', V, t]
    rw [measureReal_closedBall_eq μ z₀ hρ.le, measureReal_closedBall_eq μ z₀ hr.le,
      show ρ = (1 - s) * r by simp only [ρ, δ]; ring, mul_pow]
    ring
  -- dominated convergence for `(φ_k − H)⁺` on `P'`
  set F : ℕ → E → ℝ := fun k w ↦ max (φ k w - H w) 0
  have hHint : IntegrableOn H P' μ := (hH.mono hP'U).integrableOn_compact hP'c
  have hφint : ∀ k, IntegrableOn (φ k) P' μ :=
    fun k ↦ ((hc k).mono hP'U).integrableOn_compact hP'c
  have hFlim : Tendsto (fun k ↦ ∫ w in P', F k w ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ.restrict P') (fun w ↦ |B - H w|)
      (F := F) (f := fun _ ↦ (0 : ℝ))
      (fun k ↦ (((hφint k).sub hHint).sup integrableOn_zero).aestronglyMeasurable)
      ((integrableOn_const measure_closedBall_lt_top.ne).sub hHint).abs
      (fun k ↦ (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun w hw ↦ by
        have := hB k w (hP'U hw)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (B - H w)]) (abs_nonneg _)))
      ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun w hw ↦ by
        rw [Metric.tendsto_atTop]
        intro e he
        obtain ⟨N, hN⟩ := (hlim w (hP'U hw) (e / 2) (by positivity)).exists_forall_of_atTop
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
        exact max_lt (by linarith [hN k hk]) he))
    simpa using this
  have hev : ∀ᶠ k in atTop, ∫ w in P', F k w ∂μ ≤ ε * V :=
    (hFlim.eventually (ge_mem_nhds (by positivity)))
  refine ⟨δ, hδ, hev.mono fun k hk z hz ↦ ?_⟩
  rw [mem_closedBall] at hz
  have hzr : closedBall z r ⊆ U := (closedBall_subset_closedBall' (by linarith)).trans hrU
  have hP'z : P' ⊆ closedBall z r :=
    closedBall_subset_closedBall' (by simp only [ρ]; rw [dist_comm]; linarith)
  have hφz : IntegrableOn (φ k) (closedBall z r) μ :=
    ((hc k).mono hzr).integrableOn_compact (isCompact_closedBall z r)
  -- the ball mean
  have h1 : V * φ k z ≤ ∫ w in closedBall z r, φ k w ∂μ := by
    have := hsub k z r hr hzr
    rw [setAverage_eq, hVz, smul_eq_mul] at this
    rwa [le_inv_mul_iff₀ hV] at this
  -- `∫_{B̄(z, r)} (φ_k − B) ≤ ∫_{P'} (φ_k − B)`
  have h2 : ∫ w in closedBall z r, (B - φ k w) ∂μ ≥ ∫ w in P', (B - φ k w) ∂μ :=
    setIntegral_mono_set ((integrableOn_const measure_closedBall_lt_top.ne).sub hφz)
      ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun w hw ↦
        sub_nonneg.2 (hB k w (hzr hw))))
      (Eventually.of_forall hP'z)
  -- `∫_{P'} (φ_k − B) ≤ ∫_{P'} (H − B) + ∫_{P'} F_k ≤ |P'| a + ∫_{P'} F_k`
  have hFint : IntegrableOn (F k) P' μ := ((hφint k).sub hHint).sup (integrableOn_zero)
  have h3 : ∫ w in P', (φ k w - B) ∂μ ≤ ∫ w in P', (a + F k w) ∂μ :=
    setIntegral_mono_on ((hφint k).sub (integrableOn_const (measure_closedBall_lt_top.ne)))
      ((integrableOn_const (measure_closedBall_lt_top.ne)).add hFint) measurableSet_closedBall
      fun w hw ↦ by
        have := hrH w (closedBall_subset_closedBall (by simp only [ρ]; linarith) hw)
        have := le_max_left (φ k w - H w) 0
        simp only [F, a]
        linarith [le_abs_self (H w - H z₀)]
  rw [integral_add (integrableOn_const (measure_closedBall_lt_top.ne)) hFint, setIntegral_const,
    smul_eq_mul, hV'] at h3
  rw [integral_sub (hφint k) (integrableOn_const (measure_closedBall_lt_top.ne)),
    setIntegral_const, smul_eq_mul, hV'] at h3
  rw [integral_sub (integrableOn_const (measure_closedBall_lt_top.ne)) hφz, setIntegral_const,
    smul_eq_mul, hVz, integral_sub (integrableOn_const (measure_closedBall_lt_top.ne)) (hφint k),
    setIntegral_const, smul_eq_mul, hV'] at h2
  -- combine: `V φ_k(z) ≤ V B + t V a + ε V`
  have hfin : V * φ k z ≤ V * (B + t * a + ε) := by nlinarith
  have hφ : φ k z ≤ B + t * a + ε := le_of_mul_le_mul_left hfin hV
  have hHz := hrH z (by rw [mem_closedBall]; linarith)
  have : -((1 - t) * a) ≤ (1 - t) * |a| := by
    have := neg_abs_le a
    nlinarith
  simp only [a] at this hta hφ
  linarith [neg_abs_le (H z - H z₀), le_abs_self (H z - H z₀)]

/-- **Hartogs' lemma with a continuous majorant**, for functions below their means on closed
balls: let `φ_k` be continuous on an open `U`, bounded above by `B` there, below their means on
the closed balls in `U`, with `limsup φ_k ≤ H` pointwise on `U`, `H` continuous on `U`.  Then
`φ_k ≤ H + η` eventually, uniformly on each compact `K ⊆ U`. -/
theorem hartogs_of_submean {U K : Set E} {B : ℝ} {H : E → ℝ} {φ : ℕ → E → ℝ}
    (hU : IsOpen U) (hc : ∀ k, ContinuousOn (φ k) U)
    (hsub : ∀ k z r, 0 < r → closedBall z r ⊆ U → φ k z ≤ ⨍ w in closedBall z r, φ k w ∂μ)
    (hB : ∀ k, ∀ z ∈ U, φ k z ≤ B) (hH : ContinuousOn H U)
    (hlim : ∀ z ∈ U, ∀ η > 0, ∀ᶠ k in atTop, φ k z ≤ H z + η) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∀ η > 0, ∀ᶠ k in atTop, ∀ z ∈ K, φ k z ≤ H z + η := by
  intro η hη
  refine hK.induction_on (p := fun S ↦ ∀ᶠ k in atTop, ∀ z ∈ S, φ k z ≤ H z + η)
    (by simp) (fun S T hST hT ↦ hT.mono fun k hk z hz ↦ hk z (hST hz))
    (fun S T hS hT ↦ (hS.and hT).mono fun k hk z hz ↦ hz.elim (hk.1 z) (hk.2 z))
    fun z₀ hz₀ ↦ ?_
  obtain ⟨δ, hδ, h⟩ :=
    eventually_le_of_submean_local μ hU hc hsub hB hH hlim (hKU hz₀) hη
  exact ⟨closedBall z₀ δ, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z₀ hδ), h⟩

end Ball

/-! ## Polydiscs -/

section Polydisc

variable {d : ℕ}

/-- The closed ball of radius `r` about `z` in `ℂ^{d+1}`, read through
`ℂ^{d+1} ≃ ℂ × ℂ^d`, is the product of a closed disc and a closed polydisc. -/
theorem piFinSuccAbove_zero_symm_apply (p : ℂ × (Fin d → ℂ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℂ) 0).symm p = Fin.cons p.1 p.2 := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

theorem piFinSuccAbove_symm_preimage_closedBall (z : Fin (d + 1) → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℂ) 0).symm ⁻¹' closedBall z r =
      closedBall (z 0) r ×ˢ closedBall (Fin.tail z) r := by
  ext ⟨ζ, w⟩
  rw [mem_preimage, piFinSuccAbove_zero_symm_apply]
  simp only [mem_prod, mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr, Fin.forall_fin_succ,
    Pi.sub_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail]

/-- **Polydisc means by Fubini**: a function continuous on a closed polydisc `P̄(z, r)` and, at
each point `w` of it, below its disc mean over `D̄(zᵢ, r)` in each variable `i` with `wᵢ = zᵢ`, is
below its mean over the polydisc.  In the form `|P̄| f(z) ≤ ∫_{P̄} f`. -/
theorem volume_real_mul_le_setIntegral_polydisc :
    ∀ {d : ℕ} {z : Fin d → ℂ} {r : ℝ} {f : (Fin d → ℂ) → ℝ}, 0 < r →
      ContinuousOn f (closedBall z r) →
      (∀ w ∈ closedBall z r, ∀ i, w i = z i →
        volume.real (closedBall (z i) r) * f w ≤
          ∫ ζ in closedBall (z i) r, f (Function.update w i ζ)) →
      volume.real (closedBall z r) * f z ≤ ∫ w in closedBall z r, f w
  | 0, z, r, f, _, _, _ => by
      have h : ∀ w, f w = f z := fun w ↦ by rw [Subsingleton.elim w z]
      simp_rw [h]
      rw [setIntegral_const, smul_eq_mul]
  | d + 1, z, r, f, hr, hf, hs => by
      have he : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℂ) 0).symm
          (volume.prod volume) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm
      have hpre := piFinSuccAbove_symm_preimage_closedBall z hr.le
      set D := closedBall (z 0) r
      set z' : Fin d → ℂ := Fin.tail z
      set P' := closedBall z' r
      -- the integral and the measure through `ℂ^{d+1} ≃ ℂ × ℂ^d`
      have hint : ∫ w in closedBall z r, f w =
          ∫ p in D ×ˢ P', f (Fin.cons p.1 p.2) ∂(volume.prod volume) := by
        rw [← he.setIntegral_preimage_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℂ) 0).symm.measurableEmbedding f, hpre]
        simp only [piFinSuccAbove_zero_symm_apply]
      have hvol : volume.real (closedBall z r) = volume.real D * volume.real P' := by
        rw [measureReal_def, ← he.measure_preimage measurableSet_closedBall.nullMeasurableSet,
          hpre, Measure.prod_prod, ENNReal.toReal_mul]
        rfl
      have hcons : ∀ ζ ∈ D, ∀ w' ∈ P', (Fin.cons ζ w' : Fin (d + 1) → ℂ) ∈ closedBall z r := by
        intro ζ hζ w' hw'
        have : (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℂ) 0).symm (ζ, w') ∈ closedBall z r := by
          rw [← mem_preimage, hpre]; exact ⟨hζ, hw'⟩
        rwa [piFinSuccAbove_zero_symm_apply] at this
      have hFc : ContinuousOn (fun p : ℂ × (Fin d → ℂ) ↦ f (Fin.cons p.1 p.2)) (D ×ˢ P') :=
        hf.comp (by fun_prop) fun p hp ↦ hcons p.1 hp.1 p.2 hp.2
      have hFi : IntegrableOn (fun p : ℂ × (Fin d → ℂ) ↦ f (Fin.cons p.1 p.2)) (D ×ˢ P')
          (volume.prod volume) :=
        hFc.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      rw [hint, setIntegral_prod _ hFi, hvol]
      -- the inner integrals, by induction
      have hinner : ∀ ζ ∈ D, volume.real P' * f (Fin.cons ζ z') ≤
          ∫ w' in P', f (Fin.cons ζ w') := by
        intro ζ hζ
        refine volume_real_mul_le_setIntegral_polydisc hr
          (hf.comp (by fun_prop) fun w' hw' ↦ hcons ζ hζ w' hw') fun w' hw' i hi ↦ ?_
        have := hs (Fin.cons ζ w') (hcons ζ hζ w' hw') i.succ (by rw [Fin.cons_succ]; exact hi)
        simpa [Fin.cons_update, z', Fin.tail] using this
      have hcont0 : ContinuousOn (fun ζ ↦ f (Fin.cons ζ z')) D :=
        hf.comp (by fun_prop) fun ζ hζ ↦ hcons ζ hζ z' (mem_closedBall_self hr.le)
      have hI0 : IntegrableOn (fun ζ ↦ f (Fin.cons ζ z')) D :=
        hcont0.integrableOn_compact (isCompact_closedBall _ _)
      have houter : IntegrableOn (fun ζ ↦ ∫ w' in P', f (Fin.cons ζ w')) D := by
        have hFi' := hFi
        rw [IntegrableOn, ← Measure.prod_restrict] at hFi'
        exact hFi'.integral_prod_left
      have h0 := hs z (mem_closedBall_self hr.le) 0 rfl
      have hz : ∀ ζ, Function.update z 0 ζ = Fin.cons ζ z' := fun ζ ↦ by
        rw [← Fin.cons_self_tail z, Fin.update_cons_zero]
      simp_rw [hz] at h0
      have hcz : (Fin.cons (z 0) z' : Fin (d + 1) → ℂ) = z := Fin.cons_self_tail z
      calc volume.real D * volume.real P' * f z
          = volume.real P' * (volume.real D * f z) := by ring
        _ ≤ volume.real P' * ∫ ζ in D, f (Fin.cons ζ z') :=
            mul_le_mul_of_nonneg_left h0 measureReal_nonneg
        _ = ∫ ζ in D, volume.real P' * f (Fin.cons ζ z') := (integral_const_mul _ _).symm
        _ ≤ ∫ ζ in D, ∫ w' in P', f (Fin.cons ζ w') :=
            setIntegral_mono_on (hI0.const_mul _) houter measurableSet_closedBall hinner

/-- `φ : ℂ^d → ℝ` is below its disc means in each variable separately on `U`: at each `w ∈ U`, for
each variable `i` and each closed disc `D̄(wᵢ, r)` whose slice through `w` lies in `U`,
`φ(w) ≤ ⨍_{D̄(wᵢ, r)} φ(w₁, …, ζ, …, w_d) dζ`.  Separately subharmonic functions have it. -/
def SeparatelySubmeanOn (φ : (Fin d → ℂ) → ℝ) (U : Set (Fin d → ℂ)) : Prop :=
  ∀ w ∈ U, ∀ i, ∀ r > 0, (∀ ζ ∈ closedBall (w i) r, Function.update w i ζ ∈ U) →
    φ w ≤ ⨍ ζ in closedBall (w i) r, φ (Function.update w i ζ)

/-- A function continuous on a closed polydisc in `U` and below its disc means in each variable
separately on `U` is below its mean over the polydisc. -/
theorem SeparatelySubmeanOn.le_setAverage_polydisc {φ : (Fin d → ℂ) → ℝ} {U : Set (Fin d → ℂ)}
    (hφ : SeparatelySubmeanOn φ U) (hc : ContinuousOn φ U) {z : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hzU : closedBall z r ⊆ U) : φ z ≤ ⨍ w in closedBall z r, φ w := by
  have hV := measureReal_closedBall_pos volume z hr
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hV]
  refine volume_real_mul_le_setIntegral_polydisc hr (hc.mono hzU) fun w hw i hi ↦ ?_
  have hD := measureReal_closedBall_pos volume (z i) hr
  have := hφ w (hzU hw) i r hr fun ζ hζ ↦ hzU ?_
  · rw [setAverage_eq, smul_eq_mul, hi, le_inv_mul_iff₀ hD] at this
    exact this
  · rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [hi] at hζ; simpa [mem_closedBall_iff_norm, dist_eq_norm] using hζ
    · rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr.le] at hw
      simpa [Function.update_of_ne hj] using hw j

/-- **Hartogs' lemma in `ℂ^d` with a continuous majorant**, for functions continuous and below
their disc means in each variable separately: let `φ_k` be such functions on an open `U ⊆ ℂ^d`,
bounded above by `B` there, with `limsup φ_k ≤ H` pointwise on `U`, `H` continuous.  Then
`φ_k ≤ H + η` eventually, uniformly on each compact `K ⊆ U`. -/
theorem SeparatelySubmeanOn.hartogs {U K : Set (Fin d → ℂ)} {B : ℝ}
    {H : (Fin d → ℂ) → ℝ} {φ : ℕ → (Fin d → ℂ) → ℝ} (hU : IsOpen U)
    (hφ : ∀ k, SeparatelySubmeanOn (φ k) U) (hc : ∀ k, ContinuousOn (φ k) U)
    (hB : ∀ k, ∀ z ∈ U, φ k z ≤ B) (hH : ContinuousOn H U)
    (hlim : ∀ z ∈ U, ∀ η > 0, ∀ᶠ k in atTop, φ k z ≤ H z + η)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ η > 0, ∀ᶠ k in atTop, ∀ z ∈ K, φ k z ≤ H z + η :=
  hartogs_of_submean volume hU hc (fun k _ _ hr hzU ↦ (hφ k).le_setAverage_polydisc (hc k) hr hzU)
    hB hH hlim hK hKU

/-- `φ : ℂ^d → ℝ` is continuous on `U` and subharmonic in each variable separately: every slice
`w ↦ φ(z₁, …, w, …, z_d)` through a point of `U` is subharmonic on the slice of `U`. -/
structure SeparatelySubharmonicOn (φ : (Fin d → ℂ) → ℝ) (U : Set (Fin d → ℂ)) : Prop where
  cont : ContinuousOn φ U
  slice : ∀ z ∈ U, ∀ i, SubharmonicOn (fun w ↦ φ (Function.update z i w))
    {w | Function.update z i w ∈ U}

/-- A separately subharmonic function is below its disc means in each variable separately, by
`SubharmonicOn.submean_disk` on each slice. -/
theorem SeparatelySubharmonicOn.separatelySubmeanOn {φ : (Fin d → ℂ) → ℝ} {U : Set (Fin d → ℂ)}
    (hφ : SeparatelySubharmonicOn φ U) : SeparatelySubmeanOn φ U :=
  fun w hw i _ hr hD ↦ by simpa using ((hφ.slice w hw i).mono hD).submean_disk hr

/-- **Hartogs' lemma in `ℂ^d` with a continuous majorant**, for [BP84, Theorem 2.4]: let `φ_k` be separately subharmonic on an open `U ⊆ ℂ^d`, bounded above by `B`
there, with `limsup φ_k ≤ H` pointwise on `U`, `H` continuous.  Then `φ_k ≤ H + η` eventually,
uniformly on each compact `K ⊆ U`. -/
theorem SeparatelySubharmonicOn.hartogs {U K : Set (Fin d → ℂ)} {B : ℝ}
    {H : (Fin d → ℂ) → ℝ} {φ : ℕ → (Fin d → ℂ) → ℝ} (hU : IsOpen U)
    (hφ : ∀ k, SeparatelySubharmonicOn (φ k) U) (hB : ∀ k, ∀ z ∈ U, φ k z ≤ B)
    (hH : ContinuousOn H U) (hlim : ∀ z ∈ U, ∀ η > 0, ∀ᶠ k in atTop, φ k z ≤ H z + η)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ η > 0, ∀ᶠ k in atTop, ∀ z ∈ K, φ k z ≤ H z + η :=
  SeparatelySubmeanOn.hartogs hU (fun k ↦ (hφ k).separatelySubmeanOn) (fun k ↦ (hφ k).cont) hB hH
    hlim hK hKU

end Polydisc

end ClassicalAnalysis
