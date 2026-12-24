/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.HarmonicGeneralizedCK

/-!
# Axially harmonic functions are determined by two functions on the axis

[DG26, Theorem 3.1, p. 9 (uniqueness) and the bijection `HGCK : (A(Ω₁) ⊗ R_m)² → AH(Ω)` after it;
Definition 2.18, p. 8]. An axially harmonic function `∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S`
with smooth real coefficients has the two initial functions `F(x₀, 0) = ∑_S a_S(x₀, 0) e_S` and
`−(1/m) ∂_x F(x₀, 0) = ∑_S b_S(x₀, 0) e_S` (`smoothCKSpatialDirac_sum_smoothAxial_axis`).

* `eqOn_zero_of_smoothAxial_harmonic_axis`, `eqOn_zero_of_sum_smoothAxial_harmonic`: **an axially
  harmonic function with both initial functions zero vanishes** on a connected axially symmetric
  open set meeting the axis, every `m ≥ 1`. Harmonicity is `L_m a = 0` and `L_{m+2} b = 0` on
  `s ≥ 0` (`L_ν = ∂₀² + 2ν∂_s + 4s∂_s²`, `axialRadialLaplacian`); differentiated `k` times in `s` at
  `s = 0`, `∂ₜ²∂_sᵏ a + (2ν + 4k) ∂_s^{k+1} a = 0`, so every `∂_sᵏ a(t, 0)` vanishes, hence every
  `r`-derivative of `a(t, r²)` at `r = 0`; along a ray the function is analytic, harmonic functions
  being analytic, and vanishes, as in `CKSmooth/AxialUniquenessDegree.lean`.
* `exists_harmonicGeneralizedCK_eq_sum_smoothAxial`: the harmonic generalized CK extension is axial
  with smooth coefficients near the axis, from those of `GCK` (`generalizedCKSeries_eq_sum_smoothAxial`).
* `eqOn_harmonicGeneralizedCK_of_axial`: **every axially harmonic function is the harmonic
  generalized CK extension of its two initial functions**, which are real-analytic, near the axis.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Calculus in `(t, s)` -/

section Calculus

variable {U : Set (ℝ × ℝ)}

/-- A function continuous on an open `U` and zero on `U ∩ {s > 0}` is zero on `U ∩ {s ≥ 0}`. -/
private theorem eq_zero_of_pos_of_continuousOn (hU : IsOpen U) {V : ℝ × ℝ → ℝ}
    (hV : ContinuousOn V U) (hVz : ∀ q ∈ U, 0 < q.2 → V q = 0) {q : ℝ × ℝ} (hq : q ∈ U)
    (hs : 0 ≤ q.2) : V q = 0 := by
  rcases hs.lt_or_eq with hs' | hs'
  · exact hVz q hq hs'
  have hcl : q ∈ closure (U ∩ {q : ℝ × ℝ | 0 < q.2}) := by
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hN (hU.mem_nhds hq))
    have hmem : (q.1, q.2 + ε / 2) ∈ Metric.ball q ε := by
      simp [Prod.dist_eq, abs_of_pos hε, half_lt_self hε, hε]
    refine ⟨(q.1, q.2 + ε / 2), (hball hmem).1, (hball hmem).2, ?_⟩
    show 0 < q.2 + ε / 2
    linarith
  have h := ((hV.continuousAt (hU.mem_nhds hq)).continuousWithinAt
    (s := U ∩ {q : ℝ × ℝ | 0 < q.2})).mem_closure_image hcl
  have hsub : V '' (U ∩ {q : ℝ × ℝ | 0 < q.2}) ⊆ {0} := by
    rintro _ ⟨q', hq', rfl⟩
    exact hVz q' hq'.1 hq'.2
  simpa using closure_mono hsub h

/-- If `φ` is smooth on `U` and zero on `U ∩ {s > 0}`, every `∂_sᵏ φ` is zero on `U ∩ {s ≥ 0}`. -/
private theorem axialRadialDeriv_iterate_eq_zero_of_pos (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hz : ∀ q ∈ U, 0 < q.2 → φ q = 0) (k : ℕ) {q : ℝ × ℝ} (hq : q ∈ U)
    (hs : 0 ≤ q.2) : axialRadialDeriv^[k] φ q = 0 := by
  have hU' : IsOpen (U ∩ {q : ℝ × ℝ | 0 < q.2}) := hU.inter (isOpen_lt continuous_const
    continuous_snd)
  have hzero : ∀ k, axialRadialDeriv^[k] (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, axialRadialDeriv_zero]
  refine eq_zero_of_pos_of_continuousOn hU
    (contDiffOn_axialRadialDeriv_iterate_of_isOpen hφ hU k).continuousOn
    (fun q' hq' hs' => ?_) hq hs
  have h := axialRadialDeriv_iterate_eqOn hU' (f := φ) (g := fun _ => 0)
    (fun q'' hq'' => hz q'' hq''.1 hq''.2) k ⟨hq', hs'⟩
  rw [h, hzero]

/-- **The `s`-derivatives of a solution of `L_ν a = 0` on the axis**: if `a` is smooth on `U`,
`L_ν a = 0` on `U ∩ {s > 0}`, `ν > 0` and `a(t, 0) = 0` on the axis points of `U`, then every
`∂_sᵏ a(t, 0)` vanishes. -/
private theorem axialRadialDeriv_iterate_axis_of_laplacian (hU : IsOpen U) {a : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) {ν : ℝ} (hν : 0 < ν)
    (hL : ∀ q ∈ U, 0 < q.2 → axialRadialLaplacian ν a q = 0)
    (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → a (t, 0) = 0) (k : ℕ) :
    ∀ t, (t, (0 : ℝ)) ∈ U → axialRadialDeriv^[k] a (t, 0) = 0 := by
  have hTa := contDiffOn_axialTimeDeriv_of_isOpen ha hU
  have hRa := contDiffOn_axialRadialDeriv_of_isOpen ha hU
  have hTTa := contDiffOn_axialTimeDeriv_of_isOpen hTa hU
  have hRRa := contDiffOn_axialRadialDeriv_of_isOpen hRa hU
  have hφ : ContDiffOn ℝ ∞ (axialRadialLaplacian ν a) U :=
    contDiffOn_axialRadialLaplacian_of_isOpen ha hU ν
  -- the `s`-derivatives of `L_ν a` vanish on the axis
  have hLk : ∀ k, ∀ t, (t, (0 : ℝ)) ∈ U → axialRadialDeriv^[k] (axialRadialLaplacian ν a) (t, 0) = 0 :=
    fun k t ht => axialRadialDeriv_iterate_eq_zero_of_pos hU hφ hL k ht le_rfl
  -- the second time derivative of something zero on the axis is zero on the axis
  have hTT : ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g U → (∀ t, (t, (0 : ℝ)) ∈ U → g (t, 0) = 0) →
      ∀ t, (t, (0 : ℝ)) ∈ U → axialTimeDeriv (axialTimeDeriv g) (t, 0) = 0 := by
    intro g hg hg0 t ht
    exact axialTimeDeriv_eq_zero_of_axis hU (contDiffOn_axialTimeDeriv_of_isOpen hg hU)
      (fun t' ht' => axialTimeDeriv_eq_zero_of_axis hU hg hg0 ht') ht
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro t ht
    have hRk := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU k
    have hRk1 := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU (k + 1)
    -- `∂_sᵏ (∂ₜ²a) = ∂ₜ² ∂_sᵏ a` near the axis point
    have hcl1 : EqOn (axialRadialDeriv^[k] (axialTimeDeriv (axialTimeDeriv a)))
        (axialTimeDeriv (axialRadialDeriv^[k] (axialTimeDeriv a))) U :=
      fun q hq => (axialTimeDeriv_axialRadialDeriv_iterate hU hTa k hq).symm
    have hcl2 : EqOn (axialTimeDeriv (axialRadialDeriv^[k] (axialTimeDeriv a)))
        (axialTimeDeriv (axialTimeDeriv (axialRadialDeriv^[k] a))) U := by
      refine axialTimeDeriv_eqOn hU fun q hq => ?_
      exact (axialTimeDeriv_axialRadialDeriv_iterate hU ha k hq).symm
    have hTTk := hTT _ hRk ih t ht
    have hsplit : EqOn (axialRadialLaplacian ν a)
        (fun q => (axialTimeDeriv (axialTimeDeriv a) q + 2 * ν * axialRadialDeriv a q) +
          q.2 * (4 * axialRadialDeriv (axialRadialDeriv a) q)) U := fun q _ => by
      simp only [axialRadialLaplacian]; ring
    have hS1 : ContDiffOn ℝ ∞ (fun q => axialTimeDeriv (axialTimeDeriv a) q +
        2 * ν * axialRadialDeriv a q) U := hTTa.add (contDiffOn_const.mul hRa)
    have hS2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.2 * (4 * axialRadialDeriv (axialRadialDeriv a) q))
        U := contDiffOn_snd.mul (contDiffOn_const.mul hRRa)
    have hk := hLk k t ht
    rw [axialRadialDeriv_iterate_eqOn hU hsplit k ht,
      axialRadialDeriv_iterate_add hU hS1 hS2 k ht] at hk
    dsimp only at hk
    rw [axialRadialDeriv_iterate_add hU hTTa (contDiffOn_const.mul hRa) k ht] at hk
    dsimp only at hk
    rw [axialRadialDeriv_iterate_const_mul hU hRa _ k ht, hcl1 ht, hcl2 ht, hTTk] at hk
    dsimp only at hk
    have hRR : axialRadialDeriv^[k] (axialRadialDeriv a) = axialRadialDeriv^[k + 1] a := by
      rw [Function.iterate_succ_apply]
    rcases k with _ | k
    · simp only [Function.iterate_zero, id, zero_mul, add_zero, zero_add] at hk
      have : 2 * ν * axialRadialDeriv a (t, 0) = 0 := hk
      simpa [hν.ne'] using this
    · rw [axialRadialDeriv_iterate_snd_mul hU (contDiffOn_const.mul hRRa) k ht] at hk
      dsimp only at hk
      rw [axialRadialDeriv_iterate_const_mul hU hRRa _ k ht, hRR] at hk
      dsimp only at hk
      have hRR' : axialRadialDeriv^[k] (axialRadialDeriv (axialRadialDeriv a)) =
          axialRadialDeriv^[k + 1 + 1] a := by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      rw [hRR'] at hk
      have hpos : (0 : ℝ) < 2 * ν + 4 * (k + 1) := by positivity
      have : (2 * ν + 4 * (k + 1)) * axialRadialDeriv^[k + 1 + 1] a (t, 0) = 0 := by
        linear_combination hk
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'

/-- **Flat in `s` gives flat in `r`**: if every `∂_sⁱ g(t, 0)` vanishes, so does every
`∂_rʲ [g(t, r²)]` at `r = 0`. -/
private theorem axialRadialDeriv_iterate_comp_sq_axis (hU : IsOpen U) {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ U) (j : ℕ) :
    ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g U → (∀ i, axialRadialDeriv^[i] g (t, 0) = 0) →
      axialRadialDeriv^[j] (fun q => g (q.1, q.2 ^ 2)) (t, 0) = 0 := by
  set W : Set (ℝ × ℝ) := {q | (q.1, q.2 ^ 2) ∈ U}
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ) := by fun_prop
  have hW : IsOpen W := hU.preimage hm.continuous
  have htW : (t, (0 : ℝ)) ∈ W := by simpa [W] using ht
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g hg h0
    rcases j with _ | j
    · simpa using h0 0
    have hgW : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g (q.1, q.2 ^ 2)) W :=
      hg.comp hm.contDiffOn fun q hq => hq
    have hRg := contDiffOn_axialRadialDeriv_of_isOpen hg hU
    have hRgW : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => 2 * axialRadialDeriv g (q.1, q.2 ^ 2)) W :=
      contDiffOn_const.mul (hRg.comp hm.contDiffOn fun q hq => hq)
    have hstep : EqOn (axialRadialDeriv fun q => g (q.1, q.2 ^ 2))
        (fun q => q.2 * (2 * axialRadialDeriv g (q.1, q.2 ^ 2))) W := fun q hq => by
      rw [axialRadialDeriv_comp_sq ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt
        (by simp))]
      ring
    rw [Function.iterate_succ_apply, axialRadialDeriv_iterate_eqOn hW hstep j htW]
    rcases j with _ | i
    · simp
    · rw [axialRadialDeriv_iterate_snd_mul hW hRgW i htW]
      dsimp only
      rw [axialRadialDeriv_iterate_const_mul hW (f := fun q => axialRadialDeriv g (q.1, q.2 ^ 2))
        (hRg.comp hm.contDiffOn fun q hq => hq) 2 i htW]
      dsimp only
      rw [ih i (by omega) (axialRadialDeriv g) hRg fun i' => by
        rw [← Function.iterate_succ_apply]; exact h0 (i' + 1)]
      simp

end Calculus

/-! ## Harmonicity of an axial function -/

/-- `Δ_{n+1}` of an axial function with coefficients smooth on `U`, on `axialDomain n U`. -/
theorem smoothCKLaplacian_smoothAxial_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    EqOn (smoothCKLaplacian (smoothAxial n a b))
      (smoothAxial n (axialRadialLaplacian n a) (axialRadialLaplacian (n + 2) b))
      (axialDomain n U) := by
  have h := smoothCKLaplacian_smoothAxialMul_eqOn (n := n) hU ha hb smoothMonogenic_one
    smoothEuler_one
  rw [smoothAxialMul_one, smoothAxialMul_one] at h
  intro p hp
  rw [h hp]
  congr 2 <;> simp

/-- A point of `axialDomain n U` with `|x|² = s > 0` for given `(t, s) ∈ U`, and its reflection. -/
private theorem exists_axialPoint (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ U)
    (hs : 0 < q.2) :
    ∃ x : EuclideanPoint n, euclideanNormSq x = q.2 ∧
      ((q.1, x) : ℝ × EuclideanPoint n) ∈ axialDomain n U ∧
        ((q.1, -x) : ℝ × EuclideanPoint n) ∈ axialDomain n U := by
  set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
  set x : EuclideanPoint n := Real.sqrt q.2 • e
  have hxsq : euclideanNormSq x = q.2 := by
    simp only [euclideanNormSq, x, e, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp [Real.sq_sqrt hs.le]
  have hxsq' : euclideanNormSq (-x) = q.2 := by rw [← hxsq]; simp [euclideanNormSq]
  exact ⟨x, hxsq, by rw [mem_axialDomain]; simpa [hxsq] using hq,
    by rw [mem_axialDomain]; simpa [hxsq'] using hq⟩

/-- **Harmonicity of `∑_S (a_S + x b_S) e_S` is `L_n a_S = 0` and `L_{n+2} b_S = 0` on `s ≥ 0`**,
for coefficients smooth on the open `U`, `n ≥ 1`. -/
theorem axialRadialLaplacian_eq_zero_of_smoothCKHarmonicOnNhd_sum (hn : 1 ≤ n) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {q : ℝ × ℝ} (hq : q ∈ U) (hs : 0 ≤ q.2) (S : Finset (Fin n)) :
    axialRadialLaplacian n (a S) q = 0 ∧ axialRadialLaplacian (n + 2) (b S) q = 0 := by
  have hDom : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  have hval : ∀ p ∈ axialDomain n U,
      (∑ S, axialRadialLaplacian n (a S) (p.1, euclideanNormSq p.2) • euclideanCliffordBasis n S) +
        ιₙ p.2 * (∑ S, axialRadialLaplacian (n + 2) (b S) (p.1, euclideanNormSq p.2) •
          euclideanCliffordBasis n S) = 0 := by
    intro p hp
    have h := (hF p hp).2
    rw [smoothCKLaplacian_sum_mul_const Finset.univ _ hDom
      (fun S _ => contDiffOn_ckCoordinates_smoothAxial (ha S) (hb S)) hp] at h
    simp only [smoothCKLaplacian_smoothAxial_eqOn hU (ha _) (hb _) hp] at h
    rw [← h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [smoothAxial, add_mul, smul_mul_assoc, one_mul, mul_smul_comm]
  have hpos : ∀ q ∈ U, 0 < q.2 → ∀ S,
      axialRadialLaplacian n (a S) q = 0 ∧ axialRadialLaplacian (n + 2) (b S) q = 0 := by
    intro q hq hs S
    obtain ⟨x, hxsq, hp, hp'⟩ := exists_axialPoint hn hq hs
    have h1 := hval _ hp
    have h2 := hval _ hp'
    simp only [hxsq, show euclideanNormSq (-x) = q.2 by rw [← hxsq]; simp [euclideanNormSq],
      map_neg, neg_mul] at h1 h2
    set α := ∑ S, axialRadialLaplacian n (a S) q • euclideanCliffordBasis n S
    set β := ∑ S, axialRadialLaplacian (n + 2) (b S) q • euclideanCliffordBasis n S
    have hα : α = 0 := by
      have h3 : α + α = 0 := by
        calc α + α = (α + ιₙ x * β) + (α + -(ιₙ x * β)) := by abel
          _ = 0 := by rw [h1, h2, add_zero]
      have : (2 : ℝ) • α = 0 := by rw [two_smul]; exact h3
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have hxβ : ιₙ x * β = 0 := by rw [hα, zero_add] at h1; exact h1
    have hβ : β = 0 := by
      have : ιₙ x * (ιₙ x * β) = 0 := by rw [hxβ, mul_zero]
      rw [← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul, hxsq] at this
      exact (smul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hs.ne')
    have hcα := congrFun (euclideanCliffordCoordinateEquiv_sum_smul_basis
      (fun S => axialRadialLaplacian n (a S) q)) S
    have hcβ := congrFun (euclideanCliffordCoordinateEquiv_sum_smul_basis
      (fun S => axialRadialLaplacian (n + 2) (b S) q)) S
    rw [show (∑ S, axialRadialLaplacian n (a S) q • euclideanCliffordBasis n S) = α from rfl,
      hα, map_zero] at hcα
    rw [show (∑ S, axialRadialLaplacian (n + 2) (b S) q • euclideanCliffordBasis n S) = β from rfl,
      hβ, map_zero] at hcβ
    exact ⟨hcα.symm, hcβ.symm⟩
  exact ⟨eq_zero_of_pos_of_continuousOn hU
      (contDiffOn_axialRadialLaplacian_of_isOpen (ha S) hU _).continuousOn
      (fun q hq hs => (hpos q hq hs S).1) hq hs,
    eq_zero_of_pos_of_continuousOn hU
      (contDiffOn_axialRadialLaplacian_of_isOpen (hb S) hU _).continuousOn
      (fun q hq hs => (hpos q hq hs S).2) hq hs⟩

/-- **A pair solving the radial equations on `s ≥ 0` is harmonic** on `axialDomain n U`. -/
theorem smoothCKHarmonicOnNhd_smoothAxial_of_axialRadialLaplacian {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hL : ∀ q ∈ U, 0 ≤ q.2 → axialRadialLaplacian n a q = 0 ∧
      axialRadialLaplacian (n + 2) b q = 0) :
    SmoothCKHarmonicOnNhd (smoothAxial n a b) (axialDomain n U) := by
  intro p hp
  refine ⟨(contDiffOn_ckCoordinates_smoothAxial ha hb).contDiffAt
    ((isOpen_axialDomain hU).mem_nhds hp), ?_⟩
  have hq : (p.1, euclideanNormSq p.2) ∈ U := hp
  obtain ⟨h1, h2⟩ := hL _ hq (by simp [euclideanNormSq]; positivity)
  rw [smoothCKLaplacian_smoothAxial_eqOn hU ha hb hp, smoothAxial, h1, h2, zero_smul, zero_smul,
    add_zero]

/-! ## Uniqueness -/

/-- **An axially harmonic function with both initial functions zero vanishes**
[DG26, Theorem 3.1, p. 9, uniqueness], `n ≥ 1`: if `a(x₀, |x|²) + x b(x₀, |x|²)`, `a`, `b` smooth on
an open `U`, is harmonic on the connected `axialDomain n U`, which meets the axis, and
`a(x₀, 0) = b(x₀, 0) = 0` there, then it is `0`. -/
theorem eqOn_zero_of_smoothAxial_harmonic_axis (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hF : SmoothCKHarmonicOnNhd (smoothAxial n a b) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → a (t, 0) = 0 ∧ b (t, 0) = 0) :
    EqOn (smoothAxial n a b) 0 (axialDomain n U) := by
  -- the radial equations
  have hF' : SmoothCKHarmonicOnNhd
      (fun p => ∑ S : Finset (Fin n), smoothAxial n (if S = ∅ then a else fun _ => 0)
        (if S = ∅ then b else fun _ => 0) p * euclideanCliffordBasis n S) (axialDomain n U) := by
    refine hF.congr (isOpen_axialDomain hU) fun p _ => ?_
    rw [Finset.sum_eq_single ∅ (fun S _ hS => by simp [hS, smoothAxial])
      (by simp)]
    simp [euclideanCliffordBasis_empty]
  have hL : ∀ q ∈ U, 0 ≤ q.2 → axialRadialLaplacian n a q = 0 ∧
      axialRadialLaplacian (n + 2) b q = 0 := fun q hq hs => by
    simpa using axialRadialLaplacian_eq_zero_of_smoothCKHarmonicOnNhd_sum hn hU
      (a := fun S => if S = ∅ then a else fun _ => 0) (b := fun S => if S = ∅ then b else fun _ => 0)
      (fun S => by split_ifs <;> simp [ha, contDiffOn_const])
      (fun S => by split_ifs <;> simp [hb, contDiffOn_const]) hF' hq hs ∅
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  -- every `s`-derivative vanishes on the axis
  have hda : ∀ k t, (t, (0 : ℝ)) ∈ U → axialRadialDeriv^[k] a (t, 0) = 0 := fun k =>
    axialRadialDeriv_iterate_axis_of_laplacian hU ha hnpos
      (fun q hq hs => (hL q hq hs.le).1) (fun t ht => (h0 t ht).1) k
  have hdb : ∀ k t, (t, (0 : ℝ)) ∈ U → axialRadialDeriv^[k] b (t, 0) = 0 := fun k =>
    axialRadialDeriv_iterate_axis_of_laplacian hU hb (by positivity)
      (fun q hq hs => (hL q hq hs.le).2) (fun t ht => (h0 t ht).2) k
  -- the coefficients in `(t, r)`, `r² = s`
  set W : Set (ℝ × ℝ) := {q | (q.1, q.2 ^ 2) ∈ U} with hWdef
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ) := by fun_prop
  have hW : IsOpen W := hU.preimage hm.continuous
  set α : ℝ × ℝ → ℝ := fun q => a (q.1, q.2 ^ 2) with hαdef
  set γ : ℝ × ℝ → ℝ := fun q => b (q.1, q.2 ^ 2) with hγdef
  have hαs : ContDiffOn ℝ ∞ α W := ha.comp hm.contDiffOn fun q hq => hq
  have hγs : ContDiffOn ℝ ∞ γ W := hb.comp hm.contDiffOn fun q hq => hq
  have hW0 : ∀ t, (t, (0 : ℝ)) ∈ W ↔ (t, (0 : ℝ)) ∈ U := fun t => by simp [hWdef]
  have hvan : ∀ j, ∀ t, (t, (0 : ℝ)) ∈ W →
      axialRadialDeriv^[j] α (t, 0) = 0 ∧ axialRadialDeriv^[j] γ (t, 0) = 0 := fun j t ht =>
    ⟨axialRadialDeriv_iterate_comp_sq_axis hU ((hW0 t).1 ht) j a ha fun i => hda i t ((hW0 t).1 ht),
      axialRadialDeriv_iterate_comp_sq_axis hU ((hW0 t).1 ht) j b hb fun i =>
        hdb i t ((hW0 t).1 ht)⟩
  -- `F` is analytic
  have hΩo : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  have hAn : AnalyticOnNhd ℝ (ckCoordinates (smoothAxial n a b) ∘ ckSpaceEquiv n)
      (ckSpaceEquiv n ⁻¹' axialDomain n U) := hF.analyticOnNhd hn hΩo
  -- a box about `(t₀, 0)`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ ht₀
  set δ := min (ε / 2) 1 with hδdef
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  have hbox : ∀ t r : ℝ, |t - t₀| < δ → |r| < δ → (t, r ^ 2) ∈ U := fun t r ht hr => by
    refine hball ?_
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδ2 : δ ≤ ε / 2 := min_le_left _ _
    have hr2 : r ^ 2 < ε := by
      have : r ^ 2 < δ ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hr (abs_nonneg r) (by norm_num)
      nlinarith
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (sq_nonneg r)]
    exact max_lt (by linarith) hr2
  -- a unit vector `e`
  set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
  have he1 : euclideanNormSq e = 1 := by
    simp only [euclideanNormSq, e]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hesq : ∀ r : ℝ, euclideanNormSq (r • e) = r ^ 2 := fun r => by
    have : euclideanNormSq (r • e) = r ^ 2 * euclideanNormSq e := by
      simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [this, he1, mul_one]
  have hee : ιₙ e * ιₙ e = -1 := by
    rw [ι_mul_ι_self, he1]
    simp
  have he0 : ιₙ e ≠ 0 := fun h => by
    have := congrArg (fun v => ιₙ e * v) h
    simp [hee] at this
  have hFre : ∀ t r : ℝ, smoothAxial n a b (t, r • e) =
      α (t, r) • (1 : EuclideanCliffordAlgebra n) + (r * γ (t, r)) • ιₙ e := fun t r => by
    simp only [smoothAxial, hesq, map_smul, smul_smul, hαdef, hγdef]
    congr 1
    ring_nf
  -- along the ray `r e`, `F` vanishes
  have hray : ∀ t : ℝ, |t - t₀| < δ → ∀ r ∈ Ioo (-δ) δ, smoothAxial n a b (t, r • e) = 0 := by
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
    have hfγ := axialRadialDeriv_iterate_snd_pow_mul_axis hW hγs htW
      (fun j => (hvan j t htW).2) 1
    have hcoord : ∀ S : Finset (Fin n), EqOn (fun r => euclideanCliffordCoordinateEquiv n
        (smoothAxial n a b (t, r • e)) S) 0 (Ioo (-δ) δ) := by
      intro S
      set L : EuclideanCliffordCoordinates n →L[ℝ] ℝ := ContinuousLinearMap.proj S
      set c := euclideanCliffordCoordinateEquiv n (1 : EuclideanCliffordAlgebra n) S
      set d := euclideanCliffordCoordinateEquiv n (ιₙ e) S
      set g : ℝ × ℝ → ℝ := fun q => c * α q + d * (q.2 ^ 1 * γ q)
      have hg : ContDiffOn ℝ ∞ g W := (contDiffOn_const.mul hαs).add (contDiffOn_const.mul hfγ.1)
      have hfun : (fun r => L (euclideanCliffordCoordinateEquiv n
          (smoothAxial n a b (t, r • e)))) = fun r => g (t, r) := funext fun r => by
        simp only [L, ContinuousLinearMap.proj_apply, hFre, map_add, map_smul, smul_eq_mul, g, c, d,
          pow_one]
        ring
      have h := eqOn_zero_of_iteratedDeriv_eq_zero hδ (hfun ▸ hanal L) fun j => by
        rw [iteratedDeriv_slice hW hg j htW, axialRadialDeriv_iterate_add hW
          (contDiffOn_const.mul hαs) (contDiffOn_const.mul hfγ.1) j htW]
        dsimp only
        rw [axialRadialDeriv_iterate_const_mul hW hαs _ j htW,
          axialRadialDeriv_iterate_const_mul hW hfγ.1 _ j htW]
        dsimp only
        rw [(hvan j t htW).1, hfγ.2 j]
        ring
      intro r hr
      have h' := congrFun hfun r
      simp only [L, ContinuousLinearMap.proj_apply] at h'
      show _ = (0 : ℝ)
      dsimp only
      rw [h']
      exact h hr
    intro r hr
    apply (euclideanCliffordCoordinateEquiv n).injective
    funext S
    simpa using hcoord S hr
  -- hence `α` and `γ` vanish near the axis point
  have hαγ : ∀ t : ℝ, |t - t₀| < δ → ∀ r ∈ Ioo (-δ) δ, α (t, r) = 0 ∧ γ (t, r) = 0 := by
    intro t ht r hr
    have htW : (t, (0 : ℝ)) ∈ W := by simpa [hWdef] using hbox t 0 ht (by simpa using hδ)
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨(hvan 0 t htW).1, (hvan 0 t htW).2⟩
    have hneg : -r ∈ Ioo (-δ) δ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h1 := hray t ht r hr
    have h2 := hray t ht (-r) hneg
    rw [hFre] at h1 h2
    have hα' : α (t, -r) = α (t, r) := by simp [hαdef]
    have hγ' : γ (t, -r) = γ (t, r) := by simp [hγdef]
    rw [hα', hγ'] at h2
    set u := α (t, r) • (1 : EuclideanCliffordAlgebra n)
    set v := (r * γ (t, r)) • ιₙ e
    have hsub : u - v = 0 := by
      rw [← h2]; simp only [u, v]; module
    have hu : u = 0 := by
      have : (2 : ℝ) • u = 0 := by
        rw [show (2 : ℝ) • u = (u + v) + (u - v) by module, h1, hsub, add_zero]
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have hv : v = 0 := by rw [← sub_eq_zero.1 hsub]; exact hu
    refine ⟨?_, ?_⟩
    · exact (smul_eq_zero.1 hu).resolve_right one_ne_zero
    · have := (smul_eq_zero.1 hv).resolve_right he0
      exact (mul_eq_zero.1 this).resolve_left hr0
  -- `F = 0` near `(t₀, 0)`
  have hloc : smoothAxial n a b =ᶠ[𝓝 ((t₀, 0) : ℝ × EuclideanPoint n)] fun _ => 0 := by
    have hN : IsOpen {p : ℝ × EuclideanPoint n | |p.1 - t₀| < δ ∧ euclideanNormSq p.2 < δ ^ 2} :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
        (isOpen_lt ((show Continuous fun x : EuclideanPoint n => euclideanNormSq x from
          continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).comp continuous_snd)
          continuous_const)
    refine Filter.eventually_of_mem (hN.mem_nhds ⟨by simpa using hδ, by
      simpa [euclideanNormSq] using pow_pos hδ 2⟩) fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := hp
    set r := Real.sqrt (euclideanNormSq p.2)
    have hr2 : r ^ 2 = euclideanNormSq p.2 := Real.sq_sqrt (euclideanNormSq_nonneg _)
    have hr : r ∈ Ioo (-δ) δ := by
      refine ⟨by linarith [Real.sqrt_nonneg (euclideanNormSq p.2)], ?_⟩
      rw [Real.sqrt_lt' hδ]; exact hp2
    obtain ⟨hα0, hγ0⟩ := hαγ p.1 hp1 r hr
    have ha0 : a (p.1, euclideanNormSq p.2) = 0 := by simpa [hαdef, hr2] using hα0
    have hb0 : b (p.1, euclideanNormSq p.2) = 0 := by simpa [hγdef, hr2] using hγ0
    simp [smoothAxial, ha0, hb0]
  -- the identity theorem
  have hpre : IsPreconnected (ckSpaceEquiv n ⁻¹' axialDomain n U) := by
    have := hUc.image (ckSpaceEquiv n).symm (ckSpaceEquiv n).symm.continuous.continuousOn
    rwa [ContinuousLinearEquiv.image_symm_eq_preimage] at this
  have ht₀' : ((t₀, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n U := by
    rw [mem_axialDomain]; simpa [euclideanNormSq] using ht₀
  have hz := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre
    (z₀ := (ckSpaceEquiv n).symm (t₀, 0)) (by simpa using ht₀') (by
      have := ((ckSpaceEquiv n).continuous.continuousAt
        (x := (ckSpaceEquiv n).symm (t₀, 0))).eventually
        (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hloc)
      filter_upwards [this] with y hy
      show 𝔈 (smoothAxial n a b (ckSpaceEquiv n y)) = 0
      rw [hy, map_zero])
  intro p hp
  have h := hz (x := (ckSpaceEquiv n).symm p) (by simpa using hp)
  apply (euclideanCliffordCoordinateEquiv n).injective
  simpa [ckCoordinates] using h

/-! ## Clifford-valued coefficients -/

/-- **An axially harmonic function with Clifford-valued coefficients and both initial functions
zero vanishes** [DG26, Theorem 3.1, p. 9, uniqueness; Definition 2.18, p. 8], `n ≥ 1`: for
`F = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S`, `a_S`, `b_S` smooth on an open `U`, harmonic on the
connected `axialDomain n U` meeting the axis, with `a_S(x₀, 0) = b_S(x₀, 0) = 0` there. -/
theorem eqOn_zero_of_sum_smoothAxial_harmonic (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a b : Finset (Fin n) → ℝ × ℝ → ℝ}
    (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U) (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U)
    (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → ∀ S, a S (t, 0) = 0 ∧ b S (t, 0) = 0) :
    EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) 0
      (axialDomain n U) := by
  intro p hp
  simp only [Pi.zero_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  have hS := smoothCKHarmonicOnNhd_smoothAxial_of_axialRadialLaplacian hU (ha S) (hb S)
    fun q hq hs => axialRadialLaplacian_eq_zero_of_smoothCKHarmonicOnNhd_sum hn hU ha hb hF hq hs S
  rw [eqOn_zero_of_smoothAxial_harmonic_axis hn hU hUc (ha S) (hb S) hS ht₀
    (fun t ht => h0 t ht S) hp, Pi.zero_apply, zero_mul]

/-- Left multiplication by `eⱼ` commutes with right multiplication by a constant, in coordinates. -/
private theorem cliffordCoordinateMulι_coordMulRight (j : Fin n) (c : EuclideanCliffordAlgebra n)
    (w : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMulι j (coordMulRight c w) = coordMulRight c (cliffordCoordinateMulι j w) := by
  simp [cliffordCoordinateMulι, coordMulRight_apply, mul_assoc]

/-- **The second initial function of an axial function**: `∂_x F(x₀, 0) = −n ∑_S b_S(x₀, 0) e_S`
for `F = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` with coefficients smooth near `(x₀, 0)`. -/
theorem smoothCKSpatialDirac_sum_smoothAxial_axis {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U) {t : ℝ} (ht : (t, (0 : ℝ)) ∈ U) :
    smoothCKSpatialDirac (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
        (t, 0) = -((n : ℝ) • ∑ S, b S (t, 0) • euclideanCliffordBasis n S) := by
  have hp : ((t, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n U := by
    rw [mem_axialDomain]; simpa [euclideanNormSq] using ht
  have hDom : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  set Φ : Finset (Fin n) → ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n :=
    fun S => ckCoordinates (smoothAxial n (a S) (b S))
  have hdΦ : ∀ S, DifferentiableAt ℝ (Φ S) (t, 0) := fun S =>
    ((contDiffOn_ckCoordinates_smoothAxial (ha S) (hb S)).contDiffAt
      (hDom.mem_nhds hp)).differentiableAt (by simp)
  have hsum : HasFDerivAt (ckCoordinates
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S))
      (∑ S, (coordMulRight (euclideanCliffordBasis n S)).comp (fderiv ℝ (Φ S) (t, 0))) (t, 0) := by
    have h := HasFDerivAt.sum (u := Finset.univ) fun S _ =>
      ((coordMulRight (euclideanCliffordBasis n S)).hasFDerivAt).comp (t, 0) (hdΦ S).hasFDerivAt
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp [ckCoordinates, Φ, coordMulRight_apply, map_sum]
  -- each pair
  have hS : ∀ S, 𝔈 (smoothCKSpatialDirac (smoothAxial n (a S) (b S)) (t, 0)) =
      -((n : ℝ) * b S (t, 0)) • 𝔈 1 := by
    intro S
    obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn (ha S) hU ht
    obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn (hb S) hU ht
    have hev := smoothAxial_eventuallyEq (n := n) (p := ((t, 0) : ℝ × EuclideanPoint n))
      (by simpa [euclideanNormSq] using haa') (by simpa [euclideanNormSq] using hbb')
    rw [smoothCKSpatialDirac_congr_of_eventuallyEq hev,
      smoothCKSpatialDirac_smoothAxial (ha'.differentiable (by simp))
        (hb'.differentiable (by simp))]
    simp [smoothAxial, euclideanNormSq, ← hbb'.eq_of_nhds]
  apply (𝔈).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hsum.differentiableAt, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, map_sum, cliffordCoordinateMulι_coordMulRight]
  rw [Finset.sum_comm]
  simp only [← map_sum]
  have hS' : ∀ S, ∑ j, cliffordCoordinateMulι j (fderiv ℝ (Φ S) (t, 0)
      ((0 : ℝ), standardBasisVector j)) = -((n : ℝ) * b S (t, 0)) • 𝔈 1 := fun S => by
    rw [← euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac (hdΦ S), hS S]
  simp only [hS', map_neg, map_smul, map_sum, coordMulRight_apply, LinearEquiv.symm_apply_apply,
    one_mul, ← Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [neg_smul]

/-! ## The harmonic extension is axial -/

/-- **The harmonic generalized CK extension is axial with smooth coefficients near the axis**
[DG26, Theorem 3.1, p. 9: `HGCK` takes values in `AH(Ω)`], `n ≥ 1`. -/
theorem exists_harmonicGeneralizedCK_eq_sum_smoothAxial (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ ε > 0, ∃ a b : Finset (Fin n) → ℝ × ℝ → ℝ,
      (∀ S, ContDiffOn ℝ ∞ (a S) (Metric.ball (t₀, 0) ε)) ∧
      (∀ S, ContDiffOn ℝ ∞ (b S) (Metric.ball (t₀, 0) ε)) ∧
      EqOn (harmonicGeneralizedCK n A₀ A₁)
        (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
        (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨R, hR, c, d, hc, hd, -, -, hEq⟩ :=
    exists_harmonicGeneralizedCK_eq_generalizedCKSeries hn h₀ h₁
  set ε := generalizedCKRadius R
  refine ⟨ε, generalizedCKRadius_pos hR, fun S => generalizedCKCoordA t₀ c S,
    fun S q => (n : ℝ) * generalizedCKCoordB t₀ d S q,
    fun S => (contDiffOn_generalizedCKCoordA_generalizedCKCoordB hn t₀ hR hc S).1,
    fun S => contDiffOn_const.mul (contDiffOn_generalizedCKCoordA_generalizedCKCoordB hn t₀ hR hd
      S).2, fun p hp => ?_⟩
  have hp' : ((p.1, -p.2) : ℝ × EuclideanPoint n) ∈ axialDomain n (Metric.ball (t₀, 0) ε) := by
    simpa [mem_axialDomain, euclideanNormSq] using hp
  rw [hEq p (abs_add_euclideanNorm_lt_of_mem hR le_rfl hp),
    generalizedCKSeries_eq_sum_smoothAxial hn t₀ hR hc hp,
    generalizedCKSeries_eq_sum_smoothAxial hn t₀ hR hc hp',
    generalizedCKSeries_eq_sum_smoothAxial hn t₀ hR hd hp,
    generalizedCKSeries_eq_sum_smoothAxial hn t₀ hR hd hp', ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hsq : euclideanNormSq (-p.2) = euclideanNormSq p.2 := by simp [euclideanNormSq]
  simp only [smoothAxial, hsq, map_neg, add_mul, smul_mul_assoc, neg_mul, one_mul,
    smul_neg, smul_add, smul_sub]
  module

/-! ## Every axially harmonic function is a harmonic generalized CK extension -/

/-- `axialDomain n` of a ball about an axis point is connected. -/
theorem isPreconnected_axialDomain_ball (t₀ ε : ℝ) :
    IsPreconnected (axialDomain n (Metric.ball ((t₀, 0) : ℝ × ℝ) ε)) := by
  have h1 : Convex ℝ ((LinearMap.fst ℝ ℝ (EuclideanPoint n)) ⁻¹' Metric.ball t₀ ε) :=
    (convex_ball _ _).linear_preimage _
  have h2 : Convex ℝ (((euclideanSpaceEquiv n).symm.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.snd ℝ ℝ (EuclideanPoint n)) ⁻¹' Metric.ball 0 (Real.sqrt ε)) :=
    (convex_ball _ _).linear_preimage _
  have hconv : Convex ℝ (axialDomain n (Metric.ball ((t₀, 0) : ℝ × ℝ) ε)) := by
    convert h1.inter h2 using 1
    ext p
    have hs0 : 0 ≤ euclideanNormSq p.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [mem_axialDomain, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero,
      mem_inter_iff, mem_preimage, LinearMap.fst_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.snd_apply, max_lt_iff]
    rw [dist_zero_right]
    erw [norm_euclideanSpaceEquiv_symm p.2]
    rw [euclideanNorm, Real.sqrt_lt_sqrt_iff hs0, abs_of_nonneg hs0]
  exact hconv.isPreconnected

/-- `F(t, 0) = ∑_S a_S(t, 0) e_S` for an axial function. -/
theorem sum_smoothAxial_axis (a b : Finset (Fin n) → ℝ × ℝ → ℝ) (t : ℝ) :
    ∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S =
      ∑ S, a S (t, 0) • euclideanCliffordBasis n S := by
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [smoothAxial, euclideanNormSq]

/-- **Every axially harmonic function is the harmonic generalized CK extension of its two initial
functions** [DG26, Theorem 3.1, p. 9: `HGCK : (A(Ω₁) ⊗ R_m)² → AH(Ω)` is onto, with inverse
`F ↦ (F(x₀, 0), −(1/m) ∂_x F(x₀, 0))`], `n ≥ 1`: for
`F = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S`, `a_S`, `b_S` smooth on an open `U ∋ (t₀, 0)` and
`F` harmonic on `axialDomain n U`, the initial functions `A₀(t) = F(t, 0)` and
`A₁(t) = ∑_S b_S(t, 0) e_S = −(1/m) ∂_x F(t, 0)` are real-analytic at `t₀`, and
`F = HGCK[A₀, A₁]` near `(t₀, 0)`. -/
theorem eqOn_harmonicGeneralizedCK_of_axial (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) :
    AnalyticAt ℝ (fun t => 𝔈 (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S))
        t₀ ∧
      AnalyticAt ℝ (fun t => 𝔈 (∑ S, b S (t, 0) • euclideanCliffordBasis n S)) t₀ ∧
      ∃ ε > 0, EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
        (harmonicGeneralizedCK n
          (fun t => 𝔈 (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S))
          (fun t => 𝔈 (∑ S, b S (t, 0) • euclideanCliffordBasis n S)))
        (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  set F := fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S
  set A₀ : ℝ → EuclideanCliffordCoordinates n := fun t => 𝔈 (F (t, 0))
  set A₁ : ℝ → EuclideanCliffordCoordinates n :=
    fun t => 𝔈 (∑ S, b S (t, 0) • euclideanCliffordBasis n S)
  have hΩ : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  have hΦ : AnalyticOnNhd ℝ (ckCoordinates F) (axialDomain n U) :=
    hF.analyticOnNhd_ckCoordinates hn1 hΩ
  set ι₀ : ℝ → ℝ × EuclideanPoint n := fun t => (t, 0)
  have hι₀ : ∀ t, AnalyticAt ℝ ι₀ t := fun t => AnalyticAt.prod analyticAt_id analyticAt_const
  have hmemU : ∀ t, (t, (0 : ℝ)) ∈ U → ι₀ t ∈ axialDomain n U := fun t ht => by
    rw [mem_axialDomain]; simpa [ι₀, euclideanNormSq] using ht
  have hUt : {t : ℝ | (t, (0 : ℝ)) ∈ U} ∈ 𝓝 t₀ :=
    (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds ht₀
  -- the initial functions are analytic
  have hA₀ : ∀ t, (t, (0 : ℝ)) ∈ U → AnalyticAt ℝ A₀ t := fun t ht =>
    (hΦ _ (hmemU t ht)).comp (hι₀ t)
  have hA₁ : ∀ t, (t, (0 : ℝ)) ∈ U → AnalyticAt ℝ A₁ t := by
    intro t ht
    have hD := (hΦ.fderiv _ (hmemU t ht)).comp (hι₀ t)
    have hsum : AnalyticAt ℝ (fun t => -(1 / (n : ℝ)) • ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (ckCoordinates F) (ι₀ t) ((0 : ℝ), standardBasisVector j))) t := by
      have hj : ∀ j ∈ (Finset.univ : Finset (Fin n)), AnalyticAt ℝ (fun t =>
          cliffordCoordinateMulι j
            (fderiv ℝ (ckCoordinates F) (ι₀ t) ((0 : ℝ), standardBasisVector j))) t :=
        fun j _ => (cliffordCoordinateMulι j).analyticAt _ |>.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
            ((0 : ℝ), standardBasisVector j)).analyticAt _ |>.comp hD)
      exact (Finset.analyticAt_fun_sum _ hj).const_smul (c := -(1 / (n : ℝ)))
    have hUt' : {t : ℝ | (t, (0 : ℝ)) ∈ U} ∈ 𝓝 t :=
      (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds ht
    refine hsum.congr (Filter.eventually_of_mem hUt' fun t' ht' => ?_)
    have hd : DifferentiableAt ℝ (ckCoordinates F) (ι₀ t') :=
      (hΦ _ (hmemU t' ht')).differentiableAt
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [A₁]
    rw [← euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hd]
    simp only [ι₀, F]
    rw [smoothCKSpatialDirac_sum_smoothAxial_axis hU ha hb ht', map_neg, map_smul, smul_neg,
      smul_smul, show -(1 / (n : ℝ)) * (n : ℝ) = -1 by field_simp]
    simp
  refine ⟨hA₀ t₀ ht₀, hA₁ t₀ ht₀, ?_⟩
  -- the harmonic extension near `(t₀, 0)`
  obtain ⟨ε₁, hε₁, a', b', ha', hb', hax⟩ :=
    exists_harmonicGeneralizedCK_eq_sum_smoothAxial hn (hA₀ t₀ ht₀) (hA₁ t₀ ht₀)
  obtain ⟨R, hR, hH⟩ :=
    exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK_diamond hn (hA₀ t₀ ht₀) (hA₁ t₀ ht₀)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hU _ ht₀
  set ε := min (min ε₁ ε₂) (generalizedCKRadius R)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (generalizedCKRadius_pos hR)
  set V : Set (ℝ × ℝ) := Metric.ball (t₀, 0) ε
  have hV : IsOpen V := Metric.isOpen_ball
  have hVU : V ⊆ U := (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans
    hball
  have hV1 : V ⊆ Metric.ball (t₀, 0) ε₁ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hDV : IsOpen (axialDomain n V) := isOpen_axialDomain hV
  have hHV : SmoothCKHarmonicOnNhd (harmonicGeneralizedCK n A₀ A₁) (axialDomain n V) :=
    fun p hp => hH p (abs_add_euclideanNorm_lt_of_mem hR (min_le_right _ _) hp)
  have hFV : SmoothCKHarmonicOnNhd F (axialDomain n V) := hF.mono fun p hp => hVU hp
  set a'' : Finset (Fin n) → ℝ × ℝ → ℝ := fun S q => a S q - a' S q
  set b'' : Finset (Fin n) → ℝ × ℝ → ℝ := fun S q => b S q - b' S q
  have hD : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a'' S) (b'' S) p * euclideanCliffordBasis n S)
      (axialDomain n V) := by
    refine (hFV.sub hn1 hDV hHV).congr hDV fun p hp => ?_
    rw [hax (show p ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) from hV1 hp), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← sub_mul, smoothAxial_sub_apply]
  have ha'' : ∀ S, ContDiffOn ℝ ∞ (a'' S) V := fun S =>
    ((ha S).mono hVU).sub ((ha' S).mono hV1)
  have hb'' : ∀ S, ContDiffOn ℝ ∞ (b'' S) V := fun S =>
    ((hb S).mono hVU).sub ((hb' S).mono hV1)
  have ht₀V : (t₀, (0 : ℝ)) ∈ V := Metric.mem_ball_self hε
  -- the initial functions of the difference vanish
  have h0 : ∀ t, (t, (0 : ℝ)) ∈ V → ∀ S, a'' S (t, 0) = 0 ∧ b'' S (t, 0) = 0 := by
    intro t ht
    have htU : (t, (0 : ℝ)) ∈ U := hVU ht
    have htp : ((t, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) := by
      rw [mem_axialDomain]; simpa [euclideanNormSq] using hV1 ht
    -- first function
    have e1 : ∑ S, a S (t, 0) • euclideanCliffordBasis n S =
        ∑ S, a' S (t, 0) • euclideanCliffordBasis n S := by
      have h3 := hax htp
      simp only at h3
      rw [← sum_smoothAxial_axis a b, ← sum_smoothAxial_axis a' b', ← h3]
      apply (𝔈).injective
      rw [harmonicGeneralizedCK_axis]
    -- second function
    have hpV : ((t, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n V := by
      rw [mem_axialDomain]; simpa [euclideanNormSq] using ht
    have hev : harmonicGeneralizedCK n A₀ A₁ =ᶠ[𝓝 ((t, 0) : ℝ × EuclideanPoint n)]
        fun p => ∑ S, smoothAxial n (a' S) (b' S) p * euclideanCliffordBasis n S :=
      Filter.eventually_of_mem (hDV.mem_nhds hpV) fun p hp => hax (hV1 hp)
    have e2 := smoothCKSpatialDirac_harmonicGeneralizedCK_axis hn (hA₀ t htU) (hA₁ t htU)
    rw [smoothCKSpatialDirac_congr_of_eventuallyEq hev,
      smoothCKSpatialDirac_sum_smoothAxial_axis Metric.isOpen_ball ha' hb' (hV1 ht)] at e2
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e2' : ∑ S, b' S (t, 0) • euclideanCliffordBasis n S =
        ∑ S, b S (t, 0) • euclideanCliffordBasis n S := by
      apply (𝔈).injective
      rw [map_neg, map_smul] at e2
      exact smul_right_injective _ hn' (neg_injective e2)
    intro S
    have c1 := congrFun (congrArg (𝔈) e1) S
    have c2 := congrFun (congrArg (𝔈) e2') S
    rw [euclideanCliffordCoordinateEquiv_sum_smul_basis,
      euclideanCliffordCoordinateEquiv_sum_smul_basis] at c1 c2
    exact ⟨sub_eq_zero.2 c1, sub_eq_zero.2 c2.symm⟩
  have hz := eqOn_zero_of_sum_smoothAxial_harmonic hn1 hV (isPreconnected_axialDomain_ball t₀ ε)
    ha'' hb'' hD ht₀V h0
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h := hz hp
  simp only [Pi.zero_apply] at h
  rw [hax (hV1 hp)]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← sub_mul, smoothAxial_sub_apply]

end CliffordAnalysis
