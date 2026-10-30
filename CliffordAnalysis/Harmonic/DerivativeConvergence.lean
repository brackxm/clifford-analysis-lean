/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Liouville
public import CliffordAnalysis.Harmonic.HarmonicRegularity

/-!
# Locally uniform convergence of all derivatives

For `n ≥ 2` and a locally uniform limit of harmonic functions on an open set, every directional
derivative converges locally uniformly (`tendstoLocallyUniformlyOn_fderiv_apply`): on a compact `K`
with `cthickening r K` inside the set, the gradient estimate for `Fₖ − f` on the balls `B(y, r)`,
`y ∈ K`, bounds the derivative by `n |v| / r` times the supremum of `|Fₖ − f|` on the thickening.
Derivatives of harmonic functions being harmonic, induction gives every iterated directional
derivative (`iteratedDirDeriv`, `tendstoLocallyUniformlyOn_iteratedDirDeriv`), and for monogenic
functions every iterated derivative of every coordinate
(`tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac`) — [DSS92, II.0.2.2, Theorem 2 (ii)].  For
series, with `D` additive on finite sums (`smoothDirac_finset_sum_apply`), this is
[DSS92, II.0.2.2, Corollary 1] (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`), with the
derivatives termwise (`iteratedDirDeriv_finset_sum_eqOn`,
`tendstoLocallyUniformlyOn_sum_iteratedDirDeriv_smoothDirac`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → EuclideanSpace ℝ (Fin n) → ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- **Derivatives converge locally uniformly**: for a locally uniform limit of harmonic functions on
an open set, each directional derivative converges locally uniformly, `n ≥ 2`.  On a compact
`K ⊆ Ω` with `cthickening r K ⊆ Ω`, the gradient estimate for `Fₖ − f` on `B(y, r)` bounds
`|∂ᵥ(Fₖ − f)(y)|` by `n |v| / r` times the supremum of `|Fₖ − f|` on the thickening. -/
theorem tendstoLocallyUniformlyOn_fderiv_apply (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, HarmonicOnNhd (F k) Ω) (hlim : TendstoLocallyUniformlyOn F f l Ω) (v : 𝔼) :
    TendstoLocallyUniformlyOn (fun k x => fderiv ℝ (F k) x v) (fun x => fderiv ℝ f x v) l Ω := by
  have hf := harmonicOnNhd_of_tendstoLocallyUniformlyOn hn hΩ hF hlim
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro K hKΩ hK
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hlim _ hsub hK.cthickening
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  set c : ℝ := n * ‖v‖ / r + 1
  have hc : 0 < c := by positivity
  filter_upwards [hF, hU (ε / c) (by positivity)] with k hk hkε
  intro y hy
  have hB : closedBall y r ⊆ cthickening r K := closedBall_subset_cthickening hy r
  have hBΩ : closedBall y r ⊆ Ω := hB.trans hsub
  set g : 𝔼 → ℝ := F k - f
  have hg : HarmonicOnNhd g Ω := hk.sub hf
  have hbound : ∀ z ∈ closedBall y r, |g z| ≤ ε / c := fun z hz => by
    have := (hkε z (hB hz)).le
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this
  have hest := abs_fderiv_apply_le_of_harmonicOnNhd hn hr (hg.continuousOn.mono hBΩ)
    (hg.mono (ball_subset_closedBall.trans hBΩ)) hbound v
  have hyΩ : y ∈ Ω := hBΩ (mem_closedBall_self hr.le)
  have hdF : DifferentiableAt ℝ (F k) y := (hk y hyΩ).1.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f y := (hf y hyΩ).1.differentiableAt (by norm_num)
  have hsubd : fderiv ℝ g y v = fderiv ℝ (F k) y v - fderiv ℝ f y v := by
    simp only [g]
    rw [fderiv_sub hdF hdf]
    rfl
  rw [hsubd] at hest
  rw [Real.dist_eq, abs_sub_comm]
  calc |fderiv ℝ (F k) y v - fderiv ℝ f y v| ≤ n * (ε / c) * ‖v‖ / r := hest
    _ = ε * ((n * ‖v‖ / r) / c) := by field_simp
    _ < ε := by
        refine mul_lt_of_lt_one_right hε ?_
        rw [div_lt_one hc]
        simp only [c]
        linarith

end Limits

/-- Iterated directional derivatives `∂_{v₁} ⋯ ∂_{vₖ} u`, the innermost last in the list. -/
def iteratedDirDeriv (vs : List (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  vs.foldr (fun v g => fun x => fderiv ℝ g x v) u

/-- `∂_{v} ∂_{vs} u = ∂_v (∂_{vs} u)`, by definition. -/
theorem iteratedDirDeriv_cons (v : 𝔼) (vs : List 𝔼) (u : 𝔼 → ℝ) :
    iteratedDirDeriv (v :: vs) u = fun x => fderiv ℝ (iteratedDirDeriv vs u) x v := rfl

/-- Iterated directional derivatives of a harmonic function are harmonic, `n ≥ 2`. -/
theorem harmonicOnNhd_iteratedDirDeriv (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hu : HarmonicOnNhd u Ω) (vs : List 𝔼) : HarmonicOnNhd (iteratedDirDeriv vs u) Ω := by
  induction vs with
  | nil => exact hu
  | cons v vs ih => exact harmonicOnNhd_fderiv_apply hn ih v

/-- **Weierstrass' theorem, all derivatives** [DSS92, II.0.2.2, Theorem 2 (ii)], for harmonic
functions, `n ≥ 2`: for a locally uniform limit of harmonic functions on an open set, every iterated
directional derivative converges locally uniformly. -/
theorem tendstoLocallyUniformlyOn_iteratedDirDeriv (hn : 2 ≤ n) {ι : Type*} {l : Filter ι}
    [l.NeBot] {F : ι → 𝔼 → ℝ} {f : 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, HarmonicOnNhd (F k) Ω) (hlim : TendstoLocallyUniformlyOn F f l Ω)
    (vs : List 𝔼) :
    TendstoLocallyUniformlyOn (fun k => iteratedDirDeriv vs (F k)) (iteratedDirDeriv vs f) l Ω := by
  induction vs with
  | nil => exact hlim
  | cons v vs ih =>
    exact tendstoLocallyUniformlyOn_fderiv_apply hn hΩ
      (hF.mono fun _ hk => harmonicOnNhd_iteratedDirDeriv hn hk vs) ih v

/-- **Weierstrass' theorem for monogenic functions, all derivatives** [DSS92, II.0.2.2, Theorem 2
(ii)], `n ≥ 2`: if `C²` functions with `D fₖ = 0` on an open `Ω` converge locally uniformly,
coordinatewise, then so does every iterated directional derivative of every coordinate. -/
theorem tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac (hn : 2 ≤ n) {ι : Type*}
    {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ k in l, CliffordContDiffOn 2 (F k) Ω ∧
      Set.EqOn (smoothDirac (F k)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun k => cliffordCoordinatesL2 (F k))
      (cliffordCoordinatesL2 f) l (euclideanSpaceEquiv n ⁻¹' Ω))
    (s : Finset (Fin n)) (vs : List 𝔼) :
    TendstoLocallyUniformlyOn (fun k => iteratedDirDeriv vs (fun x => cliffordCoordinatesL2 (F k) x s))
      (iteratedDirDeriv vs (fun x => cliffordCoordinatesL2 f x s)) l (euclideanSpaceEquiv n ⁻¹' Ω) :=
  tendstoLocallyUniformlyOn_iteratedDirDeriv hn (hΩ.preimage (euclideanSpaceEquiv n).continuous)
    (hF.mono fun _ hk => (hk.1.harmonicOnNhd hΩ hk.2).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
      s).uniformContinuous.comp_tendstoLocallyUniformlyOn hlim) vs

/-! ## Series of monogenic functions -/

/-- The coordinates of a finite sum are the sum of the coordinates. -/
theorem cliffordCoordinates_finset_sum {ι : Type*} (t : Finset ι)
    (F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordCoordinates (fun x => ∑ k ∈ t, F k x) = ∑ k ∈ t, cliffordCoordinates (F k) := by
  funext x
  simp [cliffordCoordinates_apply, map_sum, Finset.sum_apply]

/-- A finite sum of `C^k` functions on `Ω` is `C^k` on `Ω`. -/
theorem CliffordContDiffOn.finset_sum {ι : Type*} {t : Finset ι} {k : ℕ}
    {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hF : ∀ i ∈ t, CliffordContDiffOn k (F i) Ω) :
    CliffordContDiffOn k (fun x => ∑ i ∈ t, F i x) Ω := by
  unfold CliffordContDiffOn
  refine (ContDiffOn.sum hF).congr fun x _ => ?_
  rw [cliffordCoordinates_finset_sum, Finset.sum_apply]

/-- `D` is additive at a point where both summands are differentiable. -/
theorem smoothDirac_add_apply {u f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => u y + f y) x = smoothDirac u x + smoothDirac f x := by
  simp only [smoothDirac, smoothPartial_add_apply _ hu hf, smul_add, Finset.sum_add_distrib]

open scoped ContDiff in
/-- Negation preserves smoothness on a set. -/
theorem CliffordSmoothOn.neg {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hh : CliffordSmoothOn h Ω) :
    CliffordSmoothOn (fun x => -h x) Ω := by
  rw [cliffordSmoothOn_iff, show cliffordCoordinates (fun x => -h x) = -cliffordCoordinates h by
    funext y; simp [cliffordCoordinates_apply]]
  exact (show ContDiffOn ℝ ∞ _ _ from hh).neg

/-- `D(−h) = −D h` where `h` is differentiable. -/
theorem smoothDirac_neg_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hd : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    smoothDirac (fun y => -h y) x = -smoothDirac h x := by
  have hdn : DifferentiableAt ℝ (cliffordCoordinates fun y => -h y) x := by
    rw [show cliffordCoordinates (fun y => -h y) = -cliffordCoordinates h by
      funext y; simp [cliffordCoordinates_apply]]
    exact hd.neg
  have h0 := smoothDirac_add_apply hd hdn
  simp only [add_neg_cancel] at h0
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h0]
  simp [smoothDirac, smoothPartial_const]

/-- `D` of a finite sum of `C¹` functions on an open set is the sum of the `D`s there. -/
theorem smoothDirac_finset_sum_apply {ι : Type*} (t : Finset ι)
    {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ i ∈ t, CliffordContDiffOn 1 (F i) Ω) {x : EuclideanPoint n}
    (hx : x ∈ Ω) :
    smoothDirac (fun y => ∑ i ∈ t, F i y) x = ∑ i ∈ t, smoothDirac (F i) x := by
  classical
  have hd : ∀ i ∈ t, DifferentiableAt ℝ (cliffordCoordinates (F i)) x := fun i hi =>
    ((hF i hi).differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp [smoothDirac, smoothPartial_const]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hdt : DifferentiableAt ℝ (cliffordCoordinates fun y => ∑ i ∈ t, F i y) x := by
      rw [cliffordCoordinates_finset_sum]
      exact DifferentiableAt.sum fun i hi => hd i (Finset.mem_insert_of_mem hi)
    rw [smoothDirac_add_apply (hd a (Finset.mem_insert_self a t)) hdt,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        (fun i hi => hd i (Finset.mem_insert_of_mem hi))]

/-- **Series of monogenic functions** [DSS92, II.0.2.2, Corollary 1, p. 149], `n ≥ 2`: if the
partial sums of `∑ fₖ`, `fₖ` `C²` with `D fₖ = 0` on an open `Ω`, converge locally uniformly to `f`,
then (i) `f` is `C²` with `D f = 0`, and (ii) every iterated directional derivative of every
coordinate of the partial sums converges locally uniformly to that of `f`. -/
theorem smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum (hn : 2 ≤ n)
    {F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ k, CliffordContDiffOn 2 (F k) Ω ∧ Set.EqOn (smoothDirac (F k)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, F k x))
      (cliffordCoordinatesL2 f) atTop (euclideanSpaceEquiv n ⁻¹' Ω)) :
    (CliffordContDiffOn 2 f Ω ∧ Set.EqOn (smoothDirac f) 0 Ω) ∧
      ∀ (s : Finset (Fin n)) (vs : List 𝔼), TendstoLocallyUniformlyOn
        (fun N => iteratedDirDeriv vs
          (fun x => cliffordCoordinatesL2 (fun y => ∑ k ∈ Finset.range N, F k y) x s))
        (iteratedDirDeriv vs (fun x => cliffordCoordinatesL2 f x s)) atTop
        (euclideanSpaceEquiv n ⁻¹' Ω) := by
  have hS : ∀ᶠ N in atTop, CliffordContDiffOn 2 (fun x => ∑ k ∈ Finset.range N, F k x) Ω ∧
      Set.EqOn (smoothDirac fun x => ∑ k ∈ Finset.range N, F k x) 0 Ω :=
    Eventually.of_forall fun N => ⟨CliffordContDiffOn.finset_sum fun k _ => (hF k).1,
      fun x hx => by
        rw [smoothDirac_finset_sum_apply _ hΩ (fun k _ => (hF k).1.of_le (by norm_num)) hx]
        simp [(hF _).2 hx]⟩
  exact ⟨smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn hn hΩ hS hlim,
    fun s vs => tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac hn hΩ hS hlim s vs⟩

/-- Iterated directional derivatives of a finite sum of harmonic functions are the sums of theirs,
`n ≥ 2`. -/
theorem iteratedDirDeriv_finset_sum_eqOn (hn : 2 ≤ n) {ι : Type*} (t : Finset ι)
    {g : ι → 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hg : ∀ i ∈ t, HarmonicOnNhd (g i) Ω)
    (vs : List 𝔼) :
    Set.EqOn (iteratedDirDeriv vs (fun x => ∑ i ∈ t, g i x))
      (fun x => ∑ i ∈ t, iteratedDirDeriv vs (g i) x) Ω := by
  induction vs with
  | nil => intro x _; rfl
  | cons v vs ih =>
    intro x hx
    simp only [iteratedDirDeriv_cons]
    have hev : iteratedDirDeriv vs (fun x => ∑ i ∈ t, g i x) =ᶠ[𝓝 x]
        fun y => ∑ i ∈ t, iteratedDirDeriv vs (g i) y :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) ih
    have hd : ∀ i ∈ t, DifferentiableAt ℝ (iteratedDirDeriv vs (g i)) x := fun i hi =>
      ((harmonicOnNhd_iteratedDirDeriv hn (hg i hi) vs) x hx).1.differentiableAt (by norm_num)
    rw [hev.fderiv_eq, fderiv_fun_sum hd, sum_apply]

/-- **Series of monogenic functions, the derivatives termwise** [DSS92, II.0.2.2, Corollary 1 (ii)],
`n ≥ 2`: under the hypotheses of `smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`,
`∂_{vs} f_s = ∑ₖ ∂_{vs} (fₖ)_s`, the series converging locally uniformly, for every coordinate `s`
and every list of directions `vs`. -/
theorem tendstoLocallyUniformlyOn_sum_iteratedDirDeriv_smoothDirac (hn : 2 ≤ n)
    {F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ k, CliffordContDiffOn 2 (F k) Ω ∧ Set.EqOn (smoothDirac (F k)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, F k x))
      (cliffordCoordinatesL2 f) atTop (euclideanSpaceEquiv n ⁻¹' Ω))
    (s : Finset (Fin n)) (vs : List 𝔼) :
    TendstoLocallyUniformlyOn
      (fun N x => ∑ k ∈ Finset.range N, iteratedDirDeriv vs (fun y => cliffordCoordinatesL2 (F k) y s) x)
      (iteratedDirDeriv vs (fun x => cliffordCoordinatesL2 f x s)) atTop
      (euclideanSpaceEquiv n ⁻¹' Ω) := by
  have hΩ' : IsOpen (euclideanSpaceEquiv n ⁻¹' Ω) := hΩ.preimage (euclideanSpaceEquiv n).continuous
  have hH : ∀ k, HarmonicOnNhd (fun y => cliffordCoordinatesL2 (F k) y s)
      (euclideanSpaceEquiv n ⁻¹' Ω) := fun k =>
    ((hF k).1.harmonicOnNhd hΩ (hF k).2).comp_CLM
      (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
  refine ((smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ hF hlim).2 s vs).congr
    fun N x hx => ?_
  have hsum : (fun y => cliffordCoordinatesL2 (fun z => ∑ k ∈ Finset.range N, F k z) y s) =
      fun y => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (F k) y s := by
    funext y
    simp only [cliffordCoordinatesL2]
    rw [cliffordCoordinates_finset_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [hsum]
  exact iteratedDirDeriv_finset_sum_eqOn hn _ hΩ' (fun k _ => hH k) vs hx

end CliffordAnalysis
