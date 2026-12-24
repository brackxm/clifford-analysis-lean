/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.SurfaceMeasure
public import ClassicalAnalysis.Sphere.Polar
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The surface measure of a smooth domain in graph charts

Plan item 7, stage 1 (the area formula on a face): for a
`SmoothDomain (n + 1)` with surface measure `σ`
(`ClassicalAnalysis/SmoothDomain/SurfaceMeasure.lean`, the Riesz measure of the slab functionals
`g ↦ ∫ g ‖∇ρ‖ q'(ρ/ε)/ε`), the boundary `{ρ = 0}` is, near each of its points and in each slot `k`
with `∂ₖρ ≠ 0`, the graph `x_k = h(x')` of a continuous function, and there
`dσ = |∇ρ| / |∂ₖρ| dx'`.

* `coordIns k t x'`, `coordDrop k y` — the point with `t` in the slot `k` and the coordinates `x'`
  off it, and the coordinates off the slot;
* `SmoothDomain.GraphChart k` — **a graph chart**: a box `|x' − x₀| ≤ a`, `|t − t₀| ≤ b` on which
  `∂ₖρ` has one sign and modulus `≥ c > 0`, and the zeros of `ρ` in the box are the graph of a
  continuous `h`; `SmoothDomain.exists_graphChart` — **charts exist** at every boundary point in
  every slot `k` with `∂ₖρ ≠ 0` (no implicit function theorem: the zero on each vertical segment is
  found by the intermediate value theorem and is unique by the slope bound, and `h` is continuous by
  the same bound);
* `GraphChart.integral_surfaceMeasure_eq` — **`∫ g dσ = ∫ g(x', h(x')) |∇ρ| / |∂ₖρ| dx'`** for `g`
  continuous with compact support in the open box: by Fubini the slab integral is an integral over
  `x'` of integrals along vertical segments, on which the slab kernel `∂ₖρ q'(ρ/ε)/ε` has one sign,
  mass `±1` and support shrinking to the zero `h(x')`, and dominated convergence concludes;
* `GraphChart.surfaceMeasure_image_graph` — **`σ(graph S) = ∫_S |∇ρ| / |∂ₖρ| dx'`** for every Borel
  `S` in the half box: `σ` and the image of `|∇ρ| / |∂ₖρ| dx'` agree after multiplication by a
  continuous cutoff equal to `1` on the graph of the half box (two finite measures with the same
  integrals of bounded continuous functions are equal).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology MeasureTheory InnerProductSpace

namespace ClassicalAnalysis

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ## The slab kernel along a crossing curve -/

/-- **The slab kernel along a crossing curve is an approximate identity**: if `r` crosses `0` at
`t₀` with `|r'| ≥ c > 0` of one sign on `[t₁, t₂]` and `q` is a slab profile on `[−1, 0]`, the
weight `W = r' q'(r/ε)/ε` has constant sign, total mass `q(r t₂/ε) − q(r t₁/ε)` and lives in
`|t − t₀| ≤ ε/c`, so `∫ H W` is `H(t₀)` times that mass up to the oscillation of `H` there. -/
private theorem abs_intervalIntegral_mul_slabKernel_sub_le {q : ℝ → ℝ} (hq : IsSlabProfile q (-1) 0)
    {r r' H : ℝ → ℝ} {t₁ t₂ t₀ ε c η δ : ℝ} (ht : t₁ ≤ t₂)
    (hr : ∀ t ∈ Icc t₁ t₂, HasDerivAt r (r' t) t) (hr' : ContinuousOn r' (Icc t₁ t₂))
    (hc : 0 < c) (hsign : (∀ t ∈ Icc t₁ t₂, c ≤ r' t) ∨ (∀ t ∈ Icc t₁ t₂, r' t ≤ -c))
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hr0 : r t₀ = 0) (hH : ContinuousOn H (Icc t₁ t₂))
    (hδ : ∀ t ∈ Icc t₁ t₂, |t - t₀| ≤ δ → |H t - H t₀| ≤ η) (hε : 0 < ε) (hεδ : ε ≤ c * δ) :
    |(∫ t in t₁..t₂, H t * (r' t * (deriv q (r t / ε) / ε))) -
        H t₀ * (q (r t₂ / ε) - q (r t₁ / ε))| ≤ η * |q (r t₂ / ε) - q (r t₁ / ε)| := by
  set W : ℝ → ℝ := fun t => r' t * (deriv q (r t / ε) / ε) with hW
  have hrc : ContinuousOn r (Icc t₁ t₂) := fun t htI => (hr t htI).continuousAt.continuousWithinAt
  have hdq : Continuous (deriv q) := hq.continuous_deriv
  have hWc : ContinuousOn W (Icc t₁ t₂) :=
    hr'.mul ((hdq.comp_continuousOn (hrc.div_const ε)).div_const ε)
  have huI : uIcc t₁ t₂ = Icc t₁ t₂ := uIcc_of_le ht
  -- the total mass
  have hmass : ∫ t in t₁..t₂, W t = q (r t₂ / ε) - q (r t₁ / ε) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => q (r t / ε))
      (fun t htI => ?_) ?_
    · rw [huI] at htI
      have h1 := ((hr t htI).div_const ε)
      have h2 : HasDerivAt (fun t => q (r t / ε)) (deriv q (r t / ε) * (r' t / ε)) t :=
        (hq.differentiable (r t / ε)).hasDerivAt.comp t h1
      refine h2.congr_deriv ?_
      show deriv q (r t / ε) * (r' t / ε) = r' t * (deriv q (r t / ε) / ε)
      ring
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact hWc.integrableOn_compact isCompact_Icc
  -- the support of the weight
  have hsupp : ∀ t ∈ Icc t₁ t₂, W t ≠ 0 → |t - t₀| ≤ δ := by
    intro t htI hWt
    have hq0 : deriv q (r t / ε) ≠ 0 := fun h0 => hWt (by simp [hW, h0])
    have hmem : r t / ε ∈ Icc (-1 : ℝ) 0 := by
      by_contra hn; exact hq0 (hq.deriv_eq_zero _ hn)
    have hrt : |r t| ≤ ε := by
      rw [abs_le]
      have h1 := hmem.1; have h2 := hmem.2
      rw [le_div_iff₀ hε] at h1; rw [div_le_iff₀ hε] at h2
      constructor <;> linarith
    -- `|r t − r t₀| ≥ c |t − t₀|`
    have hlow : c * |t - t₀| ≤ |r t - r t₀| := by
      have hconv : Convex ℝ (Icc t₁ t₂) := convex_Icc t₁ t₂
      have hdiff : DifferentiableOn ℝ r (interior (Icc t₁ t₂)) := fun s hs =>
        (hr s (interior_subset hs)).differentiableAt.differentiableWithinAt
      have hderiv : ∀ s ∈ interior (Icc t₁ t₂), deriv r s = r' s := fun s hs =>
        (hr s (interior_subset hs)).deriv
      rcases hsign with hpos | hneg
      · have key := hconv.mul_sub_le_image_sub_of_le_deriv hrc hdiff
          (fun s hs => by rw [hderiv s hs]; exact hpos s (interior_subset hs))
        rcases le_total t₀ t with h | h
        · have := key t₀ ht₀ t htI h
          rw [abs_of_nonneg (sub_nonneg.2 h)]
          exact this.trans (le_abs_self _)
        · have := key t htI t₀ ht₀ h
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
          exact this.trans (le_abs_self _)
      · have hn : ContinuousOn (fun s => -r s) (Icc t₁ t₂) := hrc.neg
        have key := hconv.mul_sub_le_image_sub_of_le_deriv (C := c) hn (hdiff.neg)
          (fun s hs => by
            have hd : deriv (fun s => -r s) s = -r' s := (hr s (interior_subset hs)).neg.deriv
            rw [hd]
            linarith [hneg s (interior_subset hs)])
        rcases le_total t₀ t with h | h
        · have := key t₀ ht₀ t htI h
          rw [abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
          refine this.trans (le_of_eq_of_le ?_ (le_abs_self _))
          ring
        · have := key t htI t₀ ht₀ h
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
          refine this.trans (le_of_eq_of_le ?_ (le_abs_self _))
          ring
    rw [hr0, sub_zero] at hlow
    have : c * |t - t₀| ≤ c * δ := hlow.trans (hrt.trans hεδ)
    exact le_of_mul_le_mul_left this hc
  -- the weight has one sign
  have hW0 : (∀ t ∈ Icc t₁ t₂, 0 ≤ W t) ∨ (∀ t ∈ Icc t₁ t₂, W t ≤ 0) := by
    have hk : ∀ t, 0 ≤ deriv q (r t / ε) / ε := fun t => div_nonneg (hq.deriv_nonneg _) hε.le
    rcases hsign with hpos | hneg
    · exact Or.inl fun t htI => mul_nonneg (hc.le.trans (hpos t htI)) (hk t)
    · exact Or.inr fun t htI => mul_nonpos_of_nonpos_of_nonneg
        ((hneg t htI).trans (by linarith)) (hk t)
  have hHW : IntegrableOn (fun t => H t * W t) (Icc t₁ t₂) :=
    (hH.mul hWc).integrableOn_compact isCompact_Icc
  have hWi : IntegrableOn W (Icc t₁ t₂) := hWc.integrableOn_compact isCompact_Icc
  have hdiffI : IntegrableOn (fun t => (H t - H t₀) * W t) (Icc t₁ t₂) :=
    ((hH.sub continuousOn_const).mul hWc).integrableOn_compact isCompact_Icc
  rw [← hmass, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul,
    ← integral_sub hHW (hWi.const_mul _)]
  have hpt : ∀ t ∈ Icc t₁ t₂, |H t * W t - H t₀ * W t| ≤ η * |W t| := fun t htI => by
    rw [← sub_mul, abs_mul]
    by_cases hWt : W t = 0
    · simp [hWt]
    · exact mul_le_mul_of_nonneg_right (hδ t htI (hsupp t htI hWt)) (abs_nonneg _)
  calc |∫ t in Icc t₁ t₂, (H t * W t - H t₀ * W t)|
      ≤ ∫ t in Icc t₁ t₂, |H t * W t - H t₀ * W t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Icc t₁ t₂, η * |W t| :=
        setIntegral_mono_on (hHW.sub (hWi.const_mul _)).abs (hWi.abs.const_mul _)
          measurableSet_Icc hpt
    _ = η * |∫ t in Icc t₁ t₂, W t| := by
        rw [integral_const_mul]
        congr 1
        rcases hW0 with h | h
        · rw [setIntegral_congr_fun measurableSet_Icc fun t htI => abs_of_nonneg (h t htI),
            abs_of_nonneg (setIntegral_nonneg measurableSet_Icc h)]
        · rw [setIntegral_congr_fun measurableSet_Icc fun t htI => abs_of_nonpos (h t htI),
            integral_neg, abs_of_nonpos (setIntegral_nonpos measurableSet_Icc h)]


/-! ## Coordinates around a slot -/

/-- The point of `ℝ^{n+1}` with the coordinate `t` in the slot `k` and the others `x'`. -/
def coordIns (k : Fin (n + 1)) (t : ℝ) (x' : Fin n → ℝ) : E :=
  (euclideanSpaceEquiv (n + 1)).symm (Fin.insertNth k t x')

/-- The coordinates of `y` off the slot `k`. -/
def coordDrop (k : Fin (n + 1)) (y : E) : Fin n → ℝ := fun l => y (k.succAbove l)

private theorem coordIns_apply_self (k : Fin (n + 1)) (t : ℝ) (x' : Fin n → ℝ) :
    coordIns k t x' k = t := by
  simp [coordIns, ← euclideanSpaceEquiv_apply_coord]

private theorem coordDrop_coordIns (k : Fin (n + 1)) (t : ℝ) (x' : Fin n → ℝ) :
    coordDrop k (coordIns k t x') = x' := by
  funext l
  simp [coordDrop, coordIns, ← euclideanSpaceEquiv_apply_coord]

theorem coordIns_coordDrop (k : Fin (n + 1)) (y : E) : coordIns k (y k) (coordDrop k y) = y := by
  apply (euclideanSpaceEquiv (n + 1)).injective
  simp only [coordIns, ContinuousLinearEquiv.apply_symm_apply]
  funext i
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · simp
  · simp [coordDrop]

private theorem continuous_coordIns (k : Fin (n + 1)) :
    Continuous fun z : ℝ × (Fin n → ℝ) => coordIns k z.1 z.2 := by
  unfold coordIns
  exact (euclideanSpaceEquiv (n + 1)).symm.continuous.comp
    (Continuous.finInsertNth (A := fun _ : Fin (n + 1) => ℝ) k continuous_fst continuous_snd)

theorem continuous_coordDrop (k : Fin (n + 1)) : Continuous (coordDrop (n := n) k) :=
  continuous_pi fun _ => PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) _

private theorem measurableEmbedding_coordIns (k : Fin (n + 1)) :
    MeasurableEmbedding fun z : ℝ × (Fin n → ℝ) => coordIns k z.1 z.2 :=
  (euclideanSpaceEquiv (n + 1)).symm.toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm.measurableEmbedding

private theorem measurePreserving_coordIns (k : Fin (n + 1)) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => coordIns k z.1 z.2) volume volume :=
  measurePreserving_euclideanSpaceEquiv_symm.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm

private theorem hasDerivAt_coordIns (k : Fin (n + 1)) (t : ℝ) (x' : Fin n → ℝ) :
    HasDerivAt (fun t => coordIns k t x')
      ((euclideanSpaceEquiv (n + 1)).symm (Pi.single k 1)) t := by
  have h : HasDerivAt (fun t => Fin.insertNth (α := fun _ => ℝ) k t x') (Pi.single k 1) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    refine Fin.succAboveCases k ?_ (fun l => ?_) i
    · simp only [Fin.insertNth_apply_same, Pi.single_eq_same]
      exact hasDerivAt_id' t
    · simpa [Fin.succAbove_ne] using hasDerivAt_const t (x' l)
  exact (euclideanSpaceEquiv (n + 1)).symm.hasFDerivAt.comp_hasDerivAt t h

private theorem continuous_apply_gradient (D : SmoothDomain (n + 1)) (k : Fin (n + 1)) :
    Continuous fun y : E => gradient D.ρ y k :=
  (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) k).comp D.continuous_gradient

/-- The derivative of `ρ` along the slot `k` is the `k`-th coordinate of `∇ρ`. -/
private theorem hasDerivAt_ρ_coordIns (D : SmoothDomain (n + 1)) (k : Fin (n + 1)) (t : ℝ)
    (x' : Fin n → ℝ) :
    HasDerivAt (fun t => D.ρ (coordIns k t x')) (gradient D.ρ (coordIns k t x') k) t := by
  have hρ := (D.differentiable (coordIns k t x')).hasFDerivAt
  refine (hρ.comp_hasDerivAt t (hasDerivAt_coordIns k t x')).congr_deriv ?_
  have hs : (euclideanSpaceEquiv (n + 1)).symm (Pi.single k 1) = EuclideanSpace.single k 1 :=
    (euclideanSpaceEquiv (n + 1)).symm_apply_eq.2 (euclideanSpaceEquiv_single k 1).symm
  have hg : ∀ v, fderiv ℝ D.ρ (coordIns k t x') v = ⟪gradient D.ρ (coordIns k t x'), v⟫_ℝ :=
    fun v => by rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hs, hg, EuclideanSpace.inner_single_right]
  simp

namespace SmoothDomain

variable (D : SmoothDomain (n + 1))

/-- **A graph chart of `∂Ω` in the slot `k`**: on the box `|x' − x₀| ≤ a`, `|t − t₀| ≤ b` the
slot-`k` derivative of `ρ` has one sign and modulus at least `c > 0`, and `{ρ = 0}` meets the box
in the graph `t = h(x')` of a continuous `h` with `|h(x') − t₀| < b`. -/
structure GraphChart (k : Fin (n + 1)) where
  /-- The centre of the chart off the slot `k`. -/
  x₀ : Fin n → ℝ
  /-- The centre of the chart in the slot `k`. -/
  t₀ : ℝ
  /-- The half-width off the slot `k`. -/
  a : ℝ
  /-- The half-height in the slot `k`. -/
  b : ℝ
  /-- The lower bound of `|∂ₖρ|`. -/
  c : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  /-- The graph function. -/
  h : (Fin n → ℝ) → ℝ
  continuous_h : Continuous h
  slope : (∀ x' ∈ closedBall x₀ a, ∀ t ∈ Icc (t₀ - b) (t₀ + b),
      c ≤ gradient D.ρ (coordIns k t x') k) ∨
    (∀ x' ∈ closedBall x₀ a, ∀ t ∈ Icc (t₀ - b) (t₀ + b), gradient D.ρ (coordIns k t x') k ≤ -c)
  h_mem : ∀ x' ∈ closedBall x₀ a, h x' ∈ Ioo (t₀ - b) (t₀ + b)
  ρ_graph : ∀ x' ∈ closedBall x₀ a, D.ρ (coordIns k (h x') x') = 0
  eq_h : ∀ x' ∈ closedBall x₀ a, ∀ t ∈ Icc (t₀ - b) (t₀ + b), D.ρ (coordIns k t x') = 0 →
    t = h x'

variable {D}

/-- A lower bound of the slope gives the monotonicity estimate along the slot. -/
theorem mul_sub_le_of_slope {k : Fin (n + 1)} {σ c t₁ t₂ : ℝ} {x' : Fin n → ℝ}
    (hσ : ∀ t ∈ Icc t₁ t₂, c ≤ σ * gradient D.ρ (coordIns k t x') k) :
    ∀ t ∈ Icc t₁ t₂, ∀ t' ∈ Icc t₁ t₂, t ≤ t' →
      c * (t' - t) ≤ σ * D.ρ (coordIns k t' x') - σ * D.ρ (coordIns k t x') := by
  have hd : ∀ t, HasDerivAt (fun t => σ * D.ρ (coordIns k t x'))
      (σ * gradient D.ρ (coordIns k t x') k) t := fun t =>
    (hasDerivAt_ρ_coordIns D k t x').const_mul σ
  exact (convex_Icc t₁ t₂).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hσ t (interior_subset ht))

/-- **Graph charts exist** at every point of `∂Ω`, in every slot `k` where `∂ₖρ ≠ 0`. -/
theorem exists_graphChart {p : E} (hp : D.ρ p = 0) {k : Fin (n + 1)}
    (hk : gradient D.ρ p k ≠ 0) :
    ∃ C : D.GraphChart k, C.x₀ = coordDrop k p ∧ C.t₀ = p k := by
  set x₀ := coordDrop k p
  set t₀ := p k
  set d := gradient D.ρ p k
  have hp' : coordIns k t₀ x₀ = p := coordIns_coordDrop k p
  set G : ℝ × (Fin n → ℝ) → ℝ := fun z => gradient D.ρ (coordIns k z.1 z.2) k with hG
  have hGc : Continuous G := (continuous_apply_gradient D k).comp (continuous_coordIns k)
  have hGz : G (t₀, x₀) = d := by simp only [hG, hp', d]
  have hd2 : 0 < |d| / 2 := by have := abs_pos.2 hk; linarith
  obtain ⟨R, hR, hRG⟩ := Metric.continuous_iff.1 hGc (t₀, x₀) (|d| / 2) hd2
  obtain ⟨b, hbR⟩ : ∃ b : ℝ, b = R / 2 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = |d| / 2 := ⟨_, rfl⟩
  rw [← hcd] at hRG hd2
  have hb : 0 < b := by rw [hbR]; linarith
  have hbox : ∀ x', dist x' x₀ ≤ b → ∀ t ∈ Icc (t₀ - b) (t₀ + b), |G (t, x') - d| < c := by
    intro x' hx' t ht
    have h1 : dist (t, x') (t₀, x₀) < R := by
      rw [Prod.dist_eq, max_lt_iff]
      have : |t - t₀| ≤ b := abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨?_, by linarith⟩
      show dist t t₀ < R
      rw [Real.dist_eq]; linarith
    have := hRG _ h1
    rwa [hGz, Real.dist_eq] at this
  -- one sign `σ` with `σ ∂ₖρ ≥ c` on the box
  obtain ⟨σ, hσ, hσG⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x', dist x' x₀ ≤ b → ∀ t ∈ Icc (t₀ - b) (t₀ + b), c ≤ σ * G (t, x') := by
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · refine ⟨-1, Or.inr rfl, fun x' hx' t ht => ?_⟩
      have := (abs_lt.1 (hbox x' hx' t ht)).2
      have hd' : |d| = -d := abs_of_neg hneg
      rw [hcd, hd'] at this ⊢
      linarith
    · refine ⟨1, Or.inl rfl, fun x' hx' t ht => ?_⟩
      have := (abs_lt.1 (hbox x' hx' t ht)).1
      have hd' : |d| = d := abs_of_pos hpos
      rw [hcd, hd'] at this ⊢
      linarith
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : 0 < c := hd2
  set F : (Fin n → ℝ) → ℝ → ℝ := fun x' t => σ * D.ρ (coordIns k t x') with hF
  have hmono : ∀ x', dist x' x₀ ≤ b → ∀ t ∈ Icc (t₀ - b) (t₀ + b),
      ∀ t' ∈ Icc (t₀ - b) (t₀ + b), t ≤ t' → c * (t' - t) ≤ F x' t' - F x' t := fun x' hx' =>
    mul_sub_le_of_slope fun t ht => hσG x' hx' t ht
  have hF0 : F x₀ t₀ = 0 := by simp [hF, hp', hp]
  have ht₀I : t₀ ∈ Icc (t₀ - b) (t₀ + b) := ⟨by linarith, by linarith⟩
  have hlo : t₀ - b ∈ Icc (t₀ - b) (t₀ + b) := ⟨le_rfl, by linarith⟩
  have hhi : t₀ + b ∈ Icc (t₀ - b) (t₀ + b) := ⟨by linarith, le_rfl⟩
  have hx₀ : dist x₀ x₀ ≤ b := by rw [dist_self]; exact hb.le
  have hFhi : c * b ≤ F x₀ (t₀ + b) := by
    have := hmono x₀ hx₀ t₀ ht₀I (t₀ + b) hhi (by linarith); rw [hF0] at this; linarith
  have hFlo : F x₀ (t₀ - b) ≤ -(c * b) := by
    have := hmono x₀ hx₀ (t₀ - b) hlo t₀ ht₀I (by linarith); rw [hF0] at this; linarith
  -- continuity in `x'` at the two ends
  have hFc : ∀ t, Continuous fun x' => F x' t := fun t =>
    continuous_const.mul (D.continuous.comp ((continuous_coordIns k).comp
      (continuous_const.prodMk continuous_id)))
  have hcb : 0 < c * b / 2 := by have := mul_pos hc hb; linarith
  obtain ⟨a₁, ha₁, h₁⟩ := Metric.continuous_iff.1 (hFc (t₀ + b)) x₀ _ hcb
  obtain ⟨a₂, ha₂, h₂⟩ := Metric.continuous_iff.1 (hFc (t₀ - b)) x₀ _ hcb
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = min (min a₁ a₂) b / 2 := ⟨_, rfl⟩
  have hm0 : 0 < min (min a₁ a₂) b := lt_min (lt_min ha₁ ha₂) hb
  have ha : 0 < a := by rw [had]; linarith
  have hm1 : min (min a₁ a₂) b ≤ min a₁ a₂ := min_le_left _ _
  have hm2 : min a₁ a₂ ≤ a₁ := min_le_left _ _
  have hm3 : min a₁ a₂ ≤ a₂ := min_le_right _ _
  have hm4 : min (min a₁ a₂) b ≤ b := min_le_right _ _
  have hab : a ≤ b := by rw [had]; linarith
  have hball : ∀ x' ∈ closedBall x₀ a, dist x' x₀ ≤ b ∧ dist x' x₀ < a₁ ∧ dist x' x₀ < a₂ := by
    intro x' hx'
    rw [mem_closedBall] at hx'
    refine ⟨hx'.trans hab, ?_, ?_⟩ <;> rw [had] at hx' <;> linarith
  have hends : ∀ x' ∈ closedBall x₀ a, F x' (t₀ - b) < 0 ∧ 0 < F x' (t₀ + b) := by
    intro x' hx'
    obtain ⟨-, hd1, hd2'⟩ := hball x' hx'
    have e1 := h₁ x' hd1
    have e2 := h₂ x' hd2'
    rw [Real.dist_eq] at e1 e2
    constructor
    · linarith [(abs_lt.1 e2).2]
    · linarith [(abs_lt.1 e1).1]
  -- the zeros
  have hex : ∀ x' ∈ closedBall x₀ a, ∃ t ∈ Ioo (t₀ - b) (t₀ + b),
      D.ρ (coordIns k t x') = 0 := by
    intro x' hx'
    obtain ⟨hlo', hhi'⟩ := hends x' hx'
    have hcont : ContinuousOn (F x') (Icc (t₀ - b) (t₀ + b)) := fun t _ =>
      ((hasDerivAt_ρ_coordIns D k t x').const_mul σ).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hlo', hhi'⟩
    exact ⟨t, ht, by simpa [hF, hσ0] using hFt⟩
  choose! h₀ hh₀I hh₀ρ using hex
  have huniq : ∀ x' ∈ closedBall x₀ a, ∀ t ∈ Icc (t₀ - b) (t₀ + b),
      D.ρ (coordIns k t x') = 0 → t = h₀ x' := by
    intro x' hx' t ht hρt
    have hbx := (hball x' hx').1
    have hh := Ioo_subset_Icc_self (hh₀I x' hx')
    have e0 : F x' t = 0 := by simp [hF, hρt]
    have e1 : F x' (h₀ x') = 0 := by simp [hF, hh₀ρ x' hx']
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono x' hbx t ht _ hh hlt.le
      rw [e0, e1] at this
      have := mul_pos hc (sub_pos.2 hlt); linarith
    · have := hmono x' hbx _ hh t ht hgt.le
      rw [e0, e1] at this
      have := mul_pos hc (sub_pos.2 hgt); linarith
  -- continuity of the graph function on the closed box
  have hh₀c : ContinuousOn h₀ (closedBall x₀ a) := by
    intro x₁ hx₁
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    set τ := h₀ x₁
    have hτ := hh₀I x₁ hx₁
    have hτ1 : 0 < τ - (t₀ - b) := by linarith [hτ.1]
    have hτ2 : 0 < (t₀ + b) - τ := by linarith [hτ.2]
    obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = min η (min (τ - (t₀ - b)) ((t₀ + b) - τ)) := ⟨_, rfl⟩
    have hm : 0 < m := by rw [hmd]; exact lt_min hη (lt_min hτ1 hτ2)
    have hmη : m ≤ η := hmd ▸ min_le_left _ _
    have hmτ1 : m ≤ τ - (t₀ - b) := hmd ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hmτ2 : m ≤ (t₀ + b) - τ := hmd ▸ (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨η', hη'd⟩ : ∃ η' : ℝ, η' = m / 2 := ⟨_, rfl⟩
    have hη' : 0 < η' := by rw [hη'd]; linarith
    have hη'2 : τ + η' ∈ Icc (t₀ - b) (t₀ + b) ∧ τ - η' ∈ Icc (t₀ - b) (t₀ + b) := by
      refine ⟨⟨by linarith [hτ.1], ?_⟩, ⟨?_, by linarith [hτ.2]⟩⟩ <;> rw [hη'd] <;> linarith
    have hbx₁ := (hball x₁ hx₁).1
    have hτI := Ioo_subset_Icc_self hτ
    have e1 : F x₁ τ = 0 := by simp [hF, τ, hh₀ρ x₁ hx₁]
    have hp1 : 0 < F x₁ (τ + η') := by
      have := hmono x₁ hbx₁ τ hτI _ hη'2.1 (by linarith); rw [e1] at this
      have := mul_pos hc hη'; linarith
    have hm1 : F x₁ (τ - η') < 0 := by
      have := hmono x₁ hbx₁ _ hη'2.2 τ hτI (by linarith); rw [e1] at this
      have := mul_pos hc hη'; linarith
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuous_iff.1 (hFc (τ + η')) x₁ _ hp1
    obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuous_iff.1 (hFc (τ - η')) x₁ _ (neg_pos.2 hm1)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x' hx' hdx => ?_⟩
    have q1 := hδ₁' x' (lt_of_lt_of_le hdx (min_le_left _ _))
    have q2 := hδ₂' x' (lt_of_lt_of_le hdx (min_le_right _ _))
    rw [Real.dist_eq] at q1 q2
    have hpos' : 0 < F x' (τ + η') := by linarith [(abs_lt.1 q1).1]
    have hneg' : F x' (τ - η') < 0 := by linarith [(abs_lt.1 q2).2]
    have hbx := (hball x' hx').1
    have hh := Ioo_subset_Icc_self (hh₀I x' hx')
    have e2 : F x' (h₀ x') = 0 := by simp [hF, hh₀ρ x' hx']
    rw [Real.dist_eq]
    have hup : h₀ x' < τ + η' := by
      by_contra hcon
      have := hmono x' hbx _ hη'2.1 _ hh (not_lt.1 hcon); rw [e2] at this
      have := mul_nonneg hc.le (sub_nonneg.2 (not_lt.1 hcon)); linarith
    have hdown : τ - η' < h₀ x' := by
      by_contra hcon
      have := hmono x' hbx _ hh _ hη'2.2 (not_lt.1 hcon); rw [e2] at this
      have := mul_nonneg hc.le (sub_nonneg.2 (not_lt.1 hcon)); linarith
    have hη'η : η' < η := by rw [hη'd]; linarith
    rw [abs_lt]; constructor <;> linarith
  -- the clamp onto the closed box
  obtain ⟨cl, hcl⟩ : ∃ cl : (Fin n → ℝ) → (Fin n → ℝ),
      cl = fun x' l => max (x₀ l - a) (min (x₀ l + a) (x' l)) := ⟨_, rfl⟩
  have hclc : Continuous cl := by
    rw [hcl]
    exact continuous_pi fun l => continuous_const.max (continuous_const.min (continuous_apply l))
  have hclm : ∀ x', cl x' ∈ closedBall x₀ a := fun x' => by
    rw [mem_closedBall, dist_pi_le_iff ha.le]
    intro l
    rw [Real.dist_eq, abs_le]
    have h1 : min (x₀ l + a) (x' l) ≤ x₀ l + a := min_le_left _ _
    have h2 : max (x₀ l - a) (min (x₀ l + a) (x' l)) ≤ x₀ l + a := max_le (by linarith) h1
    have h3 := le_max_left (x₀ l - a) (min (x₀ l + a) (x' l))
    constructor <;> simp only [hcl] <;> linarith
  have hclid : ∀ x' ∈ closedBall x₀ a, cl x' = x' := fun x' hx' => by
    rw [mem_closedBall, dist_pi_le_iff ha.le] at hx'
    funext l
    have := hx' l
    rw [Real.dist_eq, abs_le] at this
    simp only [hcl]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨⟨x₀, t₀, a, b, c, ha, hb, hc, h₀ ∘ cl, hh₀c.comp_continuous hclc hclm, ?_,
    fun x' hx' => by simpa [hclid x' hx'] using hh₀I x' hx',
    fun x' hx' => by simpa [hclid x' hx'] using hh₀ρ x' hx',
    fun x' hx' t ht hρ => by simpa [hclid x' hx'] using huniq x' hx' t ht hρ⟩, rfl, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl fun x' hx' t ht => by simpa [G] using hσG x' (hball x' hx').1 t ht
  · exact Or.inr fun x' hx' t ht => by
      have := hσG x' (hball x' hx').1 t ht
      simp only [G, neg_mul, one_mul] at this; linarith

/-- The slab integrand along the slot `k` with the slope divided out, `g ‖∇ρ‖ / ∂ₖρ`. -/
private def slotFactor (D : SmoothDomain (n + 1)) (k : Fin (n + 1)) (g : E → ℝ)
    (z : ℝ × (Fin n → ℝ)) : ℝ :=
  g (coordIns k z.1 z.2) * ‖gradient D.ρ (coordIns k z.1 z.2)‖ /
    gradient D.ρ (coordIns k z.1 z.2) k

namespace GraphChart

variable {k : Fin (n + 1)} (C : D.GraphChart k)

/-- The graph map `x' ↦ (x', h(x'))` of the chart. -/
def graph (x' : Fin n → ℝ) : E := coordIns k (C.h x') x'

/-- The area density `|∇ρ| / |∂ₖρ|` of the graph. -/
def density (x' : Fin n → ℝ) : ℝ :=
  ‖gradient D.ρ (C.graph x')‖ / |gradient D.ρ (C.graph x') k|

/-- The open box of the chart. -/
def box : Set E := {y | coordDrop k y ∈ ball C.x₀ C.a ∧ y k ∈ Ioo (C.t₀ - C.b) (C.t₀ + C.b)}

theorem continuous_graph : Continuous C.graph :=
  (continuous_coordIns k).comp (C.continuous_h.prodMk continuous_id)

private theorem coordDrop_graph (x' : Fin n → ℝ) : coordDrop k (C.graph x') = x' :=
  coordDrop_coordIns k _ x'

private theorem injective_graph : Function.Injective C.graph := fun x y hxy => by
  rw [← C.coordDrop_graph x, ← C.coordDrop_graph y, hxy]


private theorem isOpen_box : IsOpen C.box :=
  (isOpen_ball.preimage (continuous_coordDrop k)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) k))

private theorem graph_mem_box {x' : Fin n → ℝ} (hx' : x' ∈ ball C.x₀ C.a) : C.graph x' ∈ C.box :=
  ⟨by rwa [coordDrop_graph], by
    rw [graph, coordIns_apply_self]; exact C.h_mem x' (ball_subset_closedBall hx')⟩

theorem eq_graph_of_mem_box {y : E} (hy : D.ρ y = 0) (hb : y ∈ C.box) :
    y = C.graph (coordDrop k y) := by
  have h1 := C.eq_h (coordDrop k y) (ball_subset_closedBall hb.1) (y k)
    (Ioo_subset_Icc_self hb.2) (by rwa [coordIns_coordDrop])
  rw [graph, ← h1, coordIns_coordDrop]

theorem abs_slope_ge {x' : Fin n → ℝ} (hx' : x' ∈ closedBall C.x₀ C.a) {t : ℝ}
    (ht : t ∈ Icc (C.t₀ - C.b) (C.t₀ + C.b)) : C.c ≤ |gradient D.ρ (coordIns k t x') k| := by
  rcases C.slope with h | h
  · exact (h x' hx' t ht).trans (le_abs_self _)
  · exact (le_neg.2 (h x' hx' t ht)).trans (neg_le_abs _)

private theorem density_nonneg (x' : Fin n → ℝ) : 0 ≤ C.density x' :=
  div_nonneg (norm_nonneg _) (abs_nonneg _)

private theorem measurable_density : Measurable C.density :=
  ((continuous_norm.comp (D.continuous_gradient.comp C.continuous_graph)).measurable).div
    ((continuous_abs.comp ((continuous_apply_gradient D k).comp C.continuous_graph)).measurable)

private theorem continuousOn_density : ContinuousOn C.density (closedBall C.x₀ C.a) := by
  refine ((continuous_norm.comp (D.continuous_gradient.comp C.continuous_graph)).continuousOn).div
    ((continuous_abs.comp ((continuous_apply_gradient D k).comp C.continuous_graph)).continuousOn)
    fun x' hx' => ?_
  have := C.abs_slope_ge hx' (Ioo_subset_Icc_self (C.h_mem x' hx'))
  exact (lt_of_lt_of_le C.c_pos this).ne'

private theorem continuousOn_slotFactor {g : E → ℝ} (hg : Continuous g) :
    ContinuousOn (slotFactor D k g) (Icc (C.t₀ - C.b) (C.t₀ + C.b) ×ˢ closedBall C.x₀ C.a) := by
  refine ((hg.comp (continuous_coordIns k)).mul (continuous_norm.comp
    (D.continuous_gradient.comp (continuous_coordIns k)))).continuousOn.div
    ((continuous_apply_gradient D k).comp (continuous_coordIns k)).continuousOn
    fun z hz => ?_
  have := C.abs_slope_ge hz.2 hz.1
  exact abs_pos.1 (lt_of_lt_of_le C.c_pos this)

/-- **The surface measure in a graph chart**: for `g` continuous with compact support in the box,
`∫ g dσ = ∫_{|x' − x₀| < a} g(x', h(x')) |∇ρ| / |∂ₖρ| dx'`. -/
theorem integral_surfaceMeasure_eq {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ C.box) :
    ∫ y, g y ∂D.surfaceMeasure = ∫ x' in ball C.x₀ C.a, g (C.graph x') * C.density x' := by
  set q : ℝ → ℝ := fun s => -chi s
  have hq : IsSlabProfile q (-1) 0 := isSlabProfile_neg_chi
  have h1 : Tendsto (fun ε => D.slab q ε g) (𝓝[>] 0) (𝓝 (∫ y, g y ∂D.surfaceMeasure)) := by
    simpa [q, chi_of_nonneg le_rfl, chi_of_le le_rfl] using
      tendsto_slab_integral (D := D) hq hg
  refine tendsto_nhds_unique h1 ?_
  set t₁ := C.t₀ - C.b
  set t₂ := C.t₀ + C.b
  have ht : t₁ ≤ t₂ := by simp only [t₁, t₂]; linarith [C.b_pos]
  set K : ℝ → (Fin n → ℝ) → ℝ → ℝ := fun ε x' t =>
    g (coordIns k t x') * D.slabWeight q ε (coordIns k t x')
  have hint : ∀ ε, Integrable (fun z : ℝ × (Fin n → ℝ) => K ε z.2 z.1) := fun ε => by
    have h := (hg.mul (continuous_slabWeight (D := D) hq ε)).integrable_of_hasCompactSupport
      (μ := volume) (hgc.mul_right (f' := D.slabWeight q ε))
    exact ((measurePreserving_coordIns k).integrable_comp_emb
      (measurableEmbedding_coordIns k)).2 h
  have hslab : ∀ ε, D.slab q ε g = ∫ x', ∫ t, K ε x' t := fun ε => by
    rw [slab, ← (measurePreserving_coordIns k).integral_comp (measurableEmbedding_coordIns k)]
    exact integral_prod_symm _ (hint ε)
  simp_rw [hslab]
  -- vanishing off the box
  have hg0 : ∀ y, y ∉ C.box → g y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hgs h)
  have hK0 : ∀ ε x', x' ∉ ball C.x₀ C.a → ∀ t, K ε x' t = 0 := fun ε x' hx' t => by
    have hmem : coordIns k t x' ∉ C.box := fun h => hx' (by
      have := h.1; rwa [coordDrop_coordIns] at this)
    simp only [K, hg0 _ hmem, zero_mul]
  -- the inner integral as an interval integral
  have hinner : ∀ ε, 0 < ε → ∀ x' ∈ closedBall C.x₀ C.a, ∫ t, K ε x' t =
      ∫ t in t₁..t₂, slotFactor D k g (t, x') * (gradient D.ρ (coordIns k t x') k *
        (deriv q (D.ρ (coordIns k t x') / ε) / ε)) := by
    intro ε hε x' hx'
    have hzero : ∀ t ∉ Ioc t₁ t₂, K ε x' t = 0 := fun t ht' => by
      by_cases hmem : t ∈ Ioo t₁ t₂
      · exact absurd (Ioo_subset_Ioc_self hmem) ht'
      · have hnb : coordIns k t x' ∉ C.box := fun h => hmem (by
          have := h.2; rwa [coordIns_apply_self] at this)
        simp only [K, hg0 _ hnb, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← intervalIntegral.integral_of_le ht]
    refine intervalIntegral.integral_congr fun t htI => ?_
    rw [uIcc_of_le ht] at htI
    have hne : gradient D.ρ (coordIns k t x') k ≠ 0 :=
      abs_pos.1 (lt_of_lt_of_le C.c_pos (C.abs_slope_ge hx' htI))
    simp only [K, slotFactor, slabWeight]
    field_simp
  -- bounds
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall C.x₀ C.a)).exists_bound_of_continuousOn
    (C.continuousOn_slotFactor hg)
  have hM0 : 0 ≤ M := by
    have := hM (C.t₀, C.x₀) ⟨⟨by linarith [C.b_pos], by
      linarith [C.b_pos]⟩, mem_closedBall_self C.a_pos.le⟩
    exact (norm_nonneg _).trans this
  have hqI : ∀ s s', |q s - q s'| ≤ 1 := fun s s' => by
    have h1 := hq.mem_Icc s
    have h2 := hq.mem_Icc s'
    simp only [q, chi_of_nonneg le_rfl, chi_of_le le_rfl, neg_zero] at h1 h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the data of the crossing at `x'`
  have hcross : ∀ x' ∈ closedBall C.x₀ C.a, ∀ ε, 0 < ε → ∀ η δ, ε ≤ C.c * δ →
      (∀ t ∈ Icc t₁ t₂, |t - C.h x'| ≤ δ →
        |slotFactor D k g (t, x') - slotFactor D k g (C.h x', x')| ≤ η) →
      |(∫ t, K ε x' t) - slotFactor D k g (C.h x', x') *
          (q (D.ρ (coordIns k t₂ x') / ε) - q (D.ρ (coordIns k t₁ x') / ε))| ≤
        η * |q (D.ρ (coordIns k t₂ x') / ε) - q (D.ρ (coordIns k t₁ x') / ε)| := by
    intro x' hx' ε hε η δ hεδ hδ
    rw [hinner ε hε x' hx']
    refine abs_intervalIntegral_mul_slabKernel_sub_le hq ht
      (fun t _ => hasDerivAt_ρ_coordIns D k t x')
      ((continuous_apply_gradient D k).comp ((continuous_coordIns k).comp
        (continuous_id.prodMk continuous_const))).continuousOn C.c_pos ?_
      (Ioo_subset_Icc_self (C.h_mem x' hx')) (C.ρ_graph x' hx')
      ((C.continuousOn_slotFactor hg).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht' => ⟨ht', hx'⟩) hδ hε hεδ
    rcases C.slope with h | h
    · exact Or.inl fun t ht' => h x' hx' t ht'
    · exact Or.inr fun t ht' => h x' hx' t ht'
  set L : (Fin n → ℝ) → ℝ := (ball C.x₀ C.a).indicator fun x' => g (C.graph x') * C.density x'
  rw [show (∫ x' in ball C.x₀ C.a, g (C.graph x') * C.density x') = ∫ x', L x' from
    (integral_indicator measurableSet_ball).symm]
  refine tendsto_integral_filter_of_dominated_convergence
    ((ball C.x₀ C.a).indicator fun _ => 3 * M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun ε => (hint ε).integral_prod_right.aestronglyMeasurable
  · have hcb : 0 < C.c * (2 * C.b) := mul_pos C.c_pos (by linarith [C.b_pos])
    filter_upwards [Ioc_mem_nhdsGT hcb] with ε hε
    refine Eventually.of_forall fun x' => ?_
    by_cases hx' : x' ∈ ball C.x₀ C.a
    · rw [indicator_of_mem hx']
      have hx'c := ball_subset_closedBall hx'
      have hH := hM (C.h x', x') ⟨Ioo_subset_Icc_self (C.h_mem x' hx'c), hx'c⟩
      have hc := hcross x' hx'c ε hε.1 (2 * M) (2 * C.b) hε.2 fun t ht' _ => by
        have := hM (t, x') ⟨ht', hx'c⟩
        rw [Real.norm_eq_abs] at this hH
        calc _ ≤ |slotFactor D k g (t, x')| + |slotFactor D k g (C.h x', x')| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      set I := q (D.ρ (coordIns k t₂ x') / ε) - q (D.ρ (coordIns k t₁ x') / ε)
      have hI := hqI (D.ρ (coordIns k t₂ x') / ε) (D.ρ (coordIns k t₁ x') / ε)
      rw [Real.norm_eq_abs] at hH ⊢
      have e1 : |slotFactor D k g (C.h x', x') * I| ≤ M := by
        rw [abs_mul]
        calc _ ≤ M * 1 := mul_le_mul hH hI (abs_nonneg _) hM0
          _ = M := mul_one M
      have e2 : 2 * M * |I| ≤ 2 * M := by nlinarith [abs_nonneg I]
      calc |∫ t, K ε x' t| ≤ |(∫ t, K ε x' t) - slotFactor D k g (C.h x', x') * I| +
            |slotFactor D k g (C.h x', x') * I| := by
            have := abs_sub_abs_le_abs_sub (∫ t, K ε x' t) (slotFactor D k g (C.h x', x') * I)
            linarith
        _ ≤ 3 * M := by linarith
    · rw [indicator_of_notMem hx', norm_le_zero_iff]
      exact (integral_congr_ae (Eventually.of_forall (hK0 ε x' hx'))).trans (by simp)
  · exact (integrableOn_const (measure_ball_lt_top (x := C.x₀) (r := C.a)).ne).integrable_indicator
      measurableSet_ball
  · refine Eventually.of_forall fun x' => ?_
    by_cases hx' : x' ∈ ball C.x₀ C.a
    · rw [show L x' = g (C.graph x') * C.density x' from indicator_of_mem hx' _]
      have hx'c := ball_subset_closedBall hx'
      set τ := C.h x'
      have hτ := C.h_mem x' hx'c
      have hτI := Ioo_subset_Icc_self hτ
      -- the signs at the two ends and the value of the limit
      obtain ⟨s, hs, hlimval, hends⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          s * slotFactor D k g (τ, x') = g (C.graph x') * C.density x' ∧
          ∃ m > 0, ∀ ε, 0 < ε → ε ≤ m →
            q (D.ρ (coordIns k t₂ x') / ε) - q (D.ρ (coordIns k t₁ x') / ε) = s := by
        have hρτ : D.ρ (coordIns k τ x') = 0 := C.ρ_graph x' hx'c
        have hlo : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, ht⟩
        have hhi : t₂ ∈ Icc t₁ t₂ := ⟨ht, le_rfl⟩
        rcases C.slope with hpos | hneg
        · have hm := mul_sub_le_of_slope (D := D) (σ := 1) (x' := x') (k := k)
            fun t ht' => by simpa using hpos x' hx'c t ht'
          have e2 := hm τ hτI t₂ hhi hτ.2.le
          have e1 := hm t₁ hlo τ hτI hτ.1.le
          simp only [one_mul, hρτ] at e1 e2
          have hr2 : 0 < D.ρ (coordIns k t₂ x') := by
            have := mul_pos C.c_pos (sub_pos.2 hτ.2); linarith
          have hr1 : D.ρ (coordIns k t₁ x') < 0 := by
            have := mul_pos C.c_pos (sub_pos.2 hτ.1); linarith
          refine ⟨1, Or.inl rfl, ?_, -D.ρ (coordIns k t₁ x'), by linarith, fun ε hε hεm => ?_⟩
          · have hd := hpos x' hx'c τ hτI
            have hd0 : 0 < gradient D.ρ (coordIns k τ x') k := lt_of_lt_of_le C.c_pos hd
            simp only [slotFactor, density, graph, one_mul]
            rw [show C.h x' = τ from rfl, abs_of_pos hd0]
            ring
          · simp only [q]
            rw [chi_of_nonneg (div_nonneg hr2.le hε.le), chi_of_le (by
              rw [div_le_iff₀ hε]; linarith)]
            norm_num
        · have hm := mul_sub_le_of_slope (D := D) (σ := -1) (x' := x') (k := k)
            fun t ht' => by have := hneg x' hx'c t ht'; linarith
          have e2 := hm τ hτI t₂ hhi hτ.2.le
          have e1 := hm t₁ hlo τ hτI hτ.1.le
          simp only [neg_one_mul, hρτ, neg_zero] at e1 e2
          have hr2 : D.ρ (coordIns k t₂ x') < 0 := by
            have := mul_pos C.c_pos (sub_pos.2 hτ.2); linarith
          have hr1 : 0 < D.ρ (coordIns k t₁ x') := by
            have := mul_pos C.c_pos (sub_pos.2 hτ.1); linarith
          refine ⟨-1, Or.inr rfl, ?_, -D.ρ (coordIns k t₂ x'), by linarith, fun ε hε hεm => ?_⟩
          · have hd := hneg x' hx'c τ hτI
            have hd0 : gradient D.ρ (coordIns k τ x') k < 0 := by linarith [C.c_pos]
            simp only [slotFactor, density, graph]
            rw [show C.h x' = τ from rfl, abs_of_neg hd0]
            ring
          · simp only [q]
            rw [chi_of_nonneg (div_nonneg hr1.le hε.le), chi_of_le (by
              rw [div_le_iff₀ hε]; linarith)]
            norm_num
      obtain ⟨m, hm, hmI⟩ := hends
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      have hcont : ContinuousWithinAt (fun t => slotFactor D k g (t, x')) (Icc t₁ t₂) τ :=
        ((C.continuousOn_slotFactor hg).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht' => ⟨ht', hx'c⟩)) τ hτI
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hcont (η / 2) (by positivity)
      refine ⟨min m (C.c * (δ / 2)), lt_min hm (by have := C.c_pos; positivity),
        fun ε hε hdist => ?_⟩
      have hε0 : 0 < ε := hε
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hdist
      have hc := hcross x' hx'c ε hε0 (η / 2) (δ / 2)
        ((le_of_lt hdist).trans (min_le_right _ _)) fun t ht' hdt => by
          have := hδ' ht' (by rw [Real.dist_eq]; linarith)
          rw [Real.dist_eq] at this; exact this.le
      rw [hmI ε hε0 ((le_of_lt hdist).trans (min_le_left _ _))] at hc
      rw [Real.dist_eq, ← hlimval]
      have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [hs1, mul_one, mul_comm] at hc
      linarith
    · rw [show L x' = 0 from indicator_of_notMem hx' _]
      exact tendsto_const_nhds.congr fun ε =>
        ((integral_congr_ae (Eventually.of_forall (hK0 ε x' hx'))).trans (by simp)).symm

/-- **The surface measure of a graph piece**: for a Borel `S` with `|x' − x₀| ≤ a/2` on `S`,
`σ(graph S) = ∫_S |∇ρ| / |∂ₖρ| dx'`. -/
theorem surfaceMeasure_image_graph {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hSa : S ⊆ closedBall C.x₀ (C.a / 2)) :
    D.surfaceMeasure (C.graph '' S) = ∫⁻ x' in S, ENNReal.ofReal (C.density x') := by
  have ha2 : C.a / 2 < C.a := by linarith [C.a_pos]
  set K := C.graph '' closedBall C.x₀ (C.a / 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).image C.continuous_graph
  have hKbox : K ⊆ C.box := by
    rintro _ ⟨x', hx', rfl⟩
    exact C.graph_mem_box (closedBall_subset_ball ha2 hx')
  obtain ⟨V, hVo, hKV, hVbox, -⟩ := exists_open_between_and_isCompact_closure hK C.isOpen_box hKbox
  obtain ⟨φ, hφ1, hφ0, hφc, hφI⟩ :=
    exists_continuous_one_zero_of_isCompact hK hVo.isClosed_compl
      (disjoint_compl_right_iff_subset.2 hKV)
  have hφs : tsupport φ ⊆ C.box := by
    refine (closure_mono fun y hy => ?_).trans hVbox
    by_contra hyV
    exact hy (hφ0 hyV)
  set ν : Measure (Fin n → ℝ) := volume.restrict (ball C.x₀ C.a)
  set ν' := ν.withDensity fun x' => ENNReal.ofReal (C.density x')
  set μ := ν'.map C.graph
  -- finiteness
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall C.x₀ C.a).exists_bound_of_continuousOn C.continuousOn_density
  have : IsFiniteMeasure ν' := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x', ENNReal.ofReal (C.density x') ∂ν ≤ ∫⁻ _, ENNReal.ofReal B ∂ν := by
          refine setLIntegral_mono measurable_const fun x' hx' => ENNReal.ofReal_le_ofReal ?_
          have := hB x' (ball_subset_closedBall hx')
          rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans this
      _ < ⊤ := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  set φ' : E → NNReal := fun y => Real.toNNReal (φ y)
  have hφ'm : Measurable φ' := φ.continuous.measurable.real_toNNReal
  have hfin : ∀ (m : Measure E) [IsFiniteMeasure m],
      IsFiniteMeasure (m.withDensity fun y => φ' y) :=
    fun m _ => by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ y, (φ' y : ENNReal) ∂m ≤ ∫⁻ _, 1 ∂m := lintegral_mono fun y => by
            simp only [φ', ENNReal.coe_le_one_iff]
            exact Real.toNNReal_le_one.2 (hφI y).2
        _ < ⊤ := by rw [lintegral_one]; exact measure_lt_top _ _
  have := hfin D.surfaceMeasure
  have := hfin μ
  have hφφ : ∀ y, (φ' y : ℝ) = φ y := fun y => Real.coe_toNNReal _ (hφI y).1
  have heq : D.surfaceMeasure.withDensity (fun y => φ' y) = μ.withDensity fun y => φ' y := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_withDensity_eq_integral_smul hφ'm, integral_withDensity_eq_integral_smul hφ'm]
    simp only [NNReal.smul_def, smul_eq_mul, hφφ]
    have hgc : Continuous fun y => φ y * f y := φ.continuous.mul f.continuous
    rw [C.integral_surfaceMeasure_eq hgc (hφc.mul_right (f' := fun y => f y))
      ((tsupport_mul_subset_left).trans hφs)]
    rw [integral_map C.continuous_graph.aemeasurable hgc.aestronglyMeasurable,
      show ν' = ν.withDensity fun x' => ((C.density x').toNNReal : ENNReal) from rfl,
      integral_withDensity_eq_integral_smul C.measurable_density.real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (C.density_nonneg x')]
    ring
  have hT : MeasurableSet (C.graph '' S) :=
    hS.image_of_continuousOn_injOn C.continuous_graph.continuousOn C.injective_graph.injOn
  have hTK : C.graph '' S ⊆ K := image_mono hSa
  have hone : ∀ (m : Measure E), (m.withDensity fun y => φ' y) (C.graph '' S) = m (C.graph '' S) :=
    fun m => by
      rw [withDensity_apply _ hT, ← setLIntegral_one]
      refine setLIntegral_congr_fun hT fun y hy => ?_
      simp [φ', hφ1 (hTK hy)]
  rw [← hone D.surfaceMeasure, heq, hone μ, Measure.map_apply C.continuous_graph.measurable hT,
    C.injective_graph.preimage_image, withDensity_apply _ hS, Measure.restrict_restrict hS,
    inter_eq_left.2 (hSa.trans (closedBall_subset_ball ha2))]

end GraphChart

end SmoothDomain

end ClassicalAnalysis
