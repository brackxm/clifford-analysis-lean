/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.LipschitzBoundaryMeasure
public import ClassicalAnalysis.SmoothDomain.GraphChart
public import ClassicalAnalysis.SmoothDomain.DomainDivergence

/-!
# Smooth domains as Lipschitz domains

Plan item 7, stage 2, examples: a bounded domain
`Ω = {ρ < 0}` with a smooth defining function (`SmoothDomain (n + 1)`), read in the coordinates
`Fin (n + 1) → ℝ` (`domainInner`), is a Lipschitz domain, and its boundary measure `σ`
(`LipschitzDomain.boundaryMeasure`) is the image of the surface measure of the smooth domain.

* `SmoothDomain.exists_lipschitzCharts` — **finitely many Lipschitz charts of `Ω` cover `∂Ω`**,
  and in each of them the surface measure of `Ω` is the image of `√(1 + |∇φ|²) dx'`: at a
  boundary point pick a slot `k` with `∂ₖρ ≠ 0` and a graph chart `x_k = h(x')`
  (`SmoothDomain.exists_graphChart`); `h` is Lipschitz on the closed box (mean value theorem,
  `c |h(x') − h(y')| ≤ |ρ(x', h(y'))| = |ρ(x', h(y')) − ρ(y', h(y'))| ≤ M |x' − y'|`, no implicit
  function theorem), McShane extends it to `ℝⁿ` (`LipschitzOnWith.extend_real`), and on the half
  box `Ω` lies above or below the graph according to the sign of `∂ₖρ`, the second case read
  through the reflection of the slot `k`; where `h` is differentiable (almost everywhere, by
  Rademacher's theorem), differentiating `ρ(x', h(x')) = 0` gives `∂ₗh = −∂_{k(l)}ρ / ∂ₖρ`, so
  `√(1 + |∇h|²) = |∇ρ| / |∂ₖρ|`, the density of `GraphChart.surfaceMeasure_image_graph`;
* `SmoothDomain.toLipschitzDomain` — **a smooth domain is a Lipschitz domain**
  (`LipschitzDomain.ofCharts`);
* `SmoothDomain.boundaryMeasure_toLipschitzDomain`,
  `LipschitzDomain.boundaryMeasure_eq_map_surfaceMeasure` — **`σ` agrees with the surface measure
  of the smooth domain**, for any Lipschitz structure on `Ω`: two finite measures carried by `∂Ω`
  agreeing on the Borel sets inside each chart agree (the disjoint pieces `Bᵢ` of the charts).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric Matrix InnerProductSpace
open scoped ContDiff

namespace ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))

/-! ## The reflection of a slot -/

/-- The diagonal orthogonal matrix multiplying the slot `k` by `τ = ±1`. -/
private def slotSign (k : Fin (n + 1)) {τ : ℝ} (hτ : τ * τ = 1) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨Matrix.diagonal (Function.update 1 k τ), by
    rw [Matrix.mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi; simp [hτ]
    · simp [Function.update_of_ne hi]⟩

private theorem slotSign_mulVec_insertNth (k : Fin (n + 1)) {τ : ℝ} (hτ : τ * τ = 1) (t : ℝ)
    (x' : Fin n → ℝ) :
    (slotSign k hτ).1 *ᵥ Fin.insertNth k t x' = Fin.insertNth k (τ * t) x' := by
  funext i
  show (Matrix.diagonal (Function.update 1 k τ) *ᵥ Fin.insertNth k t x') i = _
  rw [mulVec_diagonal]
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · simp
  · simp

/-! ## The graph function of a graph chart is Lipschitz -/

private theorem contDiff_insertNth (k : Fin (n + 1)) :
    ContDiff ℝ ∞ fun z : ℝ × (Fin n → ℝ) => (Fin.insertNth k z.1 z.2 : Fin (n + 1) → ℝ) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · simpa using contDiff_fst
  · simp only [Fin.insertNth_apply_succAbove]
    exact (contDiff_pi.1 contDiff_id l).comp contDiff_snd

variable {D : SmoothDomain (n + 1)} {k : Fin (n + 1)}

/-- The sign of the slope of a graph chart. -/
private theorem exists_sign (C : D.GraphChart k) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ x' ∈ closedBall C.x₀ C.a, ∀ t ∈ Icc (C.t₀ - C.b) (C.t₀ + C.b),
      C.c ≤ σ * gradient D.ρ (coordIns k t x') k := by
  rcases C.slope with h | h
  · exact ⟨1, Or.inl rfl, fun x' hx' t ht => by rw [one_mul]; exact h x' hx' t ht⟩
  · exact ⟨-1, Or.inr rfl, fun x' hx' t ht => by have := h x' hx' t ht; linarith⟩

/-- On a vertical segment of a graph chart, `ρ` grows at least like `c |t − h(x')|` and is
negative exactly on one side of the graph. -/
private theorem sign_ρ (C : D.GraphChart k) {σ : ℝ} (hσ1 : σ = 1 ∨ σ = -1)
    (hσ : ∀ x' ∈ closedBall C.x₀ C.a, ∀ t ∈ Icc (C.t₀ - C.b) (C.t₀ + C.b),
      C.c ≤ σ * gradient D.ρ (coordIns k t x') k)
    {x' : Fin n → ℝ} (hx' : x' ∈ closedBall C.x₀ C.a) {t : ℝ}
    (ht : t ∈ Icc (C.t₀ - C.b) (C.t₀ + C.b)) :
    C.c * |t - C.h x'| ≤ |D.ρ (coordIns k t x')| ∧
      (D.ρ (coordIns k t x') < 0 ↔ σ * t < σ * C.h x') := by
  have hm := SmoothDomain.mul_sub_le_of_slope (hσ x' hx')
  have hhI : C.h x' ∈ Icc (C.t₀ - C.b) (C.t₀ + C.b) := Ioo_subset_Icc_self (C.h_mem x' hx')
  have h0 : D.ρ (coordIns k (C.h x') x') = 0 := C.ρ_graph x' hx'
  have hc := C.c_pos
  rcases lt_trichotomy t (C.h x') with hlt | heq | hgt
  · have h1 := hm t ht (C.h x') hhI hlt.le
    rw [h0, mul_zero] at h1
    have hpos : 0 < C.c * (C.h x' - t) := mul_pos hc (sub_pos.2 hlt)
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
    rcases hσ1 with rfl | rfl
    · refine ⟨le_abs.2 (Or.inr (by linarith)), ?_⟩
      constructor <;> intro <;> linarith
    · refine ⟨le_abs.2 (Or.inl (by linarith)), ?_⟩
      constructor <;> intro <;> linarith
  · rw [heq, h0]
    simp
  · have h1 := hm (C.h x') hhI t ht hgt.le
    rw [h0, mul_zero] at h1
    have hpos : 0 < C.c * (t - C.h x') := mul_pos hc (sub_pos.2 hgt)
    rw [abs_of_pos (sub_pos.2 hgt)]
    rcases hσ1 with rfl | rfl
    · refine ⟨le_abs.2 (Or.inl (by linarith)), ?_⟩
      constructor <;> intro <;> linarith
    · refine ⟨le_abs.2 (Or.inr (by linarith)), ?_⟩
      constructor <;> intro <;> linarith

/-- **The graph function of a graph chart is Lipschitz on the closed box**:
`c |h(x') − h(y')| ≤ |ρ(x', h(y'))| = |ρ(x', h(y')) − ρ(y', h(y'))| ≤ M |x' − y'|`. -/
private theorem exists_lipschitzOnWith_h (C : D.GraphChart k) :
    ∃ K, LipschitzOnWith K C.h (closedBall C.x₀ C.a) := by
  obtain ⟨σ, hσ1, hσ⟩ := exists_sign C
  set F : ℝ × (Fin n → ℝ) → ℝ := fun z => D.ρ (coordIns k z.1 z.2) with hFdef
  have hF : ContDiff ℝ ∞ F :=
    D.contDiff.comp ((euclideanSpaceEquiv (n + 1)).symm.contDiff.comp (contDiff_insertNth k))
  obtain ⟨K₀, hK₀⟩ := hF.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc (C.t₀ - C.b) (C.t₀ + C.b)).prod (convex_closedBall C.x₀ C.a))
    (isCompact_Icc.prod (isCompact_closedBall C.x₀ C.a))
  refine ⟨K₀ / C.c.toNNReal, LipschitzOnWith.of_dist_le_mul fun x' hx' y' hy' => ?_⟩
  have hyI := Ioo_subset_Icc_self (C.h_mem y' hy')
  have h1 := (sign_ρ C hσ1 hσ hx' hyI).1
  have h2 := hK₀.dist_le_mul (x := (C.h y', x')) ⟨hyI, hx'⟩ (y := (C.h y', y')) ⟨hyI, hy'⟩
  have hd : dist (C.h y', x') (C.h y', y') = dist x' y' := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have hFy : F (C.h y', y') = 0 := C.ρ_graph y' hy'
  rw [hd, hFy, Real.dist_eq, sub_zero] at h2
  have h3 : C.c * |C.h y' - C.h x'| ≤ K₀ * dist x' y' := h1.trans h2
  rw [NNReal.coe_div, Real.coe_toNNReal _ C.c_pos.le, Real.dist_eq, abs_sub_comm,
    div_mul_eq_mul_div, le_div_iff₀ C.c_pos]
  linarith

/-! ## The area element of the graph -/

/-- **The area element of an implicitly given graph**: if `ρ(x', h(x')) = 0` near `x'`,
`h = τ φ` near `x'` (`τ = ±1`), `φ` differentiable at `x'` and `∂ₖρ ≠ 0` there, then
`∂ₗh = −∂_{k(l)}ρ / ∂ₖρ` and `√(1 + |∇φ|²) = |∇ρ| / |∂ₖρ|`. -/
private theorem graphArea_eq_of_implicit (D : SmoothDomain (n + 1)) {h φ : (Fin n → ℝ) → ℝ}
    {τ : ℝ} (hτ : τ * τ = 1) {x' : Fin n → ℝ} (hφ : DifferentiableAt ℝ φ x')
    (hhφ : h =ᶠ[𝓝 x'] fun y' => τ * φ y')
    (hρ : (fun y' => D.ρ (coordIns k (h y') y')) =ᶠ[𝓝 x'] fun _ => 0)
    (hk : gradient D.ρ (coordIns k (h x') x') k ≠ 0) :
    graphArea φ x' = ‖gradient D.ρ (coordIns k (h x') x')‖ /
      |gradient D.ρ (coordIns k (h x') x') k| := by
  set p := coordIns k (h x') x'
  set g := gradient D.ρ p
  set ℓ := fderiv ℝ φ x'
  have hh : HasFDerivAt h (τ • ℓ) x' := (hφ.hasFDerivAt.const_mul τ).congr_of_eventuallyEq hhφ
  have hG : HasFDerivAt (fun y' => D.ρ (coordIns k (h y') y'))
      ((fderiv ℝ D.ρ p).comp (((euclideanSpaceEquiv (n + 1)).symm :
        (Fin (n + 1) → ℝ) →L[ℝ] 𝔼).comp (graphDeriv k (τ • ℓ)))) x' := by
    have h1 := hasFDerivAt_graphPoint k hh.differentiableAt
    rw [hh.fderiv] at h1
    exact (D.differentiable p).hasFDerivAt.comp x'
      ((euclideanSpaceEquiv (n + 1)).symm.hasFDerivAt.comp x' h1)
  have h0 := hG.unique ((hasFDerivAt_const (0 : ℝ) x').congr_of_eventuallyEq hρ)
  have hcoord : ∀ (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
      (euclideanSpaceEquiv (n + 1)).symm w i = w i := fun _ _ => rfl
  have hl : ∀ l, τ * ℓ (Pi.single l 1) * g k + g (k.succAbove l) = 0 := by
    intro l
    have e1 : ∑ i, g i * (Fin.insertNth k (τ * ℓ (Pi.single l 1)) (Pi.single l 1 : Fin n → ℝ) :
        Fin (n + 1) → ℝ) i = 0 := by
      have := congrArg (fun L => L (Pi.single l 1)) h0
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply,
        graphDeriv_apply, D.fderiv_apply, PiLp.inner_apply, ContinuousLinearEquiv.coe_coe,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, hcoord]
      exact mul_comm _ _
    rw [Fin.sum_univ_succAbove _ k] at e1
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e1
    linear_combination e1
  have hsq : ∀ l, graphPartial φ x' l ^ 2 = g (k.succAbove l) ^ 2 / g k ^ 2 := by
    intro l
    rw [eq_div_iff (pow_ne_zero 2 hk)]
    show ℓ (Pi.single l 1) ^ 2 * g k ^ 2 = _
    have h3 : g (k.succAbove l) = -(τ * ℓ (Pi.single l 1) * g k) := by linear_combination hl l
    rw [h3]
    linear_combination -(ℓ (Pi.single l 1) * g k) ^ 2 * hτ
  have hn : ‖g‖ ^ 2 = g k ^ 2 + ∑ l, g (k.succAbove l) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
    simp only [Real.norm_eq_abs, sq_abs]
  have hsum : 1 + ∑ l, graphPartial φ x' l ^ 2 = (‖g‖ / |g k|) ^ 2 := by
    rw [div_pow, sq_abs, hn, add_div, div_self (pow_ne_zero 2 hk), Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun l _ => hsq l
  rw [graphArea, hsum, Real.sqrt_sq (div_nonneg (norm_nonneg _) (abs_nonneg _))]

/-! ## The Lipschitz chart of a graph chart -/

/-- The half box of a graph chart, in the coordinates `Fin (n + 1) → ℝ`. -/
private def halfBox (C : D.GraphChart k) : Set (Fin (n + 1) → ℝ) :=
  {y | (fun l => y (k.succAbove l)) ∈ ball C.x₀ (C.a / 2) ∧
    y k ∈ Ioo (C.t₀ - C.b) (C.t₀ + C.b)}

private theorem isOpen_halfBox (C : D.GraphChart k) : IsOpen (halfBox C) := by
  have h1 : Continuous fun y : Fin (n + 1) → ℝ => fun l => y (k.succAbove l) :=
    continuous_pi fun l => continuous_apply _
  exact (isOpen_ball.preimage h1).inter (isOpen_Ioo.preimage (continuous_apply k))

/-- **The Lipschitz chart of a graph chart**: on the half box, `Ω` is the region above the graph
of a Lipschitz `φ = ∓h` read through the reflection of the slot `k` when `∂ₖρ > 0`, and the
surface measure of `Ω` is there the image of `√(1 + |∇φ|²) dx'`. -/
private theorem exists_chart (C : D.GraphChart k) :
    ∃ c : LipschitzChart n, c.Z = halfBox C ∧ domainInner D ∩ c.Z = c.region ∩ c.Z ∧
      ∀ E, MeasurableSet E → E ⊆ c.Z →
        D.surfaceMeasure (euclideanSpaceEquiv (n + 1) ⁻¹' E) =
          ∫⁻ x', E.indicator 1 (c.graphMap x') * ENNReal.ofReal (graphArea c.φ x') := by
  obtain ⟨σ, hσ1, hσ⟩ := exists_sign C
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_h C
  obtain ⟨g, hg, hgh⟩ := hK.extend_real
  obtain ⟨τ, hτσ⟩ : ∃ τ : ℝ, τ = -σ := ⟨_, rfl⟩
  have hτ : τ * τ = 1 := by rw [hτσ]; rcases hσ1 with rfl | rfl <;> norm_num
  have hτabs : |τ| = 1 := by rw [hτσ]; rcases hσ1 with rfl | rfl <;> norm_num
  have hφ : LipschitzWith K (fun x' => τ * g x') := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, ← mul_sub, abs_mul, hτabs, one_mul, ← Real.dist_eq]
    exact hg.dist_le_mul x y
  let c : LipschitzChart n := ⟨slotSign k hτ, 0, k, fun x' => τ * g x', K, hφ, halfBox C,
    isOpen_halfBox C⟩
  have hgm : ∀ x', c.graphMap x' = Fin.insertNth k (g x') x' := fun x' => by
    show rigidMotion (slotSign k hτ) 0 (Fin.insertNth k (τ * g x') x') = _
    rw [rigidMotion_apply, add_zero, slotSign_mulVec_insertNth, ← mul_assoc, hτ, one_mul]
  have hreg : ∀ y, y ∈ c.region ↔ τ * g (fun l => y (k.succAbove l)) < τ * y k := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : rigidMotion (slotSign k hτ) 0 z =
          Fin.insertNth k (τ * z k) (fun l => z (k.succAbove l)) := by
        conv_lhs => rw [← Fin.insertNth_self_removeNth k z]
        rw [rigidMotion_apply, add_zero, slotSign_mulVec_insertNth]
        rfl
      show τ * g (fun l => rigidMotion (slotSign k hτ) 0 z (k.succAbove l)) <
        τ * rigidMotion (slotSign k hτ) 0 z k
      rw [hz']
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [← mul_assoc, hτ, one_mul]
      exact hz
    · intro hy
      refine ⟨Fin.insertNth k (τ * y k) (fun l => y (k.succAbove l)), ?_, ?_⟩
      · show τ * g (fun l => (Fin.insertNth k (τ * y k) (fun l => y (k.succAbove l)) :
            Fin (n + 1) → ℝ) (k.succAbove l)) <
          (Fin.insertNth k (τ * y k) (fun l => y (k.succAbove l)) : Fin (n + 1) → ℝ) k
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        exact hy
      · show rigidMotion (slotSign k hτ) 0 _ = y
        rw [rigidMotion_apply, add_zero, slotSign_mulVec_insertNth, ← mul_assoc, hτ, one_mul]
        exact Fin.insertNth_self_removeNth k y
  have hha : ball C.x₀ (C.a / 2) ⊆ closedBall C.x₀ C.a :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [C.a_pos]))
  have hΩ : ∀ y ∈ halfBox C,
      (y ∈ domainInner D ↔ σ * y k < σ * g (fun l => y (k.succAbove l))) := by
    intro y hy
    have hx' : (fun l => y (k.succAbove l)) ∈ closedBall C.x₀ C.a := hha hy.1
    have hy' : (euclideanSpaceEquiv (n + 1)).symm y =
        coordIns k (y k) (fun l => y (k.succAbove l)) := by
      rw [coordIns]
      congr 1
      exact (Fin.insertNth_self_removeNth k y).symm
    show D.ρ _ < 0 ↔ _
    rw [hy', (sign_ρ C hσ1 hσ hx' (Ioo_subset_Icc_self hy.2)).2, hgh hx']
  refine ⟨c, rfl, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨hy, hyZ⟩
      refine ⟨(hreg y).2 ?_, hyZ⟩
      have := (hΩ y hyZ).1 hy
      rw [hτσ]
      linarith
    · rintro ⟨hy, hyZ⟩
      refine ⟨(hΩ y hyZ).2 ?_, hyZ⟩
      have := (hreg y).1 hy
      rw [hτσ] at this
      linarith
  · intro E hE hEZ
    set e := euclideanSpaceEquiv (n + 1)
    set S := ball C.x₀ (C.a / 2) ∩ (fun x' => e (C.graph x')) ⁻¹' E
    have hS : MeasurableSet S :=
      measurableSet_ball.inter (hE.preimage (e.continuous.comp C.continuous_graph).measurable)
    have hgraph : ∀ x' ∈ closedBall C.x₀ C.a, c.graphMap x' = e (C.graph x') := fun x' hx' => by
      rw [hgm, ← hgh hx', SmoothDomain.GraphChart.graph, coordIns,
        ContinuousLinearEquiv.apply_symm_apply]
    have himage : e ⁻¹' E ∩ D.boundary = C.graph '' S := by
      ext ζ
      constructor
      · rintro ⟨hζE, hζ0⟩
        have hζZ := hEZ hζE
        have hb : ζ ∈ C.box := ⟨ball_subset_ball (by linarith [C.a_pos]) hζZ.1, hζZ.2⟩
        have hζg := C.eq_graph_of_mem_box hζ0 hb
        refine ⟨coordDrop k ζ, ⟨hζZ.1, ?_⟩, hζg.symm⟩
        show e (C.graph (coordDrop k ζ)) ∈ E
        rw [← hζg]
        exact hζE
      · rintro ⟨x', ⟨hx'b, hx'E⟩, rfl⟩
        exact ⟨hx'E, C.ρ_graph x' (hha hx'b)⟩
    have hae : ∀ᵐ x', x' ∈ ball C.x₀ C.a → graphArea c.φ x' = C.density x' := by
      filter_upwards [hφ.ae_differentiableAt (μ := (volume : Measure (Fin n → ℝ)))] with x' hd hx'
      have hev : ∀ᶠ y' in 𝓝 x', y' ∈ closedBall C.x₀ C.a :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hx') ball_subset_closedBall
      refine graphArea_eq_of_implicit D hτ hd ?_ ?_ ?_
      · filter_upwards [hev] with y' hy'
        show C.h y' = τ * (τ * g y')
        rw [← mul_assoc, hτ, one_mul, hgh hy']
      · filter_upwards [hev] with y' hy'
        exact C.ρ_graph y' hy'
      · exact abs_pos.1 (lt_of_lt_of_le C.c_pos (C.abs_slope_ge (ball_subset_closedBall hx')
          (Ioo_subset_Icc_self (C.h_mem x' (ball_subset_closedBall hx')))))
    rw [← measure_inter_conull D.surfaceMeasure_compl_boundary, himage,
      C.surfaceMeasure_image_graph hS (inter_subset_left.trans ball_subset_closedBall),
      ← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x' hx'
    by_cases hx : x' ∈ S
    · rw [indicator_of_mem hx, hgraph x' (hha hx.1),
        indicator_of_mem (show e (C.graph x') ∈ E from hx.2), Pi.one_apply, one_mul,
        hx' (ball_subset_ball (by linarith [C.a_pos]) hx.1)]
    · have hnE : c.graphMap x' ∉ E := fun hE' => by
        have hZ := hEZ hE'
        rw [hgm] at hZ
        have hx'b : x' ∈ ball C.x₀ (C.a / 2) := by simpa using hZ.1
        refine hx ⟨hx'b, ?_⟩
        show e (C.graph x') ∈ E
        rw [← hgraph x' (hha hx'b)]
        exact hE'
      rw [indicator_of_notMem hx, indicator_of_notMem hnE, zero_mul]

/-! ## Smooth domains are Lipschitz domains -/

private theorem frontier_domainInner (D : SmoothDomain (n + 1)) :
    frontier (domainInner D) = (euclideanSpaceEquiv (n + 1)).symm ⁻¹' D.boundary := by
  have h := (euclideanSpaceEquiv (n + 1)).symm.toHomeomorph.preimage_frontier D.inner
  rw [D.frontier_inner] at h
  exact h.symm

/-- A Lipschitz chart of `Ω` at each boundary point. -/
private theorem exists_chart_at (D : SmoothDomain (n + 1)) {p : Fin (n + 1) → ℝ}
    (hp : p ∈ frontier (domainInner D)) :
    ∃ c : LipschitzChart n, p ∈ c.Z ∧ domainInner D ∩ c.Z = c.region ∩ c.Z ∧
      ∀ E, MeasurableSet E → E ⊆ c.Z →
        D.surfaceMeasure (euclideanSpaceEquiv (n + 1) ⁻¹' E) =
          ∫⁻ x', E.indicator 1 (c.graphMap x') * ENNReal.ofReal (graphArea c.φ x') := by
  rw [frontier_domainInner] at hp
  set ζ := (euclideanSpaceEquiv (n + 1)).symm p
  have hg : gradient D.ρ ζ ≠ 0 := D.gradient_ne_zero ζ hp
  obtain ⟨k, hk⟩ : ∃ k, gradient D.ρ ζ k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (by ext k; simp [hcon k])
  obtain ⟨C, hCx, hCt⟩ := D.exists_graphChart hp hk
  obtain ⟨c, hcZ, hc1, hc2⟩ := exists_chart C
  refine ⟨c, ?_, hc1, hc2⟩
  rw [hcZ]
  have h1 : (fun l => p (k.succAbove l)) = C.x₀ := by rw [hCx]; rfl
  have h2 : p k = C.t₀ := by rw [hCt]; rfl
  show (fun l => p (k.succAbove l)) ∈ ball C.x₀ (C.a / 2) ∧ p k ∈ Ioo (C.t₀ - C.b) (C.t₀ + C.b)
  rw [h1, h2]
  exact ⟨mem_ball_self (half_pos C.a_pos), by linarith [C.b_pos], by linarith [C.b_pos]⟩

namespace SmoothDomain

/-- **Finitely many Lipschitz charts of a smooth domain cover its boundary**, and in each of them
the surface measure of the smooth domain is the image of `√(1 + |∇φ|²) dx'`. -/
theorem exists_lipschitzCharts (D : SmoothDomain (n + 1)) :
    ∃ (N : ℕ) (c : Fin N → LipschitzChart n),
      (∀ i, domainInner D ∩ (c i).Z = (c i).region ∩ (c i).Z) ∧
      frontier (domainInner D) ⊆ ⋃ i, (c i).Z ∧
      ∀ i E, MeasurableSet E → E ⊆ (c i).Z →
        D.surfaceMeasure (euclideanSpaceEquiv (n + 1) ⁻¹' E) =
          ∫⁻ x', E.indicator 1 ((c i).graphMap x') * ENNReal.ofReal (graphArea (c i).φ x') := by
  have hK : IsCompact (frontier (domainInner D)) :=
    (isCompact_closure_domainInner D).of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose cp hcp using fun p : frontier (domainInner D) => exists_chart_at D p.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p => (cp p).Z) (fun p => (cp p).isOpen_Z)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, (hcp ⟨p, hp⟩).1⟩
  refine ⟨t.card, fun i => cp (t.equivFin.symm i).1, fun i => (hcp _).2.1, fun p hp => ?_,
    fun i => (hcp _).2.2⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
  refine mem_iUnion.2 ⟨t.equivFin ⟨q, hq⟩, ?_⟩
  show p ∈ (cp (t.equivFin.symm (t.equivFin ⟨q, hq⟩)).1).Z
  rw [Equiv.symm_apply_apply]
  exact hpq

/-- **A smooth domain is a Lipschitz domain**: `Ω = {ρ < 0}`, read in the coordinates
`Fin (n + 1) → ℝ`, with the charts of `exists_lipschitzCharts`. -/
def toLipschitzDomain (D : SmoothDomain (n + 1)) : LipschitzDomain n :=
  LipschitzDomain.ofCharts (isOpen_domainInner D)
    ((isCompact_closure_domainInner D).isBounded.subset subset_closure)
    D.exists_lipschitzCharts.choose_spec.choose D.exists_lipschitzCharts.choose_spec.choose_spec.1
    D.exists_lipschitzCharts.choose_spec.choose_spec.2.1

@[simp]
theorem toLipschitzDomain_Ω (D : SmoothDomain (n + 1)) : D.toLipschitzDomain.Ω = domainInner D :=
  rfl

end SmoothDomain

/-! ## The boundary measure is the surface measure -/

/-- Two measures carried by the boundary of a Lipschitz domain agree once they agree on the
measurable sets inside each chart: decompose along the disjoint pieces `Bᵢ`. -/
private theorem ext_of_chart (L : LipschitzDomain n) {μ ν : Measure (Fin (n + 1) → ℝ)}
    (hμ : μ (frontier L.Ω)ᶜ = 0) (hν : ν (frontier L.Ω)ᶜ = 0)
    (h : ∀ i E, MeasurableSet E → E ⊆ (L.chart i).Z → μ E = ν E) : μ = ν := by
  have key : ∀ m : Measure (Fin (n + 1) → ℝ), m (frontier L.Ω)ᶜ = 0 → ∀ E, MeasurableSet E →
      m E = ∑ i, m (L.piece i ∩ E) := by
    intro m hm E hE
    rw [← lintegral_indicator_one hE]
    have hae : ∀ᵐ y ∂m, E.indicator (1 : (Fin (n + 1) → ℝ) → ENNReal) y =
        ∑ i, (L.piece i).indicator (E.indicator 1) y := by
      refine ae_iff.2 (measure_mono_null ?_ hm)
      intro y hy hyf
      exact hy (L.sum_indicator_piece hyf _).symm
    rw [lintegral_congr_ae hae, lintegral_finsetSum _ fun i _ =>
      (measurable_one.indicator hE).indicator (L.measurableSet_piece i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [indicator_indicator, lintegral_indicator_one ((L.measurableSet_piece i).inter hE)]
  ext E hE
  rw [key μ hμ E hE, key ν hν E hE]
  exact Finset.sum_congr rfl fun i _ => h i _ ((L.measurableSet_piece i).inter hE)
    (inter_subset_left.trans (L.piece_subset_Z i))

namespace SmoothDomain

/-- **The boundary measure of a smooth domain is its surface measure**: `σ` of
`toLipschitzDomain` is the image of `D.surfaceMeasure` in the coordinates `Fin (n + 1) → ℝ`. -/
theorem boundaryMeasure_toLipschitzDomain (D : SmoothDomain (n + 1)) :
    D.toLipschitzDomain.boundaryMeasure = D.surfaceMeasure.map (euclideanSpaceEquiv (n + 1)) := by
  set L := D.toLipschitzDomain
  have hspec := D.exists_lipschitzCharts.choose_spec.choose_spec
  refine ext_of_chart L L.boundaryMeasure_compl_frontier ?_ fun i E hE hEZ => ?_
  · rw [Measure.map_apply (euclideanSpaceEquiv (n + 1)).continuous.measurable
      isClosed_frontier.measurableSet.compl]
    have hpre : euclideanSpaceEquiv (n + 1) ⁻¹' (frontier L.Ω)ᶜ = D.boundaryᶜ := by
      show euclideanSpaceEquiv (n + 1) ⁻¹' (frontier (domainInner D))ᶜ = _
      rw [frontier_domainInner]
      ext ζ
      simp
    rw [hpre]
    exact D.surfaceMeasure_compl_boundary
  · rw [Measure.map_apply (euclideanSpaceEquiv (n + 1)).continuous.measurable hE,
      hspec.2.2 i E hE hEZ, ← lintegral_indicator_one hE,
      L.lintegral_boundaryMeasure_chart (L.chart i) (L.inter_eq i) (measurable_one.indicator hE)
        fun y hy => indicator_of_notMem (fun h => hy (hEZ h)) _]
    rfl

/-- `∫ f dσ = ∫ f dσ_smooth` on a smooth domain. -/
theorem integral_boundaryMeasure_toLipschitzDomain (D : SmoothDomain (n + 1)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (Fin (n + 1) → ℝ) → F) :
    ∫ y, f y ∂D.toLipschitzDomain.boundaryMeasure =
      ∫ ζ, f (euclideanSpaceEquiv (n + 1) ζ) ∂D.surfaceMeasure := by
  have hme : MeasurableEmbedding (euclideanSpaceEquiv (n + 1)) :=
    (euclideanSpaceEquiv (n + 1)).toHomeomorph.measurableEmbedding
  rw [D.boundaryMeasure_toLipschitzDomain, hme.integral_map]

end SmoothDomain

/-- **The boundary measure of any Lipschitz structure on a smooth domain is its surface
measure.** -/
theorem LipschitzDomain.boundaryMeasure_eq_map_surfaceMeasure (L : LipschitzDomain n)
    (D : SmoothDomain (n + 1)) (hL : L.Ω = domainInner D) :
    L.boundaryMeasure = D.surfaceMeasure.map (euclideanSpaceEquiv (n + 1)) := by
  rw [L.boundaryMeasure_eq D.toLipschitzDomain hL, D.boundaryMeasure_toLipschitzDomain]

end ClassicalAnalysis
