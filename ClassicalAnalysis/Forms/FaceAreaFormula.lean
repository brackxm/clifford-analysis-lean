/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.FaceArea
public import ClassicalAnalysis.SmoothDomain.GraphChart

/-!
# The area formula on a face lying in the boundary of a smooth domain

Plan item 7, stage 1: for a singular `n`-cube `τ` of
`ℝ^{n+1}` whose image lies in the boundary `{ρ = 0}` of a `SmoothDomain (n + 1)`, the area element
`|N^τ| = √det(DτᵀDτ)` of `ClassicalAnalysis/Forms/FaceArea.lean` is the density of the surface
measure `σ` on the face:

* `sum_gradient_mul_fderiv_eq_zero` — **the face is tangent**: `∇ρ(τ u) ⊥ ∂ₗτ(u)` where `ρ ∘ τ = 0`
  on a set with unique derivatives at `u`;
* `abs_faceNormal_mul_div_eq_faceArea` — `|N_k| |∇ρ| / |∂ₖρ| = |N|` on the face: `N` and `∇ρ` are
  both orthogonal to the `n` columns of `Dτ`, so parallel (the equality case of Cauchy–Schwarz);
  and the projection of the face off the slot `k` has Jacobian `|N_k|`;
* `SmoothDomain.surfaceMeasure_image_face` — **the area formula on a face**:
  `σ(τ(A)) = ∫_A |N^τ(u)| du` for every Borel `A` of a set `s` with unique derivatives on which `τ`
  is injective, continuous, differentiable and maps into `∂Ω`: near each point of the face `∂Ω` is a
  graph over a coordinate hyperplane (`ClassicalAnalysis/SmoothDomain/GraphChart.lean`), with
  `dσ = |∇ρ| / |∂ₖρ| dx'`, and the change of variables of the projected face, with Jacobian `|N_k|`,
  gives `|N_k| |∇ρ| / |∂ₖρ| = |N|`; the charts are glued by a countable cover;
* `SmoothDomain.setIntegral_surfaceMeasure_face` — **`∫_{Iⁿ} f(τ u) |N^τ(u)| du = ∫_{τ(Iⁿ)} f dσ`**
  for a singular cube injective on `Iⁿ` with `τ(Iⁿ) ⊆ ∂Ω` and `f` continuous on the face.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace

namespace ClassicalAnalysis

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The equality case of Cauchy–Schwarz, coordinatewise**: if `⟨a, b⟩² = |a|²|b|²` then
`a_k² |b|² = b_k² |a|²` for every `k`. -/
private theorem sq_mul_sum_sq_eq_of_sum_mul_sq {m : ℕ} {a b : Fin m → ℝ}
    (h : (∑ r, a r * b r) ^ 2 = (∑ r, a r ^ 2) * ∑ r, b r ^ 2) (k : Fin m) :
    a k ^ 2 * ∑ r, b r ^ 2 = b k ^ 2 * ∑ r, a r ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ r, b r ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ r, a r * b r := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ r, a r ^ 2 := ⟨_, rfl⟩
  rw [← hB, ← hS, ← hA] at h
  rw [← hB, ← hA]
  have hB0' : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun r _ => sq_nonneg (b r)
  rcases hB0'.eq_or_lt with hB0 | hBpos
  · have hb : ∀ r, b r = 0 := fun r => by
      have h0 : ∑ r, b r ^ 2 = 0 := by rw [← hB]; exact hB0.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (b r)).1 h0 r
        (Finset.mem_univ r)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [← hB0, hb k]; ring
  · obtain ⟨c, hc⟩ : ∃ c, c = S / B := ⟨_, rfl⟩
    have hcB : c * B = S := by rw [hc]; exact div_mul_cancel₀ S hBpos.ne'
    have hA' : A = c ^ 2 * B := by
      refine mul_right_cancel₀ hBpos.ne' ?_
      rw [← h, ← hcB]; ring
    have hd : ∑ r, (a r - c * b r) ^ 2 = 0 := by
      have e : ∑ r, (a r - c * b r) ^ 2 = A - 2 * c * S + c ^ 2 * B := by
        rw [hA, hS, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [e, hA', ← hcB]; ring
    have hak : ∀ r, a r = c * b r := fun r => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (a r - c * b r)).1 hd r
        (Finset.mem_univ r)
      linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
    rw [hA', hak k]; ring

/-- **The face is tangent to `∂Ω`**: if `ρ ∘ τ = 0` on `s` and `s` has unique derivatives at
`u ∈ s`, then `∇ρ(τ u)` is orthogonal to every column `∂ₗτ(u)`. -/
theorem sum_gradient_mul_fderiv_eq_zero (D : SmoothDomain (n + 1))
    {τ : (Fin n → ℝ) → Fin (n + 1) → ℝ} {s : Set (Fin n → ℝ)} {u : Fin n → ℝ} (hu : u ∈ s)
    (hs : UniqueDiffWithinAt ℝ s u) (hτ : DifferentiableAt ℝ τ u)
    (hbd : ∀ v ∈ s, D.ρ ((euclideanSpaceEquiv (n + 1)).symm (τ v)) = 0) (l : Fin n) :
    ∑ r, gradient D.ρ ((euclideanSpaceEquiv (n + 1)).symm (τ u)) r *
      fderiv ℝ τ u (Pi.single l 1) r = 0 := by
  set y := (euclideanSpaceEquiv (n + 1)).symm (τ u)
  have hψ : HasFDerivAt (fun v => D.ρ ((euclideanSpaceEquiv (n + 1)).symm (τ v)))
      ((fderiv ℝ D.ρ y).comp (((euclideanSpaceEquiv (n + 1)).symm :
        (Fin (n + 1) → ℝ) →L[ℝ] E).comp (fderiv ℝ τ u))) u :=
    (D.differentiable y).hasFDerivAt.comp u
      ((euclideanSpaceEquiv (n + 1)).symm.hasFDerivAt.comp u hτ.hasFDerivAt)
  have h0 : HasFDerivWithinAt (fun v => D.ρ ((euclideanSpaceEquiv (n + 1)).symm (τ v)))
      (0 : (Fin n → ℝ) →L[ℝ] ℝ) s u :=
    (hasFDerivWithinAt_const (0 : ℝ) u s).congr (fun v hv => hbd v hv) (hbd u hu)
  have heq := hs.eq hψ.hasFDerivWithinAt h0
  have h1 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single l 1)) heq
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    zero_apply] at h1
  rw [← h1, show fderiv ℝ D.ρ y = toDual ℝ E (gradient D.ρ y) by
    rw [gradient, LinearIsometryEquiv.apply_symm_apply], InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

/-- **`|N_k| |∇ρ| / |∂ₖρ| = |N|`** on a face tangent to `∇ρ`: the normal of the face and the
gradient are both orthogonal to the columns of `Dτ`. -/
theorem abs_faceNormal_mul_div_eq_faceArea (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ) (u : Fin n → ℝ)
    {b : Fin (n + 1) → ℝ} (hb : ∀ l, ∑ r, b r * fderiv ℝ τ u (Pi.single l 1) r = 0)
    {k : Fin (n + 1)} (hbk : b k ≠ 0) :
    |faceNormal τ u k| * (√(∑ r, b r ^ 2) / |b k|) = faceArea τ u := by
  have hw : ∀ l, ∑ r, b r * faceJacobian τ u r l = 0 := fun l => by
    simpa [faceJacobian] using hb l
  have h1 := sum_mul_crossNormal_sq hw
  rw [← sum_crossNormal_sq] at h1
  simp_rw [← faceNormal_eq_crossNormal] at h1
  have h2 := sq_mul_sum_sq_eq_of_sum_mul_sq h1 k
  rw [faceArea_eq_sqrt_sum_faceNormal_sq]
  have hk : 0 < |b k| := abs_pos.2 hbk
  rw [mul_div_assoc', div_eq_iff hk.ne', ← Real.sqrt_sq_eq_abs (faceNormal τ u k),
    ← Real.sqrt_sq_eq_abs (b k), ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul
      (Finset.sum_nonneg fun r _ => sq_nonneg _), mul_comm (∑ r, faceNormal τ u r ^ 2), h2]

/-- The projection `v ↦ (v (k.succAbove l))ₗ` off the slot `k`. -/
private def dropCLM (k : Fin (n + 1)) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (k.succAbove l)

/-- **The projected face has Jacobian `|N_k|`**. -/
private theorem abs_det_dropCLM_comp (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ) (u : Fin n → ℝ)
    (k : Fin (n + 1)) : |((dropCLM k).comp (fderiv ℝ τ u)).det| = |faceNormal τ u k| := by
  have hM : LinearMap.toMatrix' (((dropCLM k).comp (fderiv ℝ τ u) :
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      Matrix.transpose (Matrix.of fun a l => fderiv ℝ τ u (Pi.single a 1) (k.succAbove l)) := by
    ext i j
    simp [LinearMap.toMatrix'_apply, dropCLM]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', hM, Matrix.det_transpose, faceNormal,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

namespace SmoothDomain

variable (D : SmoothDomain (n + 1))

/-- The local form of the area formula: near each point of the face, in a graph chart. -/
private theorem exists_isOpen_surfaceMeasure_image_face {τ : (Fin n → ℝ) → Fin (n + 1) → ℝ}
    {s : Set (Fin n → ℝ)} (hs : UniqueDiffOn ℝ s) (hτc : ContinuousOn τ s)
    (hτd : ∀ u ∈ s, DifferentiableAt ℝ τ u) (hinj : InjOn τ s)
    (hbd : ∀ u ∈ s, D.ρ ((euclideanSpaceEquiv (n + 1)).symm (τ u)) = 0) {u₀ : Fin n → ℝ}
    (hu₀ : u₀ ∈ s) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ u₀ ∈ U ∧ ∀ B : Set (Fin n → ℝ), MeasurableSet B →
      B ⊆ s ∩ U → D.surfaceMeasure ((fun u => (euclideanSpaceEquiv (n + 1)).symm (τ u)) '' B) =
        ∫⁻ u in B, ENNReal.ofReal (faceArea τ u) := by
  set F : (Fin n → ℝ) → E := fun u => (euclideanSpaceEquiv (n + 1)).symm (τ u) with hF
  have hFc : ContinuousOn F s := (euclideanSpaceEquiv (n + 1)).symm.continuous.comp_continuousOn hτc
  have hFinj : InjOn F s := fun u hu v hv h =>
    hinj hu hv ((euclideanSpaceEquiv (n + 1)).symm.injective h)
  set p := F u₀
  have hp : D.ρ p = 0 := hbd u₀ hu₀
  obtain ⟨k, hk⟩ : ∃ k, gradient D.ρ p k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact D.gradient_ne_zero p hp (by ext k; simpa using hall k)
  obtain ⟨C, hCx, hCt⟩ := exists_graphChart hp hk
  set W : Set E := {y | coordDrop k y ∈ ball C.x₀ (C.a / 2) ∧
    y k ∈ Ioo (C.t₀ - C.b) (C.t₀ + C.b)}
  have hW : IsOpen W :=
    (isOpen_ball.preimage (continuous_coordDrop k)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) k))
  have hpW : p ∈ W := ⟨by rw [hCx]; exact mem_ball_self (by linarith [C.a_pos]),
    by rw [hCt]; exact ⟨by linarith [C.b_pos], by linarith [C.b_pos]⟩⟩
  obtain ⟨U, hUo, hUeq⟩ := continuousOn_iff'.1 hFc W hW
  have hu₀U : u₀ ∈ U := by
    have : u₀ ∈ F ⁻¹' W ∩ s := ⟨hpW, hu₀⟩
    rw [hUeq] at this; exact this.1
  refine ⟨U, hUo, hu₀U, fun B hB hBsU => ?_⟩
  have ha2 : C.a / 2 < C.a := by linarith [C.a_pos]
  have hFW : ∀ u ∈ B, F u ∈ W := fun u hu => by
    have : u ∈ U ∩ s := ⟨(hBsU hu).2, (hBsU hu).1⟩
    rw [← hUeq] at this; exact this.1
  set f : (Fin n → ℝ) → (Fin n → ℝ) := fun u => dropCLM k (τ u) with hf
  have hfF : ∀ u, f u = coordDrop k (F u) := fun u => rfl
  have hFgraph : ∀ u ∈ B, F u = C.graph (f u) := fun u hu => by
    rw [hfF]
    exact C.eq_graph_of_mem_box (hbd u (hBsU hu).1)
      ⟨ball_subset_ball ha2.le (hFW u hu).1, (hFW u hu).2⟩
  have hfinj : InjOn f B := fun u hu v hv h =>
    hFinj (hBsU hu).1 (hBsU hv).1 (by rw [hFgraph u hu, hFgraph v hv, h])
  have hfc : ContinuousOn f B :=
    ((continuous_coordDrop k).comp_continuousOn hFc).mono fun u hu => (hBsU hu).1
  have hfB : MeasurableSet (f '' B) := hB.image_of_continuousOn_injOn hfc hfinj
  have himg : F '' B = C.graph '' (f '' B) := by
    rw [image_image]
    exact image_congr fun u hu => hFgraph u hu
  have hfball : f '' B ⊆ closedBall C.x₀ (C.a / 2) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ball_subset_closedBall (hFW u hu).1
  have hderiv : ∀ u ∈ B, HasFDerivWithinAt f ((dropCLM k).comp (fderiv ℝ τ u)) B u :=
    fun u hu => ((dropCLM k).hasFDerivAt.comp u (hτd u (hBsU hu).1).hasFDerivAt).hasFDerivWithinAt
  rw [himg, C.surfaceMeasure_image_graph hfB hfball,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB hderiv hfinj]
  refine setLIntegral_congr_fun hB fun u hu => ?_
  rw [abs_det_dropCLM_comp, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have hgr : C.graph (f u) = F u := (hFgraph u hu).symm
  have hbox : F u ∈ C.box := ⟨ball_subset_ball ha2.le (hFW u hu).1, (hFW u hu).2⟩
  have hbk : gradient D.ρ (F u) k ≠ 0 := by
    have hs' := C.abs_slope_ge (ball_subset_closedBall hbox.1) (Ioo_subset_Icc_self hbox.2)
    rw [coordIns_coordDrop] at hs'
    exact abs_pos.1 (lt_of_lt_of_le C.c_pos hs')
  have htan := sum_gradient_mul_fderiv_eq_zero D (hBsU hu).1 (hs u (hBsU hu).1)
    (hτd u (hBsU hu).1) hbd
  rw [GraphChart.density, hgr, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact abs_faceNormal_mul_div_eq_faceArea τ u htan hbk

/-- **The area formula on a face lying in `∂Ω`**: for `τ` continuous, injective and
differentiable on a set `s` with unique derivatives, `τ(s) ⊆ ∂Ω`, and every Borel `A ⊆ s`,
`σ(τ(A)) = ∫_A |N^τ(u)| du`, `|N^τ| = √det(DτᵀDτ)` the area element of the face. -/
theorem surfaceMeasure_image_face {τ : (Fin n → ℝ) → Fin (n + 1) → ℝ} {s : Set (Fin n → ℝ)}
    (hs : UniqueDiffOn ℝ s) (hτc : ContinuousOn τ s) (hτd : ∀ u ∈ s, DifferentiableAt ℝ τ u)
    (hinj : InjOn τ s) (hbd : ∀ u ∈ s, D.ρ ((euclideanSpaceEquiv (n + 1)).symm (τ u)) = 0)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hAs : A ⊆ s) :
    D.surfaceMeasure ((fun u => (euclideanSpaceEquiv (n + 1)).symm (τ u)) '' A) =
      ∫⁻ u in A, ENNReal.ofReal (faceArea τ u) := by
  set F : (Fin n → ℝ) → E := fun u => (euclideanSpaceEquiv (n + 1)).symm (τ u) with hF
  have hFc : ContinuousOn F s := (euclideanSpaceEquiv (n + 1)).symm.continuous.comp_continuousOn hτc
  have hFinj : InjOn F s := fun u hu v hv h =>
    hinj hu hv ((euclideanSpaceEquiv (n + 1)).symm.injective h)
  have hloc : ∀ u ∈ s, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ u ∈ U ∧ ∀ B : Set (Fin n → ℝ),
      MeasurableSet B → B ⊆ s ∩ U → D.surfaceMeasure (F '' B) =
        ∫⁻ u in B, ENNReal.ofReal (faceArea τ u) := fun u hu =>
    D.exists_isOpen_surfaceMeasure_image_face hs hτc hτd hinj hbd hu
  choose! U hUo hUmem hUmeas using hloc
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun u : s => U u)
    fun u => hUo u u.2
  have hsT : s ⊆ ⋃ i ∈ T, U (i : Fin n → ℝ) := fun u hu => by
    rw [hTU]; exact mem_iUnion.2 ⟨⟨u, hu⟩, hUmem u hu⟩
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · have hA0 : A = ∅ := by
      refine eq_empty_of_subset_empty fun u hu => ?_
      have := hsT (hAs hu)
      simp [hT0] at this
    simp [hA0]
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  set V : ℕ → Set (Fin n → ℝ) := fun i => U (e i : Fin n → ℝ)
  have hVm : ∀ i, MeasurableSet (V i) := fun i => (hUo _ (e i).2).measurableSet
  have hsV : s ⊆ ⋃ i, V i := fun u hu => by
    obtain ⟨i, hi, hui⟩ := mem_iUnion₂.1 (hsT hu)
    rw [he] at hi
    obtain ⟨j, rfl⟩ := hi
    exact mem_iUnion.2 ⟨j, hui⟩
  set Ai : ℕ → Set (Fin n → ℝ) := fun i => A ∩ disjointed V i
  have hAim : ∀ i, MeasurableSet (Ai i) := fun i => hA.inter (MeasurableSet.disjointed hVm i)
  have hAid : Pairwise (Function.onFun Disjoint Ai) := fun i j hij =>
    ((disjoint_disjointed V hij).mono inter_subset_right inter_subset_right)
  have hAU : A = ⋃ i, Ai i := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 (hAs.trans hsV)]
  have hAis : ∀ i, Ai i ⊆ s ∩ U (e i : Fin n → ℝ) := fun i u hu =>
    ⟨hAs hu.1, disjointed_subset V i hu.2⟩
  have himd : Pairwise (Function.onFun Disjoint fun i => F '' Ai i) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have := hFinj (hAis j hv).1 (hAis i hu).1 hvu
    subst this
    exact disjoint_left.1 (hAid hij) hu hv
  have himm : ∀ i, MeasurableSet (F '' Ai i) := fun i =>
    (hAim i).image_of_continuousOn_injOn (hFc.mono fun u hu => (hAis i hu).1)
      (hFinj.mono fun u hu => (hAis i hu).1)
  calc D.surfaceMeasure (F '' A) = D.surfaceMeasure (⋃ i, F '' Ai i) := by
        rw [← image_iUnion, ← hAU]
    _ = ∑' i, D.surfaceMeasure (F '' Ai i) := measure_iUnion himd himm
    _ = ∑' i, ∫⁻ u in Ai i, ENNReal.ofReal (faceArea τ u) :=
        tsum_congr fun i => hUmeas _ (e i).2 _ (hAim i) (hAis i)
    _ = ∫⁻ u in A, ENNReal.ofReal (faceArea τ u) := by
        rw [hAU, lintegral_iUnion hAim hAid]

private theorem uniqueDiffOn_cubeSet (n : ℕ) : UniqueDiffOn ℝ (cubeSet n) := by
  refine uniqueDiffOn_convex (convex_Icc 0 1) ⟨fun _ => 1 / 2, ?_⟩
  refine interior_maximal (t := Set.pi univ fun _ => Ioo (0 : ℝ) 1) (fun x hx => ?_)
    (isOpen_set_pi (Set.finite_univ : (univ : Set (Fin n)).Finite) fun _ _ => isOpen_Ioo) ?_
  · exact ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩
  · exact fun i _ => ⟨by norm_num, by norm_num⟩

private theorem continuous_faceArea {τ : (Fin n → ℝ) → Fin (n + 1) → ℝ} (hτ : ContDiff ℝ 1 τ) :
    Continuous (faceArea τ) := by
  have hd : ∀ v, Continuous fun u => fderiv ℝ τ u v := fun v =>
    (hτ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine Real.continuous_sqrt.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun k => continuous_pi fun l => ?_
  simp only [Matrix.of_apply]
  exact continuous_finsetSum _ fun r _ => ((continuous_apply r).comp (hd _)).mul
    ((continuous_apply r).comp (hd _))

/-- **The area formula on a face, as integrals**: for a singular `n`-cube `τ` injective on `Iⁿ` with
`τ(Iⁿ) ⊆ ∂Ω` and `f` continuous on the face,
`∫_{τ(Iⁿ)} f dσ = ∫_{Iⁿ} |N^τ(u)| f(τ u) du`. -/
theorem setIntegral_surfaceMeasure_face {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (τ : SingularCube (Fin (n + 1) → ℝ) n) (hinj : InjOn τ.1 (cubeSet n))
    (hbd : ∀ u ∈ cubeSet n, D.ρ ((euclideanSpaceEquiv (n + 1)).symm (τ.1 u)) = 0) {f : E → G}
    (hf : ContinuousOn f ((fun u => (euclideanSpaceEquiv (n + 1)).symm (τ.1 u)) '' cubeSet n)) :
    ∫ y in (fun u => (euclideanSpaceEquiv (n + 1)).symm (τ.1 u)) '' cubeSet n, f y
        ∂D.surfaceMeasure =
      ∫ u in cubeSet n, faceArea τ.1 u • f ((euclideanSpaceEquiv (n + 1)).symm (τ.1 u)) := by
  set F : (Fin n → ℝ) → E := fun u => (euclideanSpaceEquiv (n + 1)).symm (τ.1 u) with hF
  have hτc : Continuous τ.1 := τ.2.continuous
  have hFc : Continuous F := (euclideanSpaceEquiv (n + 1)).symm.continuous.comp hτc
  have hτ1 : ContDiff ℝ 1 τ.1 := τ.2.of_le (by norm_num)
  have harea : Measurable fun u => (faceArea τ.1 u).toNNReal :=
    (continuous_faceArea hτ1).measurable.real_toNNReal
  set ν := (volume.restrict (cubeSet n)).withDensity fun u => ((faceArea τ.1 u).toNNReal : ENNReal)
  have hmeas : D.surfaceMeasure.restrict (F '' cubeSet n) = ν.map F := by
    ext T hT
    rw [Measure.restrict_apply hT, Measure.map_apply hFc.measurable hT,
      withDensity_apply _ (hFc.measurable hT), Measure.restrict_restrict (hFc.measurable hT),
      ← image_preimage_inter]
    exact D.surfaceMeasure_image_face (uniqueDiffOn_cubeSet n) hτc.continuousOn
      (fun u _ => (τ.2.differentiable (by norm_num)).differentiableAt) hinj hbd
      ((hFc.measurable hT).inter (measurableSet_cubeSet n)) inter_subset_right
  have hFI : MeasurableSet (F '' cubeSet n) :=
    ((isCompact_cubeSet n).image hFc).isClosed.measurableSet
  have hfm : AEStronglyMeasurable f (ν.map F) := by
    rw [← hmeas]; exact hf.aestronglyMeasurable hFI
  rw [hmeas, integral_map hFc.aemeasurable hfm, integral_withDensity_eq_integral_smul harea]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (Real.sqrt_nonneg _), faceArea]
  rfl

end SmoothDomain

end ClassicalAnalysis
