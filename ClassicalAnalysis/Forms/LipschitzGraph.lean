/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.CubeDivergence
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The divergence theorem above a Lipschitz graph

Plan item 7, stage 2: the local model of a Lipschitz domain,
the region `{x_k > φ(x')}` above the graph of a Lipschitz function `φ : ℝⁿ → ℝ`, `x'` the coordinates
off the slot `k`, and the divergence theorem there for a `C¹` field with compact support:

`∫_{x_k > φ(x')} div V = ∫_{ℝⁿ} (∑ₗ ∂ₗφ(x') V_{k(l)}(x', φ(x')) − V_k(x', φ(x'))) dx'`,

`k(l)` the `l`-th slot off `k`, `∂ₗφ` existing almost everywhere by Rademacher's theorem
(`LipschitzWith.ae_differentiableAt`). The integrand is `⟨V, (∇φ, −1)⟩` at the graph point, the flux
through the graph for the area element `√(1 + |∇φ|²) dx'` and the outward normal
`(∇φ, −1)/√(1 + |∇φ|²)`.

* `graphPoint k φ x'` — the point `(x', φ(x'))`, `φ(x')` in the slot `k`; `epigraphSet k φ` — the
  region above the graph; `graphPartial φ x' l = ∂ₗφ(x')` (`fderiv`, so `0` off the a.e. set where
  `φ` is differentiable); `graphFlux k φ V x'` — the flux density;
* `abs_graphPartial_le` — `|∂ₗφ| ≤ L` for an `L`-Lipschitz `φ`;
* `integral_lineDeriv_eq_zero` — `∫ ∂ᵥW = 0` for a Lipschitz `W` with compact support, from mathlib's
  integration by parts for line derivatives of Lipschitz functions;
* `setIntegral_epigraphSet_familyDiv` — **the divergence theorem above a Lipschitz graph**.
* `graphArea`, `graphNormal` — the area element `√(1 + |∇φ|²)` and the unit outward normal
  `(∇φ, −1)/√(1 + |∇φ|²)`; `graphFlux_eq_graphArea_smul` — the flux density is `⟨V, ν⟩ √(1 + |∇φ|²)`.

The proof is Fubini and the fundamental theorem of calculus in the sheared coordinates
`(x', s) ↦ (x', φ(x') + s)`, in which the region is `s > 0`: the vertical term integrates to
`−V_k` on the graph, and for each horizontal slot the chain rule at the points of differentiability
of `φ`, `∂ₗ[V_{k(l)}(x', φ(x') + s)] = ∂_{k(l)}V_{k(l)} + ∂ₗφ ∂_k V_{k(l)}`, with
`∫ ∂ₗ[…] dx' = 0`, moves the horizontal derivative onto the graph. No mollification of `φ` and no
approximation of the region by piecewise-smooth domains is needed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The graph and the region above it -/

/-- The point `(x', φ(x'))` of `ℝ^{n+1}`, `φ(x')` in the slot `k`. -/
def graphPoint (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth k (φ x') x'

/-- The region `{x_k > φ(x')}` above the graph of `φ`, `x'` the coordinates off the slot `k`. -/
def epigraphSet (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | φ (fun l => x (k.succAbove l)) < x k}

/-- The partial derivative `∂ₗφ(x')`, through `fderiv` (`0` where `φ` is not differentiable). -/
def graphPartial (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) (l : Fin n) : ℝ :=
  fderiv ℝ φ x' (Pi.single l 1)

/-- **The flux density through the graph**, `⟨V, (∇φ, −1)⟩` at `(x', φ(x'))`:
`∑ₗ ∂ₗφ(x') V_{k(l)} − V_k`. -/
def graphFlux (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F)
    (x' : Fin n → ℝ) : F :=
  ∑ l, graphPartial φ x' l • V (k.succAbove l) (graphPoint k φ x') - V k (graphPoint k φ x')

theorem isOpen_epigraphSet (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) :
    IsOpen (epigraphSet k φ) :=
  isOpen_lt (hφ.comp (continuous_pi fun _ => continuous_apply _)) (continuous_apply k)

theorem measurableSet_epigraphSet (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) :
    MeasurableSet (epigraphSet k φ) :=
  (isOpen_epigraphSet k hφ).measurableSet

theorem continuous_graphPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) :
    Continuous (graphPoint k φ) :=
  Continuous.finInsertNth (A := fun _ => ℝ) k hφ continuous_id

theorem measurable_graphPartial (φ : (Fin n → ℝ) → ℝ) (l : Fin n) :
    Measurable fun x' => graphPartial φ x' l :=
  measurable_fderiv_apply_const ℝ φ _

/-- `|∂ₗφ| ≤ L` for an `L`-Lipschitz `φ`. -/
theorem abs_graphPartial_le {φ : (Fin n → ℝ) → ℝ} {L : NNReal} (hφ : LipschitzWith L φ)
    (x' : Fin n → ℝ) (l : Fin n) : |graphPartial φ x' l| ≤ L := by
  have h := (fderiv ℝ φ x').le_opNorm (Pi.single l 1)
  have h1 : ‖(Pi.single l (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => ?_
    by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  calc |graphPartial φ x' l| = ‖fderiv ℝ φ x' (Pi.single l 1)‖ := rfl
    _ ≤ ‖fderiv ℝ φ x'‖ * 1 :=
        h.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    _ ≤ L := by rw [mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hφ

/-! ## Line derivatives of Lipschitz functions with compact support -/

/-- **`∫ ∂ᵥW = 0`** for a Lipschitz `W` with compact support: mathlib's integration by parts
`integral_lineDeriv_mul_eq` against the constant `1`. -/
theorem integral_lineDeriv_eq_zero {W : (Fin n → ℝ) → ℝ} {C : NNReal} (hW : LipschitzWith C W)
    (hc : HasCompactSupport W) (v : Fin n → ℝ) : ∫ x, lineDeriv ℝ W x v = 0 := by
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) (LipschitzWith.const (1 : ℝ))
    hW hc (-v)
  have h0 : ∀ x, lineDeriv ℝ (fun _ : Fin n → ℝ => (1 : ℝ)) x (-v) = 0 := fun x => by
    rw [((hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt (-v)).lineDeriv]; rfl
  simp only [h0, zero_mul, integral_zero, neg_neg, mul_one] at h
  exact h.symm

/-! ## The sheared coordinates -/

/-- The sheared point `(x', φ(x') + s)`, `φ(x') + s` in the slot `k`. -/
private def shearPoint (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) (s : ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.insertNth k (φ x' + s) x'

private theorem shearPoint_zero (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) :
    shearPoint k φ x' 0 = graphPoint k φ x' := by
  simp [shearPoint, graphPoint]

private theorem shearPoint_apply_self (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ)
    (s : ℝ) : shearPoint k φ x' s k = φ x' + s := by
  simp [shearPoint]

private theorem shearPoint_apply_succAbove (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ)
    (x' : Fin n → ℝ) (s : ℝ) (l : Fin n) : shearPoint k φ x' s (k.succAbove l) = x' l := by
  simp [shearPoint]

/-- The inverse of the shear, `y ↦ (y', y_k − φ(y'))`. -/
private def shearInv (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (y : Fin (n + 1) → ℝ) :
    (Fin n → ℝ) × ℝ :=
  ((fun l => y (k.succAbove l)), y k - φ (fun l => y (k.succAbove l)))

private theorem shearInv_shearPoint (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ)
    (s : ℝ) : shearInv k φ (shearPoint k φ x' s) = (x', s) := by
  have h : (fun l => shearPoint k φ x' s (k.succAbove l)) = x' :=
    funext fun l => shearPoint_apply_succAbove k φ x' s l
  simp only [shearInv, h, shearPoint_apply_self, add_sub_cancel_left]

private theorem continuous_shearInv (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) :
    Continuous (shearInv k φ) := by
  have hd : Continuous fun y : Fin (n + 1) → ℝ => fun l => y (k.succAbove l) :=
    continuous_pi fun l => continuous_apply _
  exact hd.prodMk ((continuous_apply k).sub (hφ.comp hd))

private theorem continuous_shearPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) :
    Continuous fun p : (Fin n → ℝ) × ℝ => shearPoint k φ p.1 p.2 :=
  Continuous.finInsertNth (A := fun _ => ℝ) k ((hφ.comp continuous_fst).add continuous_snd)
    continuous_fst

/-- The vertical derivative of the shear: `∂ₛ(x', φ(x') + s) = e_k`. -/
private theorem hasDerivAt_shearPoint (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ)
    (s : ℝ) : HasDerivAt (shearPoint k φ x') (Pi.single k 1) s := by
  refine hasDerivAt_pi.2 fun i => ?_
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · simp only [shearPoint, Fin.insertNth_apply_same, Pi.single_eq_same]
    exact (hasDerivAt_id' s).const_add _
  · simpa [shearPoint, Fin.succAbove_ne] using hasDerivAt_const s (x' l)

/-- `insertNth k a eₗ = a e_k + e_{k(l)}`. -/
private theorem insertNth_single (k : Fin (n + 1)) (a : ℝ) (l : Fin n) :
    (Fin.insertNth k a (Pi.single l 1) : Fin (n + 1) → ℝ) =
      a • Pi.single k 1 + Pi.single (k.succAbove l) 1 := by
  funext i
  refine Fin.succAboveCases k ?_ (fun m => ?_) i
  · simp
  · by_cases hm : m = l
    · subst hm; simp
    · simp [Fin.succAbove_ne, hm]

/-- The horizontal line derivative of the sheared field at a point where `φ` is differentiable:
`∂ₗ[U(x', φ(x') + s)] = DU(e_{k(l)} + ∂ₗφ e_k)`. -/
private theorem hasLineDerivAt_comp_shearPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ}
    {U : (Fin (n + 1) → ℝ) → F} (hU : Differentiable ℝ U) {x' : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x') (s : ℝ) (l : Fin n) :
    HasLineDerivAt ℝ (fun y => U (shearPoint k φ y s))
      (fderiv ℝ U (shearPoint k φ x' s)
        (graphPartial φ x' l • Pi.single k 1 + Pi.single (k.succAbove l) 1)) x' (Pi.single l 1) := by
  have hline : HasDerivAt (fun t : ℝ => x' + t • (Pi.single l 1 : Fin n → ℝ)) (Pi.single l 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single l (1 : ℝ) : Fin n → ℝ)).const_add x'
  have hφl : HasDerivAt (fun t : ℝ => φ (x' + t • (Pi.single l 1 : Fin n → ℝ)))
      (graphPartial φ x' l) 0 := by
    exact hφ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hcurve : HasDerivAt (fun t : ℝ => shearPoint k φ (x' + t • (Pi.single l 1 : Fin n → ℝ)) s)
      (Fin.insertNth k (graphPartial φ x' l) (Pi.single l 1)) 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    refine Fin.succAboveCases k ?_ (fun m => ?_) i
    · simpa [shearPoint] using hφl.add_const s
    · have h := (hasDerivAt_pi.1 hline) m
      simpa [shearPoint] using h
  rw [insertNth_single] at hcurve
  have h := (hU (shearPoint k φ x' s)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve
    (by simp)
  exact h

/-- The shear is Lipschitz in `x'` for a Lipschitz `φ`. -/
private theorem lipschitzWith_shearPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} {L : NNReal}
    (hφ : LipschitzWith L φ) (s : ℝ) : LipschitzWith (L + 1) fun x' => shearPoint k φ x' s := by
  refine LipschitzWith.of_dist_le_mul fun x' y' => ?_
  have hd : 0 ≤ dist x' y' := dist_nonneg
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  refine Fin.succAboveCases k ?_ (fun m => ?_) i
  · simp only [shearPoint_apply_self, NNReal.coe_add, NNReal.coe_one]
    rw [dist_add_right]
    nlinarith [hφ.dist_le_mul x' y']
  · simp only [shearPoint_apply_succAbove, NNReal.coe_add, NNReal.coe_one]
    nlinarith [dist_le_pi_dist x' y' m, L.coe_nonneg]

variable {G : Type*} [NormedAddCommGroup G]

/-- A function of the sheared point with compact support in `ℝ^{n+1}` has compact support in
`(x', s)`. -/
private theorem hasCompactSupport_comp_shearPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : Continuous φ) {h : (Fin (n + 1) → ℝ) → G} (hh : HasCompactSupport h) :
    HasCompactSupport fun p : (Fin n → ℝ) × ℝ => h (shearPoint k φ p.1 p.2) := by
  refine HasCompactSupport.intro (hh.image (continuous_shearInv k hφ)) fun p hp => ?_
  by_contra hne
  exact hp ⟨_, subset_tsupport _ hne, shearInv_shearPoint k φ p.1 p.2⟩

private theorem hasCompactSupport_comp_shearPoint_left (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : Continuous φ) {h : (Fin (n + 1) → ℝ) → G} (hh : HasCompactSupport h) (s : ℝ) :
    HasCompactSupport fun x' => h (shearPoint k φ x' s) := by
  refine HasCompactSupport.intro (hh.image ((continuous_shearInv k hφ).fst)) fun x' hx' => ?_
  by_contra hne
  exact hx' ⟨_, subset_tsupport _ hne, by simp only [shearInv_shearPoint]⟩

private theorem hasCompactSupport_comp_shearPoint_right (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : Continuous φ) {h : (Fin (n + 1) → ℝ) → G} (hh : HasCompactSupport h) (x' : Fin n → ℝ) :
    HasCompactSupport fun s => h (shearPoint k φ x' s) := by
  refine HasCompactSupport.intro (hh.image ((continuous_shearInv k hφ).snd)) fun s hs => ?_
  by_contra hne
  exact hs ⟨_, subset_tsupport _ hne, by simp only [shearInv_shearPoint]⟩

variable [CompleteSpace F]

/-- **The vertical term**: `∫₀^∞ ∂ₖU(x', φ(x') + s) ds = −U(x', φ(x'))` for `U` of class `C¹`
with compact support. -/
private theorem integral_Ioi_fderiv_shearPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : Continuous φ) {U : (Fin (n + 1) → ℝ) → F} (hU : ContDiff ℝ 1 U)
    (hc : HasCompactSupport U) (x' : Fin n → ℝ) :
    ∫ s in Ioi 0, fderiv ℝ U (shearPoint k φ x' s) (Pi.single k 1) = -U (graphPoint k φ x') := by
  have hcs : Continuous (shearPoint k φ x') :=
    (continuous_shearPoint k hφ).comp (Continuous.prodMk_right x')
  have hint : Integrable fun s => fderiv ℝ U (shearPoint k φ x' s) (Pi.single k 1) :=
    (((hU.continuous_fderiv one_ne_zero).comp hcs).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_shearPoint_right k hφ (hc.fderiv_apply (𝕜 := ℝ) _) x')
  have hlim : Tendsto (fun s => U (shearPoint k φ x' s)) atTop (𝓝 0) := by
    have hK := hasCompactSupport_comp_shearPoint_right k hφ hc x'
    obtain ⟨M, hM⟩ := hK.isCompact.bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop M] with s hs
    by_contra hne
    exact absurd (hM (subset_tsupport _ (Ne.symm hne))) (not_le.2 hs)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ =>
      ((hU.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_shearPoint k φ x' s)) hint.integrableOn hlim, Function.comp_apply, shearPoint_zero, zero_sub]

/-- **The horizontal terms for one `s`**: `∫ ∂_{k(l)}U(x', φ(x') + s) dx' =
−∫ ∂ₗφ(x') ∂ₖU(x', φ(x') + s) dx'`, the chain rule at the points of differentiability of `φ` and
`∫ ∂ₗ[U(x', φ(x') + s)] dx' = 0`. -/
private theorem integral_fderiv_succAbove_shearPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ}
    {L : NNReal} (hφ : LipschitzWith L φ) {U : (Fin (n + 1) → ℝ) → F} (hU : ContDiff ℝ 1 U)
    (hc : HasCompactSupport U) (s : ℝ) (l : Fin n) :
    ∫ x', fderiv ℝ U (shearPoint k φ x' s) (Pi.single (k.succAbove l) 1) =
      -∫ x', graphPartial φ x' l • fderiv ℝ U (shearPoint k φ x' s) (Pi.single k 1) := by
  have hcs : Continuous fun x' => shearPoint k φ x' s :=
    (continuous_shearPoint k hφ.continuous).comp (Continuous.prodMk_left s)
  have hcont : ∀ v, Continuous fun x' => fderiv ℝ U (shearPoint k φ x' s) v := fun v =>
    ((hU.continuous_fderiv one_ne_zero).comp hcs).clm_apply continuous_const
  have hint : ∀ v, Integrable fun x' => fderiv ℝ U (shearPoint k φ x' s) v := fun v =>
    (hcont v).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_shearPoint_left k hφ.continuous (hc.fderiv_apply (𝕜 := ℝ) v) s)
  have hint2 : Integrable fun x' => graphPartial φ x' l • fderiv ℝ U (shearPoint k φ x' s)
      (Pi.single k 1) :=
    (hint _).bdd_smul L (measurable_graphPartial φ l).aestronglyMeasurable
      (ae_of_all _ fun x' => (abs_graphPartial_le hφ x' l))
  have hH : ∫ x', fderiv ℝ U (shearPoint k φ x' s)
      (graphPartial φ x' l • Pi.single k 1 + Pi.single (k.succAbove l) 1) = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => ?_
    have hHint : Integrable fun x' => fderiv ℝ U (shearPoint k φ x' s)
        (graphPartial φ x' l • Pi.single k 1 + Pi.single (k.succAbove l) 1) := by
      simp only [map_add, map_smul]
      exact hint2.add (hint _)
    rw [← ℓ.integral_comp_comm hHint]
    obtain ⟨C, hC⟩ := hU.lipschitzWith_of_hasCompactSupport hc one_ne_zero
    have hW : LipschitzWith (‖ℓ‖₊ * (C * (L + 1))) fun y => ℓ (U (shearPoint k φ y s)) :=
      ℓ.lipschitzWith.comp (hC.comp (lipschitzWith_shearPoint k hφ s))
    have hWc : HasCompactSupport fun y => ℓ (U (shearPoint k φ y s)) :=
      (hasCompactSupport_comp_shearPoint_left k hφ.continuous hc s).comp_left ℓ.map_zero
    rw [← integral_lineDeriv_eq_zero hW hWc (Pi.single l 1)]
    refine integral_congr_ae ?_
    filter_upwards [hφ.ae_differentiableAt] with x' hx'
    have hd : Differentiable ℝ fun y => ℓ (U y) :=
      ℓ.differentiable.comp (hU.differentiable one_ne_zero)
    rw [(hasLineDerivAt_comp_shearPoint k hd hx' s l).lineDeriv]
    have hfd : fderiv ℝ (fun y => ℓ (U y)) (shearPoint k φ x' s) =
        ℓ.comp (fderiv ℝ U (shearPoint k φ x' s)) :=
      (ℓ.hasFDerivAt.comp _ ((hU.differentiable one_ne_zero) _).hasFDerivAt).fderiv
    rw [hfd]
    rfl
  simp only [map_add, map_smul] at hH
  rw [integral_add hint2 (hint _)] at hH
  exact eq_neg_of_add_eq_zero_right hH

omit [CompleteSpace F] in
/-- **The region above the graph in sheared coordinates**:
`∫_{x_k > φ(x')} G = ∫_{ℝⁿ} ∫₀^∞ G(x', φ(x') + s) ds dx'` for an integrable `G`. -/
private theorem setIntegral_epigraphSet_eq (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : Continuous φ) {g : (Fin (n + 1) → ℝ) → F} (hg : Integrable g) :
    ∫ x in epigraphSet k φ, g x = ∫ x', ∫ s in Ioi 0, g (shearPoint k φ x' s) := by
  have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have hgi : Integrable ((epigraphSet k φ).indicator g) :=
    hg.indicator (measurableSet_epigraphSet k hφ)
  have hgi' : Integrable (fun z => (epigraphSet k φ).indicator g
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm z))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (e.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hgi
  rw [← integral_indicator (measurableSet_epigraphSet k hφ), ← e.symm.integral_comp',
    Measure.volume_eq_prod, integral_prod_symm _ hgi']
  refine integral_congr_ae (ae_of_all _ fun x' => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  rw [← integral_add_left_eq_self _ (φ x'), ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have hmem : Fin.insertNth k (φ x' + s) x' ∈ epigraphSet k φ ↔ s ∈ Ioi 0 := by
    simp [epigraphSet]
  show (epigraphSet k φ).indicator g (Fin.insertNth k (φ x' + s) x') = _
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem (hmem.2 hs), indicator_of_mem hs]; rfl
  · rw [indicator_of_notMem (fun h => hs (hmem.1 h)), indicator_of_notMem hs]

/-- **The horizontal terms**: `∫_{ℝⁿ} ∫₀^∞ ∂_{k(l)}U(x', φ(x') + s) ds dx' =
∫_{ℝⁿ} ∂ₗφ(x') U(x', φ(x')) dx'`. -/
private theorem integral_integral_fderiv_succAbove (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ}
    {L : NNReal} (hφ : LipschitzWith L φ) {U : (Fin (n + 1) → ℝ) → F} (hU : ContDiff ℝ 1 U)
    (hc : HasCompactSupport U) (l : Fin n) :
    ∫ x', ∫ s in Ioi 0, fderiv ℝ U (shearPoint k φ x' s) (Pi.single (k.succAbove l) 1) =
      ∫ x', graphPartial φ x' l • U (graphPoint k φ x') := by
  have hcs := continuous_shearPoint k hφ.continuous
  have hprod : ∀ v, Integrable (fun p : (Fin n → ℝ) × ℝ =>
      fderiv ℝ U (shearPoint k φ p.1 p.2) v) (volume.prod (volume.restrict (Ioi 0))) := by
    intro v
    have h : Integrable (fun p : (Fin n → ℝ) × ℝ => fderiv ℝ U (shearPoint k φ p.1 p.2) v)
        (volume.prod volume) :=
      (((hU.continuous_fderiv one_ne_zero).comp hcs).clm_apply
        continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_comp_shearPoint k hφ.continuous (hc.fderiv_apply (𝕜 := ℝ) v))
    exact h.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hprod2 : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      graphPartial φ p.1 l • fderiv ℝ U (shearPoint k φ p.1 p.2) (Pi.single k 1))
      (volume.prod (volume.restrict (Ioi 0))) :=
    (hprod _).bdd_smul L ((measurable_graphPartial φ l).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => abs_graphPartial_le hφ p.1 l)
  rw [integral_integral_swap (hprod _)]
  simp_rw [integral_fderiv_succAbove_shearPoint k hφ hU hc _ l]
  rw [integral_neg, ← integral_integral_swap hprod2]
  simp_rw [integral_smul, integral_Ioi_fderiv_shearPoint k hφ.continuous hU hc, smul_neg,
    integral_neg, neg_neg]

/-- **The divergence theorem above a Lipschitz graph**: for `φ : ℝⁿ → ℝ` Lipschitz and a field
`V` of class `C¹` with compact support,
`∫_{x_k > φ(x')} div V = ∫_{ℝⁿ} (∑ₗ ∂ₗφ(x') V_{k(l)}(x', φ(x')) − V_k(x', φ(x'))) dx'`. -/
theorem setIntegral_epigraphSet_familyDiv (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} {L : NNReal}
    (hφ : LipschitzWith L φ) {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    (hV : ∀ j, ContDiff ℝ 1 (V j)) (hc : ∀ j, HasCompactSupport (V j)) :
    ∫ x in epigraphSet k φ, familyDiv V x = ∫ x', graphFlux k φ V x' := by
  have hφc := hφ.continuous
  have hcs := continuous_shearPoint k hφc
  have hcont : ∀ j v, Continuous fun y => fderiv ℝ (V j) y v := fun j v =>
    ((hV j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgp : ∀ j, Integrable fun x' => V j (graphPoint k φ x') := fun j =>
    ((hV j).continuous.comp (continuous_graphPoint k hφc)).integrable_of_hasCompactSupport
      (show HasCompactSupport fun x' => V j (graphPoint k φ x') by
        simpa only [shearPoint_zero] using hasCompactSupport_comp_shearPoint_left k hφc (hc j) 0)
  have hgp2 : ∀ l, Integrable fun x' => graphPartial φ x' l • V (k.succAbove l) (graphPoint k φ x') :=
    fun l => (hgp _).bdd_smul L (measurable_graphPartial φ l).aestronglyMeasurable
      (ae_of_all _ fun x' => abs_graphPartial_le hφ x' l)
  have hdiv : Integrable (familyDiv V) := by
    refine (continuous_finsetSum _ fun j _ => hcont j _).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_iUnion fun j => hc j) fun x hx => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    have h' : x ∉ tsupport (fderiv ℝ (V j)) := fun h =>
      hx (mem_iUnion.2 ⟨j, tsupport_fderiv_subset ℝ h⟩)
    rw [image_eq_zero_of_notMem_tsupport h']
    rfl
  have hsec : ∀ j v x', Integrable fun s => fderiv ℝ (V j) (shearPoint k φ x' s) v := fun j v x' =>
    ((hcont j v).comp (hcs.comp (Continuous.prodMk_right x'))).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_shearPoint_right k hφc ((hc j).fderiv_apply (𝕜 := ℝ) v) x')
  have hinner : ∀ x', ∫ s in Ioi 0, familyDiv V (shearPoint k φ x' s) =
      -V k (graphPoint k φ x') + ∑ l, ∫ s in Ioi 0,
        fderiv ℝ (V (k.succAbove l)) (shearPoint k φ x' s) (Pi.single (k.succAbove l) 1) := by
    intro x'
    simp only [familyDiv, Fin.sum_univ_succAbove _ k]
    rw [integral_add (hsec _ _ _).integrableOn
      (integrable_finsetSum _ fun l _ => (hsec _ _ _).integrableOn),
      integral_finsetSum _ fun l _ => (hsec _ _ _).integrableOn,
      integral_Ioi_fderiv_shearPoint k hφc (hV k) (hc k)]
  have hIl : ∀ l, Integrable fun x' => ∫ s in Ioi 0,
      fderiv ℝ (V (k.succAbove l)) (shearPoint k φ x' s) (Pi.single (k.succAbove l) 1) := by
    intro l
    have h : Integrable (fun p : (Fin n → ℝ) × ℝ =>
        fderiv ℝ (V (k.succAbove l)) (shearPoint k φ p.1 p.2) (Pi.single (k.succAbove l) 1))
        (volume.prod volume) :=
      ((hcont _ _).comp hcs).integrable_of_hasCompactSupport
        (hasCompactSupport_comp_shearPoint k hφc ((hc _).fderiv_apply (𝕜 := ℝ) _))
    exact (h.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  rw [setIntegral_epigraphSet_eq k hφc hdiv]
  simp_rw [hinner]
  rw [integral_add (f := fun x' => -V k (graphPoint k φ x')) (hgp k).neg
      (integrable_finsetSum _ fun l _ => hIl l),
    integral_finsetSum _ fun l _ => hIl l, integral_neg]
  simp_rw [integral_integral_fderiv_succAbove k hφ (hV _) (hc _)]
  simp only [graphFlux]
  rw [integral_sub (integrable_finsetSum _ fun l _ => hgp2 l) (hgp k),
    integral_finsetSum _ fun l _ => hgp2 l]
  abel

/-! ## The area element and the normal -/

/-- **The area element** `√(1 + |∇φ|²)` of the graph. -/
def graphArea (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) : ℝ :=
  √(1 + ∑ l, graphPartial φ x' l ^ 2)

/-- **The outward normal** `(∇φ, −1)/√(1 + |∇φ|²)` of the region above the graph, `−1` in the
slot `k`. -/
def graphNormal (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  (graphArea φ x')⁻¹ • Fin.insertNth k (-1) (fun l => graphPartial φ x' l)

theorem one_le_graphArea (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) : 1 ≤ graphArea φ x' := by
  rw [graphArea, Real.one_le_sqrt]
  linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => sq_nonneg (graphPartial φ x' l)]

theorem graphArea_le {φ : (Fin n → ℝ) → ℝ} {L : NNReal} (hφ : LipschitzWith L φ)
    (x' : Fin n → ℝ) : graphArea φ x' ≤ √(1 + n * L ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  have h : ∑ l, graphPartial φ x' l ^ 2 ≤ ∑ _l : Fin n, (L : ℝ) ^ 2 :=
    Finset.sum_le_sum fun l _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_graphPartial_le hφ x' l) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- **The normal is a unit vector.** -/
theorem sum_graphNormal_sq (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) :
    ∑ j, graphNormal k φ x' j ^ 2 = 1 := by
  have hA := one_le_graphArea φ x'
  have hA2 : graphArea φ x' ^ 2 = 1 + ∑ l, graphPartial φ x' l ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [graphNormal, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [inv_pow, neg_one_sq, ← mul_add, ← hA2, inv_mul_cancel₀ (by positivity)]

omit [CompleteSpace F] in
/-- **The flux density is `⟨V, ν⟩ √(1 + |∇φ|²)`**: `graphFlux k φ V x' = √(1 + |∇φ|²) ∑ⱼ νⱼ Vⱼ`
at the graph point. -/
theorem graphFlux_eq_graphArea_smul (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ)
    (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) (x' : Fin n → ℝ) :
    graphFlux k φ V x' =
      graphArea φ x' • ∑ j, graphNormal k φ x' j • V j (graphPoint k φ x') := by
  have hA : graphArea φ x' ≠ 0 := (lt_of_lt_of_le one_pos (one_le_graphArea φ x')).ne'
  have h : ∀ (c : ℝ) (v : F), graphArea φ x' • ((graphArea φ x')⁻¹ * c) • v = c • v :=
    fun c v => by rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  simp only [graphNormal, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succAbove _ k,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, smul_add, Finset.smul_sum, h,
    neg_one_smul, graphFlux]
  abel

end ClassicalAnalysis
