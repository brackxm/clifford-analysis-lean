/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKBiregularAnalytic
public import CliffordAnalysis.FunctionTheory.CKBiregularInhomogeneous

/-!
# The Hartogs extension of biregular functions

[BP84, Theorem 3.3] for the CK operators `D_x`, `D_y` on `ℝ^{n+1} × ℝ^{n+1}`, `n ≥ 1`: for `Ω`
open, `K ⊆ Ω` compact with `Ω ∖ K` connected, a biregular function in `Ω ∖ K`, bounded on the
compact subsets of `Ω ∖ K`, extends to a biregular function in `Ω`
(`exists_isCKBiregular_eqOn_diff`), and two biregular functions in `Ω` that agree on `Ω ∖ K`
agree in `Ω` (`eqOn_of_isCKBiregular_of_eqOn_diff`); together, the unique extension
(`exists_isCKBiregular_eqOn_diff_unique`).

* **`D_x` and `·D_y` commute** on `C²` functions (`ckPointRightDirac_ckPointDirac_comm`): read off
  the second derivative (`coords_ckPointDirac`, `coords_ckPointRightDirac`), they are
  `∑ eᵢ (∂²f/∂xᵢ∂yⱼ) eⱼ` in either order, by the symmetry of the second derivative.
* **Ehrenpreis's cutoff**: take `φ` smooth, `φ = 1` near `K`, with compact support in `Ω`, and
  `f̃ = (1 − φ) f`, smooth in `Ω` (the bound makes `f` smooth, [BP84, Theorem 2.2]). Then
  `α = D_x f̃` and `β = f̃ D_y`, extended by zero outside `Ω`, are smooth with compact support and
  `α D_y = D_x β`, so Lemma 3.2 gives `g` with compact support, `D_x g = α`, `g D_y = β`, and
  `f̃ − g` is biregular in `Ω`.
* **`f̃ − g = f` on `Ω ∖ K`**: the function equal to `f̃ − g − f` in `Ω` and to `−g` off `Ω` is
  real-analytic off `K` and vanishes far out, so it vanishes on the component `Γ` of `ℝ^{2n+2} ∖ K`
  of a far point; `Γ` meets `Ω` (`connectedComponentIn_eq_univ_of_subset`), and the identity
  theorem on the connected `Ω ∖ K` finishes.
* **Uniqueness**, by the identity theorem on the slices: a component of `{x : (x, y) ∈ Ω}` is not
  contained in the compact `{x : (x, y) ∈ K}`, so the difference of two extensions, monogenic in
  `x` and zero off `K`, vanishes on it. No bound on the extensions is needed.
* **[BP84, 3.2]**: the shell `1/2 < |(x, y)| < 1` of `ℝ^{2n+2}` is connected
  (`isConnected_ckShell`), the image of a sphere times an interval.

The paper's own statements: `Literature/BrackxPincket1985HartogsTheorems.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Components of open sets -/

/-- A component of an open `U` in a connected, locally connected space that lies in a closed
`S ⊆ U` is the whole space: it is open, and closed, its closure lying in `S ⊆ U`. -/
theorem connectedComponentIn_eq_univ_of_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] [ConnectedSpace X] {U S : Set X} {x : X} (hU : IsOpen U)
    (hx : x ∈ U) (hS : IsClosed S) (hSU : S ⊆ U) (h : connectedComponentIn U x ⊆ S) :
    connectedComponentIn U x = univ := by
  have hcl : closure (connectedComponentIn U x) ⊆ connectedComponentIn U x :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) ((closure_minimal h hS).trans hSU)
  exact IsClopen.eq_univ ⟨closure_subset_iff_isClosed.mp hcl, hU.connectedComponentIn⟩
    ⟨x, mem_connectedComponentIn hx⟩

/-! ## `D_x` read off the derivative -/

/-- `D g` read off the derivative of the coordinates of `g`. -/
def ckLeftDiracCoord :
    (EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n) →L[ℝ]
      EuclideanCliffordCoordinates n :=
  ContinuousLinearMap.apply ℝ _ (standardBasisVector 0) +
    ∑ i : Fin n, (cliffordMulCoord n (𝔈 n (ιₙ (standardBasisVector i)))).comp
      (ContinuousLinearMap.apply ℝ _ (standardBasisVector i.succ))

/-- The coordinates of `D g` are `ckLeftDiracCoord` of the derivative of the coordinates. -/
theorem coords_ckPointDirac (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (v : EuclideanPoint (n + 1)) :
    𝔈 n (ckPointDirac g v) = ckLeftDiracCoord (fderiv ℝ (fun y => 𝔈 n (g y)) v) := by
  simp only [ckPointDirac, map_add, map_sum, ckLeftDiracCoord,
    add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ← coords_ckPartial, cliffordMulCoord_apply]

/-- `D_x` and `·D_y` commute, read off a bilinear map: `N(eᵢ, eⱼ)` multiplied by `eᵢ` on the left
and by `eⱼ` on the right, in either order. -/
theorem ckLeftDiracCoord_comp_ckRightDiracCoord
    (N : EuclideanPoint (n + 1) →L[ℝ] EuclideanPoint (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates n) :
    ckLeftDiracCoord (ckRightDiracCoord.comp N) =
      ckRightDiracCoord (ckLeftDiracCoord.comp N.flip) := by
  have key : ∀ a b v : EuclideanCliffordCoordinates n,
      cliffordMulCoord n a (cliffordMulCoord n v b) =
        cliffordMulCoord n (cliffordMulCoord n a v) b := fun a b v => by
    obtain ⟨α, rfl⟩ := (𝔈 n).surjective a
    obtain ⟨β, rfl⟩ := (𝔈 n).surjective b
    obtain ⟨γ, rfl⟩ := (𝔈 n).surjective v
    simp only [cliffordMulCoord_apply, mul_assoc]
  simp only [ckLeftDiracCoord, ckRightDiracCoord, add_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, map_add, map_sum, key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  abel

/-- The partial derivative in `x` of a function differentiable at `(x, y)`. -/
theorem fderiv_slice_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E × E → G} {p : E × E}
    (hF : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun u => F (u, p.2)) p.1 = (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E E) :=
  (hF.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv

/-- `D_x` at `(x, y)`, read off the derivative of `f` there. -/
theorem coords_ckPointDirac_slice
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x y : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun p => 𝔈 n (f p)) (x, y)) :
    𝔈 n (ckPointDirac (fun u => f (u, y)) x) =
      (ckLeftDiracCoord.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip
        (ContinuousLinearMap.inl ℝ _ _))) (fderiv ℝ (fun p => 𝔈 n (f p)) (x, y)) := by
  rw [coords_ckPointDirac, fderiv_slice_left (p := (x, y)) hf]
  simp

/-- `·D_y` at `(x, y)`, read off the derivative of `f` there. -/
theorem coords_ckPointRightDirac_slice
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x y : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun p => 𝔈 n (f p)) (x, y)) :
    𝔈 n (ckPointRightDirac (fun v => f (x, v)) y) =
      (ckRightDiracCoord.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip
        (ContinuousLinearMap.inr ℝ _ _))) (fderiv ℝ (fun p => 𝔈 n (f p)) (x, y)) := by
  rw [coords_ckPointRightDirac, fderiv_slice_right (p := (x, y)) hf]
  simp

/-- **`D_x` and `·D_y` commute** on functions of class `C²`: `(D_x f) D_y = D_x (f D_y)`. -/
theorem ckPointRightDirac_ckPointDirac_comm
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x y : EuclideanPoint (n + 1)} (hf : ContDiffAt ℝ 2 (fun p => 𝔈 n (f p)) (x, y)) :
    ckPointRightDirac (fun v => ckPointDirac (fun u => f (u, v)) x) y =
      ckPointDirac (fun u => ckPointRightDirac (fun v => f (u, v)) y) x := by
  set G := fun p => 𝔈 n (f p) with hG
  set T₁ := ckLeftDiracCoord.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip
    (ContinuousLinearMap.inl ℝ (EuclideanPoint (n + 1)) (EuclideanPoint (n + 1))))
  set T₂ := ckRightDiracCoord.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip
    (ContinuousLinearMap.inr ℝ (EuclideanPoint (n + 1)) (EuclideanPoint (n + 1))))
  have hev : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ G p :=
    (hf.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ G) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  set D2 := fderiv ℝ (fderiv ℝ G) (x, y)
  have hsymm : ∀ v w, D2 v w = D2 w v := hf.isSymmSndFDerivAt (by simp)
  -- the left-hand side
  have h1 : (fun v => 𝔈 n (ckPointDirac (fun u => f (u, v)) x)) =ᶠ[𝓝 y]
      fun v => T₁ (fderiv ℝ G (x, v)) := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto y).eventually hev] with v hv
    exact coords_ckPointDirac_slice hv
  have hL : fderiv ℝ (fun v => 𝔈 n (ckPointDirac (fun u => f (u, v)) x)) y =
      T₁.comp (D2.comp (ContinuousLinearMap.inr ℝ _ _)) := by
    rw [h1.fderiv_eq]
    exact (T₁.hasFDerivAt.comp y (hd2.hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right x y))).fderiv
  -- the right-hand side
  have h2 : (fun u => 𝔈 n (ckPointRightDirac (fun v => f (u, v)) y)) =ᶠ[𝓝 x]
      fun u => T₂ (fderiv ℝ G (u, y)) := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto x).eventually hev] with u hu
    exact coords_ckPointRightDirac_slice hu
  have hR : fderiv ℝ (fun u => 𝔈 n (ckPointRightDirac (fun v => f (u, v)) y)) x =
      T₂.comp (D2.comp (ContinuousLinearMap.inl ℝ _ _)) := by
    rw [h2.fderiv_eq]
    exact (T₂.hasFDerivAt.comp x (hd2.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x y))).fderiv
  set N : EuclideanPoint (n + 1) →L[ℝ] EuclideanPoint (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates n :=
    ((ContinuousLinearMap.compL ℝ _ _ _).flip (ContinuousLinearMap.inr ℝ _ _)).comp
      (D2.comp (ContinuousLinearMap.inl ℝ _ _))
  have hRN : T₂.comp (D2.comp (ContinuousLinearMap.inl ℝ _ _)) = ckRightDiracCoord.comp N := by
    ext1 u
    simp [T₂, N]
  have hLN : T₁.comp (D2.comp (ContinuousLinearMap.inr ℝ _ _)) =
      ckLeftDiracCoord.comp N.flip := by
    ext1 v
    simp only [T₁, N, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    congr 1
    ext1 u
    simp [hsymm (0, v) (u, 0)]
  apply (𝔈 n).injective
  rw [coords_ckPointRightDirac, coords_ckPointDirac, hL, hR, hRN, hLN,
    ckLeftDiracCoord_comp_ckRightDiracCoord]

/-! ## Locality of `D` -/

/-- `D` is local: functions equal near `x` have the same `D` at `x`. -/
theorem ckPointDirac_congr {g g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (h : g =ᶠ[𝓝 x] g') : ckPointDirac g x = ckPointDirac g' x := by
  have h' : (fun y => 𝔈 n (g y)) =ᶠ[𝓝 x] fun y => 𝔈 n (g' y) := h.mono fun y hy => congrArg (𝔈 n) hy
  apply (𝔈 n).injective
  rw [coords_ckPointDirac, coords_ckPointDirac, h'.fderiv_eq]

/-- `·D` is local: functions equal near `x` have the same `·D` at `x`. -/
theorem ckPointRightDirac_congr {g g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (h : g =ᶠ[𝓝 x] g') :
    ckPointRightDirac g x = ckPointRightDirac g' x := by
  have h' : (fun y => 𝔈 n (g y)) =ᶠ[𝓝 x] fun y => 𝔈 n (g' y) := h.mono fun y hy => congrArg (𝔈 n) hy
  apply (𝔈 n).injective
  rw [coords_ckPointRightDirac, coords_ckPointRightDirac, h'.fderiv_eq]

/-- `D 0 = 0`. -/
theorem ckPointDirac_zero (x : EuclideanPoint (n + 1)) :
    ckPointDirac (fun _ => (0 : EuclideanCliffordAlgebra n)) x = 0 := by
  apply (𝔈 n).injective
  simp [coords_ckPointDirac]

/-- `0 D = 0`. -/
theorem ckPointRightDirac_zero (x : EuclideanPoint (n + 1)) :
    ckPointRightDirac (fun _ => (0 : EuclideanCliffordAlgebra n)) x = 0 := by
  apply (𝔈 n).injective
  simp [coords_ckPointRightDirac]

/-- `D (g − g') = D g − D g'` at a point where both are differentiable. -/
theorem ckPointDirac_sub {g g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x)
    (hg' : DifferentiableAt ℝ (fun y => 𝔈 n (g' y)) x) :
    ckPointDirac (fun y => g y - g' y) x = ckPointDirac g x - ckPointDirac g' x := by
  apply (𝔈 n).injective
  simp only [map_sub, coords_ckPointDirac]
  rw [fderiv_fun_sub hg hg', map_sub]

/-- `(g − g') D = g D − g' D` at a point where both are differentiable. -/
theorem ckPointRightDirac_sub {g g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x)
    (hg' : DifferentiableAt ℝ (fun y => 𝔈 n (g' y)) x) :
    ckPointRightDirac (fun y => g y - g' y) x =
      ckPointRightDirac g x - ckPointRightDirac g' x := by
  apply (𝔈 n).injective
  simp only [map_sub, coords_ckPointRightDirac]
  rw [fderiv_fun_sub hg hg', map_sub]

/-- A function smooth on an open `Ω` with `D_x f = 0` and `f D_y = 0` there is biregular. -/
theorem isCKBiregular_of_contDiffOn {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun p => 𝔈 n (f p)) Ω)
    (hx : ∀ p ∈ Ω, ckPointDirac (fun x => f (x, p.2)) p.1 = 0)
    (hy : ∀ p ∈ Ω, ckPointRightDirac (fun y => f (p.1, y)) p.2 = 0) : IsCKBiregular Ω f :=
  ⟨fun _ => hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ h => h,
    fun _ => hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ h => h, hx, hy⟩

/-! ## Uniqueness -/

/-- **Two biregular functions agreeing off a compact set agree**, `n ≥ 1`: if `K ⊆ Ω` is compact
and `g = g'` on `Ω ∖ K`, then `g = g'` in `Ω`. On the slice through `(x, y)`, the component of
`x` in `{u : (u, y) ∈ Ω}` is not contained in the compact `{u : (u, y) ∈ K}`, and the difference,
left monogenic there, vanishes by the identity theorem. -/
theorem eqOn_of_isCKBiregular_of_eqOn_diff (hn : 1 ≤ n)
    {Ω K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {g g' : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBiregular Ω g) (hg' : IsCKBiregular Ω g') (h : EqOn g g' (Ω \ K)) :
    EqOn g g' Ω := by
  rintro ⟨x, y⟩ hp
  set S := {u | (u, y) ∈ Ω}
  have hS : IsOpen S := isOpen_slice_left hΩ y
  set Ky := {u | (u, y) ∈ K}
  have hKy : IsClosed Ky := hK.isClosed.preimage (continuous_id.prodMk continuous_const)
  have hA : AnalyticOnNhd ℝ (fun u => 𝔈 n (g (u, y)) - 𝔈 n (g' (u, y))) S :=
    (analyticOnNhd_ckCoords_of_ckPointDirac hn hS (hg.1 y) fun u hu => hg.2.2.1 (u, y) hu).sub
      (analyticOnNhd_ckCoords_of_ckPointDirac hn hS (hg'.1 y) fun u hu => hg'.2.2.1 (u, y) hu)
  obtain ⟨z, hzC, hzK⟩ : ∃ z ∈ connectedComponentIn S x, z ∉ Ky := by
    by_contra hall
    push Not at hall
    have huniv := connectedComponentIn_eq_univ_of_subset hS hp hKy (fun u hu => hKΩ hu) hall
    refine (hK.image continuous_fst).ne_univ (eq_univ_of_forall fun u => ?_)
    exact ⟨(u, y), hall u (huniv ▸ mem_univ u), rfl⟩
  have hzS : z ∈ S := connectedComponentIn_subset _ _ hzC
  have hz0 : (fun u => 𝔈 n (g (u, y)) - 𝔈 n (g' (u, y))) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hS.mem_nhds hzS, hKy.isOpen_compl.mem_nhds hzK] with u hu huK
    rw [h ⟨hu, huK⟩, sub_self, Pi.zero_apply]
  have h0 := (hA.mono (connectedComponentIn_subset _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_connectedComponentIn hzC hz0 (mem_connectedComponentIn hp)
  exact (𝔈 n).injective (sub_eq_zero.mp h0)

/-! ## Existence -/

/-- **The Hartogs extension** [BP84, Theorem 3.3], `n ≥ 1`: for `Ω` open and `K ⊆ Ω` compact with
`Ω ∖ K` connected, a biregular function in `Ω ∖ K`, bounded on its compact subsets, is the
restriction of a biregular function in `Ω`, smooth there: Ehrenpreis's cutoff `(1 − φ) f`,
corrected by the solution `g` of Lemma 3.2. -/
theorem exists_isCKBiregular_eqOn_diff (hn : 1 ≤ n)
    {Ω K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hc : IsPreconnected (Ω \ K))
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular (Ω \ K) f)
    (hb : ∀ K' ⊆ Ω \ K, IsCompact K' → ∃ C : ℝ, ∀ p ∈ K', ‖𝔈 n (f p)‖ ≤ C) :
    ∃ F, IsCKBiregular Ω F ∧ ContDiffOn ℝ ∞ (fun p => 𝔈 n (F p)) Ω ∧ EqOn F f (Ω \ K) := by
  classical
  set U := Ω \ K with hUdef
  have hU : IsOpen U := hΩ.sdiff hK.isClosed
  have hfs : ContDiffOn ℝ ∞ (fun p => 𝔈 n (f p)) U :=
    contDiffOn_of_isCKBiregular_of_locallyBounded hU hf hb
  -- the cutoff `φ`: `1` on a neighbourhood `interior L₁` of `K`, supported in `L₂ ⊆ Ω`
  obtain ⟨L₁, hL₁c, hL₁cl, hKL₁, hL₁Ω⟩ := exists_compact_closed_between hK hΩ hKΩ
  obtain ⟨L₂, hL₂c, hL₂cl, hL₁L₂, hL₂Ω⟩ := exists_compact_closed_between hL₁c hΩ hL₁Ω
  obtain ⟨φ, hφs, -, hφ0, hφ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl hL₁cl (Set.disjoint_compl_left_iff_subset.mpr hL₁L₂)
  have hφ1' : ∀ p ∈ interior L₁, φ p = 1 := fun p hp => (hφ1 p).mp (interior_subset hp)
  have hts : tsupport φ ⊆ L₂ := closure_minimal (fun p hp => by
    by_contra h
    exact hp ((hφ0 p).mp fun h' => h (interior_subset h'))) hL₂cl
  set W := (tsupport φ)ᶜ with hWdef
  have hW : IsOpen W := (isClosed_tsupport φ).isOpen_compl
  have hφW : ∀ p ∈ W, φ p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have hKts : K ⊆ tsupport φ := fun p hp => subset_tsupport φ (by
    rw [Function.mem_support, hφ1' p (hKL₁ hp)]
    exact one_ne_zero)
  have hΩW : ∀ p, p ∈ Ω ∨ p ∈ W := fun p => by
    by_cases hp : p ∈ tsupport φ
    · exact Or.inl (hL₂Ω (hts hp))
    · exact Or.inr hp
  have hWU : ∀ p ∈ W, p ∈ Ω → p ∈ U := fun p hpW hpΩ => ⟨hpΩ, fun h => hpW (hKts h)⟩
  -- `f̃ = (1 − φ) f`, smooth in `Ω`
  set ft := fun p => (1 - φ p) • f p with hftdef
  have hftW : ∀ p ∈ W, ft p = f p := fun p hp => by simp [ft, hφW p hp]
  have hfts : ContDiffOn ℝ ∞ (fun p => 𝔈 n (ft p)) Ω := by
    intro p hp
    by_cases hpL : p ∈ interior L₁
    · have hev : (fun q => 𝔈 n (ft q)) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [isOpen_interior.mem_nhds hpL] with q hq
        simp [ft, hφ1' q hq]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hpU : p ∈ U := ⟨hp, fun h => hpL (hKL₁ h)⟩
      have h1 : ContDiffAt ℝ ∞ (fun q => (1 - φ q) • 𝔈 n (f q)) p :=
        (contDiffAt_const.sub hφs.contDiffAt).smul (hfs.contDiffAt (hU.mem_nhds hpU))
      simp only [ft, map_smul]
      exact h1.contDiffWithinAt
  set G := fun p => 𝔈 n (ft p) with hGdef
  have hGd : ∀ p ∈ Ω, DifferentiableAt ℝ G p := fun p hp =>
    (hfts.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hGf : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := hfts.fderiv_of_isOpen hΩ (by simp)
  -- `α = D_x f̃` and `β = f̃ D_y` in `Ω`, `0` outside
  set T₁ := ckLeftDiracCoord.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip
    (ContinuousLinearMap.inl ℝ (EuclideanPoint (n + 1)) (EuclideanPoint (n + 1))))
  set T₂ := ckRightDiracCoord.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip
    (ContinuousLinearMap.inr ℝ (EuclideanPoint (n + 1)) (EuclideanPoint (n + 1))))
  set α := fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
    if p ∈ Ω then ckPointDirac (fun x => ft (x, p.2)) p.1 else 0 with hαdef
  set β := fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
    if p ∈ Ω then ckPointRightDirac (fun y => ft (p.1, y)) p.2 else 0 with hβdef
  have hαΩ : ∀ p ∈ Ω, 𝔈 n (α p) = T₁ (fderiv ℝ G p) := fun p hp => by
    simp only [α, ite_eq_left hp]
    exact coords_ckPointDirac_slice (f := ft) (x := p.1) (y := p.2) (hGd p hp)
  have hβΩ : ∀ p ∈ Ω, 𝔈 n (β p) = T₂ (fderiv ℝ G p) := fun p hp => by
    simp only [β, ite_eq_left hp]
    exact coords_ckPointRightDirac_slice (f := ft) (x := p.1) (y := p.2) (hGd p hp)
  have hαW : ∀ p ∈ W, α p = 0 := fun p hpW => by
    simp only [α]
    split_ifs with hp
    · have hev : (fun x => ft (x, p.2)) =ᶠ[𝓝 p.1] fun x => f (x, p.2) := by
        filter_upwards [((continuous_id.prodMk continuous_const).tendsto p.1).eventually
          (hW.mem_nhds hpW)] with x hx
        exact hftW _ hx
      rw [ckPointDirac_congr hev]
      exact hf.2.2.1 p (hWU p hpW hp)
    · rfl
  have hβW : ∀ p ∈ W, β p = 0 := fun p hpW => by
    simp only [β]
    split_ifs with hp
    · have hev : (fun y => ft (p.1, y)) =ᶠ[𝓝 p.2] fun y => f (p.1, y) := by
        filter_upwards [((continuous_const.prodMk continuous_id).tendsto p.2).eventually
          (hW.mem_nhds hpW)] with y hy
        exact hftW _ hy
      rw [ckPointRightDirac_congr hev]
      exact hf.2.2.2 p (hWU p hpW hp)
    · rfl
  have hsmooth : ∀ (T : ((EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) →L[ℝ]
      EuclideanCliffordCoordinates n) →L[ℝ] EuclideanCliffordCoordinates n)
      (γ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      (∀ p ∈ Ω, 𝔈 n (γ p) = T (fderiv ℝ G p)) → (∀ p ∈ W, γ p = 0) →
      ContDiff ℝ ∞ (fun p => 𝔈 n (γ p)) := fun T γ hΩγ hWγ =>
    contDiff_iff_contDiffAt.2 fun p => by
      rcases hΩW p with hp | hp
      · have hev : (fun q => 𝔈 n (γ q)) =ᶠ[𝓝 p] fun q => T (fderiv ℝ G q) := by
          filter_upwards [hΩ.mem_nhds hp] with q hq using hΩγ q hq
        exact ((T.contDiff.comp_contDiffOn hGf).contDiffAt (hΩ.mem_nhds hp)).congr_of_eventuallyEq
          hev
      · have hev : (fun q => 𝔈 n (γ q)) =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [hW.mem_nhds hp] with q hq
          rw [hWγ q hq, map_zero]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have hαs := hsmooth T₁ α hαΩ hαW
  have hβs := hsmooth T₂ β hβΩ hβW
  have hαc : HasCompactSupport α :=
    HasCompactSupport.intro hL₂c fun p hp => hαW p fun h => hp (hts h)
  have hβc : HasCompactSupport β :=
    HasCompactSupport.intro hL₂c fun p hp => hβW p fun h => hp (hts h)
  -- `α D_y = D_x β`
  have hcompat : ∀ x y, ckPointRightDirac (fun y => α (x, y)) y =
      ckPointDirac (fun x => β (x, y)) x := by
    intro x y
    rcases hΩW (x, y) with hp | hp
    · have h1 : (fun v => α (x, v)) =ᶠ[𝓝 y] fun v => ckPointDirac (fun u => ft (u, v)) x := by
        filter_upwards [((continuous_const.prodMk continuous_id).tendsto y).eventually
          (hΩ.mem_nhds hp)] with v hv
        exact ite_eq_left hv
      have h2 : (fun u => β (u, y)) =ᶠ[𝓝 x] fun u => ckPointRightDirac (fun v => ft (u, v)) y := by
        filter_upwards [((continuous_id.prodMk continuous_const).tendsto x).eventually
          (hΩ.mem_nhds hp)] with u hu
        exact ite_eq_left hu
      rw [ckPointRightDirac_congr h1, ckPointDirac_congr h2]
      exact ckPointRightDirac_ckPointDirac_comm
        ((hfts.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp))
    · have h1 : (fun v => α (x, v)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [((continuous_const.prodMk continuous_id).tendsto y).eventually
          (hW.mem_nhds hp)] with v hv
        exact hαW _ hv
      have h2 : (fun u => β (u, y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [((continuous_id.prodMk continuous_const).tendsto x).eventually
          (hW.mem_nhds hp)] with u hu
        exact hβW _ hu
      rw [ckPointRightDirac_congr h1, ckPointDirac_congr h2, ckPointRightDirac_zero,
        ckPointDirac_zero]
  -- Lemma 3.2
  obtain ⟨g, ⟨hgs, hgc⟩, hgx, hgy⟩ := (existsUnique_ckPointDirac_ckPointRightDirac hn
    (p := ⊤) le_top hαs hαc hβs hβc hcompat).exists
  have hgd : ∀ p, DifferentiableAt ℝ (fun q => 𝔈 n (g q)) p := fun p =>
    (hgs.differentiable (by simp)) p
  have hslx : ∀ {H : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
      {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)},
      DifferentiableAt ℝ (fun q => 𝔈 n (H q)) p →
        DifferentiableAt ℝ (fun x => 𝔈 n (H (x, p.2))) p.1 := fun {H p} h => by
    have := h.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2).differentiableAt
    exact this
  have hsly : ∀ {H : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
      {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)},
      DifferentiableAt ℝ (fun q => 𝔈 n (H q)) p →
        DifferentiableAt ℝ (fun y => 𝔈 n (H (p.1, y))) p.2 := fun {H p} h => by
    have := h.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
    exact this
  -- `F = f̃ − g` is biregular in `Ω`
  set F := fun p => ft p - g p with hFdef
  have hFs : ContDiffOn ℝ ∞ (fun p => 𝔈 n (F p)) Ω := by
    simp only [F, map_sub]
    exact hfts.sub hgs.contDiffOn
  have hFb : IsCKBiregular Ω F := by
    refine isCKBiregular_of_contDiffOn (hFs.of_le (by simp)) (fun p hp => ?_) (fun p hp => ?_)
    · rw [ckPointDirac_sub (g := fun x => ft (x, p.2)) (g' := fun x => g (x, p.2))
        (hslx (hGd p hp)) (hslx (hgd p)), hgx, sub_eq_zero]
      exact (ite_eq_left hp).symm
    · rw [ckPointRightDirac_sub (g := fun y => ft (p.1, y)) (g' := fun y => g (p.1, y))
        (hsly (hGd p hp)) (hsly (hgd p)), hgy, sub_eq_zero]
      exact (ite_eq_left hp).symm
  refine ⟨F, hFb, hFs, ?_⟩
  -- `F = f` in `Ω ∖ K`
  have hFan : AnalyticOnNhd ℝ (fun p => 𝔈 n (F p)) Ω :=
    analyticOnNhd_of_isCKBiregular_of_contDiffOn hn hΩ hFb (hFs.of_le (by simp))
  have hfan : AnalyticOnNhd ℝ (fun p => 𝔈 n (f p)) U :=
    analyticOnNhd_of_isCKBiregular_of_locallyBounded hn hU hf hb
  have hgb : IsCKBiregular W g := by
    refine isCKBiregular_of_contDiffOn (hgs.contDiffOn.of_le (by simp)) (fun p hp => ?_)
      (fun p hp => ?_)
    · rw [hgx]
      exact hαW p hp
    · rw [hgy]
      exact hβW p hp
  have hgan : AnalyticOnNhd ℝ (fun p => 𝔈 n (g p)) W :=
    analyticOnNhd_of_isCKBiregular_of_contDiffOn hn hW hgb (hgs.contDiffOn.of_le (by simp))
  set H := fun p => if p ∈ Ω then 𝔈 n (F p) - 𝔈 n (f p) else -𝔈 n (g p) with hHdef
  have hHU : ∀ p ∈ U, H p = 𝔈 n (F p) - 𝔈 n (f p) := fun p hp => ite_eq_left hp.1
  have hHW : ∀ p ∈ W, H p = -𝔈 n (g p) := fun p hp => by
    simp only [H]
    split_ifs
    · simp only [F, hftW p hp, map_sub]
      abel
    · rfl
  have hHan : AnalyticOnNhd ℝ H Kᶜ := fun p hp => by
    by_cases hpΩ : p ∈ Ω
    · have hpU : p ∈ U := ⟨hpΩ, hp⟩
      refine ((hFan p hpΩ).sub (hfan p hpU)).congr ?_
      filter_upwards [hU.mem_nhds hpU] with q hq
      exact (hHU q hq).symm
    · have hpW : p ∈ W := (hΩW p).resolve_left hpΩ
      refine (hgan p hpW).neg.congr ?_
      filter_upwards [hW.mem_nhds hpW] with q hq
      exact (hHW q hq).symm
  -- far out, `H = −g = 0`
  have hZ : IsCompact (K ∪ tsupport g ∪ L₂) := (hK.union hgc).union hL₂c
  obtain ⟨z, hz⟩ : ∃ z, z ∉ K ∪ tsupport g ∪ L₂ := by
    by_contra hall
    push Not at hall
    exact hZ.ne_univ (eq_univ_of_forall hall)
  have hzK : z ∈ Kᶜ := fun h => hz (Or.inl (Or.inl h))
  have hHz : H =ᶠ[𝓝 z] 0 := by
    filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds hz] with q hq
    have hqW : q ∈ W := fun h => hq (Or.inr (hts h))
    rw [hHW q hqW, image_eq_zero_of_notMem_tsupport fun h => hq (Or.inl (Or.inr h)), map_zero,
      neg_zero, Pi.zero_apply]
  have hΓ0 := (hHan.mono (connectedComponentIn_subset _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hzK) hHz
  intro p hpU
  -- the component `Γ` of `z` in `Kᶜ` meets `Ω`
  obtain ⟨q, hqΓ, hqΩ⟩ : ∃ q ∈ connectedComponentIn Kᶜ z, q ∈ Ω := by
    by_contra hall
    push Not at hall
    have huniv := connectedComponentIn_eq_univ_of_subset hK.isClosed.isOpen_compl hzK
      hΩ.isClosed_compl (compl_subset_compl.mpr hKΩ) hall
    exact hall p (huniv ▸ mem_univ p) hpU.1
  have hqU : q ∈ U := ⟨hqΩ, connectedComponentIn_subset _ _ hqΓ⟩
  have hHq : (fun r => 𝔈 n (F r) - 𝔈 n (f r)) =ᶠ[𝓝 q] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.connectedComponentIn.mem_nhds hqΓ,
      hU.mem_nhds hqU] with r hrΓ hrU
    rw [← hHU r hrU]
    exact hΓ0 hrΓ
  have h0 := ((hFan.mono sdiff_subset).sub hfan).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc hqU hHq hpU
  exact (𝔈 n).injective (sub_eq_zero.mp h0)

/-- **[BP84, Theorem 3.3]**, `n ≥ 1`: for `Ω` open and `K ⊆ Ω` compact with `Ω ∖ K` connected, a
biregular function in `Ω ∖ K`, bounded on its compact subsets, extends to a biregular function in
`Ω`, and every biregular extension is that one. -/
theorem exists_isCKBiregular_eqOn_diff_unique (hn : 1 ≤ n)
    {Ω K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hc : IsPreconnected (Ω \ K))
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular (Ω \ K) f)
    (hb : ∀ K' ⊆ Ω \ K, IsCompact K' → ∃ C : ℝ, ∀ p ∈ K', ‖𝔈 n (f p)‖ ≤ C) :
    ∃ g, IsCKBiregular Ω g ∧ EqOn g f (Ω \ K) ∧
      ∀ g', IsCKBiregular Ω g' → EqOn g' f (Ω \ K) → EqOn g' g Ω := by
  obtain ⟨g, hg, -, hgf⟩ := exists_isCKBiregular_eqOn_diff hn hΩ hK hKΩ hc hf hb
  exact ⟨g, hg, hgf, fun g' hg' hg'f => eqOn_of_isCKBiregular_of_eqOn_diff hn hΩ hK hKΩ hg' hg
    fun p hp => (hg'f hp).trans (hgf hp).symm⟩

/-! ## [BP84, 3.2]: the shell -/

/-- `√(|x|² + |y|²)`, read on `ℝ^{2N}`, is the Euclidean norm. -/
theorem sqrt_euclideanNormSq_biEuclideanEquiv (N : ℕ) (z : EuclideanSpace ℝ (Fin (N + N))) :
    √(euclideanNormSq (biEuclideanEquiv N z).1 + euclideanNormSq (biEuclideanEquiv N z).2) =
      ‖z‖ := by
  rw [EuclideanSpace.norm_eq, biEuclideanEquiv_apply, Fin.sum_univ_add]
  simp [euclideanNormSq, Real.norm_eq_abs, sq_abs]

/-- A set defined by `√(|x|² + |y|²)` is the image of the set of `ℝ^{2N}` defined by the norm. -/
theorem setOf_sqrt_euclideanNormSq_eq_image (N : ℕ) (P : ℝ → Prop) :
    {p : EuclideanPoint N × EuclideanPoint N | P √(euclideanNormSq p.1 + euclideanNormSq p.2)} =
      biEuclideanEquiv N '' {z | P ‖z‖} := by
  ext p
  constructor
  · intro hp
    refine ⟨(biEuclideanEquiv N).symm p, ?_, (biEuclideanEquiv N).apply_symm_apply p⟩
    show P _
    rw [← sqrt_euclideanNormSq_biEuclideanEquiv, ContinuousLinearEquiv.apply_symm_apply]
    exact hp
  · rintro ⟨z, hz, rfl⟩
    show P _
    rw [sqrt_euclideanNormSq_biEuclideanEquiv]
    exact hz

/-- **The shell `1/2 < |(x, y)| < 1` is connected**: in `ℝ^{2n+2}` it is the image of the unit
sphere, connected in dimension `> 1`, times `(1/2, 1)` under `(u, r) ↦ r u`. -/
theorem isConnected_ckShell : IsConnected {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
    1 / 2 < √(euclideanNormSq p.1 + euclideanNormSq p.2) ∧
      √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} := by
  rw [setOf_sqrt_euclideanNormSq_eq_image (n + 1) fun r => 1 / 2 < r ∧ r < 1]
  refine IsConnected.image ?_ _ (biEuclideanEquiv (n + 1)).continuous.continuousOn
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_cast
    omega
  have hA : {z : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} =
      (fun q : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) × ℝ => q.2 • q.1) ''
        (Metric.sphere 0 1 ×ˢ Ioo (1 / 2) 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : ‖z‖ ≠ 0 := by linarith
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, h1, h2⟩, ?_⟩
      · simp [norm_smul, hz]
      · simp [smul_smul, hz]
    · rintro ⟨⟨u, r⟩, ⟨hu, hr1, hr2⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa using hu
      have hr : (0 : ℝ) < r := by linarith
      simp only [mem_ofPred_eq, norm_smul, hu', mul_one, Real.norm_eq_abs, abs_of_pos hr]
      exact ⟨hr1, hr2⟩
  rw [hA]
  exact ((isConnected_sphere hrank 0 zero_le_one).prod (isConnected_Ioo (by norm_num))).image _
    (continuous_snd.smul continuous_fst).continuousOn

/-- **[BP84, 3.2]**, `n ≥ 1`: a biregular function in the shell `1/2 < |(x, y)| < 1`, bounded on
its compact subsets, extends to a biregular function in the unit ball: Theorem 3.3 with
`K = {|(x, y)| ≤ 1/2}`, the shell being connected. -/
theorem exists_isCKBiregular_ball_eqOn_shell (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {p | 1 / 2 < √(euclideanNormSq p.1 + euclideanNormSq p.2) ∧
      √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} f)
    (hb : ∀ K' ⊆ {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
        1 / 2 < √(euclideanNormSq p.1 + euclideanNormSq p.2) ∧
          √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1},
      IsCompact K' → ∃ C : ℝ, ∀ p ∈ K', ‖𝔈 n (f p)‖ ≤ C) :
    ∃ g, IsCKBiregular {p | √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} g ∧
      EqOn g f {p | 1 / 2 < √(euclideanNormSq p.1 + euclideanNormSq p.2) ∧
        √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} := by
  have hΩ : IsOpen {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} := by
    rw [setOf_sqrt_euclideanNormSq_eq_image (n + 1) fun r => r < 1]
    exact (biEuclideanEquiv (n + 1)).toHomeomorph.isOpenMap _
      (isOpen_lt continuous_norm continuous_const)
  have hK : IsCompact {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      √(euclideanNormSq p.1 + euclideanNormSq p.2) ≤ 1 / 2} := by
    rw [setOf_sqrt_euclideanNormSq_eq_image (n + 1) fun r => r ≤ 1 / 2]
    have h : {z : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) | ‖z‖ ≤ 1 / 2} =
        Metric.closedBall 0 (1 / 2) := by
      ext z
      simp
    rw [h]
    exact (isCompact_closedBall 0 (1 / 2)).image (biEuclideanEquiv (n + 1)).continuous
  have hKΩ : {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      √(euclideanNormSq p.1 + euclideanNormSq p.2) ≤ 1 / 2} ⊆
      {p | √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} := fun p (hp : _ ≤ _) => by
    show _ < _
    linarith
  have hset : {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} \
      {p | √(euclideanNormSq p.1 + euclideanNormSq p.2) ≤ 1 / 2} =
      {p | 1 / 2 < √(euclideanNormSq p.1 + euclideanNormSq p.2) ∧
        √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} := by
    ext p
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_le]
    exact and_comm
  rw [← hset] at hf hb ⊢
  obtain ⟨F, hF, -, hFf⟩ := exists_isCKBiregular_eqOn_diff hn hΩ hK hKΩ
    (hset ▸ isConnected_ckShell.isPreconnected) hf hb
  exact ⟨F, hF, hFf⟩

end CliffordAnalysis
