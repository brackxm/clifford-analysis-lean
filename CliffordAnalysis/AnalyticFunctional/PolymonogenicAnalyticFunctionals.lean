/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicRegularExtension
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionPolyharmonicFlux
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionals

/-!
# Functionals on `(k)`-monogenic functions: the pairing `∫ u Dᵏ(φ f)`

[DB80, §3, pp. 166–170], in the CK model: `A = Cl_{0,n}`, `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}`, the
paper's `k ≥ 1` written `k + 1` as in [DB79] (`Literature/DelangheBrackx1979RegularAtInfinity.lean`).
For `K` compact in an open `Ω`, a function `u` right `(k+1)`-monogenic off `K` (the source's
`u ∈ M̃^{(k)}(∁K; A)`, `ckRightRegularAtInfinitySet`) defines on the left `(k+1)`-monogenic
functions `f` in `Ω` (`M_k(Ω; A)`, `ckPolymonogenicSet`) the functional
`T_u f = ∫ u(t) D^{k+1}(φ f)(t) dt` (`ckFantappiePairing`), `φ` a cutoff of `Φ(K)`
(`fantappieCutoffs`, the source's `Φ_j`).

## Main results

* `integral_ckPointRightDirac_iterate_mul_eq_of_hasCompactSupport_right` — Green's identity on
  `ℝ^{n+1}`, `∫ (ψ D^{k+1}) g = (−1)^{k+1} ∫ ψ D^{k+1}g`, when `g` has compact support.
* `ckFantappiePairing_eq_integral_cutoff` — **the pairing as an integral against `f`**: for `χ`
  a smooth cutoff, `1` near `K` and supported where `φ = 1`,
  `T_u f = (−1)^{k+1} ∫ (((1 − χ)u) D^{k+1})(t) f(t) dt`; the integrand vanishes off
  `supp χ ∖ K`.
* `ckFantappiePairing_eq_of_mem_fantappieCutoffs` — **`T_u` does not depend on `φ`** [DB80,
  p. 168].
* `exists_norm_ckFantappiePairing_le` — **`T_u` is bounded** [DB80, Proposition 3.2 and its
  Remark, pp. 168–169]: by `C sup_Q |f|` for a compact `Q` inside the open set where `φ = 1`.
* `ckFantappiePairing_add_right`, `ckFantappiePairing_mul_right`, `ckFantappiePairing_add_left`,
  `ckFantappiePairing_mul_left` — `T_u` is right `A`-linear, and `u ↦ T_u` left `A`-linear.
* `ckFantappiePairing_eq_zero_of_eq_zero_off` — a `u` vanishing outside a compact `K' ⊆ Ω`
  represents `0` (the direction "if" of [DB80, Proposition 3.3, p. 170]).
* `coords_eq_ckFantappiePairing` — the point evaluation, `f(a) = T_{E_k(a − ·)} f` [DB79,
  Theorem 4.1].

The paper's own statements: `Literature/DelangheBrackx1980Duality.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-- **`M_k(Ω; A)`** [DB80, §2, p. 165], `k + 1` for the paper's `k`: the left `(k+1)`-monogenic
functions in `Ω`, of class `C^{k+1}` with `D^{k+1}f = 0` there. -/
def ckPolymonogenicSet (k : ℕ) (Ω : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {f | ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k + 1] f) 0 Ω}

/-- **`M̃^{(k)}(Ω; A)`** [DB80, §2, p. 166]: the right `(k+1)`-monogenic functions in `Ω` which are
regular at infinity with respect to `E_{k+1}`, read through the reversion: `rev ∘ u ∈ M̃_k(Ω; A)`
(`ckRegularAtInfinitySet`). -/
def ckRightRegularAtInfinitySet (k : ℕ) (Ω : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {u | (fun y => rev (u y)) ∈ ckRegularAtInfinitySet k Ω}

/-- **The pairing `T_u f = ∫ u(t) Dᵏ(f φ)(t) dt`** [DB80, (3.1), p. 168], in coordinates. -/
def ckFantappiePairing (k : ℕ) (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (φ : EuclideanPoint (n + 1) → ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n :=
  ∫ t, 𝔈 n (u t * (ckPointDirac^[k + 1] (fun z => φ z • f z)) t)

theorem contDiffOn_coords_reverse_iff {m : WithTop ℕ∞}
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))} :
    ContDiffOn ℝ m (fun y => 𝔈 n (rev (u y))) U ↔ ContDiffOn ℝ m (fun y => 𝔈 n (u y)) U := by
  simp only [coords_reverse]
  refine ⟨fun h => ?_, fun h => (reverseCoordEquiv n).contDiff.comp_contDiffOn h⟩
  have := (reverseCoordEquiv n).contDiff.comp_contDiffOn h
  simpa [Function.comp_def, ← coords_reverse] using this

/-- Membership in `M̃^{(k)}(Ω; A)`: of class `C^{k+1}` in `Ω`, `u D^{k+1} = 0` there, and `rev ∘ u`
regular at infinity. -/
theorem mem_ckRightRegularAtInfinitySet_iff {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} :
    u ∈ ckRightRegularAtInfinitySet k Ω ↔
      ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (u y)) Ω ∧
        EqOn (ckPointRightDirac^[k + 1] u) 0 Ω ∧
        IsCKRegularAtInfinityADist k (fun y => rev (u y)) Ω := by
  unfold ckRightRegularAtInfinitySet ckRegularAtInfinitySet
  simp only [Set.mem_ofPred_eq, contDiffOn_coords_reverse_iff]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  refine forall₂_congr fun y _ => ?_
  simp only [Pi.zero_apply]
  rw [ckPointRightDirac_iterate_eq_reverse]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    have := congrArg rev h
    rwa [CliffordAlgebra.reverse_reverse, map_zero] at this

/-! ## Germs and supports -/

private theorem ckPointDirac_iterate_congr {j : ℕ}
    {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hgh : g =ᶠ[𝓝 x] h) : (ckPointDirac^[j] g) =ᶠ[𝓝 x] (ckPointDirac^[j] h) := by
  induction j with
  | zero => exact hgh
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    filter_upwards [ih.eventually_nhds] with y hy
    exact ckPointDirac_eq_of_eventuallyEq hy

private theorem ckPointRightDirac_iterate_congr {j : ℕ}
    {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hgh : g =ᶠ[𝓝 x] h) : (ckPointRightDirac^[j] g) =ᶠ[𝓝 x] (ckPointRightDirac^[j] h) := by
  induction j with
  | zero => exact hgh
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    filter_upwards [ih.eventually_nhds] with y hy
    exact ckPointRightDirac_eq_of_eventuallyEq hy

/-- `D^{k+1}(φ f) = D^{k+1} f` where `φ = 1` on an open set. -/
theorem ckPointDirac_iterate_smul_eq_of_eqOn_one {j : ℕ} {φ : EuclideanPoint (n + 1) → ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {V : Set (EuclideanPoint (n + 1))}
    (hV : IsOpen V) (hφV : ∀ y ∈ V, φ y = 1) {x : EuclideanPoint (n + 1)} (hx : x ∈ V) :
    (ckPointDirac^[j] fun z => φ z • f z) x = (ckPointDirac^[j] f) x :=
  (ckPointDirac_iterate_congr (by
    filter_upwards [hV.mem_nhds hx] with z hz
    rw [hφV z hz, one_smul])).self_of_nhds

/-! ## Green's identity on `ℝ^{n+1}` -/

/-- **Green's identity for `D^j`** on `ℝ^{n+1}`, `ψ` with compact support:
`∫ (ψ Dʲ) g = (−1)ʲ ∫ ψ Dʲg`. -/
theorem integral_ckPointRightDirac_iterate_mul_eq (j : ℕ)
    {ψ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ j (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ)
    (hg : ContDiff ℝ j (fun y => 𝔈 n (g y))) :
    ∫ x, 𝔈 n ((ckPointRightDirac^[j] ψ) x * g x) =
      (-1 : ℝ) ^ j • ∫ x, 𝔈 n (ψ x * (ckPointDirac^[j] g) x) := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    have hψj : ContDiff ℝ 1 (fun y => 𝔈 n ((ckPointRightDirac^[j] ψ) y)) :=
      contDiffOn_univ.1 (contDiffOn_ckPointRightDirac_iterate (m := 1) j isOpen_univ
        (by rw [Nat.add_comm 1 j]; exact hψ.contDiffOn))
    have hψjc : HasCompactSupport (ckPointRightDirac^[j] ψ) :=
      HasCompactSupport.intro' hψc (isClosed_tsupport ψ) fun x hx =>
        ckPointRightDirac_iterate_eq_zero_of_notMem_tsupport j hx
    have hg1 : ContDiffOn ℝ 1 (fun y => 𝔈 n (g y)) univ :=
      (hg.of_le (by exact_mod_cast Nat.le_add_left 1 j)).contDiffOn
    have h1 := isCKWeakSolution_zero_of_contDiffOn isOpen_univ hg1 _
      (by simpa using hψj) hψjc (subset_univ _)
    have hDg : ContDiff ℝ j (fun y => 𝔈 n (ckPointDirac g y)) :=
      contDiffOn_univ.1 (contDiffOn_ckPointDirac_iterate (m := j) 1 isOpen_univ hg.contDiffOn)
    rw [Function.iterate_succ_apply']
    simp only [zero_add, Function.iterate_one] at h1
    rw [h1, ih (hψ.of_le (by exact_mod_cast Nat.le_succ j)) hDg, ← Function.iterate_succ_apply,
      smul_smul]
    congr 1
    ring

/-- **Green's identity for `D^j`** on `ℝ^{n+1}`, `g` with compact support:
`∫ (ψ Dʲ) g = (−1)ʲ ∫ ψ Dʲg`. -/
theorem integral_ckPointRightDirac_iterate_mul_eq_of_hasCompactSupport_right (j : ℕ)
    {ψ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ j (fun y => 𝔈 n (ψ y))) (hg : ContDiff ℝ j (fun y => 𝔈 n (g y)))
    (hgc : HasCompactSupport g) :
    ∫ x, 𝔈 n ((ckPointRightDirac^[j] ψ) x * g x) =
      (-1 : ℝ) ^ j • ∫ x, 𝔈 n (ψ x * (ckPointDirac^[j] g) x) := by
  obtain ⟨δ, hδ, -, χ, hχ, hχc, -, -, hχ1⟩ :=
    exists_contDiff_cutoff (n := n + 1) hgc isOpen_univ (subset_univ _)
  have hT : ∀ x ∈ tsupport g, (fun z => χ z • ψ z) =ᶠ[𝓝 x] ψ := fun x hx => by
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ _ hx)] with z hz
    rw [hχ1 z hz, one_smul]
  have hψ' : ContDiff ℝ j (fun y => 𝔈 n (χ y • ψ y)) := by
    simp only [map_smul]
    exact (hχ.of_le (by exact_mod_cast le_top)).smul hψ
  have h := integral_ckPointRightDirac_iterate_mul_eq j hψ' (hχc.smul_right) hg
  have e1 : ∀ x, 𝔈 n ((ckPointRightDirac^[j] fun z => χ z • ψ z) x * g x) =
      𝔈 n ((ckPointRightDirac^[j] ψ) x * g x) := fun x => by
    by_cases hx : x ∈ tsupport g
    · rw [(ckPointRightDirac_iterate_congr (hT x hx)).self_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  have e2 : ∀ x, 𝔈 n ((χ x • ψ x) * (ckPointDirac^[j] g) x) =
      𝔈 n (ψ x * (ckPointDirac^[j] g) x) := fun x => by
    by_cases hx : x ∈ tsupport g
    · have := (hT x hx).self_of_nhds
      simp only at this
      rw [this]
    · rw [ckPointDirac_iterate_eq_zero_of_notMem_tsupport j hx, mul_zero, mul_zero]
  simpa only [e1, e2] using h

/-! ## `M_k(Ω; A)` is a right `A`-module -/

theorem add_mem_ckPolymonogenicSet {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    (hg : g ∈ ckPolymonogenicSet k Ω) : (fun y => f y + g y) ∈ ckPolymonogenicSet k Ω := by
  refine ⟨by simpa only [map_add] using hf.1.add hg.1, fun y hy => ?_⟩
  rw [ckPointDirac_iterate_add_eqOn_of_le hΩ hf.1 hg.1 (k + 1) le_rfl hy]
  simp [hf.2 hy, hg.2 hy]

theorem mul_const_mem_ckPolymonogenicSet {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicSet k Ω) (c : EuclideanCliffordAlgebra n) :
    (fun y => f y * c) ∈ ckPolymonogenicSet k Ω := by
  refine ⟨?_, fun y hy => ?_⟩
  · have : (fun y => 𝔈 n (f y * c)) = fun y => cliffordCoordMulRight c (𝔈 n (f y)) := by
      funext y; simp [cliffordCoordMulRight, cliffordCoordinateMap_apply]
    rw [this]
    exact (cliffordCoordMulRight c).contDiff.comp_contDiffOn hf.1
  · rw [ckPointDirac_iterate_mul_const_eqOn_of_le hΩ hf.1 c (k + 1) le_rfl hy]
    simp [hf.2 hy]

/-! ## The pairing -/

section Pairing

variable {k : ℕ} {K Ω : Set (EuclideanPoint (n + 1))}
  {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {φ : EuclideanPoint (n + 1) → ℝ}

/-- `φ f` is of class `C^{k+1}` on `ℝ^{n+1}` with compact support. -/
theorem contDiff_smul_of_mem_fantappieCutoffs (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω) (hφ : φ ∈ fantappieCutoffs K Ω) :
    ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (φ y • f y)) ∧ HasCompactSupport fun y => φ y • f y :=
  by
  refine ⟨?_, hφ.2.1.smul_right⟩
  simpa only [map_smul] using ClassicalAnalysis.contDiff_smul_of_tsupport_subset hΩ
    (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.2.1 hf

/-- **The integrand of `T_u f` is integrable**: continuous, `D^{k+1}(φ f) = D^{k+1}f = 0` where
`φ = 1`, and of compact support. -/
theorem integrable_ckFantappiePairing (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContinuousOn (fun y => 𝔈 n (u y)) Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    Integrable fun t => 𝔈 n (u t * (ckPointDirac^[k + 1] (fun z => φ z • f z)) t) := by
  obtain ⟨hF, -⟩ := contDiff_smul_of_mem_fantappieCutoffs hΩ hf.1 hφ
  obtain ⟨-, hφc, hφΩ, V, hV, hKV, hφV⟩ := hφ
  have hDc := continuous_coords_ckPointDirac_iterate (k + 1) hF
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : t ∈ V
    · refine continuousAt_const.congr_of_eventuallyEq
        (f := fun _ => (0 : EuclideanCliffordCoordinates n)) ?_
      filter_upwards [hV.mem_nhds ht] with z hz
      rw [ckPointDirac_iterate_smul_eq_of_eqOn_one hV hφV hz,
        hf.2 (mem_of_tsupport_subset_of_eq_one hφΩ (hφV z hz))]
      simp
    · have hut : ContinuousAt (fun y => 𝔈 n (u y)) t :=
        hu.continuousAt (hK.isClosed.isOpen_compl.mem_nhds fun h => ht (hKV h))
      have := ((cliffordMulCoord n).continuous₂.continuousAt (x := (𝔈 n (u t),
        𝔈 n ((ckPointDirac^[k + 1] fun z => φ z • f z) t)))).comp (f := fun x => (𝔈 n (u x),
          𝔈 n ((ckPointDirac^[k + 1] fun z => φ z • f z) x))) (hut.prodMk hDc.continuousAt)
      refine this.congr (.of_forall fun z => ?_)
      simp [cliffordMulCoord_apply]
  · refine hφc.mono' fun t ht => ?_
    by_contra h
    exact ht (by
      simp only
      rw [ckPointDirac_iterate_eq_zero_of_notMem_tsupport (k + 1)
        (fun h' => h (tsupport_smul_subset_left φ f h')), mul_zero, map_zero])

/-- The cut-off form of `u`: `(1 − χ) u` is of class `C^{k+1}` on `ℝ^{n+1}` when `χ = 1` near
`K`. -/
theorem contDiff_one_sub_smul (hK : IsCompact K)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (u y)) Kᶜ)
    {χ : EuclideanPoint (n + 1) → ℝ} (hχ : ContDiff ℝ ∞ χ) {W : Set (EuclideanPoint (n + 1))}
    (hW : IsOpen W) (hKW : K ⊆ W) (hχW : ∀ y ∈ W, χ y = 1) :
    ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n ((1 - χ y) • u y)) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ W
  · refine contDiffAt_const.congr_of_eventuallyEq
      (f := fun _ => (0 : EuclideanCliffordCoordinates n)) ?_
    filter_upwards [hW.mem_nhds hy] with z hz
    simp [hχW z hz]
  · have hyK : y ∈ Kᶜ := fun h => hy (hKW h)
    simp only [map_smul]
    exact (contDiffAt_const.sub (hχ.contDiffAt.of_le (by exact_mod_cast le_top))).smul
      (hu.contDiffAt (hK.isClosed.isOpen_compl.mem_nhds hyK))

/-- `((1 − χ)u) D^{k+1}` vanishes off `supp χ` when `u D^{k+1} = 0` off `K ⊆ W`, `χ = 1` on
`W`. -/
theorem ckPointRightDirac_iterate_one_sub_smul_eq_zero
    (huD : EqOn (ckPointRightDirac^[k + 1] u) 0 Kᶜ) {χ : EuclideanPoint (n + 1) → ℝ}
    {W : Set (EuclideanPoint (n + 1))} (hKW : K ⊆ W) (hχW : ∀ y ∈ W, χ y = 1)
    {t : EuclideanPoint (n + 1)} (ht : t ∉ tsupport χ) :
    (ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t = 0 := by
  have htK : t ∈ Kᶜ := fun h => ht (subset_tsupport χ (by simp [hχW t (hKW h)]))
  rw [(ckPointRightDirac_iterate_congr (h := u) (by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with z hz
    simp [show χ z = 0 by simpa using hz])).self_of_nhds]
  exact huD htK

/-- **The pairing as an integral against `f`**: for `χ` smooth with support in the open `V` where
`φ = 1`, and `χ = 1` on an open `W ⊇ K`,
`T_u f = (−1)^{k+1} ∫ (((1 − χ)u) D^{k+1})(t) f(t) dt`. -/
theorem ckFantappiePairing_eq_integral_cutoff (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (u y)) Kᶜ)
    (huD : EqOn (ckPointRightDirac^[k + 1] u) 0 Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    (hφ : φ ∈ fantappieCutoffs K Ω) {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    (hφV : ∀ y ∈ V, φ y = 1) {χ : EuclideanPoint (n + 1) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχV : tsupport χ ⊆ V) {W : Set (EuclideanPoint (n + 1))} (hW : IsOpen W) (hKW : K ⊆ W)
    (hχW : ∀ y ∈ W, χ y = 1) :
    ckFantappiePairing k u φ f = (-1 : ℝ) ^ (k + 1) •
      ∫ t, 𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t * f t) := by
  obtain ⟨hF, hFc⟩ := contDiff_smul_of_mem_fantappieCutoffs hΩ hf.1 hφ
  have hφΩ := hφ.2.2.1
  have hũ := contDiff_one_sub_smul hK hu hχ hW hKW hχW
  have e1 : ∀ t, 𝔈 n (u t * (ckPointDirac^[k + 1] (fun z => φ z • f z)) t) =
      𝔈 n (((1 - χ t) • u t) * (ckPointDirac^[k + 1] (fun z => φ z • f z)) t) := fun t => by
    by_cases ht : t ∈ V
    · rw [ckPointDirac_iterate_smul_eq_of_eqOn_one hV hφV ht,
        hf.2 (mem_of_tsupport_subset_of_eq_one hφΩ (hφV t ht))]
      simp
    · rw [image_eq_zero_of_notMem_tsupport fun h => ht (hχV h), sub_zero, one_smul]
  have h := integral_ckPointRightDirac_iterate_mul_eq_of_hasCompactSupport_right (k + 1) hũ hF hFc
  have e2 : ∀ t, 𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t * (φ t • f t)) =
      𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t * f t) := fun t => by
    by_cases ht : t ∈ tsupport χ
    · rw [hφV t (hχV ht), one_smul]
    · rw [ckPointRightDirac_iterate_one_sub_smul_eq_zero huD hKW hχW ht, zero_mul, zero_mul]
  simp only [e2] at h
  unfold ckFantappiePairing
  simp only [e1]
  rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- A cutoff `χ` as in `ckFantappiePairing_eq_integral_cutoff`, inside any open `V ⊇ K`. -/
theorem exists_fantappie_cutoff (hK : IsCompact K) {V : Set (EuclideanPoint (n + 1))}
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ y ∈ W, χ y = 1 := by
  obtain ⟨δ, hδ, -, χ, hχ, hχc, hχV, -, hχ1⟩ := exists_contDiff_cutoff hK hV hKV
  exact ⟨χ, hχ, hχc, hχV, _, isOpen_thickening, self_subset_thickening hδ K, hχ1⟩

/-- **`T_u` does not depend on the cutoff** [DB80, p. 168]: `∫ u Dᵏ(f φ₁) = ∫ u Dᵏ(f φ₂)` for
`φ₁, φ₂ ∈ Φ_j`. -/
theorem ckFantappiePairing_eq_of_mem_fantappieCutoffs (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (u y)) Kᶜ)
    (huD : EqOn (ckPointRightDirac^[k + 1] u) 0 Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    {φ₁ φ₂ : EuclideanPoint (n + 1) → ℝ} (h₁ : φ₁ ∈ fantappieCutoffs K Ω)
    (h₂ : φ₂ ∈ fantappieCutoffs K Ω) :
    ckFantappiePairing k u φ₁ f = ckFantappiePairing k u φ₂ f := by
  obtain ⟨-, -, -, V₁, hV₁, hKV₁, hφV₁⟩ := id h₁
  obtain ⟨-, -, -, V₂, hV₂, hKV₂, hφV₂⟩ := id h₂
  obtain ⟨χ, hχ, -, hχV, W, hW, hKW, hχW⟩ :=
    exists_fantappie_cutoff hK (hV₁.inter hV₂) (subset_inter hKV₁ hKV₂)
  rw [ckFantappiePairing_eq_integral_cutoff hK hΩ hu huD hf h₁ hV₁ hφV₁ hχ
      (hχV.trans inter_subset_left) hW hKW hχW,
    ckFantappiePairing_eq_integral_cutoff hK hΩ hu huD hf h₂ hV₂ hφV₂ hχ
      (hχV.trans inter_subset_right) hW hKW hχW]

/-- **`T_u` is bounded** [DB80, Proposition 3.2 and its Remark, pp. 168–169]: there are a
compact `Q`, inside the open `V` where `φ = 1` and containing `K`, and `C ≥ 0` with
`|T_u f| ≤ C sup_Q |f|` for every `f ∈ M_k(Ω; A)`. -/
theorem exists_norm_ckFantappiePairing_le (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (u y)) Kᶜ)
    (huD : EqOn (ckPointRightDirac^[k + 1] u) 0 Kᶜ) (hφ : φ ∈ fantappieCutoffs K Ω)
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hKV : K ⊆ V) (hφV : ∀ y ∈ V, φ y = 1) :
    ∃ Q, IsCompact Q ∧ K ⊆ Q ∧ Q ⊆ V ∧ ∃ C, 0 ≤ C ∧ ∀ f ∈ ckPolymonogenicSet k Ω, ∀ M : ℝ,
      (∀ x ∈ Q, ‖𝔈 n (f x)‖ ≤ M) → ‖ckFantappiePairing k u φ f‖ ≤ C * M := by
  obtain ⟨χ, hχ, hχc, hχV, W, hW, hKW, hχW⟩ := exists_fantappie_cutoff hK hV hKV
  set w := ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y with hwdef
  have hw : Continuous fun t => 𝔈 n (w t) := by
    have := contDiffOn_ckPointRightDirac_iterate (m := 0) (k + 1) isOpen_univ
      ((contDiff_one_sub_smul hK hu hχ hW hKW hχW).contDiffOn.of_le (by simp))
    exact (contDiffOn_univ.1 this).continuous
  have hw0 : ∀ t ∉ tsupport χ, w t = 0 := fun t ht =>
    ckPointRightDirac_iterate_one_sub_smul_eq_zero huD hKW hχW ht
  have hwi : Integrable fun t => ‖𝔈 n (w t)‖ :=
    hw.norm.integrable_of_hasCompactSupport (HasCompactSupport.intro' hχc (isClosed_tsupport χ)
      fun t ht => by simp [hw0 t ht])
  refine ⟨tsupport χ, hχc, fun x hx => subset_tsupport χ (by simp [hχW x (hKW hx)]), hχV,
    ‖cliffordMulCoord n‖ * ∫ t, ‖𝔈 n (w t)‖, by positivity, fun f hf M hM => ?_⟩
  rw [ckFantappiePairing_eq_integral_cutoff hK hΩ hu huD hf hφ hV hφV hχ hχV hW hKW hχW,
    norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖∫ t, 𝔈 n (w t * f t)‖ ≤ ∫ t, ‖cliffordMulCoord n‖ * ‖𝔈 n (w t)‖ * M :=
        norm_integral_le_of_norm_le ((hwi.const_mul _).mul_const _) (.of_forall fun t => ?_)
    _ = _ := by rw [integral_mul_const, integral_const_mul]
  by_cases ht : t ∈ tsupport χ
  · rw [← cliffordMulCoord_apply]
    exact ((cliffordMulCoord n).le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_left (hM t ht) (by positivity))
  · simp [hw0 t ht]

/-- **`T_u` is right `A`-linear**: additive. -/
theorem ckFantappiePairing_add_right (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContinuousOn (fun y => 𝔈 n (u y)) Kᶜ) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicSet k Ω) (hg : g ∈ ckPolymonogenicSet k Ω)
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    ckFantappiePairing k u φ (fun y => f y + g y) =
      ckFantappiePairing k u φ f + ckFantappiePairing k u φ g := by
  unfold ckFantappiePairing
  rw [← integral_add (integrable_ckFantappiePairing hK hΩ hu hf hφ)
    (integrable_ckFantappiePairing hK hΩ hu hg hφ)]
  have hF := (contDiff_smul_of_mem_fantappieCutoffs hΩ hf.1 hφ).1
  have hG := (contDiff_smul_of_mem_fantappieCutoffs hΩ hg.1 hφ).1
  refine integral_congr_ae (.of_forall fun t => ?_)
  have := ckPointDirac_iterate_add_eqOn_of_le isOpen_univ hF.contDiffOn hG.contDiffOn (k + 1)
    le_rfl (mem_univ t)
  simp only [smul_add] at this ⊢
  rw [this, mul_add, map_add]

/-- **`T_u` is right `A`-linear**: `T_u(f c) = T_u(f) c`. -/
theorem ckFantappiePairing_mul_right (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContinuousOn (fun y => 𝔈 n (u y)) Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    (hφ : φ ∈ fantappieCutoffs K Ω) (c : EuclideanCliffordAlgebra n) :
    ckFantappiePairing k u φ (fun y => f y * c) =
      cliffordCoordMulRight c (ckFantappiePairing k u φ f) := by
  unfold ckFantappiePairing
  rw [← (cliffordCoordMulRight c).integral_comp_comm (integrable_ckFantappiePairing hK hΩ hu hf hφ)]
  have hF := (contDiff_smul_of_mem_fantappieCutoffs hΩ hf.1 hφ).1
  refine integral_congr_ae (.of_forall fun t => ?_)
  have := ckPointDirac_iterate_mul_const_eqOn_of_le isOpen_univ hF.contDiffOn c (k + 1) le_rfl
    (mem_univ t)
  simp only [smul_mul_assoc] at this ⊢
  rw [this, ← mul_assoc]
  simp [cliffordCoordMulRight, cliffordCoordinateMap_apply]

/-- **`u ↦ T_u` is additive.** -/
theorem ckFantappiePairing_add_left (hK : IsCompact K) (hΩ : IsOpen Ω)
    {v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : ContinuousOn (fun y => 𝔈 n (u y)) Kᶜ) (hv : ContinuousOn (fun y => 𝔈 n (v y)) Kᶜ)
    (hf : f ∈ ckPolymonogenicSet k Ω) (hφ : φ ∈ fantappieCutoffs K Ω) :
    ckFantappiePairing k (fun y => u y + v y) φ f =
      ckFantappiePairing k u φ f + ckFantappiePairing k v φ f := by
  unfold ckFantappiePairing
  rw [← integral_add (integrable_ckFantappiePairing hK hΩ hu hf hφ)
    (integrable_ckFantappiePairing hK hΩ hv hf hφ)]
  simp only [add_mul, map_add]

/-- **`u ↦ T_u` is left `A`-linear**: `T_{c u} = c T_u`. -/
theorem ckFantappiePairing_mul_left (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContinuousOn (fun y => 𝔈 n (u y)) Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    (hφ : φ ∈ fantappieCutoffs K Ω) (c : EuclideanCliffordAlgebra n) :
    ckFantappiePairing k (fun y => c * u y) φ f =
      cliffordCoordMulLeft c (ckFantappiePairing k u φ f) := by
  unfold ckFantappiePairing
  rw [← (cliffordCoordMulLeft c).integral_comp_comm (integrable_ckFantappiePairing hK hΩ hu hf hφ)]
  simp [mul_assoc, cliffordCoordMulLeft, cliffordCoordinateMap_apply]

/-- **A `u` vanishing outside a compact `K' ⊆ Ω` represents `0`**, the direction "if" of
[DB80, Proposition 3.3, p. 170]: `T_u f = 0` for a cutoff `φ ∈ Φ(K')`, hence (`K ⊆ K'`) for
every cutoff of `Φ(K)`. -/
theorem ckFantappiePairing_eq_zero_of_eq_zero_off {K' : Set (EuclideanPoint (n + 1))}
    (hK' : IsCompact K') (hΩ : IsOpen Ω) (hK'Ω : K' ⊆ Ω) (hu0 : ∀ y ∉ K', u y = 0) :
    ∃ φ ∈ fantappieCutoffs K' Ω, ∀ f ∈ ckPolymonogenicSet k Ω, ckFantappiePairing k u φ f = 0 := by
  obtain ⟨χ, hχ, hχc, hχΩ, W, hW, hKW, hχW⟩ := exists_fantappie_cutoff hK' hΩ hK'Ω
  refine ⟨χ, ⟨hχ, hχc, hχΩ, W, hW, hKW, hχW⟩, fun f hf => ?_⟩
  unfold ckFantappiePairing
  refine (integral_congr_ae (g := fun _ => (0 : EuclideanCliffordCoordinates n))
    (.of_forall fun t => ?_)).trans (integral_zero _ _)
  by_cases ht : t ∈ W
  · rw [ckPointDirac_iterate_smul_eq_of_eqOn_one hW hχW ht,
      hf.2 (mem_of_tsupport_subset_of_eq_one hχΩ (hχW t ht))]
    simp
  · simp [hu0 t fun h => ht (hKW h)]

end Pairing

/-! ## Functionals on the indicatrices -/

/-- **An analytic functional on the indicatrices of `Ω`** [DB80, §5, p. 177], read at the level of
functions: a map `𝕋` from functions to coordinates which, for each compact `K ⊆ Ω`, is additive and
left `A`-linear on `M̃^{(k)}(∁K; A)` and bounded there by `C sup_Q |u|` for a compact `Q ⊆ ∁K` —
the bound which continuity on the Fréchet module `M̃^{(k)}(∁K_j; A)/L_j`, with the seminorms
`ρ̃_X([u]) ≤ sup_X |u|`, gives. -/
def IsCKIndicatrixFunctional (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (𝕋 : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordCoordinates n) :
    Prop :=
  ∀ K, IsCompact K → K ⊆ Ω →
    (∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ, ∀ v ∈ ckRightRegularAtInfinitySet k Kᶜ,
      𝕋 (fun y => u y + v y) = 𝕋 u + 𝕋 v) ∧
    (∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ, ∀ c : EuclideanCliffordAlgebra n,
      𝕋 (fun y => c * u y) = cliffordCoordMulLeft c (𝕋 u)) ∧
    ∃ Q, IsCompact Q ∧ Q ⊆ Kᶜ ∧ ∃ C, ∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ, ∀ M : ℝ,
      (∀ x ∈ Q, ‖𝔈 n (u x)‖ ≤ M) → ‖𝕋 u‖ ≤ C * M

/-- **The point evaluation** [DB80, p. 178; DB79, Theorem 4.1]: `f(a) = T_{E_k(a − ·)} f` for a
cutoff `φ` equal to `1` at `a`. -/
theorem coords_eq_ckFantappiePairing (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    {a : EuclideanPoint (n + 1)} (ha : φ a = 1) :
    𝔈 n (f a) = ckFantappiePairing k (fun t => ckPolyFundamentalSolution n k (a - t)) φ f :=
  ckCoords_eq_integral_smul_cutoff k hΩ hf hφ hφc hφΩ ha


end CliffordAnalysis
