/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKRegularAtInfinityLimit

/-!
# The functions of minimal norm in `ML²_k(Ω; A)`

[DB78, §3.3.2]: for a point `t ∈ Ω` and an enumeration `i ↦ αᵢ` of the multi-indices, the elements
`gᵢ` of minimal norm in `ML²_{k+1}(Ω; A)` with `(Dᵏgᵢ)^{(αⱼ)}(t) = e₀δᵢⱼ`, `j ≤ i`, are orthogonal to
the `f` whose spatial derivatives `(Dᵏf)^{(αⱼ)}(t)`, `j ≤ i`, vanish (Lemma 3.2,
`ckBergmanInner_eq_zero_of_spatial`), mutually orthogonal (`ckBergmanInner_minimal_eq_zero_of_ne`),
with `(gᵢ, gᵢ)_{k+1}` invertible (Lemma 3.3, `isUnit_ckBergmanInner_minimal`); orthogonality to
`g₀, …, gᵢ` makes those derivatives vanish (Lemma 3.4); for `Ω` connected an `f` orthogonal to all
`gᵢ` lies in `ML²_k(Ω; A)` (Theorem 3.5, `isCKBergman_of_orthogonal`), which is orthogonal to all of
them (Theorem 3.6), and `ML²_{k+1} = ML²_k ⊕ c(sp_A(gᵢ))` (Theorem 3.7,
`exists_isCKBergman_add_tendsto`), so `ML²_k = ∑_{j ≤ k} ⊕ c(sp_A(g_i^{(j)}))` (Corollary 1,
`exists_tendsto_sum_minimal`).

## The argument

In `CKBergmanSpace` the constraints are the values at `t` of the functionals
`f ↦ (Dᵏf)^{(α)}(t)` (`CKBergmanSpace.spatialAt`), with `(Dᵏ(f + a·g))^{(α)}(t) = (Dᵏf)^{(α)}(t) +
(Dᵏg)^{(α)}(t) ā` (`ckSpatialDeriv_add_mul_const`). Lemma 3.2: `g + λ a·f` keeps the constraints,
so `2λ τ(g, a·f) + λ²‖a·f‖² ≥ 0` for all `λ` and the trace of `(g, f) ā` vanishes for every `a`.
Lemma 3.3: a non-unit of the finite-dimensional `A` is a left zero divisor,
`(g, g) b = 0` gives `‖b̄·g‖² = 0`, while `(Dᵏ(g b))^{(αᵢ)}(t) = b`. Lemma 3.4 by induction on `i`,
subtracting `gᵢ (Dᵏf)^{(αᵢ)}(t)`. Theorem 3.5: the spatial derivatives of the monogenic `Dᵏf` at `t`
determine all its derivatives there, `∂₀ = −∑ eᵢ∂ᵢ` and the partial derivatives commuting
(`ckPartial_ckPartial_comm`), so `Dᵏf` vanishes near `t`, being real-analytic, and on the connected
`Ω` (`eqOn_zero_of_ckSpatialDeriv_eq_zero`). Theorem 3.7 by the orthogonal projection onto the closure
of the `A`-span of the `gᵢ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- `∂ⱼf(y)` depends only on the germ of `f` at `y`. -/
theorem ckPartial_eq_of_eventuallyEq {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {y : EuclideanPoint (n + 1)} (h : f =ᶠ[𝓝 y] g) (j : Fin (n + 1)) :
    ckPartial j f y = ckPartial j g y := by
  have h' : (fun z => 𝔈 n (f z)) =ᶠ[𝓝 y] fun z => 𝔈 n (g z) := h.mono fun z hz => by simp only [hz]
  simp only [ckPartial, h'.fderiv_eq]

/-- **`∂ⱼ^m (F + G c) = ∂ⱼ^m F + (∂ⱼ^m G) c`** on an open set where `F`, `G` are smooth; and
`∂ⱼ^m` keeps smoothness. -/
theorem ckPartial_iterate_add_mul_const {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (j : Fin (n + 1)) (c : EuclideanCliffordAlgebra n) :
    ∀ (m : ℕ) {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U → ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) U →
      ContDiffOn ℝ ∞ (fun y => 𝔈 n ((ckPartial j)^[m] F y)) U ∧
      EqOn ((ckPartial j)^[m] fun y => F y + G y * c)
        (fun y => (ckPartial j)^[m] F y + (ckPartial j)^[m] G y * c) U
  | 0, F, G, hF, _ => ⟨hF, fun _ _ => rfl⟩
  | m + 1, F, G, hF, hG => by
    obtain ⟨hFm, hm⟩ := ckPartial_iterate_add_mul_const hU j c m hF hG
    obtain ⟨hGm, -⟩ := ckPartial_iterate_add_mul_const hU j c m hG hG
    refine ⟨by rw [Function.iterate_succ_apply']; exact contDiffOn_coords_ckPartial hU hFm j,
      fun y hy => ?_⟩
    have hd : ∀ H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        ContDiffOn ℝ ∞ (fun y => 𝔈 n (H y)) U → DifferentiableAt ℝ (fun y => 𝔈 n (H y)) y :=
      fun H hH => (hH.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hGc : DifferentiableAt ℝ (fun z => 𝔈 n ((ckPartial j)^[m] G z * c)) y := by
      have : (fun z => 𝔈 n ((ckPartial j)^[m] G z * c)) =
          fun z => ckMulRightCoord c (𝔈 n ((ckPartial j)^[m] G z)) :=
        funext fun z => (ckMulRightCoord_apply c _).symm
      rw [this]
      exact (ckMulRightCoord c).differentiableAt.comp y (hd _ hGm)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPartial_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hm),
      ckPartial_add (hd _ hFm) hGc, ckPartial_mul_const (hd _ hGm)]

/-- `∂ⱼ^m` is local: functions equal on an open set have equal `∂ⱼ^m` there. -/
theorem ckPartial_iterate_eqOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (j : Fin (n + 1)) :
    ∀ (m : ℕ) {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}, EqOn F G U →
      EqOn ((ckPartial j)^[m] F) ((ckPartial j)^[m] G) U
  | 0, _, _, h => h
  | m + 1, F, G, h => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ckPartial_eq_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (ckPartial_iterate_eqOn hU j m h)) j

/-- The spatial derivatives along a list of coordinates. -/
theorem foldr_ckPartial_add_mul_const {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (α : Fin n → ℕ) (c : EuclideanCliffordAlgebra n) :
    ∀ (L : List (Fin n)) {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U → ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) U →
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) F y)) U ∧
      EqOn (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) fun y => F y + G y * c)
        (fun y => L.foldr (fun i g => (ckPartial i.succ)^[α i] g) F y +
          L.foldr (fun i g => (ckPartial i.succ)^[α i] g) G y * c) U
  | [], F, G, hF, _ => ⟨hF, fun _ _ => rfl⟩
  | i :: L, F, G, hF, hG => by
    obtain ⟨hFL, hL⟩ := foldr_ckPartial_add_mul_const hU α c L hF hG
    obtain ⟨hGL, -⟩ := foldr_ckPartial_add_mul_const hU α c L hG hG
    obtain ⟨hs, he⟩ := ckPartial_iterate_add_mul_const hU i.succ c (α i) hFL hGL
    refine ⟨by simpa only [List.foldr_cons] using hs, fun y hy => ?_⟩
    simp only [List.foldr_cons]
    rw [ckPartial_iterate_eqOn hU i.succ (α i) hL hy]
    exact he hy

/-- **`(F + G c)^{(α)} = F^{(α)} + G^{(α)} c`** on an open set where `F`, `G` are smooth. -/
theorem ckSpatialDeriv_add_mul_const {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (α : Fin n → ℕ) {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) (hG : ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) U)
    (c : EuclideanCliffordAlgebra n) :
    EqOn (ckSpatialDeriv α fun y => F y + G y * c)
      (fun y => ckSpatialDeriv α F y + ckSpatialDeriv α G y * c) U :=
  (foldr_ckPartial_add_mul_const hU α c (List.finRange n) hF hG).2

/-- `f^{(α)}` is local. -/
theorem ckSpatialDeriv_eqOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (α : Fin n → ℕ)
    {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (h : EqOn F G U) :
    EqOn (ckSpatialDeriv α F) (ckSpatialDeriv α G) U := by
  unfold ckSpatialDeriv
  induction List.finRange n with
  | nil => exact h
  | cons i L ih =>
    simp only [List.foldr_cons]
    exact ckPartial_iterate_eqOn hU i.succ (α i) ih

/-- **`∂ᵢ∂ⱼ = ∂ⱼ∂ᵢ`** at a point where `f` is of class `C²`. -/
theorem ckPartial_ckPartial_comm {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : ContDiffAt ℝ 2 (fun z => 𝔈 n (f z)) x) (i j : Fin (n + 1)) :
    ckPartial i (ckPartial j f) x = ckPartial j (ckPartial i f) x := by
  set g := fun z => 𝔈 n (f z)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have key : ∀ a b : Fin (n + 1), 𝔈 n (ckPartial a (ckPartial b f) x) =
      fderiv ℝ (fderiv ℝ g) x (standardBasisVector a) (standardBasisVector b) := fun a b => by
    rw [coords_ckPartial]
    have e : (fun y => 𝔈 n (ckPartial b f y)) = fun y => fderiv ℝ g y (standardBasisVector b) :=
      funext fun y => coords_ckPartial b f y
    rw [e, (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (standardBasisVector b) x)).fderiv]
    simp
  apply (𝔈 n).injective
  rw [key, key, hf.isSymmSndFDerivAt (by simp)]

/-- `∂ⱼ^m` keeps smoothness on an open set. -/
theorem contDiffOn_ckPartial_iterate {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (j : Fin (n + 1)) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) :
    ∀ m : ℕ, ContDiffOn ℝ ∞ (fun y => 𝔈 n ((ckPartial j)^[m] F y)) U
  | 0 => hF
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_coords_ckPartial hU (contDiffOn_ckPartial_iterate hU j hF m) j

/-- `∂ⱼ^m ∂_μ = ∂_μ ∂ⱼ^m` on an open set where `F` is smooth. -/
theorem ckPartial_iterate_ckPartial_eqOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (j μ : Fin (n + 1)) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) :
    ∀ m : ℕ, EqOn ((ckPartial j)^[m] (ckPartial μ F)) (ckPartial μ ((ckPartial j)^[m] F)) U
  | 0 => fun _ _ => rfl
  | m + 1 => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPartial_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hy)
        (ckPartial_iterate_ckPartial_eqOn hU j μ hF m)) j]
    exact ckPartial_ckPartial_comm (((contDiffOn_ckPartial_iterate hU j hF m).contDiffAt
      (hU.mem_nhds hy)).of_le (by simp)) j μ

/-- The spatial-derivative fold over a list keeps smoothness and is local. -/
theorem foldr_ckPartial_smooth {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (α : Fin n → ℕ)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) :
    ∀ L : List (Fin n), ContDiffOn ℝ ∞
      (fun y => 𝔈 n (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) F y)) U
  | [] => hF
  | i :: L => by
    simp only [List.foldr_cons]
    exact contDiffOn_ckPartial_iterate hU _ (foldr_ckPartial_smooth hU α hF L) _

theorem foldr_ckPartial_eqOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (α : Fin n → ℕ)
    {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (h : EqOn F G U) :
    ∀ L : List (Fin n), EqOn (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) F)
      (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) G) U
  | [] => h
  | i :: L => by
    simp only [List.foldr_cons]
    exact ckPartial_iterate_eqOn hU _ _ (foldr_ckPartial_eqOn hU α h L)

/-- **The spatial derivatives commute with `∂_μ`.** -/
theorem foldr_ckPartial_ckPartial_eqOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (α : Fin n → ℕ) (μ : Fin (n + 1)) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) :
    ∀ L : List (Fin n), EqOn (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) (ckPartial μ F))
      (ckPartial μ (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) F)) U
  | [] => fun _ _ => rfl
  | i :: L => fun y hy => by
    simp only [List.foldr_cons]
    rw [ckPartial_iterate_eqOn hU _ _ (foldr_ckPartial_ckPartial_eqOn hU α μ hF L) hy]
    exact ckPartial_iterate_ckPartial_eqOn hU _ μ (foldr_ckPartial_smooth hU α hF L) _ hy

/-- **Raising one exponent**: `F^{(α + εᵢ)} = ∂ᵢ F^{(α)}` along a list without repetitions. -/
theorem foldr_ckPartial_single {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (α : Fin n → ℕ)
    (i : Fin n) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) :
    ∀ L : List (Fin n), L.Nodup → i ∈ L →
      EqOn (L.foldr (fun l g => (ckPartial l.succ)^[((α + Pi.single i (1 : ℕ) : Fin n → ℕ)) l] g) F)
        (ckPartial i.succ (L.foldr (fun l g => (ckPartial l.succ)^[α l] g) F)) U
  | [], _, hi => absurd hi (List.not_mem_nil)
  | j :: L, hnd, hi => fun y hy => by
    simp only [List.foldr_cons]
    rcases eq_or_ne j i with rfl | hji
    · have hjL : j ∉ L := (List.nodup_cons.1 hnd).1
      have hsame : L.foldr (fun l g => (ckPartial l.succ)^[((α + Pi.single j (1 : ℕ) : Fin n → ℕ)) l] g) F =
          L.foldr (fun l g => (ckPartial l.succ)^[α l] g) F := by
        refine List.foldr_ext _ _ _ fun l hl g => ?_
        simp [Pi.add_apply, show l ≠ j from fun h => hjL (h ▸ hl)]
      rw [hsame]
      simp only [Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
    · have hiL : i ∈ L := (List.mem_cons.1 hi).resolve_left (Ne.symm hji)
      rw [show ((α + Pi.single i (1 : ℕ) : Fin n → ℕ)) j = α j by
        simp [Pi.single_eq_of_ne hji]]
      rw [ckPartial_iterate_eqOn hU _ _
        (foldr_ckPartial_single hU α i hF L (List.nodup_cons.1 hnd).2 hiL) hy]
      exact ckPartial_iterate_ckPartial_eqOn hU _ i.succ (foldr_ckPartial_smooth hU α hF L) _ hy

/-- `∂ⱼ(c F) = c ∂ⱼF` where `F` is differentiable. -/
theorem ckPartial_const_mul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x)
    (c : EuclideanCliffordAlgebra n) (j : Fin (n + 1)) :
    ckPartial j (fun y => c * f y) x = c * ckPartial j f x := by
  have h : (fun y => 𝔈 n (c * f y)) = fun y => cliffordMulCoord n (𝔈 n c) (𝔈 n (f y)) :=
    funext fun y => (cliffordMulCoord_apply c (f y)).symm
  simp only [ckPartial, h]
  rw [show fderiv ℝ (fun y => cliffordMulCoord n (𝔈 n c) (𝔈 n (f y))) x =
    (cliffordMulCoord n (𝔈 n c)).comp (fderiv ℝ (fun y => 𝔈 n (f y)) x) from
    ((cliffordMulCoord n (𝔈 n c)).hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  apply (𝔈 n).injective
  rw [LinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply, ← cliffordMulCoord_apply,
    LinearEquiv.apply_symm_apply]

theorem contDiffOn_coords_const_mul {U : Set (EuclideanPoint (n + 1))}
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) (c : EuclideanCliffordAlgebra n) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (c * F y)) U := by
  have h : (fun y => 𝔈 n (c * F y)) = fun y => cliffordMulCoord n (𝔈 n c) (𝔈 n (F y)) :=
    funext fun y => (cliffordMulCoord_apply c (F y)).symm
  rw [h]
  exact (cliffordMulCoord n (𝔈 n c)).contDiff.comp_contDiffOn hF

/-- `∂ⱼ^m (F + c G) = ∂ⱼ^m F + c ∂ⱼ^m G` on an open set where `F`, `G` are smooth. -/
theorem ckPartial_iterate_add_const_mul {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (j : Fin (n + 1)) (c : EuclideanCliffordAlgebra n) :
    ∀ (m : ℕ) {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U → ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) U →
      EqOn ((ckPartial j)^[m] fun y => F y + c * G y)
        (fun y => (ckPartial j)^[m] F y + c * (ckPartial j)^[m] G y) U
  | 0, _, _, _, _ => fun _ _ => rfl
  | m + 1, F, G, hF, hG => fun y hy => by
    have hm := ckPartial_iterate_add_const_mul hU j c m hF hG
    have hd : ∀ H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        ContDiffOn ℝ ∞ (fun y => 𝔈 n (H y)) U → DifferentiableAt ℝ (fun y => 𝔈 n (H y)) y :=
      fun H hH => (hH.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPartial_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hm),
      ckPartial_add (hd _ (contDiffOn_ckPartial_iterate hU j hF m))
        (hd _ (contDiffOn_coords_const_mul (contDiffOn_ckPartial_iterate hU j hG m) c)),
      ckPartial_const_mul (hd _ (contDiffOn_ckPartial_iterate hU j hG m))]

theorem foldr_ckPartial_add_const_mul {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (α : Fin n → ℕ) (c : EuclideanCliffordAlgebra n) :
    ∀ (L : List (Fin n)) {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U → ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) U →
      EqOn (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) fun y => F y + c * G y)
        (fun y => L.foldr (fun i g => (ckPartial i.succ)^[α i] g) F y +
          c * L.foldr (fun i g => (ckPartial i.succ)^[α i] g) G y) U
  | [], _, _, _, _ => fun _ _ => rfl
  | i :: L, F, G, hF, hG => fun y hy => by
    simp only [List.foldr_cons]
    rw [ckPartial_iterate_eqOn hU _ _ (foldr_ckPartial_add_const_mul hU α c L hF hG) hy]
    exact ckPartial_iterate_add_const_mul hU _ c _ (foldr_ckPartial_smooth hU α hF L)
      (foldr_ckPartial_smooth hU α hG L) hy

/-- `0^{(α)} = 0`. -/
theorem ckSpatialDeriv_zero (α : Fin n → ℕ) :
    ckSpatialDeriv α (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra n)) = 0 := by
  have h0 : ∀ j : Fin (n + 1), ckPartial j (fun _ : EuclideanPoint (n + 1) =>
      (0 : EuclideanCliffordAlgebra n)) = fun _ => 0 := fun j => by
    funext x; simp [ckPartial]
  have hit : ∀ (j : Fin (n + 1)) (m : ℕ), (ckPartial j)^[m] (fun _ : EuclideanPoint (n + 1) =>
      (0 : EuclideanCliffordAlgebra n)) = fun _ => 0 := fun j m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, h0]
  unfold ckSpatialDeriv
  induction List.finRange n with
  | nil => rfl
  | cons i L ih => simp only [List.foldr_cons, ih]; exact hit _ _


/-- `(∑ cᵢ Fᵢ)^{(α)} = ∑ cᵢ Fᵢ^{(α)}` on an open set where the `Fᵢ` are smooth. -/
theorem ckSpatialDeriv_sum_const_mul {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (α : Fin n → ℕ) {ι : Type*} (s : Finset ι) (c : ι → EuclideanCliffordAlgebra n)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i, ContDiffOn ℝ ∞ (fun y => 𝔈 n (F i y)) U) :
    EqOn (ckSpatialDeriv α fun y => ∑ i ∈ s, c i * F i y)
      (fun y => ∑ i ∈ s, c i * ckSpatialDeriv α (F i) y) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    simp only [Finset.sum_empty]
    exact congrFun (ckSpatialDeriv_zero α) y
  | insert a s ha ih =>
    intro y hy
    have hs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (∑ i ∈ s, c i * F i y)) U := by
      simp only [map_sum]
      exact ContDiffOn.sum fun i _ => contDiffOn_coords_const_mul (hF i) (c i)
    have e : (fun y => ∑ i ∈ insert a s, c i * F i y) =
        fun y => (∑ i ∈ s, c i * F i y) + c a * F a y := by
      funext y; rw [Finset.sum_insert ha, add_comm]
    rw [e]
    show _ = ∑ i ∈ insert a s, c i * ckSpatialDeriv α (F i) y
    rw [Finset.sum_insert ha, add_comm (c a * ckSpatialDeriv α (F a) y)]
    unfold ckSpatialDeriv
    rw [foldr_ckPartial_add_const_mul hU α (c a) _ hs (hF a) hy]
    have := ih hy
    unfold ckSpatialDeriv at this
    dsimp only at this ⊢
    rw [this]

/-- `F^{(0)} = F`. -/
theorem ckSpatialDeriv_zero_index (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckSpatialDeriv 0 F = F := by
  unfold ckSpatialDeriv
  induction List.finRange n with
  | nil => rfl
  | cons i L ih => rw [List.foldr_cons, ih]; rfl

/-- **Unique continuation from the spatial derivatives at a point**, `n ≥ 1`: a smooth left monogenic
function on a connected open set all of whose spatial derivatives `∂^α/∂x₁^{α¹}⋯∂x_n^{αⁿ}` vanish at
one of its points vanishes. -/
theorem eqOn_zero_of_ckSpatialDeriv_eq_zero (hn : 1 ≤ n) {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hUc : IsPreconnected U) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (h y)) U) (hD : EqOn (ckPointDirac h) 0 U)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ U) (h0 : ∀ α, ckSpatialDeriv α h t = 0) :
    EqOn h 0 U := by
  let T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → Prop := fun u =>
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (u y)) U ∧ EqOn (ckPointDirac u) 0 U ∧
      ∀ α, ckSpatialDeriv α u t = 0
  have hspat : ∀ u, T u → ∀ (i : Fin n) α, ckSpatialDeriv α (ckPartial i.succ u) t = 0 :=
    fun u hu i α => by
      unfold ckSpatialDeriv
      rw [foldr_ckPartial_ckPartial_eqOn hU α i.succ hu.1 _ ht,
        ← foldr_ckPartial_single hU α i hu.1 _ (List.nodup_finRange n) (List.mem_finRange i) ht]
      exact hu.2.2 _
  have hclosed : ∀ u, T u → ∀ μ, T (ckPartial μ u) := by
    intro u hu μ
    refine ⟨contDiffOn_coords_ckPartial hU hu.1 μ, fun x hx => ?_, fun α => ?_⟩
    · rw [ckPointDirac_ckPartial_eq μ (hu.1.contDiffAt (hU.mem_nhds hx)),
        ckPartial_eq_of_eventuallyEq (g := fun _ => 0) (Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
          fun y hy => hu.2.1 hy) μ]
      simp [ckPartial]
    · refine Fin.cases ?_ (fun i => hspat u hu i α) μ
      have he : EqOn (ckPartial 0 u)
          (fun y => ∑ i : Fin n, (-CliffordAlgebra.ι (euclideanQuadraticForm n)
            (standardBasisVector i)) * ckPartial i.succ u y) U := fun y hy => by
        have := hu.2.1 hy
        simp only [ckPointDirac, Pi.zero_apply] at this
        simp only [neg_mul, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_left this
      rw [ckSpatialDeriv_eqOn hU α he ht, ckSpatialDeriv_sum_const_mul hU α Finset.univ
        (fun i => -CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
        (F := fun i => ckPartial i.succ u) (fun i => contDiffOn_coords_ckPartial hU hu.1 i.succ) ht]
      exact Finset.sum_eq_zero fun i _ => by rw [hspat u hu i α, mul_zero]
  have hderiv : ∀ m u, T u → iteratedFDeriv ℝ m (fun y => 𝔈 n (u y)) t = 0 := by
    intro m
    induction m with
    | zero =>
      intro u hu
      ext v
      rw [iteratedFDeriv_zero_apply]
      have := hu.2.2 0
      rw [ckSpatialDeriv_zero_index] at this
      simp [this]
    | succ m ih =>
      intro u hu
      ext v
      rw [iteratedFDeriv_succ_apply_eq_sum_partial hU hu.1 m ht v]
      have hp : ∀ i : Fin (n + 1), (fun z => fderiv ℝ (fun y => 𝔈 n (u y)) z (standardBasisVector i)) =
          fun z => 𝔈 n (ckPartial i u z) := fun i => funext fun z => (coords_ckPartial i u z).symm
      simp [hp, ih _ (hclosed u hu _)]
  have hT : T h := ⟨hs, hD, h0⟩
  have hA := analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn hU (k := 1) hs (by simpa using hD)
  obtain ⟨p, r, hr⟩ := hA t ht
  have hev : (fun y => 𝔈 n (h y)) =ᶠ[𝓝 t] 0 := by
    filter_upwards [Metric.eball_mem_nhds (x := t) hr.r_pos] with z hz
    have hz' : z - t ∈ Metric.eball (0 : EuclideanPoint (n + 1)) r := by
      rw [Metric.mem_eball, edist_zero_right, ← edist_eq_enorm_sub]
      exact hz
    have hsum := hr.hasSum_iteratedFDeriv hz'
    simp only [hderiv _ h hT, zero_apply, smul_zero, add_sub_cancel] at hsum
    exact hsum.unique hasSum_zero
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc ht hev
  intro y hy
  exact (𝔈 n).injective (by simpa using heq hy)

/-- `Dʲ` keeps smoothness on an open set. -/
theorem contDiffOn_ckPointDirac_iterate_of_smooth {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPointDirac^[j] f y)) U := by
  rw [contDiffOn_infty]
  intro N
  exact contDiffOn_ckPointDirac_iterate j hU (hf.of_le (by exact_mod_cast le_top))

namespace CKBergmanSpace

variable {Ω : Set (EuclideanPoint (n + 1))} {hn : 1 ≤ n} {hΩ : IsOpen Ω} {k : ℕ}

/-- **`f ↦ (Dᵏf)^{(α)}(t)`**, the functionals of [DB78, §3.3.2]. -/
def spatialAt (k : ℕ) (α : Fin n → ℕ) (t : EuclideanPoint (n + 1))
    (f : CKBergmanSpace (k + 1) hn hΩ) : EuclideanCliffordAlgebra n :=
  ckSpatialDeriv α (ckPointDirac^[k] f.val) t

/-- `(Dᵏ(f + a·g))^{(α)}(t) = (Dᵏf)^{(α)}(t) + (Dᵏg)^{(α)}(t) ā`, `a·g = g ā`. -/
theorem spatialAt_add_smul {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) (α : Fin n → ℕ)
    (f g : CKBergmanSpace (k + 1) hn hΩ) (a : EuclideanCliffordAlgebra n) :
    spatialAt k α t (f + a • g) = spatialAt k α t f + spatialAt k α t g * cliffordConj a := by
  have hf := f.val_mem.contDiffOn hn hΩ
  have hg := g.val_mem.contDiffOn hn hΩ
  have hv : (f + a • g).val = fun x => f.val x + g.val x * cliffordConj a := by
    rw [val_add, val_cliffordSmul]
  have hD : EqOn (ckPointDirac^[k] (f + a • g).val)
      (fun y => ckPointDirac^[k] f.val y + ckPointDirac^[k] g.val y * cliffordConj a) Ω := by
    intro y hy
    rw [hv, ckPointDirac_iterate_add_eqOn hΩ hf (by
      have : (fun y => 𝔈 n (g.val y * cliffordConj a)) =
          fun y => ckMulRightCoord (cliffordConj a) (𝔈 n (g.val y)) :=
        funext fun z => (ckMulRightCoord_apply _ _).symm
      rw [this]; exact (ckMulRightCoord _).contDiff.comp_contDiffOn hg) k hy]
    dsimp only
    rw [ckPointDirac_iterate_mul_const_eqOn hΩ hg _ k hy]
  unfold spatialAt
  rw [ckSpatialDeriv_eqOn hΩ α hD ht, ckSpatialDeriv_add_mul_const hΩ α
    (contDiffOn_ckPointDirac_iterate_of_smooth hΩ hf k)
    (contDiffOn_ckPointDirac_iterate_of_smooth hΩ hg k) _ ht]

end CKBergmanSpace

/-- `2λx + λ²y ≥ 0` for all `λ` forces `x = 0`. -/
theorem eq_zero_of_forall_two_mul_add_sq_nonneg {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ r : ℝ, 0 ≤ 2 * r * x + r ^ 2 * y) : x = 0 := by
  have h1 := h (-x / (y + 1))
  have hy1 : 0 < y + 1 := by linarith
  have h2 : 0 ≤ (2 * (-x / (y + 1)) * x + (-x / (y + 1)) ^ 2 * y) * (y + 1) ^ 2 :=
    mul_nonneg h1 (by positivity)
  have h3 : (2 * (-x / (y + 1)) * x + (-x / (y + 1)) ^ 2 * y) * (y + 1) ^ 2 = -x ^ 2 * (y + 2) := by
    field_simp; ring
  rw [h3] at h2
  nlinarith [sq_nonneg x]

/-- **A non-unit of `Cl_{0,n}` is a left zero divisor**: `Cl_{0,n}` is finite-dimensional, so an
injective left multiplication is onto. -/
theorem exists_mul_eq_zero_of_not_isUnit {a : EuclideanCliffordAlgebra n} (ha : ¬IsUnit a) :
    ∃ b ≠ 0, a * b = 0 := by
  have : FiniteDimensional ℝ (EuclideanCliffordAlgebra n) :=
    LinearEquiv.finiteDimensional (𝔈 n).symm
  by_contra hcon
  push Not at hcon
  have hinj : ∀ c : EuclideanCliffordAlgebra n, Function.Injective (LinearMap.mulLeft ℝ c) →
      ∃ d, c * d = 1 := fun c hc =>
    (LinearMap.injective_iff_surjective.1 hc) 1
  have hLa : Function.Injective (LinearMap.mulLeft ℝ a) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    by_contra hb0
    exact hcon b hb0 hb
  obtain ⟨b, hab⟩ := hinj a hLa
  have hLb : Function.Injective (LinearMap.mulLeft ℝ b) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have : a * (b * x) = x := by rw [← mul_assoc, hab, one_mul]
    rw [← this, show b * x = 0 from hx, mul_zero]
  obtain ⟨c, hbc⟩ := hinj b hLb
  have hca : c = a := by
    calc c = (a * b) * c := by rw [hab, one_mul]
      _ = a := by rw [mul_assoc, hbc, mul_one]
  rw [hca] at hbc
  exact ha ⟨⟨a, b, hab, hbc⟩, rfl⟩


/-- `(f, g)_k` depends only on `f` in `Ω`. -/
theorem ckBergmanInner_congr_left {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f f' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (h : EqOn f f' Ω)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckBergmanInner k Ω f g = ckBergmanInner k Ω f' g := by
  unfold ckBergmanInner
  congr 1
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => Finset.sum_congr rfl fun j _ => ?_
  rw [ckSelf_eqOn_of_eqOn hΩ h j hx]


namespace CKBergmanSpace

variable {Ω : Set (EuclideanPoint (n + 1))} {hn : 1 ≤ n} {hΩ : IsOpen Ω} {k : ℕ}

/-- `0 < k + 1`, for the norm of `ML²_{k+1}(Ω; A)`. -/
local instance factSuccPos (k : ℕ) : Fact (0 < k + 1) := ⟨Nat.succ_pos k⟩

/-- **[DB78, Lemma 3.2]**, in the module: an element `G` of minimal norm under the constraints
`(DᵏG)^{(αⱼ)}(t) = e₀δᵢⱼ`, `j ≤ i`, is orthogonal to every `f` with `(Dᵏf)^{(αⱼ)}(t) = 0`, `j ≤ i`. -/
theorem cliffordInner_eq_zero_of_minimal {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    (e : ℕ ≃ (Fin n → ℕ)) {i : ℕ} {G : CKBergmanSpace (k + 1) hn hΩ}
    (hG : ∀ j ≤ i, spatialAt k (e j) t G = if j = i then 1 else 0)
    (hmin : ∀ F : CKBergmanSpace (k + 1) hn hΩ,
      (∀ j ≤ i, spatialAt k (e j) t F = if j = i then 1 else 0) → ‖G‖ ≤ ‖F‖)
    {f : CKBergmanSpace (k + 1) hn hΩ} (hf : ∀ j ≤ i, spatialAt k (e j) t f = 0) :
    cliffordInner G f = 0 := by
  refine eq_zero_of_forall_cliffordTrace_mul_eq_zero fun b => ?_
  set v : CKBergmanSpace (k + 1) hn hΩ := cliffordConj b • f
  have hv : inner ℝ G v = cliffordTrace n (cliffordInner G f * b) := by
    rw [← isCliffordInner.trace_eq_inner, cliffordInner_smul_right isCliffordInner
      (fun f g => cliffordInner_comm f g), cliffordConj_cliffordConj]
  rw [← hv]
  refine eq_zero_of_forall_two_mul_add_sq_nonneg (sq_nonneg ‖v‖) fun r => ?_
  have hF : ∀ j ≤ i, spatialAt k (e j) t (G + (r • cliffordConj b) • f) =
      if j = i then 1 else 0 := fun j hj => by
    rw [spatialAt_add_smul ht, hf j hj, zero_mul, add_zero, hG j hj]
  have h1 := hmin _ hF
  rw [smul_assoc] at h1
  have h2 : ‖G + r • v‖ ^ 2 = ‖G‖ ^ 2 + 2 * r * inner ℝ G v + r ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg G, norm_nonneg (G + r • v), pow_le_pow_left₀ (norm_nonneg G) h1 2]

/-- `G` is a family of elements of minimal norm under the constraints of [DB78, §3.3.2]. -/
def IsMinimalFamily (e : ℕ ≃ (Fin n → ℕ)) (t : EuclideanPoint (n + 1))
    (G : ℕ → CKBergmanSpace (k + 1) hn hΩ) : Prop :=
  ∀ i, (∀ j ≤ i, spatialAt k (e j) t (G i) = if j = i then 1 else 0) ∧
    ∀ F : CKBergmanSpace (k + 1) hn hΩ,
      (∀ j ≤ i, spatialAt k (e j) t F = if j = i then 1 else 0) → ‖G i‖ ≤ ‖F‖

/-- `(f, g + h)_k = (f, g)_k + (f, h)_k`. -/
theorem cliffordInner_add_right (f g h : CKBergmanSpace (k + 1) hn hΩ) :
    cliffordInner f (g + h) = cliffordInner f g + cliffordInner f h := by
  rw [cliffordInner_comm, isCliffordInner.add_left, map_add, ← cliffordInner_comm,
    ← cliffordInner_comm]

/-- **[DB78, Lemma 3.2, Corollary 1]**: `(gᵢ, gⱼ)_k = 0` for `i ≠ j`. -/
theorem cliffordInner_eq_zero_of_ne {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {G : ℕ → CKBergmanSpace (k + 1) hn hΩ} (hG : IsMinimalFamily e t G)
    {i j : ℕ} (hij : i ≠ j) : cliffordInner (G i) (G j) = 0 := by
  have key : ∀ i j, i < j → cliffordInner (G i) (G j) = 0 := fun i j hlt =>
    cliffordInner_eq_zero_of_minimal ht e (hG i).1 (hG i).2 fun l hl => by
      rw [(hG j).1 l (by omega), ite_eq_right_iff.2 fun h => absurd h (by omega)]
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [cliffordInner_comm, key j i h, map_zero]

/-- **[DB78, Lemma 3.3]**: `(gᵢ, gᵢ)_k` is invertible. -/
theorem isUnit_cliffordInner_self {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {G : ℕ → CKBergmanSpace (k + 1) hn hΩ} (hG : IsMinimalFamily e t G)
    (i : ℕ) : IsUnit (cliffordInner (G i) (G i)) := by
  by_contra hu
  obtain ⟨b, hb0, hab⟩ := exists_mul_eq_zero_of_not_isUnit hu
  set v := cliffordConj b • G i
  have hvv : cliffordInner v v = 0 := by
    rw [isCliffordInner.smul_left, cliffordInner_smul_right isCliffordInner
      (fun f g => cliffordInner_comm f g), cliffordConj_cliffordConj, hab, mul_zero]
  have hv0 : v = 0 := by
    have h := isCliffordInner.trace_eq_inner v v
    rw [hvv, map_zero] at h
    exact inner_self_eq_zero.1 h.symm
  have h1 := spatialAt_add_smul ht (e i) 0 (G i) (cliffordConj b)
  rw [zero_add, show cliffordConj b • G i = v from rfl, hv0, (hG i).1 i le_rfl, ite_eq_left_iff.2 fun h => absurd rfl h,
    one_mul, cliffordConj_cliffordConj] at h1
  exact hb0 (left_eq_add.1 h1)

/-- **[DB78, Lemma 3.4]**: `f` orthogonal to `g₀, …, gᵢ` has `(Dᵏf)^{(αⱼ)}(t) = 0`, `j ≤ i`. -/
theorem spatialAt_eq_zero_of_orthogonal {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {G : ℕ → CKBergmanSpace (k + 1) hn hΩ} (hG : IsMinimalFamily e t G)
    {f : CKBergmanSpace (k + 1) hn hΩ} {i : ℕ} (hf : ∀ j ≤ i, cliffordInner (G j) f = 0) :
    ∀ j ≤ i, spatialAt k (e j) t f = 0 := by
  have step : ∀ j ≤ i, (∀ l < j, spatialAt k (e l) t f = 0) → spatialAt k (e j) t f = 0 := by
    intro j hj hlt
    set s := spatialAt k (e j) t f
    set c := cliffordConj (-s)
    have hf' : ∀ l ≤ j, spatialAt k (e l) t (f + c • G j) = 0 := fun l hl => by
      rw [spatialAt_add_smul ht, (hG j).1 l hl]
      rcases eq_or_lt_of_le hl with rfl | hl'
      · rw [ite_eq_left_iff.2 fun h => absurd rfl h, one_mul, cliffordConj_cliffordConj]; simp [s]
      · rw [ite_eq_right_iff.2 fun h => absurd h (ne_of_lt hl'), zero_mul, add_zero, hlt l hl']
    have h0 := cliffordInner_eq_zero_of_minimal ht e (hG j).1 (hG j).2 hf'
    rw [cliffordInner_add_right, hf j hj, zero_add, cliffordInner_smul_right isCliffordInner
      (fun f g => cliffordInner_comm f g), cliffordConj_cliffordConj] at h0
    have hu := isUnit_cliffordInner_self ht hG j
    have : cliffordInner (G j) (G j) * s = 0 := by
      rw [show s = -(-s) by simp, mul_neg, h0, neg_zero]
    exact (hu.mul_right_eq_zero).1 this
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih => exact step j hj fun l hl => ih l hl (by omega)

/-- The element `1_Ω φ` of `ML²_{k+1}(Ω; A)` of a function of it. -/
def ofFun {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hφ : IsCKBergman (k + 1) Ω φ) :
    CKBergmanSpace (k + 1) hn hΩ :=
  mk (Ω.indicator φ) (hφ.indicator hΩ) fun _ hx => indicator_of_notMem hx _

theorem ofFun_val_eqOn {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : IsCKBergman (k + 1) Ω φ) : EqOn (ofFun (hn := hn) (hΩ := hΩ) hφ).val φ Ω := fun x hx => by
  simp only [ofFun, val_mk, indicator_of_mem hx]

theorem spatialAt_ofFun {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) (α : Fin n → ℕ)
    {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hφ : IsCKBergman (k + 1) Ω φ) :
    spatialAt k α t (ofFun (hn := hn) (hΩ := hΩ) hφ) = ckSpatialDeriv α (ckPointDirac^[k] φ) t :=
  ckSpatialDeriv_eqOn hΩ α (fun _ hx => (ckPointDirac_iterate_eventuallyEq k
    (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun _ hy => ofFun_val_eqOn hφ hy)).eq_of_nhds) ht

theorem spatialAt_val {t : EuclideanPoint (n + 1)} (α : Fin n → ℕ) (F : CKBergmanSpace (k + 1) hn hΩ) :
    spatialAt k α t F = ckSpatialDeriv α (ckPointDirac^[k] F.val) t := rfl

theorem cliffordInner_ofFun {φ ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : IsCKBergman (k + 1) Ω φ) (hψ : IsCKBergman (k + 1) Ω ψ) :
    cliffordInner (ofFun (hn := hn) (hΩ := hΩ) hφ) (ofFun (hn := hn) (hΩ := hΩ) hψ) =
      ckBergmanInner (k + 1) Ω φ ψ := by
  rw [cliffordInner, ckBergmanInner_congr_left hΩ (ofFun_val_eqOn hφ),
    ckBergmanInner_congr_right hΩ _ (ofFun_val_eqOn hψ)]

theorem cliffordInner_ofFun_val {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : IsCKBergman (k + 1) Ω φ) (F : CKBergmanSpace (k + 1) hn hΩ) :
    cliffordInner (ofFun (hn := hn) (hΩ := hΩ) hφ) F = ckBergmanInner (k + 1) Ω φ F.val := by
  rw [cliffordInner, ckBergmanInner_congr_left hΩ (ofFun_val_eqOn hφ)]

theorem norm_ofFun {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : IsCKBergman (k + 1) Ω φ) :
    ‖ofFun (hn := hn) (hΩ := hΩ) hφ‖ = ckBergmanNorm (k + 1) Ω φ := by
  rw [norm_eq, ckBergmanNorm_congr hΩ (ofFun_val_eqOn hφ)]

/-- A minimal family of functions is one of the module. -/
theorem isMinimalFamily_of {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)}
    {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) :
    IsMinimalFamily (hn := hn) (hΩ := hΩ) e t fun i => ofFun (hg i).1.1 := by
  intro i
  refine ⟨fun j hj => by rw [spatialAt_ofFun ht]; exact (hg i).1.2 j hj, fun F hF => ?_⟩
  rw [norm_ofFun, norm_eq]
  exact (hg i).2 ⟨F.val_mem, fun j hj => by rw [← spatialAt_val]; exact hF j hj⟩

theorem val_zero_eq : (0 : CKBergmanSpace (k + 1) hn hΩ).val = fun _ => 0 := by
  have h := val_sub (0 : CKBergmanSpace (k + 1) hn hΩ) 0
  rw [sub_self] at h
  funext x
  have := congrFun h x
  simpa using this

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → CKBergmanSpace (k + 1) hn hΩ)
    (x : EuclideanPoint (n + 1)) : (∑ i ∈ s, f i).val x = ∑ i ∈ s, (f i).val x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, val_add]
    show (f a).val x + (∑ i ∈ s, f i).val x = _
    rw [Finset.sum_insert ha, ih]

/-- **[DB78, Theorem 3.7]**, in the module: `F = h + φ` with `h ⊥ gᵢ` for all `i` and `φ` a limit of
finite right combinations `∑_{i<N} gᵢ aᵢ`. -/
theorem exists_orthogonal_add_tendsto {G : ℕ → CKBergmanSpace (k + 1) hn hΩ}
    (F : CKBergmanSpace (k + 1) hn hΩ) :
    ∃ h : CKBergmanSpace (k + 1) hn hΩ, (∀ i, cliffordInner (G i) h = 0) ∧
      ∃ (N : ℕ → ℕ) (a : ℕ → ℕ → EuclideanCliffordAlgebra n),
        Tendsto (fun m => ‖F - h - ∑ i ∈ Finset.range (N m), a m i • G i‖) atTop (𝓝 0) := by
  set V := Submodule.span (EuclideanCliffordAlgebra n) (Set.range G)
  set W : Submodule ℝ (CKBergmanSpace (k + 1) hn hΩ) := (V.restrictScalars ℝ).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set φ := W.starProjection F
  refine ⟨F - φ, fun i => ?_, ?_⟩
  · refine eq_zero_of_forall_cliffordTrace_mul_eq_zero fun c => ?_
    have hmem : c • G i ∈ W := Submodule.le_topologicalClosure _
      (V.smul_mem c (Submodule.subset_span ⟨i, rfl⟩))
    have h0 := Submodule.starProjection_inner_eq_zero (K := W) F _ hmem
    rw [real_inner_comm, ← isCliffordInner.trace_eq_inner, isCliffordInner.smul_left,
      cliffordTrace_mul_comm] at h0
    exact h0
  · have hφ : φ ∈ closure (V : Set (CKBergmanSpace (k + 1) hn hΩ)) := by
      have := W.starProjection_apply_mem F
      have hW : (W : Set (CKBergmanSpace (k + 1) hn hΩ)) = closure (V : Set _) :=
        Submodule.topologicalClosure_coe _
      rw [← hW]
      exact this
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hφ
    choose c hc using fun m => Finsupp.mem_span_range_iff_exists_finsupp.1 (hu m)
    classical
    refine ⟨fun m => (c m).support.sup id + 1, fun m i => c m i, ?_⟩
    have hsum : ∀ m, ∑ i ∈ Finset.range ((c m).support.sup id + 1), c m i • G i = u m := fun m => by
      rw [← hc m, Finsupp.sum]
      refine (Finset.sum_subset (fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le
        (Finset.le_sup (f := id) hi))) fun i _ hi => ?_).symm
      rw [Finsupp.notMem_support_iff.1 hi, zero_smul]
    have h1 : ∀ m, F - (F - φ) - ∑ i ∈ Finset.range ((c m).support.sup id + 1), c m i • G i =
        φ - u m := fun m => by rw [hsum]; abel
    simp only [h1]
    have := tendsto_iff_norm_sub_tendsto_zero.1 hlim
    exact this.congr fun m => norm_sub_rev _ _


end CKBergmanSpace

section Statements

variable {Ω : Set (EuclideanPoint (n + 1))} {k : ℕ}

/-- [DB78, Lemma 3.2]. -/
theorem ckBergmanInner_eq_zero_of_spatial (hn : 1 ≤ n) (hΩ : IsOpen Ω) {t : EuclideanPoint (n + 1)}
    (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) {i : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman (k + 1) Ω f)
    (h0 : ∀ j ≤ i, ckSpatialDeriv (e j) (ckPointDirac^[k] f) t = 0) :
    ckBergmanInner (k + 1) Ω (g i) f = 0 := by
  have hG := CKBergmanSpace.isMinimalFamily_of (hn := hn) (hΩ := hΩ) ht hg
  rw [← CKBergmanSpace.cliffordInner_ofFun (hg i).1.1 hf]
  exact CKBergmanSpace.cliffordInner_eq_zero_of_minimal ht e (hG i).1 (hG i).2 fun j hj => by
    rw [CKBergmanSpace.spatialAt_ofFun ht]; exact h0 j hj

/-- [DB78, Lemma 3.2, Corollary 1]. -/
theorem ckBergmanInner_minimal_eq_zero_of_ne (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)}
    {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) {i j : ℕ} (hij : i ≠ j) :
    ckBergmanInner (k + 1) Ω (g i) (g j) = 0 := by
  rw [← CKBergmanSpace.cliffordInner_ofFun (hn := hn) (hΩ := hΩ) (hg i).1.1 (hg j).1.1]
  exact CKBergmanSpace.cliffordInner_eq_zero_of_ne ht (CKBergmanSpace.isMinimalFamily_of ht hg) hij

/-- [DB78, Lemma 3.3]. -/
theorem isUnit_ckBergmanInner_minimal (hn : 1 ≤ n) (hΩ : IsOpen Ω) {t : EuclideanPoint (n + 1)}
    (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) (i : ℕ) :
    IsUnit (ckBergmanInner (k + 1) Ω (g i) (g i)) := by
  rw [← CKBergmanSpace.cliffordInner_ofFun (hn := hn) (hΩ := hΩ) (hg i).1.1 (hg i).1.1]
  exact CKBergmanSpace.isUnit_cliffordInner_self ht (CKBergmanSpace.isMinimalFamily_of ht hg) i

/-- [DB78, Lemma 3.4]. -/
theorem ckSpatialDeriv_eq_zero_of_orthogonal (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)}
    {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) {i : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman (k + 1) Ω f)
    (h0 : ∀ j ≤ i, ckBergmanInner (k + 1) Ω (g j) f = 0) :
    ∀ j ≤ i, ckSpatialDeriv (e j) (ckPointDirac^[k] f) t = 0 := by
  intro j hj
  rw [← CKBergmanSpace.spatialAt_ofFun (hn := hn) (hΩ := hΩ) ht _ hf]
  exact CKBergmanSpace.spatialAt_eq_zero_of_orthogonal ht (CKBergmanSpace.isMinimalFamily_of ht hg)
    (fun l hl => by rw [CKBergmanSpace.cliffordInner_ofFun]; exact h0 l hl) j hj

/-- [DB78, Theorem 3.6]: `f ∈ ML²_k` is orthogonal to the `g_i` of `ML²_{k+1}`. -/
theorem ckBergmanInner_minimal_eq_zero_of_isCKBergman (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)}
    {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f) (i : ℕ) :
    ckBergmanInner (k + 1) Ω (g i) f = 0 :=
  ckBergmanInner_eq_zero_of_spatial hn hΩ ht hg (hf.mono hn hΩ (Nat.le_succ k)) fun j _ => by
    rw [ckSpatialDeriv_eqOn hΩ (e j) (G := fun _ => 0) (fun x hx => hf.2.1 hx) ht,
      ckSpatialDeriv_zero]
    rfl

/-- [DB78, Theorem 3.5]: `f ∈ ML²_{k+1}` orthogonal to every `gᵢ` lies in `ML²_k`, `Ω` connected:
by Lemma 3.4 every spatial derivative of the monogenic `Dᵏf` vanishes at `t`. -/
theorem isCKBergman_of_orthogonal (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)}
    {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman (k + 1) Ω f)
    (h0 : ∀ i, ckBergmanInner (k + 1) Ω (g i) f = 0) : IsCKBergman k Ω f := by
  have hs := hf.contDiffOn hn hΩ
  have hspat : ∀ α, ckSpatialDeriv α (ckPointDirac^[k] f) t = 0 := fun α => by
    have := ckSpatialDeriv_eq_zero_of_orthogonal hn hΩ ht hg hf (i := e.symm α)
      (fun j _ => h0 j) (e.symm α) le_rfl
    rwa [Equiv.apply_symm_apply] at this
  have hz := eqOn_zero_of_ckSpatialDeriv_eq_zero hn hΩ hc.isPreconnected
    (contDiffOn_ckPointDirac_iterate_of_smooth hΩ hs k)
    (fun x hx => by rw [← Function.iterate_succ_apply' ckPointDirac]; exact hf.2.1 hx) ht hspat
  exact ⟨hf.1.of_le (by norm_cast; omega), hz, fun j hj => hf.2.2 j (by omega)⟩

/-- [DB78, Theorem 3.7]: `ML²_{k+1}(Ω; A) = ML²_k(Ω; A) ⊕ c(sp_A(gᵢ))`, `Ω` connected. -/
theorem exists_isCKBergman_add_tendsto (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)}
    {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman (k + 1) Ω f) :
    ∃ h, IsCKBergman k Ω h ∧ ∃ (N : ℕ → ℕ) (a : ℕ → ℕ → EuclideanCliffordAlgebra n),
      Tendsto (fun m => ckBergmanNorm (k + 1) Ω
        (fun x => f x - h x - ∑ i ∈ Finset.range (N m), g i x * a m i)) atTop (𝓝 0) := by
  have : Fact (0 < k + 1) := ⟨Nat.succ_pos k⟩
  set G : ℕ → CKBergmanSpace (k + 1) hn hΩ := fun i => CKBergmanSpace.ofFun (hg i).1.1
  set F : CKBergmanSpace (k + 1) hn hΩ := CKBergmanSpace.ofFun hf
  obtain ⟨H, hH, N, a, hlim⟩ := CKBergmanSpace.exists_orthogonal_add_tendsto (G := G) F
  refine ⟨H.val, isCKBergman_of_orthogonal hn hΩ hc ht hg H.val_mem fun i => ?_, N,
    fun m i => cliffordConj (a m i), hlim.congr fun m => ?_⟩
  · rw [← CKBergmanSpace.cliffordInner_ofFun_val]; exact hH i
  · rw [CKBergmanSpace.norm_eq]
    refine ckBergmanNorm_congr hΩ fun x hx => ?_
    simp only [CKBergmanSpace.val_sub, CKBergmanSpace.val_sum, CKBergmanSpace.val_cliffordSmul, F, G,
      CKBergmanSpace.ofFun_val_eqOn _ hx]

/-- `ML²_k(Ω; A)` is closed under finite sums. -/
theorem isCKBergman_sum (hn : 1 ≤ n) (hΩ : IsOpen Ω) {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hF : ∀ i ∈ s, IsCKBergman k Ω (F i)) :
    IsCKBergman k Ω (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCKBergman_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add hn hΩ
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- `‖A + B‖_{k+1} ≤ ‖A‖_{k+1} + ‖B‖_{k+1}` in `ML²_{k+1}(Ω; A)`. -/
theorem ckBergmanNorm_add_le (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {A B : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hA : IsCKBergman (k + 1) Ω A)
    (hB : IsCKBergman (k + 1) Ω B) :
    ckBergmanNorm (k + 1) Ω (fun x => A x + B x) ≤
      ckBergmanNorm (k + 1) Ω A + ckBergmanNorm (k + 1) Ω B := by
  have : Fact (0 < k + 1) := ⟨Nat.succ_pos k⟩
  set FA : CKBergmanSpace (k + 1) hn hΩ := CKBergmanSpace.ofFun hA
  set FB : CKBergmanSpace (k + 1) hn hΩ := CKBergmanSpace.ofFun hB
  have h : ckBergmanNorm (k + 1) Ω (fun x => A x + B x) = ‖FA + FB‖ := by
    rw [CKBergmanSpace.norm_eq, CKBergmanSpace.val_add]
    exact ckBergmanNorm_congr hΩ fun x hx => by
      simp only [FA, FB, CKBergmanSpace.ofFun_val_eqOn _ hx]
  rw [h, ← CKBergmanSpace.norm_ofFun hA, ← CKBergmanSpace.norm_ofFun hB]
  exact norm_add_le _ _

/-- [DB78, Theorem 3.7, Corollary 1]: `ML²_k(Ω; A) = ∑_{j=1}^k ⊕ c(sp_A(g_i^{(j)}))`, `Ω`
connected. -/
theorem exists_tendsto_sum_minimal (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)}
    {g : ℕ → ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ∀ j, IsCKBergmanMinimalFamily e j Ω t (g j)) :
    ∀ (k : ℕ) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}, IsCKBergman k Ω f →
      ∃ (N : ℕ → ℕ) (a : ℕ → ℕ → ℕ → EuclideanCliffordAlgebra n),
        Tendsto (fun m => ckBergmanNorm k Ω (fun x => f x - ∑ j ∈ Finset.range k,
          ∑ i ∈ Finset.range (N m), g j i x * a m j i)) atTop (𝓝 0)
  | 0, f, _ => ⟨fun _ => 0, fun _ _ _ => 0, by simp [ckBergmanNorm]⟩
  | k + 1, f, hf => by
    obtain ⟨h, hh, N1, a1, h1⟩ := exists_isCKBergman_add_tendsto hn hΩ hc ht (hg k) hf
    obtain ⟨N2, a2, h2⟩ := exists_tendsto_sum_minimal hn hΩ hc ht hg k hh
    classical
    refine ⟨fun m => max (N1 m) (N2 m), fun m j i => if j = k then (if i < N1 m then a1 m i else 0)
      else (if i < N2 m then a2 m j i else 0), ?_⟩
    have hgm : ∀ j i, j < k → IsCKBergman k Ω (g j i) := fun j i hj =>
      ((hg j i).1.1).mono hn hΩ (by omega)
    set S1 : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun m x =>
      ∑ i ∈ Finset.range (N1 m), g k i x * a1 m i
    set S2 : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun m x =>
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (N2 m), g j i x * a2 m j i
    have hsplit : ∀ m x, (∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (max (N1 m) (N2 m)),
        g j i x * (if j = k then (if i < N1 m then a1 m i else 0)
          else (if i < N2 m then a2 m j i else 0))) = S2 m x + S1 m x := fun m x => by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≠ k := by simp at hj; omega
        simp only [hjk, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.range_mono (le_max_right (N1 m) (N2 m)))
          fun i _ hi => by simp only [Finset.mem_range] at hi; simp [hi]]
        exact Finset.sum_congr rfl fun i hi => by simp only [Finset.mem_range] at hi; simp [hi]
      · simp only [↓reduceIte, S1]
        rw [← Finset.sum_subset (Finset.range_mono (le_max_left (N1 m) (N2 m)))
          fun i _ hi => by simp only [Finset.mem_range] at hi; simp [hi]]
        exact Finset.sum_congr rfl fun i hi => by simp only [Finset.mem_range] at hi; simp [hi]
    have hA : ∀ m, IsCKBergman (k + 1) Ω (fun x => f x - h x - S1 m x) := fun m =>
      (hf.sub hn hΩ (hh.mono hn hΩ (Nat.le_succ k))).sub hn hΩ
        (isCKBergman_sum hn hΩ _ fun i _ => ((hg k i).1.1).mul_const hn hΩ _)
    have hB : ∀ m, IsCKBergman k Ω (fun x => h x - S2 m x) := fun m =>
      hh.sub hn hΩ (isCKBergman_sum hn hΩ _ fun j hj =>
        isCKBergman_sum hn hΩ _ fun i _ => (hgm j i (by simpa using hj)).mul_const hn hΩ _)
    refine squeeze_zero (fun _ => ckBergmanNorm_nonneg _) (fun m => ?_)
      (by simpa using h1.add h2)
    have he : (fun x => f x - ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (max (N1 m) (N2 m)),
        g j i x * (if j = k then (if i < N1 m then a1 m i else 0)
          else (if i < N2 m then a2 m j i else 0))) =
        fun x => (f x - h x - S1 m x) + (h x - S2 m x) := funext fun x => by
      rw [hsplit]; abel
    rw [he]
    refine (ckBergmanNorm_add_le hn hΩ (hA m) ((hB m).mono hn hΩ (Nat.le_succ k))).trans ?_
    rw [ckBergmanNorm_eq_of_le hΩ (Nat.le_succ k) (hB m)]

end Statements

end CliffordAnalysis
