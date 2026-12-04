/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Variation.AnalysisBridge
public import ClassicalAnalysis.SzegoDiagonals.Variation.OrderedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Differentiating a parameter-dependent reproducing pairing

All derivatives below are Mathlib's actual Fréchet derivatives.  The first
listed direction is the outermost derivative, as in `mixedDirectional`.
The Leibniz identity is proved from the first derivative product rule; no
coefficient recurrence or formal Taylor series is assumed.

The intended application has `A t` equal to a boundary pairing with a fixed
test function, transported to a fixed normed space of sufficiently regular
traces, and `k t` equal to the transported Eulerian Szegő kernel.  The required
transport and parameter regularity must be proved for that application.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace ClassicalAnalysis.SzegoDiagonals.ReproducingDifferentiation

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual Fréchet directional differentiation. -/
def direction (v : P) (f : P → E) : P → E :=
  fun x => fderiv ℝ f x v

/-- Actual successive directional derivatives, with the head outermost. -/
def iterDirection {ι : Type*} (v : ι → P) : List ι → (P → E) → P → E
  | [], f => f
  | i :: is, f => direction (v i) (iterDirection v is f)

theorem direction_congr_on {U : Set P} (hU : IsOpen U)
    {f g : P → E} (hfg : EqOn f g U) (v : P) :
    EqOn (direction v f) (direction v g) U := by
  intro x hx
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have heq : f =ᶠ[𝓝 x] g := hmem.mono fun y hy => hfg hy
  exact congrArg (fun L : P →L[ℝ] E => L v) heq.fderiv_eq

theorem iterDirection_congr_on {ι : Type*} {U : Set P} (hU : IsOpen U)
    {f g : P → E} (hfg : EqOn f g U) (v : ι → P) (is : List ι) :
    EqOn (iterDirection v is f) (iterDirection v is g) U := by
  induction is with
  | nil => exact hfg
  | cons i is ih => exact direction_congr_on hU ih (v i)

/-- Agreement with the affine-line derivative used by the counterexample's
existing scalar coefficient API. -/
theorem directionalDerivative_eq_direction {f : P → ℝ} {x : P}
    (hf : DifferentiableAt ℝ f x) (v : P) :
    directionalDerivative v f x = direction v f x := by
  have hc : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at hlin
    exact HasDerivAt.const_add x hlin
  have hfc : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  simpa [directionalDerivative, direction, Function.comp_def] using
    (hfc.comp_hasDerivAt (0 : ℝ) hc).deriv

theorem directionalDerivative_congr_on {U : Set P} (hU : IsOpen U)
    {f g : P → ℝ} (hfg : EqOn f g U) (v : P) :
    EqOn (directionalDerivative v f) (directionalDerivative v g) U := by
  intro x hx
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto (0 : ℝ)
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U := ht (hU.mem_nhds hx)
  have heq : (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ => g (x + t • v)) := hmem.mono fun t ht => hfg ht
  exact heq.deriv_eq

theorem contDiffOn_direction {U : Set P} (hU : IsOpen U)
    {f : P → E} (hf : ContDiffOn ℝ ∞ f U) (v : P) :
    ContDiffOn ℝ ∞ (direction v f) U := by
  exact (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_iterDirection {ι : Type*} {U : Set P} (hU : IsOpen U)
    {f : P → E} (hf : ContDiffOn ℝ ∞ f U) (v : ι → P) (is : List ι) :
    ContDiffOn ℝ ∞ (iterDirection v is f) U := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact contDiffOn_direction hU ih (v i)

/-- A finite regularity budget loses one derivative at each actual
directional differentiation. -/
theorem contDiffOn_iterDirection_order {ι : Type*} {U : Set P} (hU : IsOpen U)
    {f : P → E} (v : ι → P) (is : List ι) (n : ℕ)
    (hf : ContDiffOn ℝ ((n + is.length : ℕ) : ℕ∞ω) f U) :
    ContDiffOn ℝ (n : ℕ∞ω) (iterDirection v is f) U := by
  induction is generalizing n with
  | nil => simpa [iterDirection] using hf
  | cons i is ih =>
      have ht : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) (iterDirection v is f) U :=
        ih (n + 1) (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hf)
      exact (ht.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Agreement with the existing scalar mixed-derivative API needs only as
many continuous derivatives as the length of the list. -/
theorem mixedDirectional_eq_iterDirection_of_contDiffOn {ι : Type*} {U : Set P}
    (hU : IsOpen U) {f : P → ℝ} (v : ι → P) (is : List ι)
    (hf : ContDiffOn ℝ (is.length : ℕ∞ω) f U) :
    EqOn (mixedDirectional (is.map v) f) (iterDirection v is f) U := by
  induction is with
  | nil => intro x hx; rfl
  | cons i is ih =>
      have hf' : ContDiffOn ℝ (is.length : ℕ∞ω) f U :=
        hf.of_le (by simp)
      have hi := ih hf'
      have hd : DifferentiableOn ℝ (iterDirection v is f) U :=
        (contDiffOn_iterDirection_order hU v is 1
          (by simpa [Nat.add_comm] using hf)).differentiableOn (by simp)
      intro x hx
      change directionalDerivative (v i) (mixedDirectional (is.map v) f) x =
        direction (v i) (iterDirection v is f) x
      rw [directionalDerivative_congr_on hU hi (v i) hx]
      exact directionalDerivative_eq_direction
        ((hd x hx).differentiableAt (hU.mem_nhds hx)) (v i)

/-- The iterated derivatives used here agree with `mixedDirectional`, including
the convention that the first direction is outermost. -/
theorem mixedDirectional_eq_iterDirection {ι : Type*} {U : Set P} (hU : IsOpen U)
    {f : P → ℝ} (hf : ContDiffOn ℝ ∞ f U) (v : ι → P) (is : List ι) :
    EqOn (mixedDirectional (is.map v) f) (iterDirection v is f) U := by
  exact mixedDirectional_eq_iterDirection_of_contDiffOn hU v is (hf.of_le (by simp))

theorem iterDirection_comp_clm_of_contDiffOn {ι : Type*} {U : Set P}
    (hU : IsOpen U) {k : P → E} (v : ι → P) (is : List ι)
    (hk : ContDiffOn ℝ (is.length : ℕ∞ω) k U) (ℓ : E →L[ℝ] F) :
    EqOn (iterDirection v is (fun t => ℓ (k t)))
      (fun t => ℓ (iterDirection v is k t)) U := by
  induction is with
  | nil => intro x hx; rfl
  | cons i is ih =>
      have hk' : ContDiffOn ℝ (is.length : ℕ∞ω) k U := hk.of_le (by simp)
      have hi := ih hk'
      have hkd : DifferentiableOn ℝ (iterDirection v is k) U :=
        (contDiffOn_iterDirection_order hU v is 1
          (by simpa [Nat.add_comm] using hk)).differentiableOn (by simp)
      intro x hx
      change direction (v i) (iterDirection v is (fun t => ℓ (k t))) x = _
      rw [direction_congr_on hU hi (v i) hx]
      have hd := (ℓ.hasFDerivAt.comp x
        ((hkd x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt).fderiv
      exact congrArg (fun L : P →L[ℝ] F => L (v i)) hd

/-- Continuous linear coefficient extraction commutes with actual mixed
derivatives. -/
theorem iterDirection_comp_clm {ι : Type*} {U : Set P} (hU : IsOpen U)
    {k : P → E} (hk : ContDiffOn ℝ ∞ k U) (v : ι → P) (is : List ι)
    (ℓ : E →L[ℝ] F) :
    EqOn (iterDirection v is (fun t => ℓ (k t)))
      (fun t => ℓ (iterDirection v is k t)) U := by
  exact iterDirection_comp_clm_of_contDiffOn hU v is (hk.of_le (by simp)) ℓ

/-- Direct finite-order bridge to the scalar mixed coefficient used by the
integration layer. -/
theorem mixedDirectional_comp_clm_of_contDiffOn {ι : Type*} {U : Set P}
    (hU : IsOpen U) {k : P → E} (v : ι → P) (is : List ι)
    (hk : ContDiffOn ℝ (is.length : ℕ∞ω) k U) (ℓ : E →L[ℝ] ℝ) :
    EqOn (mixedDirectional (is.map v) (fun t => ℓ (k t)))
      (fun t => ℓ (iterDirection v is k t)) U := by
  intro x hx
  rw [mixedDirectional_eq_iterDirection_of_contDiffOn hU v is
    (ℓ.contDiff.fun_comp_contDiffOn hk) hx]
  exact iterDirection_comp_clm_of_contDiffOn hU v is hk ℓ hx

/-- Scalar fixed-function pairing derivatives suffice to establish vanishing
of an operator-valued mixed derivative.  This is the bridge from a proved
surface-integral variation formula to `hhigh` in the recurrence theorem. -/
theorem iterDirection_eq_zero_of_scalar_pairings {ι : Type*} {U : Set P}
    (hU : IsOpen U) {A : P → E →L[ℝ] ℝ} (v : ι → P) (is : List ι)
    (hA : ContDiffOn ℝ (is.length : ℕ∞ω) A U) {x : P} (hx : x ∈ U)
    (hzero : ∀ z : E, mixedDirectional (is.map v) (fun t => A t z) x = 0) :
    iterDirection v is A x = 0 := by
  ext z
  have hb := mixedDirectional_comp_clm_of_contDiffOn hU v is hA
    (ContinuousLinearMap.apply ℝ ℝ z) hx
  simpa only [ContinuousLinearMap.apply_apply, hzero, zero_apply] using hb.symm

theorem direction_clm_apply {U : Set P} (hU : IsOpen U)
    {A : P → E →L[ℝ] F} {k : P → E}
    (hA : ContDiffOn ℝ 1 A U) (hk : ContDiffOn ℝ 1 k U)
    (v : P) {x : P} (hx : x ∈ U) :
    direction v (fun t => A t (k t)) x =
      direction v A x (k x) + A x (direction v k x) := by
  have hAd := (hA.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  have hkd := (hk.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  simp only [direction, fderiv_clm_apply hAd hkd, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

theorem contDiffOn_list_sum {ι : Type*} {U : Set P} {n : ℕ∞ω}
    (fs : ι → P → F) (L : List ι)
    (hfs : ∀ i ∈ L, ContDiffOn ℝ n (fs i) U) :
    ContDiffOn ℝ n (fun t => (L.map (fun i => fs i t)).sum) U := by
  induction L with
  | nil => simpa using (contDiffOn_const : ContDiffOn ℝ n (fun _ : P => (0 : F)) U)
  | cons i L ih =>
      simpa using (hfs i (by simp)).add (ih (fun j hj => hfs j (by simp [hj])))

theorem direction_list_sum {ι : Type*} {U : Set P} (hU : IsOpen U)
    (fs : ι → P → F) (L : List ι)
    (hfs : ∀ i ∈ L, ContDiffOn ℝ 1 (fs i) U) (v : P)
    {x : P} (hx : x ∈ U) :
    direction v (fun t => (L.map (fun i => fs i t)).sum) x =
      (L.map (fun i => direction v (fs i) x)).sum := by
  induction L with
  | nil => simp [direction]
  | cons i L ih =>
      have hi : ContDiffOn ℝ 1 (fs i) U := hfs i (by simp)
      have hL : ∀ j ∈ L, ContDiffOn ℝ 1 (fs j) U :=
        fun j hj => hfs j (by simp [hj])
      have hsum := contDiffOn_list_sum fs L hL
      have hid := (hi.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
      have hsd := (hsum.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
      simp only [List.map_cons, List.sum_cons]
      change (fderiv ℝ (fun t => fs i t + (L.map (fun j => fs j t)).sum) x) v = _
      rw [fderiv_fun_add hid hsd, add_apply]
      exact congrArg (fun z => direction v (fs i) x + z) (ih hL)

/-- The two ordered sublists of a Leibniz term.  Each original direction is
assigned exactly once, to the left factor or the right factor. -/
def splits {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | i :: is =>
      (splits is).map (fun p => (i :: p.1, p.2)) ++
      (splits is).map (fun p => (p.1, i :: p.2))

/-- Splitting a derivative word assigns every occurrence exactly once. -/
theorem splits_perm_append {ι : Type*} {is : List ι} {p : List ι × List ι}
    (hp : p ∈ splits is) : List.Perm (p.1 ++ p.2) is := by
  induction is generalizing p with
  | nil =>
      have he : p = ([], []) := by simpa [splits] using hp
      subst p
      exact List.Perm.refl []
  | cons i is ih =>
      simp only [splits, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact (ih hq).cons i
      · exact List.perm_middle.trans ((ih hq).cons i)

theorem splits_length {ι : Type*} {is : List ι} {p : List ι × List ι}
    (hp : p ∈ splits is) : p.1.length + p.2.length = is.length := by
  simpa only [List.length_append] using (splits_perm_append hp).length_eq

/-- The left list of every ordered split is a sublist of the original. -/
theorem splits_left_sublist {ι : Type*} {is : List ι} {p : List ι × List ι}
    (hp : p ∈ splits is) : List.Sublist p.1 is := by
  induction is generalizing p with
  | nil =>
      have he : p = ([], []) := by simpa [splits] using hp
      subst p
      exact List.Sublist.refl []
  | cons i is ih =>
      simp only [splits, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact (ih hq).cons_cons i
      · exact (ih hq).cons i

private theorem splits_sum_empty_left {ι G : Type*} [AddCommMonoid G]
    (is : List ι) (f : List ι → List ι → G)
    (hzero : ∀ p ∈ splits is, p.1 ≠ [] → f p.1 p.2 = 0) :
    ((splits is).map (fun p => f p.1 p.2)).sum = f [] is := by
  induction is generalizing f with
  | nil => simp [splits]
  | cons i is ih =>
      have hz : ((splits is).map (fun p => f (i :: p.1) p.2)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        exact hzero (i :: p.1, p.2) (by
          simp only [splits, List.mem_append, List.mem_map]
          exact Or.inl ⟨p, hp, rfl⟩) (by simp)
      have hr := ih (fun l r => f l (i :: r)) (fun p hp hn =>
        hzero (p.1, i :: p.2) (by
          simp only [splits, List.mem_append, List.mem_map]
          exact Or.inr ⟨p, hp, rfl⟩) hn)
      simp only [splits, List.map_append, List.map_map, List.sum_append]
      change ((splits is).map (fun p => f (i :: p.1) p.2)).sum +
        ((splits is).map (fun p => f p.1 (i :: p.2))).sum = _
      rw [hz, zero_add, hr]

/-- For distinct directions, only the empty and singleton left splits survive
when all higher left terms vanish. The order of the right list is preserved. -/
theorem splits_sum_first_only {ι G : Type*} [DecidableEq ι] [AddCommMonoid G]
    (is : List ι) (hnd : is.Nodup) (f : List ι → List ι → G)
    (hzero : ∀ l r, l.Nodup → 2 ≤ l.length → f l r = 0) :
    ((splits is).map (fun p => f p.1 p.2)).sum =
      f [] is + (is.map (fun i => f [i] (is.erase i))).sum := by
  induction is generalizing f with
  | nil => simp [splits]
  | cons i is ih =>
      have hn := List.nodup_cons.mp hnd
      have hl := splits_sum_empty_left is (fun l r => f (i :: l) r)
        (fun p hp hne => hzero (i :: p.1) p.2
          ((splits_left_sublist hp).cons_cons i |>.nodup hnd) (by
            cases he : p.1 with
            | nil => exact (hne he).elim
            | cons j js => simp))
      have hr := ih hn.2 (fun l r => f l (i :: r))
        (fun l r hnod hlen => hzero l (i :: r) hnod hlen)
      simp only [splits, List.map_append, List.map_map, List.sum_append]
      change ((splits is).map (fun p => f (i :: p.1) p.2)).sum +
        ((splits is).map (fun p => f p.1 (i :: p.2))).sum = _
      rw [hl, hr]
      simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
      have he : (is.map (fun j => f [j] ((i :: is).erase j))).sum =
          (is.map (fun j => f [j] (i :: is.erase j))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        have hij : i ≠ j := fun h => hn.1 (h.symm ▸ hj)
        rw [List.erase_cons_tail (by simpa using hij)]
      rw [he]
      ac_rfl

/-- The same genuine Leibniz rule with only the finite regularity needed by
the derivative list. -/
theorem iterDirection_clm_apply_of_contDiffOn {ι : Type*} {U : Set P} (hU : IsOpen U)
    {A : P → E →L[ℝ] F} {k : P → E} (v : ι → P) (is : List ι)
    (hA : ContDiffOn ℝ (is.length : ℕ∞ω) A U)
    (hk : ContDiffOn ℝ (is.length : ℕ∞ω) k U) {x : P} (hx : x ∈ U) :
    iterDirection v is (fun t => A t (k t)) x =
      ((splits is).map (fun p =>
        iterDirection v p.1 A x (iterDirection v p.2 k x))).sum := by
  induction is generalizing x with
  | nil => simp [iterDirection, splits]
  | cons i is ih =>
      have hA' : ContDiffOn ℝ (is.length : ℕ∞ω) A U := hA.of_le (by simp)
      have hk' : ContDiffOn ℝ (is.length : ℕ∞ω) k U := hk.of_le (by simp)
      have heq : EqOn (iterDirection v is (fun t => A t (k t)))
          (fun t => ((splits is).map (fun p =>
            iterDirection v p.1 A t (iterDirection v p.2 k t))).sum) U :=
        fun t ht => ih hA' hk' ht
      have hleft (p : List ι × List ι) (hp : p ∈ splits is) :
          ContDiffOn ℝ 1 (iterDirection v p.1 A) U := by
        apply contDiffOn_iterDirection_order hU v p.1 1
        apply hA.of_le
        have hl := splits_length hp
        exact_mod_cast (show 1 + p.1.length ≤ (i :: is).length by simp only [List.length_cons]; omega)
      have hright (p : List ι × List ι) (hp : p ∈ splits is) :
          ContDiffOn ℝ 1 (iterDirection v p.2 k) U := by
        apply contDiffOn_iterDirection_order hU v p.2 1
        apply hk.of_le
        have hl := splits_length hp
        exact_mod_cast (show 1 + p.2.length ≤ (i :: is).length by simp only [List.length_cons]; omega)
      change direction (v i) (iterDirection v is (fun t => A t (k t))) x = _
      rw [direction_congr_on hU heq (v i) hx]
      rw [direction_list_sum hU _ _ (fun p hp => (hleft p hp).clm_apply (hright p hp))
        (v i) hx]
      simp only [splits, List.map_append, List.map_map, List.sum_append]
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro p hp
      exact direction_clm_apply hU (hleft p hp) (hright p hp) (v i) hx

/-- The full mixed Leibniz formula for an actual parameter-dependent bounded
linear pairing and an actual vector-valued map. -/
theorem iterDirection_clm_apply {ι : Type*} {U : Set P} (hU : IsOpen U)
    {A : P → E →L[ℝ] F} {k : P → E}
    (hA : ContDiffOn ℝ ∞ A U) (hk : ContDiffOn ℝ ∞ k U)
    (v : ι → P) (is : List ι) {x : P} (hx : x ∈ U) :
    iterDirection v is (fun t => A t (k t)) x =
      ((splits is).map (fun p =>
        iterDirection v p.1 A x (iterDirection v p.2 k x))).sum := by
  exact iterDirection_clm_apply_of_contDiffOn hU v is (hA.of_le (by simp))
    (hk.of_le (by simp)) hx

theorem iterDirection_const {ι : Type*} (v : ι → P) (is : List ι)
    (his : is ≠ []) (c : F) : iterDirection v is (fun _ => c) = 0 := by
  cases is with
  | nil => exact (his rfl).elim
  | cons i is =>
      cases is with
      | nil => funext x; simp [iterDirection, direction]
      | cons j js =>
          have ih := iterDirection_const v (j :: js) (by simp) c
          simp only [iterDirection] at ih ⊢
          rw [ih]
          funext x
          simp [direction]

/-- Finite-order differentiation of reproduction. -/
theorem differentiated_reproduction_of_contDiffOn {ι : Type*} {U : Set P}
    (hU : IsOpen U) {A : P → E →L[ℝ] F} {k : P → E}
    (v : ι → P) (is : List ι)
    (hA : ContDiffOn ℝ (is.length : ℕ∞ω) A U)
    (hk : ContDiffOn ℝ (is.length : ℕ∞ω) k U)
    {c : F} (hreproduce : ∀ t ∈ U, A t (k t) = c)
    (his : is ≠ []) {x : P} (hx : x ∈ U) :
    ((splits is).map (fun p =>
      iterDirection v p.1 A x (iterDirection v p.2 k x))).sum = 0 := by
  rw [← iterDirection_clm_apply_of_contDiffOn hU v is hA hk hx]
  rw [iterDirection_congr_on hU (fun t ht => hreproduce t ht) v is hx]
  rw [iterDirection_const v is his c]
  rfl

/-- Differentiating a locally constant reproducing identity gives a sum of
actual mixed-derivative pairing terms equal to zero. -/
theorem differentiated_reproduction {ι : Type*} {U : Set P} (hU : IsOpen U)
    {A : P → E →L[ℝ] F} {k : P → E}
    (hA : ContDiffOn ℝ ∞ A U) (hk : ContDiffOn ℝ ∞ k U)
    {c : F} (hreproduce : ∀ t ∈ U, A t (k t) = c)
    (v : ι → P) (is : List ι) (his : is ≠ []) {x : P} (hx : x ∈ U) :
    ((splits is).map (fun p =>
      iterDirection v p.1 A x (iterDirection v p.2 k x))).sum = 0 := by
  exact differentiated_reproduction_of_contDiffOn hU v is (hA.of_le (by simp))
    (hk.of_le (by simp)) hreproduce his hx

/-- Increasing lists representing subsets of the four parameter labels. -/
def indices (J : Finset (Fin 4)) : List (Fin 4) :=
  [0, 1, 2, 3].filter (fun i => i ∈ J)

/-- An actual mixed derivative of the kernel map, not a coefficient supplied
as independent data. -/
def kernelJet (v : Fin 4 → P) (k : P → E) (x : P) (J : Finset (Fin 4)) : E :=
  iterDirection v (indices J) k x

private theorem indices_nodup (J : Finset (Fin 4)) : (indices J).Nodup := by
  revert J
  decide

private theorem indices_toFinset (J : Finset (Fin 4)) : (indices J).toFinset = J := by
  revert J
  decide

private theorem indices_erase (J : Finset (Fin 4)) (i : Fin 4) :
    (indices J).erase i = indices (J.erase i) := by
  revert J i
  decide

/-- The list split reduction expressed in the original four-parameter API. -/
theorem splits_sum_first_only_fin4 {G : Type*} [AddCommMonoid G]
    (J : Finset (Fin 4)) (f : List (Fin 4) → List (Fin 4) → G)
    (hzero : ∀ l r, l.Nodup → 2 ≤ l.length → f l r = 0) :
    ((splits (indices J)).map (fun p => f p.1 p.2)).sum =
      f [] (indices J) + ∑ i ∈ J, f [i] (indices (J.erase i)) := by
  rw [splits_sum_first_only (indices J) (indices_nodup J) f hzero]
  rw [← List.sum_toFinset _ (indices_nodup J), indices_toFinset]
  simp only [indices_erase]

set_option linter.unusedSimpArgs false in
/-- The derivative of a reproducing identity after all fixed-function mixed
boundary variations of order at least two have vanished.  This is the
pairing-level form of the manuscript's subset recurrence. -/
theorem subset_pairing_identity {U : Set P} (hU : IsOpen U)
    {A : P → E →L[ℝ] F} {k : P → E}
    (hA : ContDiffOn ℝ 4 A U) (hk : ContDiffOn ℝ 4 k U)
    {c : F} (hreproduce : ∀ t ∈ U, A t (k t) = c)
    (v : Fin 4 → P) {x : P} (hx : x ∈ U)
    (hhigh : ∀ is : List (Fin 4), is.Nodup → 2 ≤ is.length →
      iterDirection v is A x = 0)
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    A x (kernelJet v k x J) +
      ∑ i ∈ J, direction (v i) A x (kernelJet v k x (J.erase i)) = 0 := by
  have hn : indices J ≠ [] := by
    intro he
    obtain ⟨i, hi⟩ := hJ
    have hm : i ∈ indices J := by
      simp only [indices, List.mem_filter]
      constructor
      · fin_cases i <;> simp
      · simpa using hi
    simp [he] at hm
  have hlen : (indices J).length ≤ 4 := by
    dsimp [indices]
    exact List.length_filter_le _ _
  have hbound : ((indices J).length : ℕ∞ω) ≤ 4 := by exact_mod_cast hlen
  have hd := differentiated_reproduction_of_contDiffOn hU v (indices J)
    (hA.of_le hbound) (hk.of_le hbound) hreproduce hn hx
  rw [splits_sum_first_only_fin4 J
    (fun l r => iterDirection v l A x (iterDirection v r k x))
    (fun l r hnd hlen => by rw [hhigh l hnd hlen, zero_apply])] at hd
  exact hd

/-- Separation of the base pairing turns differentiated reproduction into the
actual subset recurrence.  The operators `L i` are only additive; continuity
of a first-variation operator is not assumed. -/
theorem recurrence_from_reproduction {T : Type*} {U : Set P} (hU : IsOpen U)
    (A : T → P → E →L[ℝ] F) (k : P → E)
    (hA : ∀ a, ContDiffOn ℝ 4 (A a) U) (hk : ContDiffOn ℝ 4 k U)
    (c : T → F) (hreproduce : ∀ a t, t ∈ U → A a t (k t) = c a)
    (v : Fin 4 → P) {x : P} (hx : x ∈ U)
    (L : Fin 4 → E →+ E)
    (hfirst : ∀ a i z, direction (v i) (A a) x z = A a x (L i z))
    (hhigh : ∀ a (is : List (Fin 4)), is.Nodup → 2 ≤ is.length →
      iterDirection v is (A a) x = 0)
    (hseparate : ∀ z : E, (∀ a, A a x z = 0) → z = 0) :
    OrderedVariation.Recurrence L (kernelJet v k x) := by
  intro J hJ
  apply eq_neg_of_add_eq_zero_left
  apply hseparate
  intro a
  have h := subset_pairing_identity hU (hA a) hk (hreproduce a) v hx (hhigh a) J hJ
  simpa only [map_add, map_sum, hfirst] using h

/-- The recurrence may live in a separate trace space.  Parameter derivatives
are taken in `E`; `trace` carries them into `G`, where the base pairings
separate points.  This permits high-regularity extension spaces and avoids
requiring the first-variation operators to act continuously on that space.

The first-variation identity is required only on the actual kernel jets. -/
theorem trace_recurrence_from_reproduction {T G : Type*} [AddCommGroup G]
    {U : Set P} (hU : IsOpen U)
    (A : T → P → E →L[ℝ] F) (k : P → E)
    (hA : ∀ a, ContDiffOn ℝ 4 (A a) U) (hk : ContDiffOn ℝ 4 k U)
    (c : T → F) (hreproduce : ∀ a t, t ∈ U → A a t (k t) = c a)
    (v : Fin 4 → P) {x : P} (hx : x ∈ U)
    (trace : E →+ G) (B : T → G →+ F) (L : Fin 4 → G →+ G)
    (hbase : ∀ a z, A a x z = B a (trace z))
    (hfirst : ∀ a i J, direction (v i) (A a) x (kernelJet v k x J) =
      B a (L i (trace (kernelJet v k x J))))
    (hhigh : ∀ a (is : List (Fin 4)), is.Nodup → 2 ≤ is.length →
      iterDirection v is (A a) x = 0)
    (hseparate : ∀ z : G, (∀ a, B a z = 0) → z = 0) :
    OrderedVariation.Recurrence L (fun J => trace (kernelJet v k x J)) := by
  intro J hJ
  apply eq_neg_of_add_eq_zero_left
  apply hseparate
  intro a
  have h := subset_pairing_identity hU (hA a) hk (hreproduce a) v hx (hhigh a) J hJ
  simpa only [map_add, map_sum, hbase, hfirst] using h

/-- The traced actual fourth derivative is the 24-chain expression, with
finite parameter regularity and no continuity assumption on the `L i`. -/
theorem fourth_trace_derivative_eq_ordered_sum {T G : Type*} [AddCommGroup G]
    {U : Set P} (hU : IsOpen U)
    (A : T → P → E →L[ℝ] F) (k : P → E)
    (hA : ∀ a, ContDiffOn ℝ 4 (A a) U) (hk : ContDiffOn ℝ 4 k U)
    (c : T → F) (hreproduce : ∀ a t, t ∈ U → A a t (k t) = c a)
    (v : Fin 4 → P) {x : P} (hx : x ∈ U)
    (trace : E →+ G) (B : T → G →+ F) (L : Fin 4 → G →+ G)
    (hbase : ∀ a z, A a x z = B a (trace z))
    (hfirst : ∀ a i J, direction (v i) (A a) x (kernelJet v k x J) =
      B a (L i (trace (kernelJet v k x J))))
    (hhigh : ∀ a (is : List (Fin 4)), is.Nodup → 2 ≤ is.length →
      iterDirection v is (A a) x = 0)
    (hseparate : ∀ z : G, (∀ a, B a z = 0) → z = 0) :
    trace (iterDirection v [0, 1, 2, 3] k x) =
      (FiniteCoefficient.orders.map (OrderedVariation.orderedChain L (trace (k x)))).sum := by
  have hrec := trace_recurrence_from_reproduction hU A k hA hk c hreproduce v hx
    trace B L hbase hfirst hhigh hseparate
  simpa [kernelJet, indices, iterDirection] using
    OrderedVariation.fourfold_recurrence_eq_ordered_sum L
      (fun J => trace (kernelJet v k x J)) hrec

/-- The genuine fourth derivative becomes the sum of all 24 ordered operator
chains once reproduction, smoothness, boundary-variation identities, and
separation have been supplied. -/
theorem fourth_derivative_eq_ordered_sum {T : Type*} {U : Set P} (hU : IsOpen U)
    (A : T → P → E →L[ℝ] F) (k : P → E)
    (hA : ∀ a, ContDiffOn ℝ 4 (A a) U) (hk : ContDiffOn ℝ 4 k U)
    (c : T → F) (hreproduce : ∀ a t, t ∈ U → A a t (k t) = c a)
    (v : Fin 4 → P) {x : P} (hx : x ∈ U)
    (L : Fin 4 → E →+ E)
    (hfirst : ∀ a i z, direction (v i) (A a) x z = A a x (L i z))
    (hhigh : ∀ a (is : List (Fin 4)), is.Nodup → 2 ≤ is.length →
      iterDirection v is (A a) x = 0)
    (hseparate : ∀ z : E, (∀ a, A a x z = 0) → z = 0) :
    iterDirection v [0, 1, 2, 3] k x =
      (FiniteCoefficient.orders.map (OrderedVariation.orderedChain L (k x))).sum := by
  have hrec := recurrence_from_reproduction hU A k hA hk c hreproduce v hx L
    hfirst hhigh hseparate
  simpa [kernelJet, indices, iterDirection] using
    OrderedVariation.fourfold_recurrence_eq_ordered_sum L (kernelJet v k x) hrec

/-- Uniqueness of subset jets tested against two separating families.
The first-order test terms may be arbitrary functions of the lower jet;
only the base tests need to be linear. -/
theorem subset_jets_unique_of_pairings {ι T : Type*} [DecidableEq ι]
    (X Y : Finset ι → E) (A B : T → E →L[ℝ] F)
    (D N : T → ι → E → F)
    (hbase : X ∅ = Y ∅)
    (hsep : ∀ z : E, (∀ a, A a z = 0 ∧ B a z = 0) → z = 0)
    (hX : ∀ a J, J.Nonempty →
      (A a (X J) + ∑ i ∈ J, D a i (X (J.erase i)) = 0) ∧
      (B a (X J) + ∑ i ∈ J, N a i (X (J.erase i)) = 0))
    (hY : ∀ a J, J.Nonempty →
      (A a (Y J) + ∑ i ∈ J, D a i (Y (J.erase i)) = 0) ∧
      (B a (Y J) + ∑ i ∈ J, N a i (Y (J.erase i)) = 0))
    (J : Finset ι) : X J = Y J := by
  refine Finset.strongInductionOn J ?_
  intro J ih
  by_cases he : J = ∅
  · subst J
    exact hbase
  have hJ : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  have hs (C : ι → E → F) :
      (∑ i ∈ J, C i (X (J.erase i))) = ∑ i ∈ J, C i (Y (J.erase i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih _ (Finset.erase_ssubset hi)]
  apply sub_eq_zero.mp
  apply hsep
  intro a
  obtain ⟨hx, hx'⟩ := hX a J hJ
  obtain ⟨hy, hy'⟩ := hY a J hJ
  rw [hs (D a)] at hx
  rw [hs (N a)] at hx'
  constructor
  · rw [map_sub, sub_eq_zero]
    exact add_right_cancel (hx.trans hy.symm)
  · rw [map_sub, sub_eq_zero]
    exact add_right_cancel (hx'.trans hy'.symm)

/-- A test annihilating every correction present in a reconstructed subset
sees only the original jet. This uses only additivity. -/
theorem map_reconstruction_eq {ι G H : Type*} [DecidableEq ι]
    [AddCommMonoid G] [AddCommMonoid H]
    (X R : Finset ι → G) (C : ι → Finset ι → G)
    (hR : ∀ J, R J = X J + ∑ j ∈ J, C j (J.erase j))
    (i : ι) (J : Finset ι) (hi : i ∉ J) (D : G →+ H)
    (hD : ∀ j, i ≠ j → ∀ K, D (C j K) = 0) :
    D (R J) = D (X J) := by
  rw [hR J, map_add, map_sum]
  have hz : (∑ j ∈ J, D (C j (J.erase j))) = 0 :=
    Finset.sum_eq_zero fun j hj => hD j (fun he => hi (he ▸ hj)) _
  rw [hz, add_zero]

/-- In a differentiated pairing of reconstructed jets, cross-index
corrections vanish and only the matching first variations survive. -/
theorem reconstruction_pairing_reduce {ι G H : Type*} [DecidableEq ι]
    [AddCommMonoid G] [AddCommMonoid H]
    (X R : Finset ι → G) (C : ι → Finset ι → G)
    (hR : ∀ J, R J = X J + ∑ j ∈ J, C j (J.erase j))
    (J : Finset ι) (A : G →+ H) (D : ι → G →+ H)
    (hD : ∀ i j, i ≠ j → ∀ K, D i (C j K) = 0) :
    A (R J) + (∑ i ∈ J, D i (R (J.erase i))) =
      A (X J) + ∑ i ∈ J, (A (C i (J.erase i)) + D i (X (J.erase i))) := by
  have he : (∑ i ∈ J, D i (R (J.erase i))) =
      ∑ i ∈ J, D i (X (J.erase i)) :=
    Finset.sum_congr rfl fun i _ =>
      map_reconstruction_eq X R C hR i (J.erase i) (by simp) (D i) (hD i)
  rw [he, hR J, map_add, map_sum, Finset.sum_add_distrib]
  ac_rfl

section Composition

variable {H Q ι : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Freezing the second variable commutes with every parameter directional
derivative on the open region where the joint kernel is smooth. -/
theorem iterDirection_prodMk {K : H × Q → E} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W) {U : Set H} (hU : IsOpen U)
    (q : Q) (hUW : ∀ x ∈ U, (x, q) ∈ W) (v : ι → H) (w : List ι) :
    EqOn (iterDirection v w (fun x => K (x, q)))
      (fun x => iterDirection (fun i => (v i, (0 : Q))) w K (x, q)) U := by
  induction w with
  | nil => intro x hx; rfl
  | cons i w ih =>
    intro x hx
    change direction (v i) (iterDirection v w (fun y => K (y, q))) x = _
    rw [direction_congr_on hU ih (v i) hx]
    have hd := ((contDiffOn_iterDirection hW hK (fun j => (v j, (0 : Q))) w).contDiffAt
      (hW.mem_nhds (hUW x hx))).differentiableAt (by simp)
    have hp := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x q)
    change fderiv ℝ (fun y => iterDirection (fun j => (v j, (0 : Q))) w K (y, q)) x (v i) = _
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, iterDirection, direction] using
        congrArg (fun L : H →L[ℝ] E => L (v i)) hp.fderiv

end Composition

end ClassicalAnalysis.SzegoDiagonals.ReproducingDifferentiation
