/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.TimeIntegral
public import ClassicalAnalysis.PDE.MultiPowerSeriesAnalytic

/-!
# Mixed partial derivatives in space and time

On `ℝⁿ × ℝ` (points `(x, t)`, `x ∈ EuclideanSpace ℝ (Fin n)`) the mixed partial derivative
`∂_t^i ∂_x^α h` is the iterated directional derivative along `i` copies of the time direction
`(0, 1)` after `αⱼ` copies of each space direction `(eⱼ, 0)`; similarly `∂_x^α f` for the Cauchy
data `f` on `ℝⁿ`. The coordinates `ckXTCoord n : ℝⁿ × ℝ ≃L (Option (Fin n) → ℝ)` (`none` the time)
carry these derivatives exactly to the coordinate partial derivatives `pdList (ckList i α)` of
`ClassicalAnalysis/PDE/MultiPowerSeries.lean`, with no differentiability hypothesis. Hence a
finite family of convergent power series read in these coordinates has the mixed partials given by
the formal derivatives, is analytic, and every analytic function near `0` is of this form; the same
holds for the data and for the nonlinearity in its jet variables (`ckJetCoord`).

* `directionalDeriv`, `dirDerivList` — directional derivatives, iterated along a list.
* `mixedPartial`, `dataPartial` — `∂_t^i ∂_x^α` and `∂_x^α`.
* `ckJetIndex`, `ckJetIndexPrinted` — the jet indices `i < k, i + |α| ≤ k` (and `i ≤ k`).
* `ckXTCoord`, `ckSpaceCoord`, `ckJetCoord` — coordinates.
* `mixedPartial_comp_ckXTCoord`, `dataPartial_comp_ckSpaceCoord` — transport to `pdList`.
* `mixedPartial_congr`, `mixedPartial_comp_cle`, `mixedPartial_comp_add_right` and the data
  versions — locality, linear maps, translations.
* `mixedPartial_ckSeriesFun`, `analyticOnNhd_ckSeriesFun`, `exists_ckSeriesFun_of_analyticAt`,
  `dataPartial_ckDataFun`, `exists_ckDataFun_of_analyticAt`, `exists_jetSeries_of_analyticAt` —
  power series in these coordinates.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {V W X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-! ## Directional derivatives along lists -/

/-- The directional derivative `p ↦ Dh(p) v`, for `h` with values in any normed space (the
real-valued `dirDeriv` of `ClassicalAnalysis/PotentialTheory/SolidHarmonic.lean` is the same
operator for scalar functions); `pdFun i = directionalDeriv (Pi.single i 1)` on `σ → ℝ`
(`pdList_eq_dirDerivList`). -/
def directionalDeriv (v : X) (h : X → V) : X → V := fun p => fderiv ℝ h p v

/-- The iterated directional derivative `D_{v₁} ⋯ D_{v_k} h` along a list of directions. -/
def dirDerivList (l : List X) (h : X → V) : X → V := l.foldr directionalDeriv h

/-- `dirDerivList (v :: l) h = D_v (dirDerivList l h)`. -/
theorem dirDerivList_cons (v : X) (l : List X) (h : X → V) :
    dirDerivList (v :: l) h = directionalDeriv v (dirDerivList l h) := rfl

/-- `dirDerivList (l₁ ++ l₂) h = dirDerivList l₁ (dirDerivList l₂ h)`. -/
theorem dirDerivList_append (l₁ l₂ : List X) (h : X → V) :
    dirDerivList (l₁ ++ l₂) h = dirDerivList l₁ (dirDerivList l₂ h) := by
  simp [dirDerivList, List.foldr_append]

/-- `D_v^k h = dirDerivList (replicate k v) h`. -/
theorem iterate_directionalDeriv (v : X) (k : ℕ) (h : X → V) :
    (directionalDeriv v)^[k] h = dirDerivList (List.replicate k v) h := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ, dirDerivList_cons]

/-- A fold of iterated directional derivatives over a list of indices. -/
theorem foldr_iterate_directionalDeriv {ι : Type*} (L : List ι) (α : ι → ℕ) (f : ι → X) (h : X → V) :
    L.foldr (fun j g => (directionalDeriv (f j))^[α j] g) h =
      dirDerivList (L.flatMap fun j => List.replicate (α j) (f j)) h := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, ih, List.flatMap_cons, dirDerivList_append,
      iterate_directionalDeriv]

/-- The coordinate partial derivatives are directional derivatives along the unit vectors. -/
theorem pdList_eq_dirDerivList {σ : Type*} [Fintype σ] [DecidableEq σ] (l : List σ)
    (G : (σ → ℝ) → V) :
    pdList l G = dirDerivList (l.map fun i => Pi.single i 1) G := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pdList_cons, List.map_cons, dirDerivList_cons, ← ih]; rfl

/-- Directional derivatives are transported by a linear change of variables. -/
theorem dirDerivList_comp_cle (L : X ≃L[ℝ] Y) (l : List X) (G : Y → V) :
    dirDerivList l (G ∘ L) = dirDerivList (l.map L) G ∘ L := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirDerivList_cons, ih, List.map_cons, dirDerivList_cons]
    funext p
    simp only [directionalDeriv, Function.comp_apply, L.comp_right_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- Directional derivatives commute with a linear isomorphism of the values. -/
theorem dirDerivList_comp_left_cle (L : V ≃L[ℝ] W) (l : List X) (h : X → V) :
    dirDerivList l (L ∘ h) = L ∘ dirDerivList l h := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirDerivList_cons, ih, dirDerivList_cons]
    funext p
    simp only [directionalDeriv, Function.comp_apply, L.comp_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]

/-- Directional derivatives commute with translations. -/
theorem dirDerivList_comp_add_right (a : X) (l : List X) (h : X → V) :
    dirDerivList l (fun p => h (p + a)) = fun p => dirDerivList l h (p + a) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirDerivList_cons, ih, dirDerivList_cons]
    funext p
    simp only [directionalDeriv]
    rw [fderiv_comp_add_right]

/-- Directional derivatives of functions agreeing on an open set agree there. -/
theorem dirDerivList_congr {h₁ h₂ : X → V} {O : Set X} (hO : IsOpen O) (h : Set.EqOn h₁ h₂ O)
    (l : List X) : Set.EqOn (dirDerivList l h₁) (dirDerivList l h₂) O := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    intro p hp
    have hev : dirDerivList l h₁ =ᶠ[nhds p] dirDerivList l h₂ :=
      Filter.eventuallyEq_of_mem (hO.mem_nhds hp) ih
    simp only [dirDerivList_cons, directionalDeriv, hev.fderiv_eq]

/-! ## Mixed partial derivatives -/

variable {n : ℕ}

/-- The time direction `(0, 1)`. -/
def ckTimeDir : EuclideanSpace ℝ (Fin n) × ℝ := (0, 1)

/-- The space direction `(eⱼ, 0)`. -/
def ckSpaceDir (j : Fin n) : EuclideanSpace ℝ (Fin n) × ℝ := (EuclideanSpace.single j 1, 0)

/-- The spatial partial derivative `∂_x^α h` of a function of `(x, t)`. -/
def spatialPartial (α : Fin n → ℕ) (h : EuclideanSpace ℝ (Fin n) × ℝ → V) :
    EuclideanSpace ℝ (Fin n) × ℝ → V :=
  (List.finRange n).foldr (fun j g => (directionalDeriv (ckSpaceDir j))^[α j] g) h

/-- The mixed partial derivative `∂_t^i ∂_x^α h`, the time derivatives outermost. -/
def mixedPartial (i : ℕ) (α : Fin n → ℕ) (h : EuclideanSpace ℝ (Fin n) × ℝ → V) :
    EuclideanSpace ℝ (Fin n) × ℝ → V :=
  (directionalDeriv ckTimeDir)^[i] (spatialPartial α h)

/-- The partial derivative `∂_x^α f` of a function on `ℝⁿ` (the Cauchy data). -/
def dataPartial (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → V) :
    EuclideanSpace ℝ (Fin n) → V :=
  (List.finRange n).foldr (fun j g => (directionalDeriv (EuclideanSpace.single j (1 : ℝ)))^[α j] g) f

/-- `∂_t^i ∂_x^α` as a directional derivative along a list. -/
theorem mixedPartial_eq_dirDerivList (i : ℕ) (α : Fin n → ℕ)
    (h : EuclideanSpace ℝ (Fin n) × ℝ → V) :
    mixedPartial i α h = dirDerivList (List.replicate i ckTimeDir ++
      (List.finRange n).flatMap fun j => List.replicate (α j) (ckSpaceDir j)) h := by
  rw [mixedPartial, spatialPartial, foldr_iterate_directionalDeriv, iterate_directionalDeriv,
    dirDerivList_append]

/-- `∂_x^α` as a directional derivative along a list. -/
theorem dataPartial_eq_dirDerivList (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → V) :
    dataPartial α f = dirDerivList ((List.finRange n).flatMap fun j =>
      List.replicate (α j) (EuclideanSpace.single j (1 : ℝ))) f :=
  foldr_iterate_directionalDeriv _ _ _ _

/-- The list of `α = eⱼ`: a single direction. -/
theorem flatMap_replicate_single {Z : Type*} (j : Fin n) (f : Fin n → Z) :
    ((List.finRange n).flatMap fun k => List.replicate ((Pi.single j 1 : Fin n → ℕ) k) (f k)) =
      [f j] := by
  rw [← List.replicate_one, List.eq_replicate_iff]
  refine ⟨?_, fun b hb => ?_⟩
  · rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Fin.sum_univ_def]
    simp
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hb
    obtain ⟨hk0, rfl⟩ := List.mem_replicate.1 hk
    by_cases hkj : k = j
    · rw [hkj]
    · simp [Pi.single_eq_of_ne hkj] at hk0

/-- `∂_t^0 ∂_x^0 h = h`. -/
@[simp] theorem mixedPartial_zero_zero (h : EuclideanSpace ℝ (Fin n) × ℝ → V) :
    mixedPartial 0 0 h = h := by
  simp only [mixedPartial_eq_dirDerivList, Pi.zero_apply, List.replicate_zero, List.nil_append]
  rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
  rfl

/-- `∂_x^0 f = f`. -/
@[simp] theorem dataPartial_zero (f : EuclideanSpace ℝ (Fin n) → V) : dataPartial 0 f = f := by
  simp only [dataPartial_eq_dirDerivList, Pi.zero_apply, List.replicate_zero]
  rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
  rfl

/-- `∂_t h (p) = Dh(p)(0, 1)`. -/
theorem mixedPartial_one_zero (h : EuclideanSpace ℝ (Fin n) × ℝ → V)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : mixedPartial 1 0 h p = fderiv ℝ h p (0, 1) := by
  simp only [mixedPartial_eq_dirDerivList, Pi.zero_apply, List.replicate_zero]
  rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
  rfl

/-- `∂_{xⱼ} h (p) = Dh(p)(eⱼ, 0)`. -/
theorem mixedPartial_zero_single (j : Fin n) (h : EuclideanSpace ℝ (Fin n) × ℝ → V)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    mixedPartial 0 (Pi.single j 1) h p = fderiv ℝ h p (EuclideanSpace.single j 1, 0) := by
  rw [mixedPartial_eq_dirDerivList, flatMap_replicate_single]
  rfl

/-- Mixed partials of functions agreeing on an open set agree there. -/
theorem mixedPartial_congr {i : ℕ} {α : Fin n → ℕ} {h₁ h₂ : EuclideanSpace ℝ (Fin n) × ℝ → V}
    {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hO : IsOpen O) (h : Set.EqOn h₁ h₂ O) :
    Set.EqOn (mixedPartial i α h₁) (mixedPartial i α h₂) O := by
  rw [mixedPartial_eq_dirDerivList, mixedPartial_eq_dirDerivList]
  exact dirDerivList_congr hO h _

/-- Partials of data agreeing on an open set agree there. -/
theorem dataPartial_congr {α : Fin n → ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → V}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (h : Set.EqOn f₁ f₂ O) :
    Set.EqOn (dataPartial α f₁) (dataPartial α f₂) O := by
  rw [dataPartial_eq_dirDerivList, dataPartial_eq_dirDerivList]
  exact dirDerivList_congr hO h _

/-- Mixed partials commute with a linear isomorphism of the values. -/
theorem mixedPartial_comp_cle (L : V ≃L[ℝ] W) (i : ℕ) (α : Fin n → ℕ)
    (h : EuclideanSpace ℝ (Fin n) × ℝ → V) : mixedPartial i α (L ∘ h) = L ∘ mixedPartial i α h := by
  rw [mixedPartial_eq_dirDerivList, mixedPartial_eq_dirDerivList, dirDerivList_comp_left_cle]

/-- Partials of data commute with a linear isomorphism of the values. -/
theorem dataPartial_comp_cle (L : V ≃L[ℝ] W) (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → V) :
    dataPartial α (L ∘ f) = L ∘ dataPartial α f := by
  rw [dataPartial_eq_dirDerivList, dataPartial_eq_dirDerivList, dirDerivList_comp_left_cle]

/-- Mixed partials commute with translations. -/
theorem mixedPartial_comp_add_right (a : EuclideanSpace ℝ (Fin n) × ℝ) (i : ℕ) (α : Fin n → ℕ)
    (h : EuclideanSpace ℝ (Fin n) × ℝ → V) :
    mixedPartial i α (fun p => h (p + a)) = fun p => mixedPartial i α h (p + a) := by
  rw [mixedPartial_eq_dirDerivList, mixedPartial_eq_dirDerivList, dirDerivList_comp_add_right]

/-- Partials of data commute with translations. -/
theorem dataPartial_comp_add_right (a : EuclideanSpace ℝ (Fin n)) (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → V) :
    dataPartial α (fun x => f (x + a)) = fun x => dataPartial α f (x + a) := by
  rw [dataPartial_eq_dirDerivList, dataPartial_eq_dirDerivList, dirDerivList_comp_add_right]

/-! ## Jet indices -/

/-- The jet indices `(i, α)` with `i < k` and `i + |α| ≤ k`: the derivatives on which the
nonlinearity of a Cauchy–Kowalevski system of order `k` may depend. -/
def ckJetIndex (n k : ℕ) : Finset (ℕ × (Fin n → ℕ)) :=
  ((Finset.range k) ×ˢ Fintype.piFinset fun _ => Finset.range (k + 1)).filter
    fun q => q.1 + ∑ j, q.2 j ≤ k

/-- The jet indices `(i, α)` with `i + |α| ≤ k`, `i = k` included. -/
def ckJetIndexPrinted (n k : ℕ) : Finset (ℕ × (Fin n → ℕ)) :=
  ((Finset.range (k + 1)) ×ˢ Fintype.piFinset fun _ => Finset.range (k + 1)).filter
    fun q => q.1 + ∑ j, q.2 j ≤ k

/-- A multi-index of order `≤ k` has entries `≤ k`. -/
theorem mem_piFinset_range_of_sum_le {k : ℕ} {q : ℕ × (Fin n → ℕ)} (h : q.1 + ∑ j, q.2 j ≤ k) :
    q.2 ∈ Fintype.piFinset fun _ => Finset.range (k + 1) := by
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (by omega)

/-- `(i, α) ∈ ckJetIndex n k ↔ i < k ∧ i + |α| ≤ k`. -/
theorem mem_ckJetIndex {k : ℕ} {q : ℕ × (Fin n → ℕ)} :
    q ∈ ckJetIndex n k ↔ q.1 < k ∧ q.1 + ∑ j, q.2 j ≤ k := by
  rw [ckJetIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mem_piFinset_range_of_sum_le h.2⟩, h.2⟩⟩

/-- `(i, α) ∈ ckJetIndexPrinted n k ↔ i + |α| ≤ k`. -/
theorem mem_ckJetIndexPrinted {k : ℕ} {q : ℕ × (Fin n → ℕ)} :
    q ∈ ckJetIndexPrinted n k ↔ q.1 + ∑ j, q.2 j ≤ k := by
  rw [ckJetIndexPrinted, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => h.2, fun h =>
    ⟨⟨by omega, mem_piFinset_range_of_sum_le h⟩, h⟩⟩

/-! ## Coordinates -/

variable (n) in
/-- The coordinates of `ℝⁿ`. -/
def ckSpaceCoord : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ

/-- The `j`-th coordinate of `x`. -/
@[simp] theorem ckSpaceCoord_apply (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ckSpaceCoord n x j = x j := rfl

/-- The point with coordinates `y`. -/
@[simp] theorem ckSpaceCoord_symm_apply (y : Fin n → ℝ) (j : Fin n) :
    (ckSpaceCoord n).symm y j = y j := rfl

/-- The coordinates of `eⱼ`. -/
@[simp] theorem ckSpaceCoord_single (j : Fin n) :
    ckSpaceCoord n (EuclideanSpace.single j 1) = Pi.single j 1 := rfl

variable (n) in
/-- The coordinates of `ℝⁿ × ℝ`: `none` is the time `t`, `some j` the space coordinate `xⱼ`. -/
def ckXTCoord : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (Option (Fin n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p o => Option.elim o p.2 fun j => p.1 j
      map_add' := fun p q => by funext o; cases o <;> rfl
      map_smul' := fun a p => by funext o; cases o <;> rfl
      invFun := fun y => ((ckSpaceCoord n).symm fun j => y (some j), y none)
      left_inv := fun p => rfl
      right_inv := fun y => by funext o; cases o <;> rfl }

/-- The time coordinate. -/
@[simp] theorem ckXTCoord_none (p : EuclideanSpace ℝ (Fin n) × ℝ) : ckXTCoord n p none = p.2 := rfl

/-- The space coordinates. -/
@[simp] theorem ckXTCoord_some (p : EuclideanSpace ℝ (Fin n) × ℝ) (j : Fin n) :
    ckXTCoord n p (some j) = p.1 j := rfl

/-- The point with coordinates `y`. -/
theorem ckXTCoord_symm_apply (y : Option (Fin n) → ℝ) :
    (ckXTCoord n).symm y = ((ckSpaceCoord n).symm fun j => y (some j), y none) := rfl

/-- The coordinates of the time direction. -/
theorem ckXTCoord_ckTimeDir : ckXTCoord n ckTimeDir = Pi.single none 1 := by
  funext o
  cases o with
  | none => simp [ckTimeDir]
  | some j => simp [ckTimeDir]

/-- The coordinates of a space direction. -/
theorem ckXTCoord_ckSpaceDir (j : Fin n) : ckXTCoord n (ckSpaceDir j) = Pi.single (some j) 1 := by
  funext o
  cases o with
  | none => simp [ckSpaceDir]
  | some k =>
    by_cases hk : k = j
    · subst hk; simp [ckSpaceDir]
    · simp [ckSpaceDir, hk]

variable (n) in
/-- The coordinates of the jet space `ℝⁿ × ℝ × (J → ℝᴺ)`: `inl o` the coordinates of the point,
`inr (ι, l)` the `l`-th component of the jet variable `ι`. -/
def ckJetCoord (N : ℕ) (J : Type*) [Fintype J] :
    (EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ)) ≃L[ℝ] (Option (Fin n) ⊕ (J × Fin N) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y =>
        Sum.elim (fun o => Option.elim o y.2.1 fun j => y.1 j) fun q => y.2.2 q.1 q.2
      map_add' := fun p q => by funext o; rcases o with ((_ | _) | ⟨ι, l⟩) <;> rfl
      map_smul' := fun a p => by funext o; rcases o with ((_ | _) | ⟨ι, l⟩) <;> rfl
      invFun := fun z => ((ckSpaceCoord n).symm fun j => z (Sum.inl (some j)),
        z (Sum.inl none), fun ι l => z (Sum.inr (ι, l)))
      left_inv := fun y => rfl
      right_inv := fun z => by funext o; rcases o with ((_ | _) | ⟨ι, l⟩) <;> rfl }

/-- The point coordinates of a jet. -/
@[simp] theorem ckJetCoord_inl {N : ℕ} {J : Type*} [Fintype J]
    (y : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ)) (o : Option (Fin n)) :
    ckJetCoord n N J y (Sum.inl o) = ckXTCoord n (y.1, y.2.1) o := by
  cases o <;> rfl

/-- The jet coordinates of a jet. -/
@[simp] theorem ckJetCoord_inr {N : ℕ} {J : Type*} [Fintype J]
    (y : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ)) (ι : J) (l : Fin N) :
    ckJetCoord n N J y (Sum.inr (ι, l)) = y.2.2 ι l := rfl

/-- The jet with coordinates `y` is `((x, t), Y)` with `xⱼ = y (inl (some j))`,
`t = y (inl none)` and `Y ι l = y (inr (ι, l))`. -/
theorem ckJetCoord_symm_apply {N : ℕ} {J : Type*} [Fintype J]
    (y : Option (Fin n) ⊕ (J × Fin N) → ℝ) :
    (ckJetCoord n N J).symm y = ((ckSpaceCoord n).symm fun j => y (Sum.inl (some j)),
      y (Sum.inl none), fun ι l => y (Sum.inr (ι, l))) := rfl

/-! ## Mixed partials in coordinates -/

/-- **Mixed partials in coordinates**:
`∂_t^i ∂_x^α (G ∘ ckXTCoord) = pdList (ckList i α) G ∘ ckXTCoord`, for every function `G`. -/
theorem mixedPartial_comp_ckXTCoord (G : (Option (Fin n) → ℝ) → V) (i : ℕ) (α : Fin n → ℕ) :
    mixedPartial i α (G ∘ ckXTCoord n) = pdList (ckList i α) G ∘ ckXTCoord n := by
  rw [mixedPartial_eq_dirDerivList, dirDerivList_comp_cle, pdList_eq_dirDerivList]
  congr 2
  simp [ckList, ckSpaceList, List.map_flatMap, ckXTCoord_ckTimeDir, ckXTCoord_ckSpaceDir]

/-- **Partials of data in coordinates**:
`∂_x^α (G ∘ ckSpaceCoord) = pdList (ckSpaceList' α) G ∘ ckSpaceCoord`. -/
theorem dataPartial_comp_ckSpaceCoord (G : (Fin n → ℝ) → V) (α : Fin n → ℕ) :
    dataPartial α (G ∘ ckSpaceCoord n) = pdList (ckSpaceList' α) G ∘ ckSpaceCoord n := by
  rw [dataPartial_eq_dirDerivList, dirDerivList_comp_cle, pdList_eq_dirDerivList]
  congr 2
  simp [ckSpaceList', List.map_flatMap]

/-! ## Power series in coordinates -/

/-- The function `(x, t) ↦ (psEval (c l) (t, x))_l` of finitely many power series in `(t, x)`. -/
def ckSeriesFun {N : ℕ} (c : Fin N → MvPowerSeries (Option (Fin n)) ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ) := fun p l => psEval (c l) (ckXTCoord n p)

/-- The function `x ↦ (psEval (b l) x)_l` of finitely many power series in `x`. -/
def ckDataFun {N : ℕ} (b : Fin N → MvPowerSeries (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) → (Fin N → ℝ) := fun x l => psEval (b l) (ckSpaceCoord n x)

/-- The mixed partials of convergent series are the evaluations of the formal derivatives. -/
theorem mixedPartial_ckSeriesFun {N : ℕ} {c : Fin N → MvPowerSeries (Option (Fin n)) ℝ} {r : ℝ}
    (hc : ∀ l, PSConv (c l) r) {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : ‖ckXTCoord n p‖ < r)
    (i : ℕ) (α : Fin n → ℕ) :
    mixedPartial i α (ckSeriesFun c) p =
      fun l => psEval (psPdList (ckList i α) (c l)) (ckXTCoord n p) := by
  have h : ckSeriesFun c = (fun q l => psEval (c l) q) ∘ ckXTCoord n := rfl
  rw [h, mixedPartial_comp_ckXTCoord, Function.comp_apply, pdList_psEval_pi c hc hp]

/-- The partials of convergent data series are the evaluations of the formal derivatives. -/
theorem dataPartial_ckDataFun {N : ℕ} {b : Fin N → MvPowerSeries (Fin n) ℝ} {r : ℝ}
    (hb : ∀ l, PSConv (b l) r) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖ckSpaceCoord n x‖ < r)
    (α : Fin n → ℕ) :
    dataPartial α (ckDataFun b) x =
      fun l => psEval (psPdList (ckSpaceList' α) (b l)) (ckSpaceCoord n x) := by
  have h : ckDataFun b = (fun q l => psEval (b l) q) ∘ ckSpaceCoord n := rfl
  rw [h, dataPartial_comp_ckSpaceCoord, Function.comp_apply, pdList_psEval_pi b hb hx]

/-- Convergent series in coordinates are analytic. -/
theorem analyticOnNhd_ckSeriesFun {N : ℕ} {c : Fin N → MvPowerSeries (Option (Fin n)) ℝ} {r : ℝ}
    (hc : ∀ l, PSConv (c l) r) :
    AnalyticOnNhd ℝ (ckSeriesFun c) (ckXTCoord n ⁻¹' Metric.ball 0 r) := fun p hp =>
  (AnalyticAt.pi fun l => (hc l).analyticOnNhd _ hp).comp
    ((ckXTCoord n).analyticAt p)

/-- **Finitely many analytic functions are convergent series with a common radius.** -/
theorem exists_psConv_pi_of_analyticAt {σ ι : Type*} [Fintype σ] [Fintype ι]
    {g : (σ → ℝ) → ι → ℝ} {z : σ → ℝ} (hg : AnalyticAt ℝ g z) :
    ∃ R > 0, ∃ c : ι → MvPowerSeries σ ℝ, (∀ l, PSConv (c l) R) ∧
      ∀ y, ‖y‖ < R → ∀ l, psEval (c l) y = g (z + y) l := by
  have hl : ∀ l, AnalyticAt ℝ (fun q => g q l) z := analyticAt_pi_iff.1 hg
  choose R hR c hc he using fun l => exists_psConv_of_analyticAt (hl l)
  obtain ⟨R₀, hR₀, hle⟩ : ∃ R₀ > 0, ∀ l, R₀ ≤ R l := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun l => isEmptyElim l⟩
    · obtain ⟨l₀, hl₀⟩ := Finite.exists_min R
      exact ⟨R l₀, hR l₀, hl₀⟩
  exact ⟨R₀, hR₀, c, fun l => (hc l).mono (hle l), fun y hy l =>
    he l y (hy.trans_le (hle l))⟩

/-- **An analytic function of `(x, t)` near `0` is a family of convergent series.** -/
theorem exists_ckSeriesFun_of_analyticAt {N : ℕ}
    {h : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)} (hh : AnalyticAt ℝ h 0) :
    ∃ R > 0, ∃ c : Fin N → MvPowerSeries (Option (Fin n)) ℝ, (∀ l, PSConv (c l) R) ∧
      ∀ p, ‖ckXTCoord n p‖ < R → h p = ckSeriesFun c p := by
  have hg : AnalyticAt ℝ (h ∘ (ckXTCoord n).symm) 0 := by
    refine AnalyticAt.comp ?_ ((ckXTCoord n).symm.analyticAt 0)
    simpa using hh
  obtain ⟨R, hR, c, hc, he⟩ := exists_psConv_pi_of_analyticAt hg
  refine ⟨R, hR, c, hc, fun p hp => funext fun l => ?_⟩
  rw [ckSeriesFun, he _ hp l, zero_add, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **Analytic Cauchy data near `0` are a family of convergent series.** -/
theorem exists_ckDataFun_of_analyticAt {N : ℕ} {f : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    (hf : AnalyticAt ℝ f 0) :
    ∃ R > 0, ∃ b : Fin N → MvPowerSeries (Fin n) ℝ, (∀ l, PSConv (b l) R) ∧
      ∀ x, ‖ckSpaceCoord n x‖ < R → f x = ckDataFun b x := by
  have hg : AnalyticAt ℝ (f ∘ (ckSpaceCoord n).symm) 0 := by
    refine AnalyticAt.comp ?_ ((ckSpaceCoord n).symm.analyticAt 0)
    simpa using hf
  obtain ⟨R, hR, b, hb, he⟩ := exists_psConv_pi_of_analyticAt hg
  refine ⟨R, hR, b, hb, fun x hx => funext fun l => ?_⟩
  rw [ckDataFun, he _ hx l, zero_add, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **An analytic nonlinearity is a family of convergent series in the jet coordinates.** -/
theorem exists_jetSeries_of_analyticAt {N : ℕ} {J : Type*} [Fintype J]
    {F : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ) → (Fin N → ℝ)}
    {z₀ : EuclideanSpace ℝ (Fin n) × ℝ × (J → Fin N → ℝ)} (hF : AnalyticAt ℝ F z₀) :
    ∃ R > 0, ∃ a : Fin N → MvPowerSeries (Option (Fin n) ⊕ (J × Fin N)) ℝ,
      (∀ l, PSConv (a l) R) ∧
      ∀ y, ‖y‖ < R → ∀ l, F (z₀ + (ckJetCoord n N J).symm y) l = psEval (a l) y := by
  have hg : AnalyticAt ℝ (fun y => F (z₀ + (ckJetCoord n N J).symm y)) 0 := by
    refine AnalyticAt.comp (g := F) (f := fun y => z₀ + (ckJetCoord n N J).symm y) ?_ ?_
    · simpa using hF
    · exact analyticAt_const.add
        ((ckJetCoord n N J).symm.analyticAt 0)
  obtain ⟨R, hR, a, ha, he⟩ := exists_psConv_pi_of_analyticAt hg
  exact ⟨R, hR, a, ha, fun y hy l => by rw [he y hy l, zero_add]⟩

end ClassicalAnalysis
