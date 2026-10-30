/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKSpatialPrimitive
public import CliffordAnalysis.CKSmooth.NormalNeighbourhood

/-!
# Open sets normal with respect to the origin, and primitives on them

[BDS82, 20.2, p. 166]. In the CK model `ℝ^{m+1} = ℝ × ℝᵐ`, write `x_d` for the coordinate `x₀`
(`d = none`) or `xⱼ` (`d = some j`) (`ckVarCoord`) and `e_d` for the corresponding basis vector
(`ckVarUnit`). A set `Ω` is **`x_d`-normal** (`IsCKNormal`) if for each `x ∈ Ω` the set
`{x + s e_d : s ∈ ℝ} ∩ Ω` is connected and has exactly one point in common with the hyperplane
`{x_d = 0}`; it is **normal with respect to the origin** (`IsCKNormalOrigin`) if it is
`x_d`-normal for every `d`.

An `x_d`-normal set contains with each point the segment in `x_d` to the hyperplane `{x_d = 0}`
(`IsCKNormal.add_smul_mem`, `IsCKNormal.segment_time`, `IsCKNormal.segment_spatial`): the
coordinates `x_d` of the points of the line in `Ω` form a preconnected set of reals containing `x_d`
and `0`. This is the hypothesis under which the library proves 20.3–20.5
(`FunctionTheory/CKPrimitive.lean`, `FunctionTheory/CKSpatialPrimitive.lean`), so they hold as
stated in the source:

* `IsCKNormal.exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq` — **Lemma 20.3**
  [BDS82, 20.3, p. 166]: on an open `x₀`-normal `Ω`, a monogenic `g` has a monogenic `f` with
  `∂₀ f = g`;
* `IsCKNormal.exists_smoothCKMonogenicOnNhd_smoothPartial_eq` — **20.4** [BDS82, 20.4, p. 167],
  in `xⱼ`;
* `IsCKNormalOrigin.exists_smoothCKMonogenicOnNhd_ckMultiIndexDeriv_eq` — **Theorem 20.5**
  [BDS82, 20.5]: on an open `Ω` normal with respect to the origin, for every multi-index `α` some
  monogenic `f` has `∂^α f = g`;
* `IsCKNormal.eq_add_of_smoothCKTimeDerivative_eq` — the step of the proof of 20.3 that every
  solution of `∂₀ u = g` on an `x₀`-normal `Ω` is `h + ψ(x)`, `ψ` a function on the trace
  `Ω ∩ {x₀ = 0}`;
* `isX0NormalNhd_iff_isCKNormal` — the `x₀`-normal neighbourhoods of [BDS82, 14.3]
  (`CKSmooth/NormalNeighbourhood.lean`) are exactly the open `x₀`-normal sets of 20.2, as
  neighbourhoods of their trace on `x₀ = 0`.

The source's 20.4 and 20.5 work in `ℝ^{M∖J}` with the operator `D_J`; as in
`FunctionTheory/CKSpatialPrimitive.lean`, here `J = ∅`. Its 20.4 asks normality with respect to the
origin; `xⱼ`-normality is what is used. The primitives are for `n + 1 ≥ 2` and monogenicity for `∂₀
+ D`, as in those modules. Its `∂^α` is order-independent on smooth functions; here the derivatives
are taken in the order of `ckMultiIndexList`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Coordinates and basis vectors of `ℝ × ℝⁿ` -/

/-- The coordinate `x_d` of `ℝ × ℝⁿ`: `x₀` for `none`, the spatial `xⱼ` for `some j`. -/
def ckVarCoord : Option (Fin n) → ℝ × EuclideanPoint n → ℝ
  | none, p => p.1
  | some j, p => p.2 j

/-- The basis vector `e_d` of `ℝ × ℝⁿ`: `e₀ = (1, 0)` for `none`, `(0, eⱼ)` for `some j`. -/
def ckVarUnit : Option (Fin n) → ℝ × EuclideanPoint n
  | none => (1, 0)
  | some j => (0, Pi.single j 1)

theorem ckVarCoord_add_smul_ckVarUnit (d : Option (Fin n)) (p : ℝ × EuclideanPoint n) (s : ℝ) :
    ckVarCoord d (p + s • ckVarUnit d) = ckVarCoord d p + s := by
  cases d with
  | none => simp [ckVarCoord, ckVarUnit]
  | some j => simp [ckVarCoord, ckVarUnit]

theorem continuous_ckVarCoord (d : Option (Fin n)) :
    Continuous fun p : ℝ × EuclideanPoint n => ckVarCoord d p := by
  cases d with
  | none => exact continuous_fst
  | some j => exact (continuous_apply j).comp continuous_snd

/-! ## Normal sets (20.2) -/

/-- **`x_d`-normal set** [BDS82, 20.2, p. 166]: for each `x ∈ Ω` the set
`{x + s e_d : s ∈ ℝ} ∩ Ω` is connected and has exactly one point in common with the hyperplane
`{x_d = 0}`. The source asks `Ω` open in the definition; here openness is a separate
hypothesis. -/
def IsCKNormal (d : Option (Fin n)) (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ p ∈ Ω, IsConnected (range (fun s : ℝ => p + s • ckVarUnit d) ∩ Ω) ∧
    ∃! q, q ∈ range (fun s : ℝ => p + s • ckVarUnit d) ∩ Ω ∧ ckVarCoord d q = 0

/-- **Normal with respect to the origin** [BDS82, 20.2, p. 166]: `x_d`-normal for every
coordinate `x_d`, `d = 0, 1, …, m`. -/
def IsCKNormalOrigin (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ d, IsCKNormal d Ω

/-- **The segment to the hyperplane**: an `x_d`-normal `Ω` contains with `p` every
`p + (s − p_d) e_d` with `s` between `0` and `p_d`. -/
theorem IsCKNormal.add_smul_mem {d : Option (Fin n)} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsCKNormal d Ω) {p : ℝ × EuclideanPoint n} (hp : p ∈ Ω) {s : ℝ}
    (hs : s ∈ uIcc 0 (ckVarCoord d p)) : p + (s - ckVarCoord d p) • ckVarUnit d ∈ Ω := by
  obtain ⟨hc, q, ⟨hqL, hq0⟩, -⟩ := hΩ p hp
  have hpre : IsPreconnected
      ((fun x => ckVarCoord d x) '' (range (fun s : ℝ => p + s • ckVarUnit d) ∩ Ω)) :=
    hc.isPreconnected.image _ (continuous_ckVarCoord d).continuousOn
  have h0 : (0 : ℝ) ∈ (fun x => ckVarCoord d x) '' (range (fun s : ℝ => p + s • ckVarUnit d) ∩ Ω) :=
    ⟨q, hqL, hq0⟩
  have hp' : ckVarCoord d p ∈
      (fun x => ckVarCoord d x) '' (range (fun s : ℝ => p + s • ckVarUnit d) ∩ Ω) :=
    ⟨p, ⟨⟨0, by simp⟩, hp⟩, rfl⟩
  obtain ⟨r, ⟨⟨t, rfl⟩, hr⟩, hrs⟩ := hpre.ordConnected.uIcc_subset h0 hp' hs
  simp only [ckVarCoord_add_smul_ckVarUnit] at hrs
  have ht : t = s - ckVarCoord d p := by linarith
  rwa [← ht]

/-- **An `x₀`-normal set contains the segments from `(0, x)`**: `(t, x) ∈ Ω` gives `(s, x) ∈ Ω`
for `s` between `0` and `t`. -/
theorem IsCKNormal.segment_time {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsCKNormal none Ω) :
    ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω := by
  intro p hp s hs
  have h := hΩ.add_smul_mem hp (s := s) hs
  convert h using 1
  refine Prod.ext ?_ ?_ <;> simp [ckVarCoord, ckVarUnit]

/-- **An `xⱼ`-normal set contains the segments in `xⱼ` from `xⱼ = 0`**. -/
theorem IsCKNormal.segment_spatial {j : Fin n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsCKNormal (some j) Ω) :
    ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) (p.2 j), (p.1, Function.update p.2 j s) ∈ Ω := by
  intro p hp s hs
  have h := hΩ.add_smul_mem hp (s := s) hs
  convert h using 1
  refine Prod.ext (by simp [ckVarUnit]) (funext fun k => ?_)
  rcases eq_or_ne k j with rfl | hk
  · simp [ckVarCoord, ckVarUnit]
  · simp [ckVarUnit, hk]

/-! ## Primitives on normal sets (20.3–20.5) -/

/-- **Lemma 20.3** [BDS82, 20.3, p. 166], `n + 1 ≥ 2`: for `Ω ⊆ ℝ × ℝ^{n+1}` open and
`x₀`-normal, and `g` monogenic for `∂₀ + D` on `Ω`, some `f` monogenic on `Ω` has `∂₀ f = g`
there. The source asks `Ω` normal with respect to the origin; `x₀`-normality is what is used. -/
theorem IsCKNormal.exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq (hn : 2 ≤ n + 1)
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω) (hΩ : IsCKNormal none Ω)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : SmoothCKMonogenicOnNhd G Ω) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, smoothCKTimeDerivative F p = G p :=
  CliffordAnalysis.exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq hn hΩo
    hΩ.segment_time hG

/-- **20.4** [BDS82, 20.4, p. 167], `n + 1 ≥ 2`, `J = ∅`: for `Ω ⊆ ℝ × ℝ^{n+1}` open and
`xⱼ`-normal, and `g` monogenic on `Ω`, some `f` monogenic on `Ω` has `∂ⱼ f = g` there. -/
theorem IsCKNormal.exists_smoothCKMonogenicOnNhd_smoothPartial_eq (hn : 2 ≤ n + 1)
    {j : Fin (n + 1)} {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩ : IsCKNormal (some j) Ω)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : SmoothCKMonogenicOnNhd G Ω) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, smoothPartial j (fun x => F (p.1, x)) p.2 = G p :=
  CliffordAnalysis.exists_smoothCKMonogenicOnNhd_smoothPartial_eq hn j hΩo hΩ.segment_spatial hG

/-- The derivatives of a multi-index `α`: each variable `d` repeated `α d` times, the variables
in the order of `Finset.univ.toList`. -/
def ckMultiIndexList (α : Option (Fin n) → ℕ) : List (Option (Fin n)) :=
  (Finset.univ : Finset (Option (Fin n))).toList.flatMap fun d => List.replicate (α d) d

/-- `∂^α F` for a multi-index `α` on the variables `x₀, x₁, …, xₙ`, the derivatives in the order
of `ckMultiIndexList`. -/
def ckMultiIndexDeriv (α : Option (Fin n) → ℕ)
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  (ckMultiIndexList α).foldr smoothCKPartial F

/-- `∂^α` takes `αᵈ` derivatives in `x_d`. -/
theorem count_ckMultiIndexList (α : Option (Fin n) → ℕ) (d : Option (Fin n)) :
    (ckMultiIndexList α).count d = α d := by
  rw [ckMultiIndexList, List.count_flatMap, Finset.sum_map_toList]
  simp [List.count_replicate]

/-- **Theorem 20.5** [BDS82, 20.5, p. 167], `n + 1 ≥ 2`, `J = ∅`: for `Ω ⊆ ℝ × ℝ^{n+1}` open and
normal with respect to the origin, `g` monogenic on `Ω` and a multi-index `α`, some `f` monogenic
on `Ω` has `∂^α f = g` there. -/
theorem IsCKNormalOrigin.exists_smoothCKMonogenicOnNhd_ckMultiIndexDeriv_eq (hn : 2 ≤ n + 1)
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω) (hΩ : IsCKNormalOrigin Ω)
    (α : Option (Fin (n + 1)) → ℕ)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : SmoothCKMonogenicOnNhd G Ω) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, ckMultiIndexDeriv α F p = G p :=
  exists_smoothCKMonogenicOnNhd_foldr_smoothCKPartial_eq hn hΩo (hΩ none).segment_time
    (fun j => (hΩ (some j)).segment_spatial) _ hG

/-! ## Solutions of `∂₀ u = g` (the proof of 20.3) -/

/-- **Every solution of `∂₀ u = g` is `h + ψ(x)`** [BDS82, 20.3, proof, p. 166]: on an open
`x₀`-normal `Ω`, if `F₁` and `F₂` are differentiable on `Ω` with `∂₀ F₁ = ∂₀ F₂` there, then for
`(t, x) ∈ Ω` the point `(0, x)` lies in `Ω` and `F₂(t, x) = F₁(t, x) + ψ(x)` with
`ψ(x) = F₂(0, x) − F₁(0, x)`, a function on the trace `Ω ∩ {x₀ = 0}`. -/
theorem IsCKNormal.eq_add_of_smoothCKTimeDerivative_eq {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩo : IsOpen Ω) (hΩ : IsCKNormal none Ω)
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF₁ : DifferentiableOn ℝ (ckCoordinates F₁) Ω)
    (hF₂ : DifferentiableOn ℝ (ckCoordinates F₂) Ω)
    (h : ∀ p ∈ Ω, smoothCKTimeDerivative F₁ p = smoothCKTimeDerivative F₂ p) :
    ∀ p ∈ Ω, ((0 : ℝ), p.2) ∈ Ω ∧
      F₂ p = F₁ p + (F₂ ((0 : ℝ), p.2) - F₁ ((0 : ℝ), p.2)) := by
  intro p hp
  have h0 : ((0 : ℝ), p.2) ∈ Ω := hΩ.segment_time p hp 0 left_mem_uIcc
  refine ⟨h0, ?_⟩
  have hSo : IsOpen {t : ℝ | (t, p.2) ∈ Ω} :=
    hΩo.preimage (continuous_id.prodMk continuous_const)
  have hSc : IsPreconnected {t : ℝ | (t, p.2) ∈ Ω} := by
    unfold IsCKNormal at hΩ
    obtain ⟨hc, -⟩ := hΩ p hp
    have himg := hc.isPreconnected.image Prod.fst continuous_fst.continuousOn
    convert himg using 1
    ext t
    constructor
    · intro ht
      exact ⟨(t, p.2), ⟨⟨t - p.1, by ext <;> simp [ckVarUnit]⟩, ht⟩, rfl⟩
    · rintro ⟨q, ⟨⟨s, rfl⟩, hq⟩, rfl⟩
      have he : ((p + s • ckVarUnit none).1, p.2) = p + s • ckVarUnit none := by
        ext <;> simp [ckVarUnit]
      change ((p + s • ckVarUnit none).1, p.2) ∈ Ω
      rw [he]
      exact hq
  have hd : ∀ t ∈ {t : ℝ | (t, p.2) ∈ Ω}, HasDerivAt
      (fun t => ckCoordinates F₂ (t, p.2) - ckCoordinates F₁ (t, p.2)) 0 t := by
    intro t ht
    have hmap : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint n)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)
    have hdiff₁ := (hF₁ _ ht).differentiableAt (hΩo.mem_nhds ht)
    have hdiff₂ := (hF₂ _ ht).differentiableAt (hΩo.mem_nhds ht)
    have hsub := (hdiff₂.hasFDerivAt.comp_hasDerivAt t hmap).sub
      (hdiff₁.hasFDerivAt.comp_hasDerivAt t hmap)
    rw [← euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hdiff₁,
      ← euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hdiff₂, h _ ht, sub_self] at hsub
    exact hsub
  have hconst := hSo.is_const_of_deriv_eq_zero hSc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) (show p.1 ∈ {t : ℝ | (t, p.2) ∈ Ω} from hp)
    (show (0 : ℝ) ∈ {t : ℝ | (t, p.2) ∈ Ω} from h0)
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_add, map_sub, ← sub_eq_iff_eq_add']
  exact hconst

/-! ## `x₀`-normal sets and `x₀`-normal neighbourhoods (14.3) -/

theorem add_smul_ckVarUnit_none (p : ℝ × EuclideanPoint n) :
    (fun s : ℝ => p + s • ckVarUnit none) = fun t : ℝ => p + (t, (0 : EuclideanPoint n)) := by
  funext s
  simp [ckVarUnit]

/-- **The slice form of `x₀`-normality**: `U` is `x₀`-normal iff every `(x₀, x) ∈ U` has
`(0, x) ∈ U` and a preconnected vertical slice `{s : (s, x) ∈ U}`. -/
theorem isCKNormal_none_iff {U : Set (ℝ × EuclideanPoint n)} :
    IsCKNormal none U ↔
      ∀ p ∈ U, ((0 : ℝ), p.2) ∈ U ∧ IsPreconnected {s : ℝ | (s, p.2) ∈ U} := by
  unfold IsCKNormal
  refine forall₂_congr fun p hp => ?_
  rw [add_smul_ckVarUnit_none, range_add_inter_eq_image, IsConnected,
    (isEmbedding_prodMkLeft (X := ℝ) p.2).isInducing.isPreconnected_image]
  have hne : ((fun s : ℝ => (s, p.2)) '' {s : ℝ | (s, p.2) ∈ U}).Nonempty :=
    ⟨p, p.1, hp, rfl⟩
  constructor
  · rintro ⟨⟨-, hc⟩, q, ⟨⟨s, hs, rfl⟩, hq0⟩, -⟩
    simp only [ckVarCoord] at hq0
    subst hq0
    exact ⟨hs, hc⟩
  · rintro ⟨h0, hc⟩
    refine ⟨⟨hne, hc⟩, (0, p.2), ⟨⟨0, h0, rfl⟩, rfl⟩, ?_⟩
    rintro q ⟨⟨s, -, rfl⟩, hq0⟩
    simp only [ckVarCoord] at hq0
    rw [hq0]

/-- **`x₀`-normal neighbourhoods are the open `x₀`-normal sets** [BDS82, 14.3, p. 110; 20.2,
p. 166]: `U` is an `x₀`-normal neighbourhood of `Ω ⊆ ℝᵐ` (`IsX0NormalNhd`) iff `U` is open and
`x₀`-normal and `Ω` is its trace `{x : (0, x) ∈ U}` on the hyperplane `x₀ = 0`. -/
theorem isX0NormalNhd_iff_isCKNormal {Ω : Set (EuclideanPoint n)}
    {U : Set (ℝ × EuclideanPoint n)} :
    IsX0NormalNhd Ω U ↔ IsOpen U ∧ IsCKNormal none U ∧ Ω = Prod.mk (0 : ℝ) ⁻¹' U := by
  rw [isX0NormalNhd_iff, isCKNormal_none_iff]
  constructor
  · rintro ⟨hU, h0, h⟩
    refine ⟨hU, fun p hp => ⟨h0 _ (h p hp).1, (h p hp).2⟩, ?_⟩
    ext x
    exact ⟨h0 x, fun hx => (h _ hx).1⟩
  · rintro ⟨hU, h, rfl⟩
    exact ⟨hU, fun x hx => hx, fun p hp => h p hp⟩

end CliffordAnalysis
