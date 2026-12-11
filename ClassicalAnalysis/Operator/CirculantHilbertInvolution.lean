/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.HilbertInvolutionAlgebra
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Circulant `2 × 2` matrices of Hilbert involutions

The operator algebra behind F. Brackx–B. De Knock–H. De Schepper, *A matrix Hilbert transform in
Hermitean Clifford analysis*, §5 [BDKDeS08]. A pair `(g₁, g₂)` stands for the circulant matrix
`[[g₁, g₂], [g₂, g₁]]`; two operators `T`, `T'` act on it through the circulant matrix

  `½ [[T + T', −T + T'], [−T + T', T + T']]`

(`circApply`, as a bounded operator on `L²`-pairs `circL`). In the coordinates `u = g₁ − g₂`,
`w = g₁ + g₂` it is the diagonal operator `(u, w) ↦ (T u, T' w)` (`circApply_fst_sub_snd`,
`circApply_fst_add_snd`), so it is multiplicative (`circApply_circApply`) and:

* **matrix-valued pairings**: for any real-bilinear pairing `p` with values in a module `A`, the
  circulant pairing `⟨F, G⟩ = (p f₁ g₁ + p f₂ g₂, p f₁ g₂ + p f₂ g₁)` (`circPair`, the circulant
  matrix of the entrywise products) moves circulant operators across as soon as their entries do
  (`circPair_circApply_left`); for the real inner product it is the inner product of
  `WithLp 2 (X × X)` (`inner_eq_circPair`);
* **two Hilbert involutions** `(H, ν)`, `(H', ν')` on `X` give a Hilbert involution on the pairs
  (`HilbertInvolutionData.circ`): `𝐇 = ½[[H + H', −H + H'], [−H + H', H + H']]`,
  `𝐕 = ½[[ν + ν', −ν + ν'], [−ν + ν', ν + ν']]`, `𝐇² = 1`, `𝐕² = −1`, `𝐇* = 𝐕𝐇𝐕`; its Hardy space
  is `{H(g₁ − g₂) = g₁ − g₂, H'(g₁ + g₂) = g₁ + g₂}` (`HilbertInvolutionData.mem_circ_hardyPlus_iff`);
  with `D' = D` it is the complexification `(a, b) ↦ (H a, H b)` (`HilbertInvolutionData.circ_self_H`);
* **conjugation** by a linear isometry equivalence `U` (`HilbertInvolutionData.conj`):
  `(U H U⁻¹, U ν U⁻¹)`, whose Hardy space is `U H₂⁺` (`HilbertInvolutionData.conj_hardyPlus`);
* **the orthogonal decomposition** `X = H₂⁺ ⊕⊥ ν H₂⁺` of any Hilbert involution
  (`HilbertInvolutionData.isCompl_hardyPlus_map_ν`, `HilbertInvolutionData.orthogonal_hardyPlus_map_ν`).
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open scoped InnerProductSpace RealInnerProductSpace

/-! ## Circulant operators on pairs -/

section Circulant

variable {X A : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup A] [Module ℝ A]

/-- **The circulant operator** `½ [[T + T', −T + T'], [−T + T', T + T']]` on the circulant matrix
`[[g₁, g₂], [g₂, g₁]]`, written on its first row `(g₁, g₂)`. -/
def circApply (T T' : X →ₗ[ℝ] X) (g : X × X) : X × X :=
  ((1 / 2 : ℝ) • (T (g.1 - g.2) + T' (g.1 + g.2)),
    (1 / 2 : ℝ) • (-T (g.1 - g.2) + T' (g.1 + g.2)))

/-- The printed form of the circulant operator:
`(½((T + T') g₁ + (−T + T') g₂), ½((−T + T') g₁ + (T + T') g₂))`. -/
theorem circApply_eq (T T' : X →ₗ[ℝ] X) (g : X × X) :
    circApply T T' g = ((1 / 2 : ℝ) • ((T + T') g.1 + (-T + T') g.2),
      (1 / 2 : ℝ) • ((-T + T') g.1 + (T + T') g.2)) := by
  simp only [circApply, map_sub, map_add, LinearMap.add_apply, LinearMap.neg_apply]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

private theorem circApply_fst_sub_snd (T T' : X →ₗ[ℝ] X) (g : X × X) :
    (circApply T T' g).1 - (circApply T T' g).2 = T (g.1 - g.2) := by
  simp only [circApply, map_sub]
  module

private theorem circApply_fst_add_snd (T T' : X →ₗ[ℝ] X) (g : X × X) :
    (circApply T T' g).1 + (circApply T T' g).2 = T' (g.1 + g.2) := by
  simp only [circApply, map_add]
  module

/-- A pair is determined by `g₁ − g₂` and `g₁ + g₂`. -/
private theorem prod_ext_sub_add {g h : X × X} (h₁ : g.1 - g.2 = h.1 - h.2) (h₂ : g.1 + g.2 = h.1 + h.2) :
    g = h := by
  have e1 : g.1 = (1 / 2 : ℝ) • ((g.1 - g.2) + (g.1 + g.2)) := by module
  have e2 : g.2 = (1 / 2 : ℝ) • ((g.1 + g.2) - (g.1 - g.2)) := by module
  have f1 : h.1 = (1 / 2 : ℝ) • ((h.1 - h.2) + (h.1 + h.2)) := by module
  have f2 : h.2 = (1 / 2 : ℝ) • ((h.1 + h.2) - (h.1 - h.2)) := by module
  exact Prod.ext (by rw [e1, f1, h₁, h₂]) (by rw [e2, f2, h₁, h₂])

/-- **Circulant operators multiply as their diagonal forms**:
`circ(T, T') circ(S, S') = circ(TS, T'S')`. -/
theorem circApply_circApply (T T' S S' : X →ₗ[ℝ] X) (g : X × X) :
    circApply T T' (circApply S S' g) = circApply (T ∘ₗ S) (T' ∘ₗ S') g :=
  prod_ext_sub_add (by rw [circApply_fst_sub_snd, circApply_fst_sub_snd, circApply_fst_sub_snd,
    LinearMap.comp_apply]) (by rw [circApply_fst_add_snd, circApply_fst_add_snd,
      circApply_fst_add_snd, LinearMap.comp_apply])

/-- `circ(1, 1) = 1`. -/
theorem circApply_id (g : X × X) : circApply LinearMap.id LinearMap.id g = g :=
  prod_ext_sub_add (by rw [circApply_fst_sub_snd, LinearMap.id_apply])
    (by rw [circApply_fst_add_snd, LinearMap.id_apply])

/-- `circ(T, T)` acts diagonally: `(g₁, g₂) ↦ (T g₁, T g₂)`. -/
private theorem circApply_self (T : X →ₗ[ℝ] X) (g : X × X) : circApply T T g = (T g.1, T g.2) := by
  refine prod_ext_sub_add ?_ ?_
  · rw [circApply_fst_sub_snd, map_sub]
  · rw [circApply_fst_add_snd, map_add]

/-- `circ(−T, −T') = −circ(T, T')`. -/
theorem circApply_neg (T T' : X →ₗ[ℝ] X) (g : X × X) :
    circApply (-T) (-T') g = -circApply T T' g := by
  refine Prod.ext ?_ ?_ <;>
    simp only [circApply, LinearMap.neg_apply, Prod.fst_neg, Prod.snd_neg] <;> module

/-- **The circulant pairing** `⟨F, G⟩ = (p f₁ g₁ + p f₂ g₂, p f₁ g₂ + p f₂ g₁)`: the first row
of the circulant matrix of entrywise pairings. -/
def circPair (p : X →ₗ[ℝ] X →ₗ[ℝ] A) (F G : X × X) : A × A :=
  (p F.1 G.1 + p F.2 G.2, p F.1 G.2 + p F.2 G.1)

/-- The circulant pairing in the coordinates `u = g₁ − g₂`, `w = g₁ + g₂`. -/
private theorem circPair_eq (p : X →ₗ[ℝ] X →ₗ[ℝ] A) (F G : X × X) :
    circPair p F G =
      ((1 / 2 : ℝ) • (p (F.1 - F.2) (G.1 - G.2) + p (F.1 + F.2) (G.1 + G.2)),
        (1 / 2 : ℝ) • (p (F.1 + F.2) (G.1 + G.2) - p (F.1 - F.2) (G.1 - G.2))) := by
  simp only [circPair, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

/-- **Circulant operators move across the circulant pairing as their entries do**: if
`p (T f) g = p f (S g)` and `p (T' f) g = p f (S' g)`, then
`⟨circ(T, T') F, G⟩ = ⟨F, circ(S, S') G⟩`. -/
theorem circPair_circApply_left (p : X →ₗ[ℝ] X →ₗ[ℝ] A) {T T' S S' : X →ₗ[ℝ] X}
    (h : ∀ f g, p (T f) g = p f (S g)) (h' : ∀ f g, p (T' f) g = p f (S' g)) (F G : X × X) :
    circPair p (circApply T T' F) G = circPair p F (circApply S S' G) := by
  rw [circPair_eq, circPair_eq, circApply_fst_sub_snd, circApply_fst_add_snd,
    circApply_fst_sub_snd, circApply_fst_add_snd, h, h']

end Circulant

/-! ## Circulant operators on `L²`-pairs -/

section CirculantL2

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The two components of an `L²`-pair, as a pair. -/
abbrev pairOf (g : WithLp 2 (X × X)) : X × X := WithLp.ofLp g

/-- **The circulant operator** `½ [[T + T', −T + T'], [−T + T', T + T']]` on `WithLp 2 (X × X)`. -/
def circL (T T' : X →L[ℝ] X) : WithLp 2 (X × X) →L[ℝ] WithLp 2 (X × X) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap ∘L
    (((1 / 2 : ℝ) • (T ∘L (ContinuousLinearMap.fst ℝ X X - ContinuousLinearMap.snd ℝ X X) +
      T' ∘L (ContinuousLinearMap.fst ℝ X X + ContinuousLinearMap.snd ℝ X X))).prod
      ((1 / 2 : ℝ) • (-(T ∘L (ContinuousLinearMap.fst ℝ X X - ContinuousLinearMap.snd ℝ X X)) +
      T' ∘L (ContinuousLinearMap.fst ℝ X X + ContinuousLinearMap.snd ℝ X X)))) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap

theorem circL_apply (T T' : X →L[ℝ] X) (g : WithLp 2 (X × X)) :
    pairOf (circL T T' g) = circApply (T : X →ₗ[ℝ] X) (T' : X →ₗ[ℝ] X) (pairOf g) :=
  rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem circL_ext {F G : WithLp 2 (X × X)} (h : pairOf F = pairOf G) : F = G :=
  (WithLp.ofLp_injective 2) h

/-- `circ(T, T') circ(S, S') = circ(TS, T'S')` on `L²`-pairs. -/
theorem circL_comp (T T' S S' : X →L[ℝ] X) :
    circL T T' ∘L circL S S' = circL (T ∘L S) (T' ∘L S') :=
  ContinuousLinearMap.ext fun g => circL_ext (by
    rw [ContinuousLinearMap.comp_apply, circL_apply, circL_apply, circL_apply, circApply_circApply]
    rfl)

/-- The inner product of `WithLp 2 (X × X)` is the first entry of the circulant pairing. -/
private theorem inner_eq_circPair (F G : WithLp 2 (X × X)) :
    ⟪F, G⟫ = (circPair (innerₗ X) (pairOf F) (pairOf G)).1 := by
  rw [WithLp.prod_inner_apply]
  rfl

/-- **The adjoint of a circulant operator is the circulant of the adjoints**. -/
theorem adjoint_circL [CompleteSpace X] (T T' : X →L[ℝ] X) :
    ContinuousLinearMap.adjoint (circL T T') =
      circL (ContinuousLinearMap.adjoint T) (ContinuousLinearMap.adjoint T') := by
  have h : ∀ f g, innerₗ X ((ContinuousLinearMap.adjoint T : X →ₗ[ℝ] X) f) g =
      innerₗ X f ((T : X →ₗ[ℝ] X) g) := fun f g => by
    simp [ContinuousLinearMap.adjoint_inner_left]
  have h' : ∀ f g, innerₗ X ((ContinuousLinearMap.adjoint T' : X →ₗ[ℝ] X) f) g =
      innerₗ X f ((T' : X →ₗ[ℝ] X) g) := fun f g => by
    simp [ContinuousLinearMap.adjoint_inner_left]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun F G => ?_).symm
  rw [inner_eq_circPair, inner_eq_circPair, circL_apply, circL_apply,
    circPair_circApply_left (innerₗ X) h h']

theorem circL_self_apply (T : X →L[ℝ] X) (g : WithLp 2 (X × X)) :
    pairOf (circL T T g) = (T (pairOf g).1, T (pairOf g).2) := by
  rw [circL_apply, circApply_self]
  rfl

end CirculantL2

/-! ## Hilbert involutions: conjugation, circulants, the orthogonal decomposition -/

namespace HilbertInvolutionData

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **The orthogonal complement of `H₂⁺` is `ν H₂⁺`**. -/
private theorem orthogonal_hardyPlus_map_ν (D : HilbertInvolutionData X) :
    D.hardyPlusᗮ = D.hardyPlus.map (D.ν : X →ₗ[ℝ] X) :=
  D.map_ν_hardyPlus.symm

instance (D : HilbertInvolutionData X) : D.hardyPlus.HasOrthogonalProjection :=
  have : CompleteSpace D.hardyPlus := D.isClosed_hardyPlus.completeSpace_coe
  inferInstance

/-- **The orthogonal decomposition** `X = H₂⁺ ⊕⊥ ν H₂⁺`: complementary, and orthogonal. -/
theorem isCompl_hardyPlus_map_ν (D : HilbertInvolutionData X) :
    IsCompl D.hardyPlus (D.hardyPlus.map (D.ν : X →ₗ[ℝ] X)) := by
  rw [← orthogonal_hardyPlus_map_ν]
  exact Submodule.isCompl_orthogonal _

theorem isOrtho_hardyPlus_map_ν (D : HilbertInvolutionData X) :
    D.hardyPlus ⟂ D.hardyPlus.map (D.ν : X →ₗ[ℝ] X) := by
  rw [← orthogonal_hardyPlus_map_ν]
  exact Submodule.isOrtho_orthogonal_right _

/-- **Conjugation by a linear isometry equivalence**: `(U H U⁻¹, U ν U⁻¹)`. -/
def conj (D : HilbertInvolutionData X) (U : X ≃ₗᵢ[ℝ] X) : HilbertInvolutionData X where
  H := (U : X →L[ℝ] X) ∘L D.H ∘L (U.symm : X →L[ℝ] X)
  ν := (U : X →L[ℝ] X) ∘L D.ν ∘L (U.symm : X →L[ℝ] X)
  H_H f := by simp [D.H_H]
  ν_ν f := by simp [D.ν_ν]
  adjoint_ν := by
    have hU : ContinuousLinearMap.adjoint (U.symm : X →L[ℝ] X) = (U : X →L[ℝ] X) := by
      rw [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, D.adjoint_ν, hU,
      LinearIsometryEquiv.adjoint_eq_symm]
    refine ContinuousLinearMap.ext fun f => ?_
    simp
  adjoint_H := by
    have hU : ContinuousLinearMap.adjoint (U.symm : X →L[ℝ] X) = (U : X →L[ℝ] X) := by
      rw [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, D.adjoint_H, hU,
      LinearIsometryEquiv.adjoint_eq_symm]
    refine ContinuousLinearMap.ext fun f => ?_
    simp

theorem conj_H_apply (D : HilbertInvolutionData X) (U : X ≃ₗᵢ[ℝ] X) (f : X) :
    (D.conj U).H f = U (D.H (U.symm f)) := rfl

theorem conj_ν_apply (D : HilbertInvolutionData X) (U : X ≃ₗᵢ[ℝ] X) (f : X) :
    (D.conj U).ν f = U (D.ν (U.symm f)) := rfl

/-- The Hardy space of the conjugate is the image `U H₂⁺`. -/
theorem conj_hardyPlus (D : HilbertInvolutionData X) (U : X ≃ₗᵢ[ℝ] X) :
    (D.conj U).hardyPlus = D.hardyPlus.map (U.toLinearEquiv : X →ₗ[ℝ] X) := by
  ext f
  rw [mem_hardyPlus_iff, conj_H_apply, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨U.symm f, ?_, by simp⟩
    rw [mem_hardyPlus_iff]
    have := congrArg U.symm h
    simpa using this
  · rintro ⟨g, hg, rfl⟩
    rw [mem_hardyPlus_iff] at hg
    simp [hg]

/-- **The circulant of two Hilbert involutions** on `WithLp 2 (X × X)`:
`𝐇 = ½[[H + H', −H + H'], [−H + H', H + H']]`, `𝐕 = ½[[ν + ν', −ν + ν'], [−ν + ν', ν + ν']]`. -/
def circ (D D' : HilbertInvolutionData X) : HilbertInvolutionData (WithLp 2 (X × X)) where
  H := circL D.H D'.H
  ν := circL D.ν D'.ν
  H_H f := by
    rw [← ContinuousLinearMap.comp_apply, circL_comp, D.H_comp_H, D'.H_comp_H]
    refine circL_ext ?_
    rw [circL_apply]
    exact circApply_id _
  ν_ν f := by
    refine circL_ext ?_
    have h1 : (D.ν : X →ₗ[ℝ] X) ∘ₗ (D.ν : X →ₗ[ℝ] X) = -LinearMap.id :=
      LinearMap.ext fun g => by simp [D.ν_ν]
    have h2 : (D'.ν : X →ₗ[ℝ] X) ∘ₗ (D'.ν : X →ₗ[ℝ] X) = -LinearMap.id :=
      LinearMap.ext fun g => by simp [D'.ν_ν]
    rw [circL_apply, circL_apply, circApply_circApply, h1, h2, circApply_neg, circApply_id]
    rfl
  adjoint_ν := by
    rw [adjoint_circL, D.adjoint_ν, D'.adjoint_ν]
    refine ContinuousLinearMap.ext fun f => circL_ext ?_
    rw [circL_apply]
    change _ = -pairOf (circL D.ν D'.ν f)
    rw [circL_apply, ← circApply_neg]
    rfl
  adjoint_H := by
    rw [adjoint_circL, D.adjoint_H, D'.adjoint_H, circL_comp, circL_comp]

theorem circ_H (D D' : HilbertInvolutionData X) : (D.circ D').H = circL D.H D'.H := rfl

theorem circ_ν (D D' : HilbertInvolutionData X) : (D.circ D').ν = circL D.ν D'.ν := rfl

/-- **The Hardy space of the circulant**: `𝐇 G = G` iff `H(g₁ − g₂) = g₁ − g₂` and
`H'(g₁ + g₂) = g₁ + g₂`. -/
theorem mem_circ_hardyPlus_iff (D D' : HilbertInvolutionData X) {G : WithLp 2 (X × X)} :
    G ∈ (D.circ D').hardyPlus ↔ D.H ((pairOf G).1 - (pairOf G).2) = (pairOf G).1 - (pairOf G).2 ∧
      D'.H ((pairOf G).1 + (pairOf G).2) = (pairOf G).1 + (pairOf G).2 := by
  rw [mem_hardyPlus_iff, circ_H]
  constructor
  · intro h
    have h' := congrArg pairOf h
    rw [circL_apply] at h'
    have e1 := circApply_fst_sub_snd (D.H : X →ₗ[ℝ] X) (D'.H : X →ₗ[ℝ] X) (pairOf G)
    have e2 := circApply_fst_add_snd (D.H : X →ₗ[ℝ] X) (D'.H : X →ₗ[ℝ] X) (pairOf G)
    rw [h'] at e1 e2
    exact ⟨e1.symm, e2.symm⟩
  · rintro ⟨h1, h2⟩
    refine circL_ext ?_
    rw [circL_apply]
    exact prod_ext_sub_add (by rw [circApply_fst_sub_snd]; exact h1)
      (by rw [circApply_fst_add_snd]; exact h2)

/-- **The complexification** `circ(D, D)` acts diagonally: `𝐇 (a, b) = (H a, H b)`. -/
private theorem circ_self_H (D : HilbertInvolutionData X) (g : WithLp 2 (X × X)) :
    pairOf ((D.circ D).H g) = (D.H (pairOf g).1, D.H (pairOf g).2) :=
  circL_self_apply D.H g

private theorem circ_self_ν (D : HilbertInvolutionData X) (g : WithLp 2 (X × X)) :
    pairOf ((D.circ D).ν g) = (D.ν (pairOf g).1, D.ν (pairOf g).2) :=
  circL_self_apply D.ν g

theorem mem_circ_self_hardyPlus_iff (D : HilbertInvolutionData X) {G : WithLp 2 (X × X)} :
    G ∈ (D.circ D).hardyPlus ↔ (pairOf G).1 ∈ D.hardyPlus ∧ (pairOf G).2 ∈ D.hardyPlus := by
  rw [mem_hardyPlus_iff, mem_hardyPlus_iff, mem_hardyPlus_iff]
  constructor
  · intro h
    have h' := congrArg pairOf h
    rw [circ_self_H] at h'
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · rintro ⟨h1, h2⟩
    refine circL_ext ?_
    rw [circ_self_H, h1, h2]

end HilbertInvolutionData

end ClassicalAnalysis
