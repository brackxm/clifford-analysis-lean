/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Hilbert-like operators and the reflection in a closed subspace

[BDKDE05b, §4]: the operator theory behind "Hilbert-like" operators on the boundary of a domain.

* `hilbertLike_sq_and_fixed` — **[BDKDE05b, Proposition 4.3]**: if `B` is a bounded linear
  operator and `(1 + B)/2` is a (skew) projection with range `M`, then `B² = 1`, and `B h = h`
  exactly for `h ∈ M`; `hilbertLike_half_add_mem` — the construction after it, `½f + ½B f ∈ M`.
* `starProjection_orthogonal_eq_neg_conj` — **`P^⊥ = −N P N`**: for a linear isometry `N` with
  `N² = −1` mapping the closed subspace `M` onto `Mᗮ`, the orthogonal projection onto `Mᗮ` is
  `f ↦ −N P[N f]`, `P` the one onto `M`.
* `reflectionOperator` and its properties — **the `K`-transform** `K f = P f + N P[N f]` of
  [BDKDE05b, Example 4.6], `K = 2P − 1`: `K² = 1`, `K* = K`, `K` unitary, `K h = h` exactly on
  `M`, `K g = −g` exactly on `Mᗮ`, `P = ½ + ½K` and `P^⊥ = ½ − ½K`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace ClassicalAnalysis

/-! ## Proposition 4.3: a Hilbert-like operator is an involution fixing `M` -/

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **[BDKDE05b, Proposition 4.3]**: for a bounded linear `B` such that `(1 + B)/2` is a (skew)
projection onto `M` (idempotent, with range `M`), `B² = 1` and `B h = h ↔ h ∈ M`. -/
theorem hilbertLike_sq_and_fixed {B : E →L[ℝ] E} {M : Submodule ℝ E}
    (hidem : IsIdempotentElem ((1 / 2 : ℝ) • (1 + B)))
    (hrange : LinearMap.range (((1 / 2 : ℝ) • (1 + B) : E →L[ℝ] E) : E →ₗ[ℝ] E) = M) :
    B * B = 1 ∧ ∀ h : E, B h = h ↔ h ∈ M := by
  set p : E →L[ℝ] E := (1 / 2 : ℝ) • (1 + B) with hp
  have hB : B = (2 : ℝ) • p - 1 := by
    rw [hp, smul_smul]; norm_num
  have hpp : p * p = p := hidem
  refine ⟨?_, fun h => ?_⟩
  · rw [hB, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hpp]
    simp only [mul_one, one_mul]
    module
  · have hfix : B h = h ↔ p h = h := by
      have e0 : B h = (2 : ℝ) • p h - h := by rw [hB]; rfl
      rw [e0]
      constructor
      · intro e
        have : (2 : ℝ) • p h = (2 : ℝ) • h := by rw [sub_eq_iff_eq_add.1 e]; module
        exact smul_right_injective E (two_ne_zero) this
      · intro e; rw [e]; module
    rw [hfix, ← hrange]
    constructor
    · intro e; exact ⟨h, e⟩
    · rintro ⟨g, rfl⟩
      change (p * p) g = p g
      rw [hpp]

/-- **[BDKDE05b, §4], p. 7**: for a Hilbert-like `B`, `h = ½f + ½B f` lies in `M` and `B h = h`. -/
theorem hilbertLike_half_add_mem {B : E →L[ℝ] E} {M : Submodule ℝ E}
    (hidem : IsIdempotentElem ((1 / 2 : ℝ) • (1 + B)))
    (hrange : LinearMap.range (((1 / 2 : ℝ) • (1 + B) : E →L[ℝ] E) : E →ₗ[ℝ] E) = M) (f : E) :
    (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f ∈ M ∧
      B ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f) = (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f := by
  have hmem : (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f ∈ M := by
    rw [← hrange]
    exact ⟨f, by simp [smul_add]⟩
  exact ⟨hmem, ((hilbertLike_sq_and_fixed hidem hrange).2 _).2 hmem⟩

end Algebraic

/-! ## The reflection `K = 2P − 1` in a closed subspace -/

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`P^⊥ = −N P N`**: if the linear isometry `N` squares to `−1` and maps `M` onto `Mᗮ`, the
orthogonal projection onto `Mᗮ` is `f ↦ −N P[N f]`. -/
theorem starProjection_orthogonal_eq_neg_conj {M : Submodule ℝ E} [M.HasOrthogonalProjection]
    {N : E ≃ₗᵢ[ℝ] E} (hN : ∀ f, N (N f) = -f)
    (hmap : M.map (N.toLinearEquiv : E →ₗ[ℝ] E) = Mᗮ) (f : E) :
    Mᗮ.starProjection f = -N (M.starProjection (N f)) := by
  have hsymm : ∀ g, N.symm g = -N g := fun g => by
    apply N.injective
    rw [N.apply_symm_apply, map_neg, hN, neg_neg]
  have := Submodule.starProjection_map_apply N M f
  simp only [hmap] at this
  rw [this, hsymm, map_neg, map_neg]

/-- **The decomposition** `f = P f − N P[N f]` [BDKDE05b, (4.4)]. -/
theorem eq_starProjection_sub_conj {M : Submodule ℝ E} [M.HasOrthogonalProjection]
    {N : E ≃ₗᵢ[ℝ] E} (hN : ∀ f, N (N f) = -f)
    (hmap : M.map (N.toLinearEquiv : E →ₗ[ℝ] E) = Mᗮ) (f : E) :
    f = M.starProjection f - N (M.starProjection (N f)) := by
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := M) f
  rw [starProjection_orthogonal_eq_neg_conj hN hmap] at h
  rw [← sub_eq_add_neg] at h
  exact h.symm

/-- **The `K`-transform** `K f = P f + N P[N f]` [BDKDE05b, (4.5)], the reflection `2P − 1` in `M`
when `N` maps `M` onto `Mᗮ`. -/
def reflectionOperator (M : Submodule ℝ E) [M.HasOrthogonalProjection] (N : E ≃ₗᵢ[ℝ] E) :
    E →L[ℝ] E :=
  M.starProjection + (N : E →L[ℝ] E) ∘L M.starProjection ∘L (N : E →L[ℝ] E)

theorem reflectionOperator_apply (M : Submodule ℝ E) [M.HasOrthogonalProjection]
    (N : E ≃ₗᵢ[ℝ] E) (f : E) :
    reflectionOperator M N f = M.starProjection f + N (M.starProjection (N f)) :=
  rfl

variable {M : Submodule ℝ E} [M.HasOrthogonalProjection] {N : E ≃ₗᵢ[ℝ] E}

/-- `K = 2P − 1`. -/
theorem reflectionOperator_eq (hN : ∀ f, N (N f) = -f)
    (hmap : M.map (N.toLinearEquiv : E →ₗ[ℝ] E) = Mᗮ) (f : E) :
    reflectionOperator M N f = (2 : ℝ) • M.starProjection f - f := by
  have h := eq_starProjection_sub_conj hN hmap f
  rw [reflectionOperator_apply]
  linear_combination (norm := module) h

/-- **`K` is mathlib's reflection in `M`**, `Submodule.reflection`. -/
theorem reflectionOperator_eq_reflection (hN : ∀ f, N (N f) = -f)
    (hmap : M.map (N.toLinearEquiv : E →ₗ[ℝ] E) = Mᗮ) (f : E) :
    reflectionOperator M N f = M.reflection f := by
  rw [reflectionOperator_eq hN hmap, Submodule.reflection_apply, two_smul, two_smul]

/-- **The properties of `K`** [BDKDE05b, Example 4.6], p. 8: `K² = 1`, `K* = K`, `‖K f‖ = ‖f‖`,
`K h = h ↔ h ∈ M`, `K g = −g ↔ g ∈ Mᗮ`, `P = ½ + ½K` and `P^⊥ = ½ − ½K`. -/
theorem reflectionOperator_properties [CompleteSpace E] (hN : ∀ f, N (N f) = -f)
    (hmap : M.map (N.toLinearEquiv : E →ₗ[ℝ] E) = Mᗮ) :
    (∀ f, reflectionOperator M N (reflectionOperator M N f) = f) ∧
      IsSelfAdjoint (reflectionOperator M N) ∧
      (∀ f, ‖reflectionOperator M N f‖ = ‖f‖) ∧
      (∀ h, reflectionOperator M N h = h ↔ h ∈ M) ∧
      (∀ g, reflectionOperator M N g = -g ↔ g ∈ Mᗮ) ∧
      (∀ f, M.starProjection f = (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • reflectionOperator M N f) ∧
      (∀ f, Mᗮ.starProjection f = (1 / 2 : ℝ) • f - (1 / 2 : ℝ) • reflectionOperator M N f) := by
  have hK := reflectionOperator_eq hN hmap
  have hKop : reflectionOperator M N = (2 : ℝ) • M.starProjection - ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun f => by rw [hK]; rfl
  have hR := reflectionOperator_eq_reflection hN hmap
  have hinv : ∀ f, reflectionOperator M N (reflectionOperator M N f) = f := fun f => by
    rw [hR, hR, Submodule.reflection_reflection]
  have hsa : IsSelfAdjoint (reflectionOperator M N) := by
    rw [hKop]
    have h1 : IsSelfAdjoint (ContinuousLinearMap.id ℝ E) := IsSelfAdjoint.one (E →L[ℝ] E)
    exact ((IsSelfAdjoint.all (2 : ℝ)).smul (isSelfAdjoint_starProjection M)).sub h1
  have hP : ∀ f, M.starProjection f = (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • reflectionOperator M N f :=
    fun f => by rw [hK]; module
  refine ⟨hinv, hsa, fun f => ?_, fun h => ?_, fun g => ?_, hP, fun f => ?_⟩
  · rw [hR]; exact M.reflection.norm_map f
  · rw [hR]; exact Submodule.reflection_eq_self_iff h
  · rw [hR, ← Submodule.reflection_eq_self_iff, Submodule.reflection_orthogonal_apply,
      neg_eq_iff_eq_neg]
  · rw [Submodule.starProjection_orthogonal]
    change f - M.starProjection f = _
    rw [hP]
    module

end Reflection

end ClassicalAnalysis
