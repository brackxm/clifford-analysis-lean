/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The operator algebra of a Hilbert involution with a skew unit normal

The abstract operator algebra of F. Brackx–H. De Schepper, *The Hilbert transform on a smooth
closed hypersurface*, §§5–8.  On a real Hilbert space `X` two bounded operators are given
(`HilbertInvolutionData`): the Hilbert transform `H` with `H² = 1`, and the multiplication `ν`
by the unit normal with `ν² = −1`, `ν* = −ν` and `H* = νHν`.

The Hardy spaces are the eigenspaces `H₂⁺ = ker (H − 1)` (`hardyPlus`) and `H₂⁻ = ker (H + 1)`
(`hardyMinus`); the Cauchy transforms are `C⁺ = ½(1 + H)` and `C⁻ = ½(−1 + H)`, their adjoints
`D⁻ = ½(1 + H*)` and `D⁺ = ½(−1 + H*)`, the Kerzman–Stein operator `A = ½(H − H*)` and
`B = ½(H + H*)`.  `P`, `P⊥` (`Q`, `Q⊥`) are the orthogonal projections onto `H₂⁺` and its
orthogonal complement (onto `H₂⁻` and its complement).

* §5: the skew direct sum `X = H₂⁺ ⊕ H₂⁻` (`isCompl_hardyPlus_hardyMinus`) with the idempotents
  `C⁺`, `−C⁻`; `ν` is an isometry.
* §6: `(H₂⁺)ᗮ = ker (H* + 1)` (`mem_hardyPlus_orthogonal_iff`) and `ν H₂⁺ = (H₂⁺)ᗮ`
  (`map_ν_hardyPlus`).
* §7: Proposition 7.1, the projection `P` against `ν`, the operators `D^±`, and the
  Kerzman–Stein formula `P(1 + A) = C⁺` (`P_one_add_ks`).
* §8: the same for `H₂⁻` and `Q`.

A linear isometry commuting with `H` commutes with `P`, `P⊥`, `Q`, `Q⊥`
(`P_map_of_comm` and its companions).
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open scoped InnerProductSpace RealInnerProductSpace

/-- A linear isometry equivalence that maps a closed subspace `K` onto itself commutes with the
orthogonal projection onto `K`. -/
theorem starProjection_comm_of_mapsTo {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (K : Submodule ℝ X) [K.HasOrthogonalProjection] (R : X ≃ₗᵢ[ℝ] X)
    (h₁ : ∀ x ∈ K, R x ∈ K) (h₂ : ∀ x ∈ K, R.symm x ∈ K) (x : X) :
    K.starProjection (R x) = R (K.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z := R (Kᗮ.starProjection x))
    (h₁ _ (K.starProjection_apply_mem x)) ?_ ?_
  · intro g hg
    rw [real_inner_comm, LinearIsometryEquiv.inner_map_eq_flip, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (h₂ g hg) (Kᗮ.starProjection_apply_mem x)
  · rw [← map_add, Submodule.starProjection_add_starProjection_orthogonal]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

variable (X) in
/-- The data of §5 of Brackx–De Schepper: a bounded involution `H` (the Hilbert transform) and a
skew-adjoint bounded operator `ν` with `ν² = −1` (multiplication by the unit normal), linked by
`H* = νHν`. -/
structure HilbertInvolutionData where
  /-- The Hilbert transform. -/
  H : X →L[ℝ] X
  /-- Multiplication by the unit normal. -/
  ν : X →L[ℝ] X
  /-- `H² = 1`. -/
  H_H : ∀ f, H (H f) = f
  /-- `ν² = −1`. -/
  ν_ν : ∀ f, ν (ν f) = -f
  /-- `ν* = −ν`. -/
  adjoint_ν : ContinuousLinearMap.adjoint ν = -ν
  /-- `H* = νHν`. -/
  adjoint_H : ContinuousLinearMap.adjoint H = ν ∘L H ∘L ν

namespace HilbertInvolutionData

variable (D : HilbertInvolutionData X)

attribute [simp] H_H ν_ν

/-- The adjoint `H*` of the Hilbert transform. -/
def Hstar : X →L[ℝ] X := ContinuousLinearMap.adjoint D.H

/-- `adjoint H f = H* f` (unfolding `Hstar`). -/
theorem adjoint_H_apply (f : X) : ContinuousLinearMap.adjoint D.H f = D.Hstar f := rfl

/-- `H* f = ν(H(ν f))`. -/
theorem Hstar_apply (f : X) : D.Hstar f = D.ν (D.H (D.ν f)) := by
  simp [Hstar, D.adjoint_H]

/-- The Hardy space `H₂⁺ = ker (H − 1)`. -/
def hardyPlus : Submodule ℝ X := LinearMap.ker ((D.H - 1 : X →L[ℝ] X) : X →ₗ[ℝ] X)

/-- The Hardy space `H₂⁻ = ker (H + 1)`. -/
def hardyMinus : Submodule ℝ X := LinearMap.ker ((D.H + 1 : X →L[ℝ] X) : X →ₗ[ℝ] X)

/-- The Cauchy transform `C⁺ = ½(1 + H)`. -/
def cauchyPlus : X →L[ℝ] X := (1 / 2 : ℝ) • (1 + D.H)

/-- The Cauchy transform `C⁻ = ½(−1 + H)`. -/
def cauchyMinus : X →L[ℝ] X := (1 / 2 : ℝ) • (-1 + D.H)

/-- The operator `D⁻ = ½(1 + H*)`, the adjoint of `C⁺`. -/
def dMinus : X →L[ℝ] X := (1 / 2 : ℝ) • (1 + D.Hstar)

/-- The operator `D⁺ = ½(−1 + H*)`, the adjoint of `C⁻`. -/
def dPlus : X →L[ℝ] X := (1 / 2 : ℝ) • (-1 + D.Hstar)

/-- The Kerzman–Stein operator `A = ½(H − H*)`. -/
def ks : X →L[ℝ] X := (1 / 2 : ℝ) • (D.H - D.Hstar)

/-- The operator `B = ½(H + H*)`. -/
def B : X →L[ℝ] X := (1 / 2 : ℝ) • (D.H + D.Hstar)

/-- `C⁺ f = ½(f + H f)`. -/
theorem cauchyPlus_apply (f : X) : D.cauchyPlus f = (1 / 2 : ℝ) • (f + D.H f) := rfl

/-- `C⁻ f = ½(−f + H f)`. -/
theorem cauchyMinus_apply (f : X) : D.cauchyMinus f = (1 / 2 : ℝ) • (-f + D.H f) := rfl

/-- `D⁻ f = ½(f + H* f)`. -/
theorem dMinus_apply (f : X) : D.dMinus f = (1 / 2 : ℝ) • (f + D.Hstar f) := rfl

/-- `D⁺ f = ½(−f + H* f)`. -/
theorem dPlus_apply (f : X) : D.dPlus f = (1 / 2 : ℝ) • (-f + D.Hstar f) := rfl

/-- `A f = ½(H f − H* f)`. -/
theorem ks_apply (f : X) : D.ks f = (1 / 2 : ℝ) • (D.H f - D.Hstar f) := rfl

/-- `B f = ½(H f + H* f)`. -/
theorem B_apply (f : X) : D.B f = (1 / 2 : ℝ) • (D.H f + D.Hstar f) := rfl

/-- `g ∈ H₂⁺ ↔ H g = g`. -/
theorem mem_hardyPlus_iff {g : X} : g ∈ D.hardyPlus ↔ D.H g = g := by
  simp [hardyPlus, sub_eq_zero]

/-- `g ∈ H₂⁻ ↔ H g = −g`. -/
theorem mem_hardyMinus_iff {g : X} : g ∈ D.hardyMinus ↔ D.H g = -g := by
  simp [hardyMinus, add_eq_zero_iff_eq_neg]

/-- `H₂⁺` is closed. -/
theorem isClosed_hardyPlus : IsClosed (D.hardyPlus : Set X) :=
  ContinuousLinearMap.isClosed_ker (D.H - 1)

/-- `H₂⁻` is closed. -/
theorem isClosed_hardyMinus : IsClosed (D.hardyMinus : Set X) :=
  ContinuousLinearMap.isClosed_ker (D.H + 1)

/-- `H₂⁺` is complete, so it has an orthogonal projection. -/
instance : CompleteSpace D.hardyPlus := D.isClosed_hardyPlus.completeSpace_coe

/-- `H₂⁻` is complete, so it has an orthogonal projection. -/
instance : CompleteSpace D.hardyMinus := D.isClosed_hardyMinus.completeSpace_coe

/-- The orthogonal projection `P` onto `H₂⁺`. -/
def P : X →L[ℝ] X := D.hardyPlus.starProjection

/-- The orthogonal projection `P⊥` onto `(H₂⁺)ᗮ`. -/
def Pperp : X →L[ℝ] X := D.hardyPlusᗮ.starProjection

/-- The orthogonal projection `Q` onto `H₂⁻`. -/
def Q : X →L[ℝ] X := D.hardyMinus.starProjection

/-- The orthogonal projection `Q⊥` onto `(H₂⁻)ᗮ`. -/
def Qperp : X →L[ℝ] X := D.hardyMinusᗮ.starProjection

/-! ## §5. The Hardy spaces and the Cauchy transforms -/

/-- `f = C⁺f − C⁻f`. -/
theorem cauchyPlus_sub_cauchyMinus (f : X) : D.cauchyPlus f - D.cauchyMinus f = f := by
  simp only [cauchyPlus_apply, cauchyMinus_apply]; module

/-- `Hf = C⁺f + C⁻f`. -/
theorem cauchyPlus_add_cauchyMinus (f : X) : D.cauchyPlus f + D.cauchyMinus f = D.H f := by
  simp only [cauchyPlus_apply, cauchyMinus_apply]; module

/-- `H ∘ H = id`, so `H⁻¹ = H`. -/
theorem H_comp_H : D.H ∘L D.H = 1 := by ext f; simp

/-- `H` is surjective. -/
theorem H_surjective : Function.Surjective D.H := fun f => ⟨D.H f, D.H_H f⟩

/-- `H* (H* f) = f`. -/
@[simp] theorem Hstar_Hstar (f : X) : D.Hstar (D.Hstar f) = f := by simp [Hstar_apply]

/-- `H* ∘ H* = id`. -/
theorem Hstar_comp_Hstar : D.Hstar ∘L D.Hstar = 1 := by ext f; simp

/-- `(C⁺)² = C⁺`. -/
theorem cauchyPlus_cauchyPlus (f : X) : D.cauchyPlus (D.cauchyPlus f) = D.cauchyPlus f := by
  simp only [cauchyPlus_apply, map_add, map_smul, H_H]; module

/-- `(−C⁻)² = −C⁻`. -/
theorem cauchyMinus_cauchyMinus (f : X) :
    -D.cauchyMinus (-D.cauchyMinus f) = -D.cauchyMinus f := by
  simp only [cauchyMinus_apply, map_add, map_neg, map_smul, H_H]; module

/-- `C⁺(−C⁻) = 0`. -/
theorem cauchyPlus_cauchyMinus (f : X) : D.cauchyPlus (-D.cauchyMinus f) = 0 := by
  simp only [cauchyPlus_apply, cauchyMinus_apply, map_add, map_neg, map_smul, H_H]; module

/-- `(−C⁻)C⁺ = 0`. -/
theorem cauchyMinus_cauchyPlus (f : X) : -D.cauchyMinus (D.cauchyPlus f) = 0 := by
  simp only [cauchyPlus_apply, cauchyMinus_apply, map_add, map_smul, H_H]; module

/-- `C⁺ g = g ↔ H g = g`. -/
theorem cauchyPlus_eq_self_iff {g : X} : D.cauchyPlus g = g ↔ D.H g = g := by
  rw [cauchyPlus_apply]
  constructor <;> intro h
  · linear_combination (norm := module) (2 : ℝ) • h
  · rw [h]; module

/-- `C⁻ g = 0 ↔ H g = g`. -/
theorem cauchyMinus_eq_zero_iff {g : X} : D.cauchyMinus g = 0 ↔ D.H g = g := by
  rw [cauchyMinus_apply]
  constructor <;> intro h
  · linear_combination (norm := module) (2 : ℝ) • h
  · rw [h]; module

/-- `C⁻ g = −g ↔ H g = −g`. -/
theorem cauchyMinus_eq_neg_iff {g : X} : D.cauchyMinus g = -g ↔ D.H g = -g := by
  rw [cauchyMinus_apply]
  constructor <;> intro h
  · linear_combination (norm := module) (2 : ℝ) • h
  · rw [h]; module

/-- `C⁺ g = 0 ↔ H g = −g`. -/
theorem cauchyPlus_eq_zero_iff {g : X} : D.cauchyPlus g = 0 ↔ D.H g = -g := by
  rw [cauchyPlus_apply]
  constructor <;> intro h
  · linear_combination (norm := module) (2 : ℝ) • h
  · rw [h]; module

/-- `g ∈ H₂⁺ ↔ C⁺ g = g`. -/
theorem mem_hardyPlus_iff_cauchyPlus {g : X} : g ∈ D.hardyPlus ↔ D.cauchyPlus g = g := by
  rw [mem_hardyPlus_iff, cauchyPlus_eq_self_iff]

/-- `g ∈ H₂⁺ ↔ C⁻ g = 0`. -/
theorem mem_hardyPlus_iff_cauchyMinus {g : X} : g ∈ D.hardyPlus ↔ D.cauchyMinus g = 0 := by
  rw [mem_hardyPlus_iff, cauchyMinus_eq_zero_iff]

/-- `g ∈ H₂⁻ ↔ C⁻ g = −g`. -/
theorem mem_hardyMinus_iff_cauchyMinus {g : X} : g ∈ D.hardyMinus ↔ D.cauchyMinus g = -g := by
  rw [mem_hardyMinus_iff, cauchyMinus_eq_neg_iff]

/-- `g ∈ H₂⁻ ↔ C⁺ g = 0`. -/
theorem mem_hardyMinus_iff_cauchyPlus {g : X} : g ∈ D.hardyMinus ↔ D.cauchyPlus g = 0 := by
  rw [mem_hardyMinus_iff, cauchyPlus_eq_zero_iff]

/-- `C⁺ f ∈ H₂⁺`. -/
theorem cauchyPlus_mem_hardyPlus (f : X) : D.cauchyPlus f ∈ D.hardyPlus := by
  rw [mem_hardyPlus_iff_cauchyPlus, cauchyPlus_cauchyPlus]

/-- `C⁻ f ∈ H₂⁻`. -/
theorem cauchyMinus_mem_hardyMinus (f : X) : D.cauchyMinus f ∈ D.hardyMinus := by
  rw [mem_hardyMinus_iff_cauchyPlus, ← neg_eq_zero, ← map_neg, cauchyPlus_cauchyMinus]

/-- `range C⁺ = H₂⁺`. -/
theorem range_cauchyPlus : LinearMap.range (D.cauchyPlus : X →ₗ[ℝ] X) = D.hardyPlus := by
  ext g
  refine ⟨?_, fun h => ⟨g, D.mem_hardyPlus_iff_cauchyPlus.1 h⟩⟩
  rintro ⟨f, rfl⟩
  exact D.cauchyPlus_mem_hardyPlus f

/-- `ker C⁻ = H₂⁺`. -/
theorem ker_cauchyMinus : LinearMap.ker (D.cauchyMinus : X →ₗ[ℝ] X) = D.hardyPlus := by
  ext g; rw [LinearMap.mem_ker, mem_hardyPlus_iff_cauchyMinus]; rfl

/-- `range C⁻ = H₂⁻`. -/
theorem range_cauchyMinus : LinearMap.range (D.cauchyMinus : X →ₗ[ℝ] X) = D.hardyMinus := by
  ext g
  refine ⟨?_, fun h => ⟨-g, ?_⟩⟩
  · rintro ⟨f, rfl⟩
    exact D.cauchyMinus_mem_hardyMinus f
  · change D.cauchyMinus (-g) = g
    rw [map_neg, D.mem_hardyMinus_iff_cauchyMinus.1 h, neg_neg]

/-- `ker C⁺ = H₂⁻`. -/
theorem ker_cauchyPlus : LinearMap.ker (D.cauchyPlus : X →ₗ[ℝ] X) = D.hardyMinus := by
  ext g; rw [LinearMap.mem_ker, mem_hardyMinus_iff_cauchyPlus]; rfl

/-- The skew splitting `f = C⁺f + (−C⁻)f`. -/
theorem cauchyPlus_add_neg_cauchyMinus (f : X) : D.cauchyPlus f + -D.cauchyMinus f = f := by
  rw [← sub_eq_add_neg, cauchyPlus_sub_cauchyMinus]

/-- `X = H₂⁺ ⊕ H₂⁻` (direct, not orthogonal). -/
theorem isCompl_hardyPlus_hardyMinus : IsCompl D.hardyPlus D.hardyMinus := by
  refine ⟨Submodule.disjoint_def.2 fun g h₁ h₂ => ?_, codisjoint_iff.2 ?_⟩
  · rw [mem_hardyPlus_iff] at h₁
    rw [mem_hardyMinus_iff, h₁] at h₂
    linear_combination (norm := module) (1 / 2 : ℝ) • h₂
  · refine Submodule.eq_top_iff'.2 fun f => Submodule.mem_sup.2
      ⟨_, D.cauchyPlus_mem_hardyPlus f, _, D.hardyMinus.neg_mem (D.cauchyMinus_mem_hardyMinus f),
        D.cauchyPlus_add_neg_cauchyMinus f⟩

/-- `⟪ν f, g⟫ = −⟪f, ν g⟫`. -/
theorem inner_ν_left (f g : X) : ⟪D.ν f, g⟫ = -⟪f, D.ν g⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, D.adjoint_ν]
  simp [inner_neg_right]

/-- `⟪ν f, ν g⟫ = ⟪f, g⟫`. -/
@[simp] theorem inner_ν_ν (f g : X) : ⟪D.ν f, D.ν g⟫ = ⟪f, g⟫ := by
  rw [inner_ν_left]; simp

/-- `‖ν f‖ = ‖f‖`. -/
@[simp] theorem norm_ν (f : X) : ‖D.ν f‖ = ‖f‖ := by
  rw [norm_eq_sqrt_real_inner, inner_ν_ν, ← norm_eq_sqrt_real_inner]

/-- `ν` is injective. -/
theorem ν_injective : Function.Injective D.ν := fun f g h => by
  simpa using congrArg (fun x => -D.ν x) h

/-! ## §6. The orthogonal complement of `H₂⁺` -/

/-- Proposition 6.4: `h ∈ (H₂⁺)ᗮ ↔ H* h = −h`. -/
theorem mem_hardyPlus_orthogonal_iff {h : X} : h ∈ D.hardyPlusᗮ ↔ D.Hstar h = -h := by
  constructor
  · intro hh
    rw [← sub_eq_zero, sub_neg_eq_add]
    refine ext_inner_right ℝ fun f => ?_
    have := Submodule.inner_left_of_mem_orthogonal (D.cauchyPlus_mem_hardyPlus f) hh
    rw [cauchyPlus_apply, inner_smul_right, inner_add_right,
      ← ContinuousLinearMap.adjoint_inner_left] at this
    rw [inner_zero_left, inner_add_left, ← adjoint_H_apply]
    linarith
  · intro hh g hg
    rw [mem_hardyPlus_iff] at hg
    have : ⟪g, h⟫ = -⟪g, h⟫ := by
      conv_lhs => rw [← hg, ← ContinuousLinearMap.adjoint_inner_right, adjoint_H_apply, hh]
      rw [inner_neg_right]
    linarith

/-- Proposition 6.5: `g ∈ H₂⁺ ↔ ν g ∈ (H₂⁺)ᗮ`. -/
theorem mem_hardyPlus_iff_ν_mem_orthogonal {g : X} :
    g ∈ D.hardyPlus ↔ D.ν g ∈ D.hardyPlusᗮ := by
  rw [mem_hardyPlus_orthogonal_iff, Hstar_apply, mem_hardyPlus_iff, ν_ν, map_neg, map_neg,
    neg_inj]
  exact D.ν_injective.eq_iff.symm

/-- Proposition 6.5: `h ∈ (H₂⁺)ᗮ ↔ ν h ∈ H₂⁺`. -/
theorem mem_hardyPlus_orthogonal_iff_ν_mem {h : X} :
    h ∈ D.hardyPlusᗮ ↔ D.ν h ∈ D.hardyPlus := by
  rw [mem_hardyPlus_orthogonal_iff, Hstar_apply, mem_hardyPlus_iff]
  constructor <;> intro e
  · simpa using congrArg D.ν e
  · rw [e, ν_ν]

/-- Corollary 6.6: `ν H₂⁺ = (H₂⁺)ᗮ`. -/
theorem map_ν_hardyPlus : D.hardyPlus.map (D.ν : X →ₗ[ℝ] X) = D.hardyPlusᗮ := by
  ext h
  refine ⟨?_, fun hh => ⟨-D.ν h, D.hardyPlus.neg_mem
    (D.mem_hardyPlus_orthogonal_iff_ν_mem.1 hh), by simp⟩⟩
  rintro ⟨g, hg, rfl⟩
  exact D.mem_hardyPlus_iff_ν_mem_orthogonal.1 hg

/-- Corollary 6.6: `ν (H₂⁺)ᗮ = H₂⁺`. -/
theorem map_ν_hardyPlus_orthogonal :
    D.hardyPlusᗮ.map (D.ν : X →ₗ[ℝ] X) = D.hardyPlus := by
  ext g
  refine ⟨?_, fun hg => ⟨-D.ν g, D.hardyPlusᗮ.neg_mem
    (D.mem_hardyPlus_iff_ν_mem_orthogonal.1 hg), by simp⟩⟩
  rintro ⟨h, hh, rfl⟩
  exact D.mem_hardyPlus_orthogonal_iff_ν_mem.1 hh

/-- `P f ∈ H₂⁺`. -/
theorem P_mem (f : X) : D.P f ∈ D.hardyPlus := D.hardyPlus.starProjection_apply_mem f

/-- `P⊥ f ∈ (H₂⁺)ᗮ`. -/
theorem Pperp_mem (f : X) : D.Pperp f ∈ D.hardyPlusᗮ := D.hardyPlusᗮ.starProjection_apply_mem f

/-- `P (P f) = P f`. -/
theorem P_P (f : X) : D.P (D.P f) = D.P f :=
  Submodule.starProjection_eq_self_iff.2 (D.P_mem f)

/-- `P⊥ (P⊥ f) = P⊥ f`. -/
theorem Pperp_Pperp (f : X) : D.Pperp (D.Pperp f) = D.Pperp f :=
  Submodule.starProjection_eq_self_iff.2 (D.Pperp_mem f)

/-- `P f + P⊥ f = f`. -/
theorem P_add_Pperp (f : X) : D.P f + D.Pperp f = f :=
  D.hardyPlus.starProjection_add_starProjection_orthogonal f

/-- `H (P f) = P f`. -/
theorem H_P (f : X) : D.H (D.P f) = D.P f := D.mem_hardyPlus_iff.1 (D.P_mem f)

/-- `C⁺ (P f) = P f`. -/
theorem cauchyPlus_P (f : X) : D.cauchyPlus (D.P f) = D.P f :=
  D.mem_hardyPlus_iff_cauchyPlus.1 (D.P_mem f)

/-- `C⁻ (P f) = 0`. -/
theorem cauchyMinus_P (f : X) : D.cauchyMinus (D.P f) = 0 :=
  D.mem_hardyPlus_iff_cauchyMinus.1 (D.P_mem f)

/-- `P ∘ C⁺ = C⁺`. -/
theorem P_cauchyPlus (f : X) : D.P (D.cauchyPlus f) = D.cauchyPlus f :=
  Submodule.starProjection_eq_self_iff.2 (D.cauchyPlus_mem_hardyPlus f)

/-- `P⊥ f = f − P f`. -/
theorem Pperp_apply (f : X) : D.Pperp f = f - D.P f :=
  Submodule.starProjection_orthogonal_val f

/-! ## §7. Proposition 7.1, the projection `P` and the operators `D^±` -/

/-- Proposition 7.1: `H ν` is self-adjoint. -/
theorem isSelfAdjoint_H_ν : IsSelfAdjoint (D.H ∘L D.ν) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp, D.adjoint_ν,
    D.adjoint_H]
  ext f; simp

/-- Proposition 7.1: `ν H` is self-adjoint. -/
theorem isSelfAdjoint_ν_H : IsSelfAdjoint (D.ν ∘L D.H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp, D.adjoint_ν,
    D.adjoint_H]
  ext f; simp

/-- Proposition 7.1: `ν H*` is self-adjoint. -/
theorem isSelfAdjoint_ν_Hstar : IsSelfAdjoint (D.ν ∘L D.Hstar) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp, D.adjoint_ν,
    Hstar, ContinuousLinearMap.adjoint_adjoint, D.adjoint_H]
  ext f; simp

/-- Proposition 7.1: `H* ν` is self-adjoint. -/
theorem isSelfAdjoint_Hstar_ν : IsSelfAdjoint (D.Hstar ∘L D.ν) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp, D.adjoint_ν,
    Hstar, ContinuousLinearMap.adjoint_adjoint, D.adjoint_H]
  ext f; simp

/-- Proposition 7.1 (i): `(νH)² = H* H`. -/
theorem ν_H_sq (f : X) : D.ν (D.H (D.ν (D.H f))) = D.Hstar (D.H f) := by
  simp [Hstar_apply]

/-- Proposition 7.1 (i): `(H*ν)² = H* H`. -/
theorem Hstar_ν_sq (f : X) : D.Hstar (D.ν (D.Hstar (D.ν f))) = D.Hstar (D.H f) := by
  simp [Hstar_apply]

/-- Proposition 7.1 (ii): `(νH*)² = H H*`. -/
theorem ν_Hstar_sq (f : X) : D.ν (D.Hstar (D.ν (D.Hstar f))) = D.H (D.Hstar f) := by
  simp [Hstar_apply]

/-- Proposition 7.1 (ii): `(Hν)² = H H*`. -/
theorem H_ν_sq (f : X) : D.H (D.ν (D.H (D.ν f))) = D.H (D.Hstar f) := by
  simp [Hstar_apply]

/-- Proposition 7.1 (iii): `(νH)(Hν) = −1`. -/
theorem ν_H_H_ν (f : X) : D.ν (D.H (D.H (D.ν f))) = -f := by simp

/-- Proposition 7.1 (iii): `(Hν)(νH) = −1`. -/
theorem H_ν_ν_H (f : X) : D.H (D.ν (D.ν (D.H f))) = -f := by simp

/-- Proposition 7.1 (iv): `(νH*)(H*ν) = −1`. -/
theorem ν_Hstar_Hstar_ν (f : X) : D.ν (D.Hstar (D.Hstar (D.ν f))) = -f := by simp

/-- Proposition 7.1 (iv): `(H*ν)(νH*) = −1`. -/
theorem Hstar_ν_ν_Hstar (f : X) : D.Hstar (D.ν (D.ν (D.Hstar f))) = -f := by simp

/-- Proposition 7.1 (v): `⟪Hνf, Hνg⟫ = ⟪H*f, H*g⟫`. -/
theorem inner_H_ν (f g : X) : ⟪D.H (D.ν f), D.H (D.ν g)⟫ = ⟪D.Hstar f, D.Hstar g⟫ := by
  simp [Hstar_apply]

/-- Proposition 7.1 (v): `⟪H*f, H*g⟫ = ⟪νH*f, νH*g⟫`. -/
theorem inner_Hstar_eq_inner_ν_Hstar (f g : X) :
    ⟪D.Hstar f, D.Hstar g⟫ = ⟪D.ν (D.Hstar f), D.ν (D.Hstar g)⟫ := by simp

/-- Proposition 7.1 (vi): `⟪H*νf, H*νg⟫ = ⟪Hf, Hg⟫`. -/
theorem inner_Hstar_ν (f g : X) : ⟪D.Hstar (D.ν f), D.Hstar (D.ν g)⟫ = ⟪D.H f, D.H g⟫ := by
  simp [Hstar_apply]

/-- Proposition 7.1 (vi): `⟪Hf, Hg⟫ = ⟪νHf, νHg⟫`. -/
theorem inner_H_eq_inner_ν_H (f g : X) :
    ⟪D.H f, D.H g⟫ = ⟪D.ν (D.H f), D.ν (D.H g)⟫ := by simp

/-- For `g ∈ H₂⁺` (the paper's `g = 1`): `ν g ∈ (H₂⁺)ᗮ`. -/
theorem ν_mem_hardyPlus_orthogonal {g : X} (hg : g ∈ D.hardyPlus) :
    D.ν g ∈ D.hardyPlusᗮ := D.mem_hardyPlus_iff_ν_mem_orthogonal.1 hg

/-- For `g ∈ H₂⁺`: `H*(ν g) = −ν g`. -/
theorem Hstar_ν_of_mem {g : X} (hg : g ∈ D.hardyPlus) : D.Hstar (D.ν g) = -D.ν g :=
  D.mem_hardyPlus_orthogonal_iff.1 (D.ν_mem_hardyPlus_orthogonal hg)

/-- `⟪νg, H(νg)⟫ = ⟪H*(νg), νg⟫`. -/
theorem inner_ν_H_ν (g : X) : ⟪D.ν g, D.H (D.ν g)⟫ = ⟪D.Hstar (D.ν g), D.ν g⟫ := by
  rw [← adjoint_H_apply, ContinuousLinearMap.adjoint_inner_left]

/-- For `g ∈ H₂⁺`: `⟪H*(νg), νg⟫ = −⟪νg, νg⟫`. -/
theorem inner_Hstar_ν_of_mem {g : X} (hg : g ∈ D.hardyPlus) :
    ⟪D.Hstar (D.ν g), D.ν g⟫ = -⟪D.ν g, D.ν g⟫ := by
  rw [D.Hstar_ν_of_mem hg, inner_neg_left]

/-- `‖H(ν g)‖ = ‖H* g‖`. -/
theorem norm_H_ν (g : X) : ‖D.H (D.ν g)‖ = ‖D.Hstar g‖ := by
  rw [Hstar_apply, norm_ν]

/-- `P(ν f) = ν(P⊥ f)`. -/
theorem P_ν (f : X) : D.P (D.ν f) = D.ν (D.Pperp f) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z := D.ν (D.P f))
    (D.mem_hardyPlus_orthogonal_iff_ν_mem.1 (D.Pperp_mem f))
    (D.mem_hardyPlus_iff_ν_mem_orthogonal.1 (D.P_mem f)) ?_
  rw [← map_add, add_comm, P_add_Pperp]

/-- `P⊥(ν f) = ν(P f)`. -/
theorem Pperp_ν (f : X) : D.Pperp (D.ν f) = D.ν (D.P f) := by
  rw [Pperp_apply, P_ν, ← map_sub, Pperp_apply, sub_sub_cancel]

/-- `P f = −ν P⊥(ν f)`. -/
theorem P_eq_neg_ν_Pperp_ν (f : X) : D.P f = -D.ν (D.Pperp (D.ν f)) := by
  simp [Pperp_ν]

/-- `P⊥ f = −ν P(ν f)`. -/
theorem Pperp_eq_neg_ν_P_ν (f : X) : D.Pperp f = -D.ν (D.P (D.ν f)) := by
  simp [P_ν]

/-- `f = P f − ν P(ν f)`. -/
theorem P_sub_ν_P_ν (f : X) : D.P f - D.ν (D.P (D.ν f)) = f := by
  rw [sub_eq_add_neg, ← Pperp_eq_neg_ν_P_ν, P_add_Pperp]

/-- `f = −ν P⊥(ν f) + P⊥ f`. -/
theorem neg_ν_Pperp_ν_add_Pperp (f : X) : -D.ν (D.Pperp (D.ν f)) + D.Pperp f = f := by
  rw [← P_eq_neg_ν_Pperp_ν, P_add_Pperp]

/-- `ν f = P(ν f) + ν P f`. -/
theorem P_ν_add_ν_P (f : X) : D.P (D.ν f) + D.ν (D.P f) = D.ν f := by
  rw [P_ν, ← map_add, add_comm, P_add_Pperp]

/-- `ν f = ν P⊥ f + P⊥(ν f)`. -/
theorem ν_Pperp_add_Pperp_ν (f : X) : D.ν (D.Pperp f) + D.Pperp (D.ν f) = D.ν f := by
  rw [Pperp_ν, ← map_add, add_comm, P_add_Pperp]

/-- `H f = P f + H(P⊥ f)`. -/
theorem H_eq_P_add_H_Pperp (f : X) : D.H f = D.P f + D.H (D.Pperp f) := by
  conv_lhs => rw [← D.P_add_Pperp f]
  rw [map_add, H_P]

/-- `½(1 − H) f = ½(1 − H)(P⊥ f)`. -/
theorem half_one_sub_H_Pperp (f : X) :
    ((1 / 2 : ℝ) • (1 - D.H)) f = ((1 / 2 : ℝ) • (1 - D.H)) (D.Pperp f) := by
  have h1 := D.P_add_Pperp f
  have h2 := D.H_eq_P_add_H_Pperp f
  simp only [smul_apply, sub_apply, one_apply_eq_self]
  linear_combination (norm := module) (-(1 / 2 : ℝ)) • h1 + (-(1 / 2 : ℝ)) • h2

/-- `(D⁻)² = D⁻`. -/
theorem dMinus_dMinus (f : X) : D.dMinus (D.dMinus f) = D.dMinus f := by
  simp only [dMinus_apply, map_add, map_smul, Hstar_Hstar]; module

/-- `(−D⁺)² = −D⁺`. -/
theorem dPlus_dPlus (f : X) : -D.dPlus (-D.dPlus f) = -D.dPlus f := by
  simp only [dPlus_apply, map_add, map_neg, map_smul, Hstar_Hstar]; module

/-- `D⁺ D⁻ = 0`. -/
theorem dPlus_dMinus (f : X) : D.dPlus (D.dMinus f) = 0 := by
  simp only [dPlus_apply, dMinus_apply, map_add, map_smul, Hstar_Hstar]; module

/-- `D⁻ D⁺ = 0`. -/
theorem dMinus_dPlus (f : X) : D.dMinus (D.dPlus f) = 0 := by
  simp only [dPlus_apply, dMinus_apply, map_add, map_neg, map_smul, Hstar_Hstar]; module

/-- `D⁻ h = 0 ↔ H* h = −h`. -/
theorem dMinus_eq_zero_iff {h : X} : D.dMinus h = 0 ↔ D.Hstar h = -h := by
  rw [dMinus_apply]
  constructor <;> intro e
  · linear_combination (norm := module) (2 : ℝ) • e
  · rw [e]; module

/-- `D⁺ h = −h ↔ H* h = −h`. -/
theorem dPlus_eq_neg_iff {h : X} : D.dPlus h = -h ↔ D.Hstar h = -h := by
  rw [dPlus_apply]
  constructor <;> intro e
  · linear_combination (norm := module) (2 : ℝ) • e
  · rw [e]; module

/-- `D⁺ h = 0 ↔ H* h = h`. -/
theorem dPlus_eq_zero_iff {h : X} : D.dPlus h = 0 ↔ D.Hstar h = h := by
  rw [dPlus_apply]
  constructor <;> intro e
  · linear_combination (norm := module) (2 : ℝ) • e
  · rw [e]; module

/-- `D⁻ h = h ↔ H* h = h`. -/
theorem dMinus_eq_self_iff {h : X} : D.dMinus h = h ↔ D.Hstar h = h := by
  rw [dMinus_apply]
  constructor <;> intro e
  · linear_combination (norm := module) (2 : ℝ) • e
  · rw [e]; module

/-- `h ∈ (H₂⁺)ᗮ ↔ D⁻ h = 0`. -/
theorem mem_hardyPlus_orthogonal_iff_dMinus {h : X} :
    h ∈ D.hardyPlusᗮ ↔ D.dMinus h = 0 := by
  rw [mem_hardyPlus_orthogonal_iff, dMinus_eq_zero_iff]

/-- `h ∈ (H₂⁺)ᗮ ↔ D⁺ h = −h`. -/
theorem mem_hardyPlus_orthogonal_iff_dPlus {h : X} :
    h ∈ D.hardyPlusᗮ ↔ D.dPlus h = -h := by
  rw [mem_hardyPlus_orthogonal_iff, dPlus_eq_neg_iff]

/-- `adjoint C⁺ = D⁻`. -/
theorem adjoint_cauchyPlus : ContinuousLinearMap.adjoint D.cauchyPlus = D.dMinus := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [dMinus_apply, cauchyPlus_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, ← adjoint_H_apply, ContinuousLinearMap.adjoint_inner_left]

/-- `adjoint C⁻ = D⁺`. -/
theorem adjoint_cauchyMinus : ContinuousLinearMap.adjoint D.cauchyMinus = D.dPlus := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [dPlus_apply, cauchyMinus_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, ← adjoint_H_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- `D⁺ f ∈ (H₂⁺)ᗮ`. -/
theorem dPlus_mem_hardyPlus_orthogonal (f : X) : D.dPlus f ∈ D.hardyPlusᗮ := by
  rw [mem_hardyPlus_orthogonal_iff_dPlus]
  simpa using D.dPlus_dPlus f


/-- `D⁻ f = ½(1 + H*) f = ½(1 + H*)(P f)`. -/
theorem dMinus_P (f : X) : D.dMinus f = D.dMinus (D.P f) := by
  conv_lhs => rw [← D.P_add_Pperp f]
  rw [map_add, D.mem_hardyPlus_orthogonal_iff_dMinus.1 (D.Pperp_mem f), add_zero]

/-- Proposition 8.1 (ii): `h ∈ (H₂⁻)ᗮ ↔ H* h = h`. -/
theorem mem_hardyMinus_orthogonal_iff {h : X} : h ∈ D.hardyMinusᗮ ↔ D.Hstar h = h := by
  constructor
  · intro hh
    rw [← sub_eq_zero]
    refine ext_inner_right ℝ fun f => ?_
    have := Submodule.inner_left_of_mem_orthogonal (D.cauchyMinus_mem_hardyMinus f) hh
    rw [cauchyMinus_apply, inner_smul_right, inner_add_right, inner_neg_right,
      ← ContinuousLinearMap.adjoint_inner_left] at this
    rw [inner_zero_left, inner_sub_left, ← adjoint_H_apply]
    linarith
  · intro hh g hg
    rw [mem_hardyMinus_iff] at hg
    have : ⟪g, h⟫ = -⟪g, h⟫ := by
      conv_lhs => rw [← neg_neg g, ← hg, inner_neg_left,
        ← ContinuousLinearMap.adjoint_inner_right, adjoint_H_apply, hh]
    linarith

/-- Proposition 8.1 (ii): `h ∈ (H₂⁻)ᗮ ↔ D⁺ h = 0`. -/
theorem mem_hardyMinus_orthogonal_iff_dPlus {h : X} :
    h ∈ D.hardyMinusᗮ ↔ D.dPlus h = 0 := by
  rw [mem_hardyMinus_orthogonal_iff, dPlus_eq_zero_iff]

/-- Proposition 8.1 (ii): `h ∈ (H₂⁻)ᗮ ↔ D⁻ h = h`. -/
theorem mem_hardyMinus_orthogonal_iff_dMinus {h : X} :
    h ∈ D.hardyMinusᗮ ↔ D.dMinus h = h := by
  rw [mem_hardyMinus_orthogonal_iff, dMinus_eq_self_iff]

/-- `D⁻ f ∈ (H₂⁻)ᗮ`. -/
theorem dMinus_mem_hardyMinus_orthogonal (f : X) : D.dMinus f ∈ D.hardyMinusᗮ := by
  rw [mem_hardyMinus_orthogonal_iff_dMinus, dMinus_dMinus]

/-- `⟪C⁺ f, D⁺ f⟫ = 0`. -/
theorem inner_cauchyPlus_dPlus (f : X) : ⟪D.cauchyPlus f, D.dPlus f⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (D.cauchyPlus_mem_hardyPlus f)
    (D.dPlus_mem_hardyPlus_orthogonal f)

/-- `⟪C⁻ f, D⁻ f⟫ = 0`. -/
theorem inner_cauchyMinus_dMinus (f : X) : ⟪D.cauchyMinus f, D.dMinus f⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (D.cauchyMinus_mem_hardyMinus f)
    (D.dMinus_mem_hardyMinus_orthogonal f)

/-- `1 = D⁻ − D⁺`. -/
theorem dMinus_sub_dPlus (f : X) : D.dMinus f - D.dPlus f = f := by
  simp only [dMinus_apply, dPlus_apply]; module

/-- `H* = D⁺ + D⁻`. -/
theorem dPlus_add_dMinus (f : X) : D.dPlus f + D.dMinus f = D.Hstar f := by
  simp only [dMinus_apply, dPlus_apply]; module

/-- `A = C⁺ − D⁻`. -/
theorem ks_eq_cauchyPlus_sub_dMinus (f : X) : D.ks f = D.cauchyPlus f - D.dMinus f := by
  simp only [ks_apply, cauchyPlus_apply, dMinus_apply]; module

/-- `A = C⁻ − D⁺`. -/
theorem ks_eq_cauchyMinus_sub_dPlus (f : X) : D.ks f = D.cauchyMinus f - D.dPlus f := by
  simp only [ks_apply, cauchyMinus_apply, dPlus_apply]; module

/-- `A = C⁺ − (C⁺)*`. -/
theorem ks_eq_cauchyPlus_sub_adjoint :
    D.ks = D.cauchyPlus - ContinuousLinearMap.adjoint D.cauchyPlus := by
  ext f; rw [adjoint_cauchyPlus, sub_apply, ks_eq_cauchyPlus_sub_dMinus]

/-- `A = C⁻ − (C⁻)*`. -/
theorem ks_eq_cauchyMinus_sub_adjoint :
    D.ks = D.cauchyMinus - ContinuousLinearMap.adjoint D.cauchyMinus := by
  ext f; rw [adjoint_cauchyMinus, sub_apply, ks_eq_cauchyMinus_sub_dPlus]

/-- `B = C⁺ + D⁺`. -/
theorem B_eq_cauchyPlus_add_dPlus (f : X) : D.B f = D.cauchyPlus f + D.dPlus f := by
  simp only [B_apply, cauchyPlus_apply, dPlus_apply]; module

/-- `B = C⁻ + D⁻`. -/
theorem B_eq_cauchyMinus_add_dMinus (f : X) : D.B f = D.cauchyMinus f + D.dMinus f := by
  simp only [B_apply, cauchyMinus_apply, dMinus_apply]; module

/-- `B` is self-adjoint. -/
theorem isSelfAdjoint_B : IsSelfAdjoint D.B := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [B_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, ← adjoint_H_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

/-- `1 + A = C⁺ − D⁺`. -/
theorem one_add_ks_apply (f : X) : (1 + D.ks) f = D.cauchyPlus f - D.dPlus f := by
  simp only [add_apply, one_apply_eq_self, ks_apply, cauchyPlus_apply, dPlus_apply]; module

/-- `−1 + A = C⁻ − D⁻`. -/
theorem neg_one_add_ks_apply (f : X) : (-1 + D.ks) f = D.cauchyMinus f - D.dMinus f := by
  simp only [add_apply, neg_apply, one_apply_eq_self, ks_apply, cauchyMinus_apply,
    dMinus_apply]; module

/-- `1 + B = C⁺ + D⁻`. -/
theorem one_add_B_apply (f : X) : (1 + D.B) f = D.cauchyPlus f + D.dMinus f := by
  simp only [add_apply, one_apply_eq_self, B_apply, cauchyPlus_apply, dMinus_apply]; module

/-- `−1 + B = C⁻ + D⁺`. -/
theorem neg_one_add_B_apply (f : X) : (-1 + D.B) f = D.cauchyMinus f + D.dPlus f := by
  simp only [add_apply, neg_apply, one_apply_eq_self, B_apply, cauchyMinus_apply,
    dPlus_apply]; module

/-- `P D⁺ = 0`. -/
theorem P_dPlus (f : X) : D.P (D.dPlus f) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 (D.dPlus_mem_hardyPlus_orthogonal f)

/-- `P⊥ D⁺ = D⁺`. -/
theorem Pperp_dPlus (f : X) : D.Pperp (D.dPlus f) = D.dPlus f :=
  Submodule.starProjection_eq_self_iff.2 (D.dPlus_mem_hardyPlus_orthogonal f)

/-- `P⊥ C⁺ = 0`. -/
theorem Pperp_cauchyPlus (f : X) : D.Pperp (D.cauchyPlus f) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2
    (D.hardyPlus.le_orthogonal_orthogonal (D.cauchyPlus_mem_hardyPlus f))

/-- The Kerzman–Stein formula `P(1 + A) = C⁺`. -/
theorem P_one_add_ks (f : X) : D.P ((1 + D.ks) f) = D.cauchyPlus f := by
  rw [one_add_ks_apply, map_sub, P_cauchyPlus, P_dPlus, sub_zero]

/-- `P B = C⁺`. -/
theorem P_B (f : X) : D.P (D.B f) = D.cauchyPlus f := by
  rw [B_eq_cauchyPlus_add_dPlus, map_add, P_cauchyPlus, P_dPlus, add_zero]

/-- `P⊥(1 + A) = −D⁺`. -/
theorem Pperp_one_add_ks (f : X) : D.Pperp ((1 + D.ks) f) = -D.dPlus f := by
  rw [one_add_ks_apply, map_sub, Pperp_cauchyPlus, Pperp_dPlus, zero_sub]

/-- `P⊥ B = D⁺`, so `P⊥(1 + A) = −P⊥ B`. -/
theorem Pperp_B (f : X) : D.Pperp (D.B f) = D.dPlus f := by
  rw [B_eq_cauchyPlus_add_dPlus, map_add, Pperp_cauchyPlus, Pperp_dPlus, zero_add]

/-- For `g ∈ H₂⁺`: `A g = C⁻ g − D⁺ g = −D⁺ g`. -/
theorem ks_of_mem_hardyPlus {g : X} (hg : g ∈ D.hardyPlus) : D.ks g = -D.dPlus g := by
  rw [ks_eq_cauchyMinus_sub_dPlus, D.mem_hardyPlus_iff_cauchyMinus.1 hg, zero_sub]

/-- For `g ∈ H₂⁺`: `B g = C⁻ g + D⁻ g = D⁻ g`. -/
theorem B_of_mem_hardyPlus {g : X} (hg : g ∈ D.hardyPlus) : D.B g = D.dMinus g := by
  rw [B_eq_cauchyMinus_add_dMinus, D.mem_hardyPlus_iff_cauchyMinus.1 hg, zero_add]

/-- For `h ∈ (H₂⁺)ᗮ`: `A h = C⁺ h − D⁻ h = C⁺ h`. -/
theorem ks_of_mem_hardyPlus_orthogonal {h : X} (hh : h ∈ D.hardyPlusᗮ) :
    D.ks h = D.cauchyPlus h := by
  rw [ks_eq_cauchyPlus_sub_dMinus, D.mem_hardyPlus_orthogonal_iff_dMinus.1 hh, sub_zero]

/-- For `h ∈ (H₂⁺)ᗮ`: `B h = C⁻ h + D⁻ h = C⁻ h`. -/
theorem B_of_mem_hardyPlus_orthogonal {h : X} (hh : h ∈ D.hardyPlusᗮ) :
    D.B h = D.cauchyMinus h := by
  rw [B_eq_cauchyMinus_add_dMinus, D.mem_hardyPlus_orthogonal_iff_dMinus.1 hh, add_zero]

/-- `A P = −D⁺ P`. -/
theorem ks_P (f : X) : D.ks (D.P f) = -D.dPlus (D.P f) := D.ks_of_mem_hardyPlus (D.P_mem f)

/-- `B P = D⁻ P`. -/
theorem B_P (f : X) : D.B (D.P f) = D.dMinus (D.P f) := D.B_of_mem_hardyPlus (D.P_mem f)

/-- `A P⊥ = C⁺ P⊥`. -/
theorem ks_Pperp (f : X) : D.ks (D.Pperp f) = D.cauchyPlus (D.Pperp f) :=
  D.ks_of_mem_hardyPlus_orthogonal (D.Pperp_mem f)

/-- `C⁺ P⊥ = (1 + B) P⊥`. -/
theorem cauchyPlus_Pperp (f : X) : D.cauchyPlus (D.Pperp f) = (1 + D.B) (D.Pperp f) := by
  rw [one_add_B_apply, D.mem_hardyPlus_orthogonal_iff_dMinus.1 (D.Pperp_mem f), add_zero]

/-- `B P⊥ = C⁻ P⊥`. -/
theorem B_Pperp (f : X) : D.B (D.Pperp f) = D.cauchyMinus (D.Pperp f) :=
  D.B_of_mem_hardyPlus_orthogonal (D.Pperp_mem f)

/-- `C⁻ P⊥ = (−1 + A) P⊥`. -/
theorem cauchyMinus_Pperp (f : X) :
    D.cauchyMinus (D.Pperp f) = (-1 + D.ks) (D.Pperp f) := by
  rw [neg_one_add_ks_apply, D.mem_hardyPlus_orthogonal_iff_dMinus.1 (D.Pperp_mem f), sub_zero]

/-- For `g ∈ H₂⁺`: `A g ∈ (H₂⁺)ᗮ`. -/
theorem ks_mem_hardyPlus_orthogonal {g : X} (hg : g ∈ D.hardyPlus) :
    D.ks g ∈ D.hardyPlusᗮ := by
  rw [D.ks_of_mem_hardyPlus hg]
  exact neg_mem (D.dPlus_mem_hardyPlus_orthogonal g)

/-- For `g ∈ H₂⁺`: `B g ∈ (H₂⁻)ᗮ`. -/
theorem B_mem_hardyMinus_orthogonal {g : X} (hg : g ∈ D.hardyPlus) :
    D.B g ∈ D.hardyMinusᗮ := by
  rw [D.B_of_mem_hardyPlus hg]
  exact D.dMinus_mem_hardyMinus_orthogonal g

/-- For `h ∈ (H₂⁺)ᗮ`: `A h = (1 + B) h`. -/
theorem ks_eq_one_add_B_of_mem_orthogonal {h : X} (hh : h ∈ D.hardyPlusᗮ) :
    D.ks h = (1 + D.B) h := by
  rw [D.ks_of_mem_hardyPlus_orthogonal hh, one_add_B_apply,
    D.mem_hardyPlus_orthogonal_iff_dMinus.1 hh, add_zero]

/-- For `h ∈ (H₂⁺)ᗮ`: `A h ∈ H₂⁺`. -/
theorem ks_mem_hardyPlus {h : X} (hh : h ∈ D.hardyPlusᗮ) : D.ks h ∈ D.hardyPlus := by
  rw [D.ks_of_mem_hardyPlus_orthogonal hh]
  exact D.cauchyPlus_mem_hardyPlus h

/-- For `h ∈ (H₂⁺)ᗮ`: `B h = (−1 + A) h`. -/
theorem B_eq_neg_one_add_ks_of_mem_orthogonal {h : X} (hh : h ∈ D.hardyPlusᗮ) :
    D.B h = (-1 + D.ks) h := by
  rw [D.B_of_mem_hardyPlus_orthogonal hh, neg_one_add_ks_apply,
    D.mem_hardyPlus_orthogonal_iff_dMinus.1 hh, sub_zero]

/-- For `h ∈ (H₂⁺)ᗮ`: `B h ∈ H₂⁻`. -/
theorem B_mem_hardyMinus {h : X} (hh : h ∈ D.hardyPlusᗮ) : D.B h ∈ D.hardyMinus := by
  rw [D.B_of_mem_hardyPlus_orthogonal hh]
  exact D.cauchyMinus_mem_hardyMinus h


/-! ## §8. The orthogonal complement of `H₂⁻` -/

/-- Proposition 8.1 (i): `g ∈ H₂⁻ ↔ H g = −g` (with `C⁺ g = 0`, `C⁻ g = −g` in
`mem_hardyMinus_iff_cauchyPlus`, `mem_hardyMinus_iff_cauchyMinus`). -/
theorem mem_hardyMinus_iff_H_cauchyPlus_cauchyMinus {g : X} :
    (g ∈ D.hardyMinus ↔ D.H g = -g) ∧ (g ∈ D.hardyMinus ↔ D.cauchyPlus g = 0) ∧
      (g ∈ D.hardyMinus ↔ D.cauchyMinus g = -g) :=
  ⟨D.mem_hardyMinus_iff, D.mem_hardyMinus_iff_cauchyPlus, D.mem_hardyMinus_iff_cauchyMinus⟩

/-- Proposition 8.2: `g ∈ H₂⁻ ↔ ν g ∈ (H₂⁻)ᗮ`. -/
theorem mem_hardyMinus_iff_ν_mem_orthogonal {g : X} :
    g ∈ D.hardyMinus ↔ D.ν g ∈ D.hardyMinusᗮ := by
  rw [mem_hardyMinus_orthogonal_iff, Hstar_apply, mem_hardyMinus_iff, ν_ν, map_neg, map_neg,
    neg_eq_iff_eq_neg, ← map_neg]
  exact D.ν_injective.eq_iff.symm

/-- Proposition 8.2: `h ∈ (H₂⁻)ᗮ ↔ ν h ∈ H₂⁻`. -/
theorem mem_hardyMinus_orthogonal_iff_ν_mem {h : X} :
    h ∈ D.hardyMinusᗮ ↔ D.ν h ∈ D.hardyMinus := by
  rw [mem_hardyMinus_orthogonal_iff, Hstar_apply, mem_hardyMinus_iff]
  constructor <;> intro e
  · have := congrArg D.ν e
    rw [ν_ν] at this
    linear_combination (norm := module) (-1 : ℝ) • this
  · rw [e, map_neg, ν_ν, neg_neg]

/-- Corollary 8.3: `ν H₂⁻ = (H₂⁻)ᗮ`. -/
theorem map_ν_hardyMinus : D.hardyMinus.map (D.ν : X →ₗ[ℝ] X) = D.hardyMinusᗮ := by
  ext h
  refine ⟨?_, fun hh => ⟨-D.ν h, D.hardyMinus.neg_mem
    (D.mem_hardyMinus_orthogonal_iff_ν_mem.1 hh), by simp⟩⟩
  rintro ⟨g, hg, rfl⟩
  exact D.mem_hardyMinus_iff_ν_mem_orthogonal.1 hg

/-- Corollary 8.3: `ν (H₂⁻)ᗮ = H₂⁻`. -/
theorem map_ν_hardyMinus_orthogonal :
    D.hardyMinusᗮ.map (D.ν : X →ₗ[ℝ] X) = D.hardyMinus := by
  ext g
  refine ⟨?_, fun hg => ⟨-D.ν g, D.hardyMinusᗮ.neg_mem
    (D.mem_hardyMinus_iff_ν_mem_orthogonal.1 hg), by simp⟩⟩
  rintro ⟨h, hh, rfl⟩
  exact D.mem_hardyMinus_orthogonal_iff_ν_mem.1 hh

/-- `Q f ∈ H₂⁻`. -/
theorem Q_mem (f : X) : D.Q f ∈ D.hardyMinus := D.hardyMinus.starProjection_apply_mem f

/-- `Q⊥ f ∈ (H₂⁻)ᗮ`. -/
theorem Qperp_mem (f : X) : D.Qperp f ∈ D.hardyMinusᗮ :=
  D.hardyMinusᗮ.starProjection_apply_mem f

/-- `Q (Q f) = Q f`. -/
theorem Q_Q (f : X) : D.Q (D.Q f) = D.Q f :=
  Submodule.starProjection_eq_self_iff.2 (D.Q_mem f)

/-- `Q⊥ (Q⊥ f) = Q⊥ f`. -/
theorem Qperp_Qperp (f : X) : D.Qperp (D.Qperp f) = D.Qperp f :=
  Submodule.starProjection_eq_self_iff.2 (D.Qperp_mem f)

/-- `Q f + Q⊥ f = f`. -/
theorem Q_add_Qperp (f : X) : D.Q f + D.Qperp f = f :=
  D.hardyMinus.starProjection_add_starProjection_orthogonal f

/-- `Q⊥ f = f − Q f`. -/
theorem Qperp_apply (f : X) : D.Qperp f = f - D.Q f :=
  Submodule.starProjection_orthogonal_val f

/-- `Q C⁻ = C⁻`. -/
theorem Q_cauchyMinus (f : X) : D.Q (D.cauchyMinus f) = D.cauchyMinus f :=
  Submodule.starProjection_eq_self_iff.2 (D.cauchyMinus_mem_hardyMinus f)

/-- `Q D⁻ = 0`. -/
theorem Q_dMinus (f : X) : D.Q (D.dMinus f) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 (D.dMinus_mem_hardyMinus_orthogonal f)

/-- `Q⊥ D⁻ = D⁻`. -/
theorem Qperp_dMinus (f : X) : D.Qperp (D.dMinus f) = D.dMinus f :=
  Submodule.starProjection_eq_self_iff.2 (D.dMinus_mem_hardyMinus_orthogonal f)

/-- `Q⊥ C⁻ = 0`. -/
theorem Qperp_cauchyMinus (f : X) : D.Qperp (D.cauchyMinus f) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2
    (D.hardyMinus.le_orthogonal_orthogonal (D.cauchyMinus_mem_hardyMinus f))

/-- `Q(−1 + A) = C⁻`. -/
theorem Q_neg_one_add_ks (f : X) : D.Q ((-1 + D.ks) f) = D.cauchyMinus f := by
  rw [neg_one_add_ks_apply, map_sub, Q_cauchyMinus, Q_dMinus, sub_zero]

/-- `Q B = C⁻`. -/
theorem Q_B (f : X) : D.Q (D.B f) = D.cauchyMinus f := by
  rw [B_eq_cauchyMinus_add_dMinus, map_add, Q_cauchyMinus, Q_dMinus, add_zero]

/-- `Q⊥(−1 + A) = −D⁻`. -/
theorem Qperp_neg_one_add_ks (f : X) : D.Qperp ((-1 + D.ks) f) = -D.dMinus f := by
  rw [neg_one_add_ks_apply, map_sub, Qperp_cauchyMinus, Qperp_dMinus, zero_sub]

/-- `Q⊥ B = D⁻`, so `Q⊥(−1 + A) = −Q⊥ B`. -/
theorem Qperp_B (f : X) : D.Qperp (D.B f) = D.dMinus f := by
  rw [B_eq_cauchyMinus_add_dMinus, map_add, Qperp_cauchyMinus, Qperp_dMinus, zero_add]

/-- For `g ∈ H₂⁻`: `A g = C⁺ g − D⁻ g = −D⁻ g`. -/
theorem ks_of_mem_hardyMinus {g : X} (hg : g ∈ D.hardyMinus) : D.ks g = -D.dMinus g := by
  rw [ks_eq_cauchyPlus_sub_dMinus, D.mem_hardyMinus_iff_cauchyPlus.1 hg, zero_sub]

/-- For `g ∈ H₂⁻`: `B g = C⁺ g + D⁺ g = D⁺ g`. -/
theorem B_of_mem_hardyMinus {g : X} (hg : g ∈ D.hardyMinus) : D.B g = D.dPlus g := by
  rw [B_eq_cauchyPlus_add_dPlus, D.mem_hardyMinus_iff_cauchyPlus.1 hg, zero_add]

/-- For `h ∈ (H₂⁻)ᗮ`: `A h = C⁻ h − D⁺ h = C⁻ h`. -/
theorem ks_of_mem_hardyMinus_orthogonal {h : X} (hh : h ∈ D.hardyMinusᗮ) :
    D.ks h = D.cauchyMinus h := by
  rw [ks_eq_cauchyMinus_sub_dPlus, D.mem_hardyMinus_orthogonal_iff_dPlus.1 hh, sub_zero]

/-- For `h ∈ (H₂⁻)ᗮ`: `B h = C⁺ h + D⁺ h = C⁺ h`. -/
theorem B_of_mem_hardyMinus_orthogonal {h : X} (hh : h ∈ D.hardyMinusᗮ) :
    D.B h = D.cauchyPlus h := by
  rw [B_eq_cauchyPlus_add_dPlus, D.mem_hardyMinus_orthogonal_iff_dPlus.1 hh, add_zero]

/-- `A Q = −D⁻ Q`. -/
theorem ks_Q (f : X) : D.ks (D.Q f) = -D.dMinus (D.Q f) := D.ks_of_mem_hardyMinus (D.Q_mem f)

/-- `B Q = D⁺ Q`. -/
theorem B_Q (f : X) : D.B (D.Q f) = D.dPlus (D.Q f) := D.B_of_mem_hardyMinus (D.Q_mem f)

/-- For `g ∈ H₂⁻`: `A g ∈ (H₂⁻)ᗮ`. -/
theorem ks_mem_hardyMinus_orthogonal {g : X} (hg : g ∈ D.hardyMinus) :
    D.ks g ∈ D.hardyMinusᗮ := by
  rw [D.ks_of_mem_hardyMinus hg]
  exact neg_mem (D.dMinus_mem_hardyMinus_orthogonal g)

/-- For `g ∈ H₂⁻`: `B g ∈ (H₂⁺)ᗮ`. -/
theorem B_mem_hardyPlus_orthogonal {g : X} (hg : g ∈ D.hardyMinus) :
    D.B g ∈ D.hardyPlusᗮ := by
  rw [D.B_of_mem_hardyMinus hg]
  exact D.dPlus_mem_hardyPlus_orthogonal g

/-- `A Q⊥ = C⁻ Q⊥`. -/
theorem ks_Qperp (f : X) : D.ks (D.Qperp f) = D.cauchyMinus (D.Qperp f) :=
  D.ks_of_mem_hardyMinus_orthogonal (D.Qperp_mem f)

/-- `C⁻ Q⊥ = −(1 − B) Q⊥`. -/
theorem cauchyMinus_Qperp (f : X) :
    D.cauchyMinus (D.Qperp f) = -((1 - D.B) (D.Qperp f)) := by
  have h := D.neg_one_add_B_apply (D.Qperp f)
  have h0 := D.mem_hardyMinus_orthogonal_iff_dPlus.1 (D.Qperp_mem f)
  simp only [add_apply, neg_apply, one_apply_eq_self] at h
  simp only [sub_apply, one_apply_eq_self]
  linear_combination (norm := module) (-1 : ℝ) • h - h0

/-- `B Q⊥ = C⁺ Q⊥`. -/
theorem B_Qperp (f : X) : D.B (D.Qperp f) = D.cauchyPlus (D.Qperp f) :=
  D.B_of_mem_hardyMinus_orthogonal (D.Qperp_mem f)

/-- `C⁺ Q⊥ = (1 + A) Q⊥`. -/
theorem cauchyPlus_Qperp (f : X) : D.cauchyPlus (D.Qperp f) = (1 + D.ks) (D.Qperp f) := by
  rw [one_add_ks_apply, D.mem_hardyMinus_orthogonal_iff_dPlus.1 (D.Qperp_mem f), sub_zero]

/-- For `h ∈ (H₂⁻)ᗮ`: `A h = (−1 + B) h`. -/
theorem ks_eq_neg_one_add_B_of_mem_orthogonal {h : X} (hh : h ∈ D.hardyMinusᗮ) :
    D.ks h = (-1 + D.B) h := by
  rw [D.ks_of_mem_hardyMinus_orthogonal hh, neg_one_add_B_apply,
    D.mem_hardyMinus_orthogonal_iff_dPlus.1 hh, add_zero]

/-- For `h ∈ (H₂⁻)ᗮ`: `A h ∈ H₂⁻`. -/
theorem ks_mem_hardyMinus {h : X} (hh : h ∈ D.hardyMinusᗮ) : D.ks h ∈ D.hardyMinus := by
  rw [D.ks_of_mem_hardyMinus_orthogonal hh]
  exact D.cauchyMinus_mem_hardyMinus h

/-- For `h ∈ (H₂⁻)ᗮ`: `B h = (1 + A) h`. -/
theorem B_eq_one_add_ks_of_mem_orthogonal {h : X} (hh : h ∈ D.hardyMinusᗮ) :
    D.B h = (1 + D.ks) h := by
  rw [D.B_of_mem_hardyMinus_orthogonal hh, one_add_ks_apply,
    D.mem_hardyMinus_orthogonal_iff_dPlus.1 hh, sub_zero]

/-- For `h ∈ (H₂⁻)ᗮ`: `B h ∈ H₂⁺`. -/
theorem B_mem_hardyPlus {h : X} (hh : h ∈ D.hardyMinusᗮ) : D.B h ∈ D.hardyPlus := by
  rw [D.B_of_mem_hardyMinus_orthogonal hh]
  exact D.cauchyPlus_mem_hardyPlus h

/-! ## Isometries commuting with `H` -/

section Commuting

variable {R : X ≃ₗᵢ[ℝ] X}

/-- If `R` commutes with `H`, so does `R⁻¹`. -/
theorem symm_comm_H (hR : ∀ f, R (D.H f) = D.H (R f)) (f : X) :
    R.symm (D.H f) = D.H (R.symm f) := by
  apply R.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hR, LinearIsometryEquiv.apply_symm_apply]

/-- A linear isometry commuting with `H` maps `H₂⁺` into itself. -/
theorem map_mem_hardyPlus (hR : ∀ f, R (D.H f) = D.H (R f)) {g : X}
    (hg : g ∈ D.hardyPlus) : R g ∈ D.hardyPlus := by
  rw [mem_hardyPlus_iff] at hg ⊢
  rw [← hR, hg]

/-- A linear isometry commuting with `H` maps `H₂⁻` into itself. -/
theorem map_mem_hardyMinus (hR : ∀ f, R (D.H f) = D.H (R f)) {g : X}
    (hg : g ∈ D.hardyMinus) : R g ∈ D.hardyMinus := by
  rw [mem_hardyMinus_iff] at hg ⊢
  rw [← hR, hg, map_neg]

/-- A linear isometry commuting with `H` commutes with `P`. -/
theorem P_map_of_comm (hR : ∀ f, R (D.H f) = D.H (R f)) (f : X) :
    D.P (R f) = R (D.P f) :=
  starProjection_comm_of_mapsTo _ R (fun _ hg => D.map_mem_hardyPlus hR hg)
    (fun _ hg => D.map_mem_hardyPlus (R := R.symm) (D.symm_comm_H hR) hg) f

/-- A linear isometry commuting with `H` commutes with `P⊥`. -/
theorem Pperp_map_of_comm (hR : ∀ f, R (D.H f) = D.H (R f)) (f : X) :
    D.Pperp (R f) = R (D.Pperp f) := by
  rw [Pperp_apply, Pperp_apply, D.P_map_of_comm hR, map_sub]

/-- A linear isometry commuting with `H` commutes with `Q`. -/
theorem Q_map_of_comm (hR : ∀ f, R (D.H f) = D.H (R f)) (f : X) :
    D.Q (R f) = R (D.Q f) :=
  starProjection_comm_of_mapsTo _ R (fun _ hg => D.map_mem_hardyMinus hR hg)
    (fun _ hg => D.map_mem_hardyMinus (R := R.symm) (D.symm_comm_H hR) hg) f

/-- A linear isometry commuting with `H` commutes with `Q⊥`. -/
theorem Qperp_map_of_comm (hR : ∀ f, R (D.H f) = D.H (R f)) (f : X) :
    D.Qperp (R f) = R (D.Qperp f) := by
  rw [Qperp_apply, Qperp_apply, D.Q_map_of_comm hR, map_sub]

end Commuting

end HilbertInvolutionData

end ClassicalAnalysis
