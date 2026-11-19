/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Internal Hilbert sums and spaces of functions as inner product spaces

* `starProjection_eq_of_hasSum`, `hasSum_starProjection_of_isHilbertSum`,
  `hasSum_norm_sq_starProjection_of_isHilbertSum` — **internal Hilbert sums**: the summands of an
  expansion in an orthogonal family are the orthogonal projections, and Parseval's identity, used
  by every Hilbert sum of `Spherical/` and of the ball.
* `FunctionSubspace` — a real space `S` of functions `X → A` as a type, with `val`, `mk` and the
  real inner product space of an `InnerProductSpace.Core` on it: the Bergman, Szegő, Hardy and
  eigenfunction spaces of `CliffordAnalysis/FunctionTheory/` and `CliffordAnalysis/Hardy/`.

Clifford-free; stated so that they can be offered to mathlib as they stand.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-! ## Internal Hilbert sums: the summands are the orthogonal projections -/

section InternalHilbertSum

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {V : ι → Submodule 𝕜 E} [∀ i, (V i).HasOrthogonalProjection]

/-- **Expansions in an orthogonal family are unique**: if `x = ∑ᵢ wᵢ` with `wᵢ ∈ Vᵢ`, the `Vᵢ`
pairwise orthogonal, then `wᵢ` is the orthogonal projection of `x` onto `Vᵢ`. -/
theorem starProjection_eq_of_hasSum
    (hV : OrthogonalFamily 𝕜 (fun i => V i) fun i => (V i).subtypeₗᵢ) {w : ι → E}
    (hw : ∀ i, w i ∈ V i) {x : E} (hx : HasSum w x) (i : ι) :
    (V i).starProjection x = w i := by
  have h := hx.mapL (V i).starProjection
  have hsingle : HasSum (fun j => (V i).starProjection (w j)) ((V i).starProjection (w i)) :=
    hasSum_single i fun j hji => (Submodule.starProjection_apply_eq_zero_iff _).2
      (orthogonalFamily_iff_pairwise.1 hV hji (hw j))
  rw [h.unique hsingle, Submodule.starProjection_eq_self_iff.2 (hw i)]

variable [CompleteSpace E]

/-- In an internal Hilbert sum, the `i`-th coordinate of `x` in `ℓ²` is its orthogonal projection
onto `Vᵢ`. -/
theorem isHilbertSum_linearIsometryEquiv_apply
    (hV : IsHilbertSum 𝕜 (fun i => V i) fun i => (V i).subtypeₗᵢ) (x : E) (i : ι) :
    (hV.linearIsometryEquiv x i : E) = (V i).starProjection x := by
  have h := hV.hasSum_linearIsometryEquiv_symm (hV.linearIsometryEquiv x)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact (starProjection_eq_of_hasSum hV.OrthogonalFamily (fun j => (hV.linearIsometryEquiv x j).2)
    h i).symm

/-- **Expansion in an internal Hilbert sum**: `x = ∑ᵢ Pᵢ x`, `L²`-convergent, with `Pᵢ` the
orthogonal projection onto `Vᵢ`. -/
theorem hasSum_starProjection_of_isHilbertSum
    (hV : IsHilbertSum 𝕜 (fun i => V i) fun i => (V i).subtypeₗᵢ) (x : E) :
    HasSum (fun i => (V i).starProjection x) x := by
  have h := hV.hasSum_linearIsometryEquiv_symm (hV.linearIsometryEquiv x)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  simpa only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply,
    isHilbertSum_linearIsometryEquiv_apply hV] using h

/-- An element of an internal Hilbert sum is determined by its projections. -/
theorem eq_of_starProjection_eq
    (hV : IsHilbertSum 𝕜 (fun i => V i) fun i => (V i).subtypeₗᵢ) {x y : E}
    (h : ∀ i, (V i).starProjection x = (V i).starProjection y) : x = y := by
  have hy := hasSum_starProjection_of_isHilbertSum hV y
  simp_rw [← h] at hy
  exact (hasSum_starProjection_of_isHilbertSum hV x).unique hy

/-- **Parseval's identity in an internal Hilbert sum**, polarized: `⟪x, y⟫ = ∑ᵢ ⟪Pᵢ x, Pᵢ y⟫`. -/
theorem hasSum_inner_starProjection_of_isHilbertSum
    (hV : IsHilbertSum 𝕜 (fun i => V i) fun i => (V i).subtypeₗᵢ) (x y : E) :
    HasSum (fun i => inner 𝕜 ((V i).starProjection x) ((V i).starProjection y)) (inner 𝕜 x y) := by
  have h := lp.hasSum_inner (𝕜 := 𝕜) (hV.linearIsometryEquiv x) (hV.linearIsometryEquiv y)
  rw [LinearIsometryEquiv.inner_map_map] at h
  simpa only [Submodule.coe_inner, isHilbertSum_linearIsometryEquiv_apply hV] using h

/-- **Parseval's identity in an internal Hilbert sum**: `‖x‖² = ∑ᵢ ‖Pᵢ x‖²`. -/
theorem hasSum_norm_sq_starProjection_of_isHilbertSum
    (hV : IsHilbertSum 𝕜 (fun i => V i) fun i => (V i).subtypeₗᵢ) (x : E) :
    HasSum (fun i => ‖(V i).starProjection x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq] using
    (hasSum_inner_starProjection_of_isHilbertSum hV x x).mapL (RCLike.reCLM (K := 𝕜))

end InternalHilbertSum

/-! ## A real space of functions as a type -/

section FunctionSubspace

variable {X A : Type*} [AddCommGroup A] [Module ℝ A]

/-- The elements of a real space `S` of functions `X → A`, as a type of its own: the carrier of
the inner products and scalar actions a function space is given, which `S` itself does not get. -/
def FunctionSubspace (S : Submodule ℝ (X → A)) : Type _ := S

namespace FunctionSubspace

variable {S : Submodule ℝ (X → A)}

instance : AddCommGroup (FunctionSubspace S) := inferInstanceAs (AddCommGroup S)

instance : Module ℝ (FunctionSubspace S) := inferInstanceAs (Module ℝ S)

/-- The function of an element. -/
def val (f : FunctionSubspace S) : X → A := Subtype.val (show S from f)

theorem val_mem (f : FunctionSubspace S) : f.val ∈ S := (show S from f).2

/-- The element of a function of `S`. -/
def mk (f : X → A) (hf : f ∈ S) : FunctionSubspace S := show S from ⟨f, hf⟩

theorem val_mk (f : X → A) (hf : f ∈ S) : (mk f hf).val = f := rfl

theorem val_injective : Function.Injective (val : FunctionSubspace S → X → A) :=
  fun f g h => Subtype.val_injective (a₁ := (show S from f)) (a₂ := (show S from g)) h

theorem val_add (f g : FunctionSubspace S) : (f + g).val = fun x => f.val x + g.val x := rfl

theorem val_sub (f g : FunctionSubspace S) : (f - g).val = fun x => f.val x - g.val x := rfl

theorem val_smul (r : ℝ) (f : FunctionSubspace S) : (r • f).val = fun x => r • f.val x := rfl

theorem val_zero : (0 : FunctionSubspace S).val = fun _ => 0 := rfl

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → FunctionSubspace S) (x : X) :
    (∑ i ∈ s, f i).val x = ∑ i ∈ s, (f i).val x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, val_add, ← ih]

/-- The norm of a real inner product on the space. -/
instance [InnerProductSpace.Core ℝ (FunctionSubspace S)] :
    NormedAddCommGroup (FunctionSubspace S) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance [InnerProductSpace.Core ℝ (FunctionSubspace S)] :
    InnerProductSpace ℝ (FunctionSubspace S) :=
  InnerProductSpace.ofCore _

end FunctionSubspace

end FunctionSubspace

end ClassicalAnalysis
