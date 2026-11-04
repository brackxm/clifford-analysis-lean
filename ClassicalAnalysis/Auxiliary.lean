/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# General lemmas, free of Clifford analysis

Statements that mention no Clifford algebra and no part of this library, collected in one place
so that they are proved once and can be offered to mathlib as they stand.

## Main results

* `aeval_range_separatesPoints`, `aeval_range_topologicalClosure_eq_top`,
  `denseRange_aeval_of_injective` — **Stone–Weierstrass for polynomials in coordinates**: on a
  compact space, real polynomials in finitely or infinitely many continuous coordinate functions
  that together separate points are dense in `C(X, ℝ)`.  The sphere (`Spherical/Completeness.lean`)
  and the closed ball (`Ball/CliffordGegenbauerCompleteness.lean`) are the two instances.
* `starProjection_eq_of_hasSum`, `hasSum_starProjection_of_isHilbertSum`,
  `hasSum_norm_sq_starProjection_of_isHilbertSum` — **internal Hilbert sums**: the summands of an
  expansion in an orthogonal family are the orthogonal projections, and Parseval's identity, used
  by every Hilbert sum of `Spherical/` and of the ball.
* `real_inner_euclideanSpace_eq_sum`, `exists_continuous_eqOn_Icc` — the inner product of `ℝⁿ` in
  coordinates, and the continuous extension of a function continuous on `[−1, 1]`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-! ## Stone–Weierstrass for polynomials in coordinates -/

section StoneWeierstrass

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Polynomials in coordinate functions that jointly separate points separate points. -/
theorem aeval_range_separatesPoints (c : ι → C(X, ℝ))
    (hc : Function.Injective fun x i => c i x) :
    (MvPolynomial.aeval c : MvPolynomial ι ℝ →ₐ[ℝ] C(X, ℝ)).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h => hxy (hc h))
  exact ⟨c i, ⟨c i, ⟨MvPolynomial.X i, by simp⟩, rfl⟩, hi⟩

variable [CompactSpace X]

/-- **Stone–Weierstrass in coordinates**: on a compact space, the polynomials in continuous
coordinate functions that jointly separate points form a dense subalgebra of `C(X, ℝ)`. -/
theorem aeval_range_topologicalClosure_eq_top (c : ι → C(X, ℝ))
    (hc : Function.Injective fun x i => c i x) :
    (MvPolynomial.aeval c : MvPolynomial ι ℝ →ₐ[ℝ] C(X, ℝ)).range.topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (aeval_range_separatesPoints c hc)

/-- The same density, as a `DenseRange`. -/
theorem denseRange_aeval_of_injective (c : ι → C(X, ℝ))
    (hc : Function.Injective fun x i => c i x) :
    DenseRange (MvPolynomial.aeval c : MvPolynomial ι ℝ →ₐ[ℝ] C(X, ℝ)) := by
  have h := congrArg (fun A : Subalgebra ℝ C(X, ℝ) => (A : Set C(X, ℝ)))
    (aeval_range_topologicalClosure_eq_top c hc)
  simp only [Subalgebra.topologicalClosure_coe, Algebra.coe_top] at h
  rw [DenseRange, dense_iff_closure_eq, ← AlgHom.coe_range, h]

end StoneWeierstrass

/-! ## Internal Hilbert sums: the summands are the orthogonal projections -/

section InternalHilbertSum

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : ι → Submodule ℝ E}
  [∀ i, (V i).HasOrthogonalProjection]

/-- **Expansions in an orthogonal family are unique**: if `x = ∑ᵢ wᵢ` with `wᵢ ∈ Vᵢ`, the `Vᵢ`
pairwise orthogonal, then `wᵢ` is the orthogonal projection of `x` onto `Vᵢ`. -/
theorem starProjection_eq_of_hasSum
    (hV : OrthogonalFamily ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ) {w : ι → E}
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
    (hV : IsHilbertSum ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ) (x : E) (i : ι) :
    (hV.linearIsometryEquiv x i : E) = (V i).starProjection x := by
  have h := hV.hasSum_linearIsometryEquiv_symm (hV.linearIsometryEquiv x)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact (starProjection_eq_of_hasSum hV.OrthogonalFamily (fun j => (hV.linearIsometryEquiv x j).2)
    h i).symm

/-- **Expansion in an internal Hilbert sum**: `x = ∑ᵢ Pᵢ x`, `L²`-convergent, with `Pᵢ` the
orthogonal projection onto `Vᵢ`. -/
theorem hasSum_starProjection_of_isHilbertSum
    (hV : IsHilbertSum ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ) (x : E) :
    HasSum (fun i => (V i).starProjection x) x := by
  have h := hV.hasSum_linearIsometryEquiv_symm (hV.linearIsometryEquiv x)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  simpa only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply,
    isHilbertSum_linearIsometryEquiv_apply hV] using h

/-- **Parseval's identity in an internal Hilbert sum**, polarized: `⟪x, y⟫ = ∑ᵢ ⟪Pᵢ x, Pᵢ y⟫`. -/
theorem hasSum_inner_starProjection_of_isHilbertSum
    (hV : IsHilbertSum ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ) (x y : E) :
    HasSum (fun i => inner ℝ ((V i).starProjection x) ((V i).starProjection y)) (inner ℝ x y) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (hV.linearIsometryEquiv x) (hV.linearIsometryEquiv y)
  rw [LinearIsometryEquiv.inner_map_map] at h
  simpa only [Submodule.coe_inner, isHilbertSum_linearIsometryEquiv_apply hV] using h

/-- **Parseval's identity in an internal Hilbert sum**: `‖x‖² = ∑ᵢ ‖Pᵢ x‖²`. -/
theorem hasSum_norm_sq_starProjection_of_isHilbertSum
    (hV : IsHilbertSum ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ) (x : E) :
    HasSum (fun i => ‖(V i).starProjection x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using hasSum_inner_starProjection_of_isHilbertSum hV x x

end InternalHilbertSum

/-! ## Coordinates and extensions -/

/-- The real inner product of `ℝⁿ` in coordinates. -/
theorem real_inner_euclideanSpace_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

open Set in
/-- A function continuous on `[−1, 1]` agrees there with a continuous function on `ℝ`. -/
theorem exists_continuous_eqOn_Icc {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1)) :
    ∃ F' : ℝ → ℝ, Continuous F' ∧ EqOn F F' (Icc (-1) 1) :=
  ⟨IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ((Icc (-1 : ℝ) 1).domRestrict F),
    hF.domRestrict.comp continuous_projIcc, fun t ht => by rw [IccExtend_of_mem _ _ ht]; rfl⟩

/-- `∏ᵢ sᵢ^{αᵢ} ≤ ∏ᵢ rᵢ^{αᵢ}` for `0 ≤ sᵢ ≤ rᵢ`. -/
theorem finsupp_prod_pow_le_prod_pow {n : ℕ} (α : Fin n →₀ ℕ) {s r : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hsr : ∀ i, s i ≤ r i) : (α.prod fun i e => s i ^ e) ≤ α.prod fun i e => r i ^ e :=
  Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hs i) _)
    fun i _ => pow_le_pow_left₀ (hs i) (hsr i) _

/-- An orthogonal matrix has determinant `±1`. -/
theorem det_orthogonalGroup_eq_one_or {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- The hockey stick: `∑_{i ≤ k} (i + a − 2 choose i) = (a + k − 1 choose k)` for `a ≥ 1`, the dimension
of the scalar homogeneous polynomials of degree `k` in `a` variables as a sum over `a − 1` variables. -/
theorem sum_range_choose_hockey {a : ℕ} (ha : 0 < a) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (a + i - 2).choose i = (a + k - 1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.lt_or_ge a 2 with h | h
    · obtain rfl : a = 1 := by omega
      simp only [show 1 + k - 1 = k by omega, show 1 + (k + 1) - 2 = k by omega,
        show 1 + (k + 1) - 1 = k + 1 by omega, Nat.choose_self, Nat.choose_succ_self, add_zero]
    · rw [show a + (k + 1) - 1 = (a + k - 1) + 1 by omega,
        show a + (k + 1) - 2 = a + k - 1 by omega, Nat.choose_succ_succ', add_comm]

/-- `∑ⱼ xʲ/j! = eˣ`. -/
theorem hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun j => x ^ j / j.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

end ClassicalAnalysis
