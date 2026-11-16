/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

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
* `sum_sum_eq_sum_diag_add_sum_Ioi`, `sum_sum_eq_two_smul_sum_Ioi`, `sum_sum_eq_zero_of_antisymm` —
  a double sum over `Fin n` as the diagonal plus the pairs `i < j`.
* `eval_smul_of_isHomogeneous` — `R(cz) = cᵏ R(z)` for `R` homogeneous of degree `k`;
  `starConvex_ball_zero` — a ball about `0` is star-shaped about `0`.
* `lineDeriv_lineDeriv_comm` — Schwarz's theorem for line derivatives of a smooth function;
  `iterate_neg_apply` — `(−f)ⁿ = (−1)ⁿ fⁿ` for a map commuting with the scalars.
* `ascPochhammer_eval_eq_prod_range` — the rising factorial as a product;
* `finrank_pos_real`, `tendsto_add_const_nhdsNE`, `two_cpow_ne_zero`, `pi_cpow_ne_zero` — small
  facts used across the Fourier modules.
* `natCast_two_mul_div_two_add_mod_two` — `p = p_e + e` in any additive monoid with one;
  `sum_range_eq_sum_range_half`, `sum_range_eq_sum_range_two_mul` — a sum whose odd terms vanish
  over its even terms; `sum_sum_sum_comm_jik`, `sum_sum_sum_comm_jki` — reordering triple sums;
  `isUnit_of_mul_self_eq_neg_one` — an element of square `−1` is a unit.
* `multilinearPoly`, `eval_multilinearPoly`, `isHomogeneous_multilinearPoly` — a `k`-linear form
  on `𝕜ⁿ` on the diagonal, `x ↦ f(x, …, x)`, as a polynomial homogeneous of degree `k`: the
  homogeneous terms of a power series, real (`ClassicalAnalysis/Forms/HomogeneousExpansion.lean`) or complex
  (`ClassicalAnalysis/LieBall/Taylor.lean`).
* `contDiff_eval_mvPolynomial`, `differentiable_eval_mvPolynomial` — a polynomial function on
  `𝕜^σ` is smooth, over any nontrivially normed field.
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

/-! ## Sums over pairs `i < j` -/

/-- A double sum over `Fin n` split into the diagonal and the pairs `i < j`. -/
theorem sum_sum_eq_sum_diag_add_sum_Ioi {n : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin n → Fin n → M) :
    ∑ i, ∑ j, g i j = ∑ i, g i i + ∑ i, ∑ j ∈ Finset.Ioi i, (g i j + g j i) := by
  have hsplit : ∀ i, ∑ j, g i j =
      g i i + (∑ j ∈ Finset.Ioi i, g i j + ∑ j ∈ Finset.Iio i, g i j) := by
    intro i
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun j hj hj' =>
      absurd ((Finset.mem_Ioi.1 hj).trans (Finset.mem_Iio.1 hj')) (lt_irrefl _)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg _ (Finset.sum_congr (by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩) fun _ _ => rfl)
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_comm' (s' := fun j => Finset.Ioi j) (t' := Finset.univ) (fun i j => by simp)]

/-- A double sum of a symmetric family vanishing on the diagonal is twice its sum over `i < j`. -/
theorem sum_sum_eq_two_smul_sum_Ioi {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 • ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  rw [sum_sum_eq_sum_diag_add_sum_Ioi]
  simp only [hdiag, Finset.sum_const_zero, zero_add, Finset.smul_sum, two_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]

/-- `∑ᵢⱼ Tᵢⱼ = 0` when `Tᵢᵢ = 0` and `Tᵢⱼ = −Tⱼᵢ`. -/
theorem sum_sum_eq_zero_of_antisymm {n : ℕ} {M : Type*} [AddCommGroup M] (T : Fin n → Fin n → M)
    (hd : ∀ i, T i i = 0) (ha : ∀ i j, i ≠ j → T i j = -T j i) : ∑ i, ∑ j, T i j = 0 := by
  rw [sum_sum_eq_sum_diag_add_sum_Ioi]
  simp only [hd, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  rw [ha i j (ne_of_lt (Finset.mem_Ioi.1 hj)), neg_add_cancel]

/-! ## Homogeneous polynomials and balls -/

/-- **Homogeneity**: `R(cz) = cᵏ R(z)` for `R` homogeneous of degree `k`. -/
theorem eval_smul_of_isHomogeneous {K : Type*} [CommSemiring K] {m : ℕ} {R : MvPolynomial (Fin m) K}
    {k : ℕ} (hR : R.IsHomogeneous k) (c : K) (z : Fin m → K) :
    MvPolynomial.eval (c • z) R = c ^ k * MvPolynomial.eval z R := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : k = ∑ i ∈ s.support, s i := hR.degree_eq_sum_deg_support hs
  have hprod : ∏ i ∈ s.support, (c • z) i ^ s i =
      c ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, z i ^ s i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hprod, ← hdeg]
  ring

/-- A ball about `0` is star-shaped about `0`. -/
theorem starConvex_ball_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) : StarConvex ℝ 0 (Metric.ball (0 : E) R) :=
  (convex_ball 0 R).starConvex (Metric.mem_ball_self hR)

/-! ## Line derivatives -/

open scoped ContDiff in
/-- **Schwarz for line derivatives**: `∂_w ∂_v h = ∂_v ∂_w h` for `h` smooth. -/
theorem lineDeriv_lineDeriv_comm {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : D → E} (hh : ContDiff ℝ ∞ h) (v w x : D) :
    lineDeriv ℝ (fun y => lineDeriv ℝ h y v) x w =
      lineDeriv ℝ (fun y => lineDeriv ℝ h y w) x v := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e1 : ∀ u, (fun y => lineDeriv ℝ h y u) = fun y => fderiv ℝ h y u := fun u =>
    funext fun y => (hd y).lineDeriv_eq_fderiv
  rw [e1, e1]
  have hfd : ∀ u u' : D,
      lineDeriv ℝ (fun y => fderiv ℝ h y u) x u' = fderiv ℝ (fderiv ℝ h) x u' u := fun u u' => by
    have hdu : DifferentiableAt ℝ (fun y => fderiv ℝ h y u) x :=
      (hdd x).clm_apply (differentiableAt_const u)
    rw [hdu.lineDeriv_eq_fderiv, fderiv_clm_apply (hdd x) (differentiableAt_const u)]
    simp
  rw [hfd, hfd]
  exact (hh.contDiffAt.isSymmSndFDerivAt (by simp)) w v

/-- **The powers of `−f`**: `(−f)ⁿ x = (−1)ⁿ fⁿ x` for `f` commuting with the scalars, as the
Laplacian does; it turns `(−Δ)ⁿ` into `Δⁿ`. -/
theorem iterate_neg_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {f : M → M}
    (hf : ∀ (c : R) x, f (c • x) = c • f x) (n : ℕ) (x : M) :
    (fun y => -f y)^[n] x = ((-1 : R) ^ n) • f^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hf, Function.iterate_succ_apply', pow_succ', mul_smul,
      neg_one_smul]

/-! ## Multilinear maps on the diagonal as polynomials -/

section MultilinearPoly

open MvPolynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n k : ℕ}

/-- **The polynomial `x ↦ f(x, …, x)`** of a `k`-linear form `f` on `𝕜ⁿ`:
`∑_{g : Fin k → Fin n} f(e_{g 1}, …, e_{g k}) x_{g 1} ⋯ x_{g k}`. -/
def multilinearPoly (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin k => Fin n → 𝕜) 𝕜) :
    MvPolynomial (Fin n) 𝕜 :=
  ∑ g : Fin k → Fin n, C (f fun i => Pi.single (g i) 1) * ∏ i, X (g i)

theorem eval_multilinearPoly (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin k => Fin n → 𝕜) 𝕜)
    (x : Fin n → 𝕜) : eval x (multilinearPoly f) = f fun _ => x := by
  classical
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin n → 𝕜) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [f.map_sum]
  simp only [multilinearPoly, map_sum, map_mul, eval_C, map_prod, eval_X]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [f.map_smul_univ, smul_eq_mul, mul_comm]

theorem isHomogeneous_multilinearPoly
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin k => Fin n → 𝕜) 𝕜) :
    (multilinearPoly f).IsHomogeneous k := by
  refine IsHomogeneous.sum _ _ _ fun g _ => ?_
  have h := (isHomogeneous_C (Fin n) (f fun i => Pi.single (g i) 1)).mul
    (IsHomogeneous.prod Finset.univ (fun i => X (g i)) (fun _ => 1) fun i _ =>
      isHomogeneous_X 𝕜 (g i))
  simpa using h

end MultilinearPoly


/-- **The rising factorial as a product**: `(x)_m = ∏_{j<m} (x + j)`. -/
theorem ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (m : ℕ) (x : R) :
    (ascPochhammer R m).eval x = ∏ j ∈ Finset.range m, (x + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-! ## Small facts on real dimensions, punctured neighbourhoods and complex powers -/

theorem finrank_pos_real {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [Nontrivial V] : (0 : ℝ) < Module.finrank ℝ V := by
  exact_mod_cast Module.finrank_pos

open Filter Topology in
/-- The shift `z ↦ z + c` maps punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_add_const_nhdsNE (c z₀ : ℂ) :
    Tendsto (fun z => z + c) (𝓝[≠] z₀) (𝓝[≠] (z₀ + c)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz h
  exact hz (by simpa using h)

theorem two_cpow_ne_zero (a : ℂ) : (2 : ℂ) ^ a ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl two_ne_zero)

theorem pi_cpow_ne_zero (a : ℂ) : (Real.pi : ℂ) ^ a ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast Real.pi_ne_zero))

/-! ## Polynomial functions are smooth -/

section PolynomialSmooth

variable {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]

/-- **A polynomial function on `𝕜^σ` is smooth**, of every order. -/
theorem contDiff_eval_mvPolynomial (p : MvPolynomial σ 𝕜) {k : WithTop ℕ∞} :
    ContDiff 𝕜 k fun x : σ → 𝕜 => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply 𝕜 (fun _ => 𝕜) i)

/-- A polynomial function on `𝕜^σ` is differentiable. -/
theorem differentiable_eval_mvPolynomial (p : MvPolynomial σ 𝕜) :
    Differentiable 𝕜 fun x : σ → 𝕜 => MvPolynomial.eval x p :=
  (contDiff_eval_mvPolynomial p (k := 1)).differentiable one_ne_zero

end PolynomialSmooth

/-! ## Even and odd parts of an index -/

/-- `p = p_e + e`, `p_e = 2⌊p/2⌋` and `e = p mod 2`, read in any additive monoid with one. -/
theorem natCast_two_mul_div_two_add_mod_two {R : Type*} [AddMonoidWithOne R] (p : ℕ) :
    ((2 * (p / 2) : ℕ) : R) + ((p % 2 : ℕ) : R) = p := by
  rw [← Nat.cast_add, Nat.div_add_mod]

/-- A sum whose odd terms vanish runs over the even indices. -/
theorem sum_range_eq_sum_range_half {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : ∀ i, f (2 * i + 1) = 0) (N : ℕ) :
    ∑ j ∈ Finset.range N, f j = ∑ i ∈ Finset.range ((N + 1) / 2), f (2 * i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k + 1 + 1) / 2 = (k + k + 1) / 2 + 1 by omega, Finset.sum_range_succ,
        show (k + k + 1) / 2 = k by omega, show 2 * k = k + k by ring]
    · rw [hf, add_zero, show (2 * k + 1 + 1 + 1) / 2 = (2 * k + 1 + 1) / 2 by omega]

/-- A sum over `range N` of a function vanishing at the odd integers, `2l − 1 ≤ N ≤ 2l`, is the
sum of its even terms `f(2j)`, `j < l`. -/
theorem sum_range_eq_sum_range_two_mul {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : ∀ i, Odd i → f i = 0) {N l : ℕ} (h1 : 2 * l ≤ N + 1) (h2 : N ≤ 2 * l) :
    ∑ i ∈ Finset.range N, f i = ∑ j ∈ Finset.range l, f (2 * j) := by
  rw [sum_range_eq_sum_range_half (fun i => hf _ (odd_two_mul_add_one i)) N,
    show (N + 1) / 2 = l by omega]

/-- Reordering a triple sum: `∑ⱼ∑ᵢ∑ₖ F i k j = ∑ᵢ∑ₖ∑ⱼ F i k j`. -/
theorem sum_sum_sum_comm_jik {V α β γ : Type*} [AddCommMonoid V] [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → V) :
    ∑ j, ∑ i, ∑ k, F i k j = ∑ i, ∑ k, ∑ j, F i k j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Reordering a triple sum: `∑ⱼ∑ᵢ∑ₖ F j k i = ∑ᵢ∑ₖ∑ⱼ F i k j`. -/
theorem sum_sum_sum_comm_jki {V α β γ : Type*} [AddCommMonoid V] [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → V) :
    ∑ j, ∑ i, ∑ k, F j k i = ∑ i, ∑ k, ∑ j, F i k j :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- An element of a ring with square `−1` is a unit. -/
theorem isUnit_of_mul_self_eq_neg_one {R : Type*} [Ring R] {u : R} (h : u * u = -1) :
    IsUnit u :=
  Units.isUnit ⟨u, -u, by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩

end ClassicalAnalysis
