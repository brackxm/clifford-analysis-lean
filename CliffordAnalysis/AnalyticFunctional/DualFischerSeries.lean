/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.DualFischer
public import CliffordAnalysis.GeneralizedTaylor.CKOrderEntire

/-!
# The series in the degree: the Fischer exponentials and the dual Fischer decomposition

`AnalyticFunctional/DualFischer.lean` and `Transform/FischerExponential.lean` build [Som08]'s
Fischer exponential and dual Fischer decomposition degree by degree.  This file sums the series in
the degree, through estimates of the Fischer components in the real Fischer norm.

## The real Fischer form

`fischerScalarForm m f g = ⟨⟨f, g⟩⟩₀`, the scalar part of the Clifford-valued Fischer form, is a
positive semidefinite symmetric real bilinear form, `∑_S ⟨f_S, g_S⟩` in Clifford coordinates:

* `abs_fischerScalarForm_le` — Cauchy–Schwarz;
* `norm_realize_le_fischerScalarForm` — for `f ∈ P_d`, `|f(x)| ≤ ‖f‖ |x|ᵈ/√d!` (in the sup norm of
  the Clifford coordinates), from `p(x) = ⟨p, ⟨x, ·⟩ᵈ/d!⟩` and `‖⟨x, ·⟩ᵈ/d!‖² = |x|^{2d}/d!`;
* `fischerScalarForm_le_of_pieces` — a Fischer piece `xᵏNₖ` of `A = ∑ xˢNₛ` has `‖xᵏNₖ‖ ≤ ‖A‖`
  (the pieces are orthogonal).

## The Fischer exponentials

* `norm_fischerExpComponent_le` — `|E_{n,k}(x, u)| ≤ (|x||u|)^{n−k}/((n − k)! k!)`, since the
  monogenic component `Q_u` of `⟨u, ·⟩ᵈ/d!` has `‖Q_u‖ ≤ |u|ᵈ/√d!` and `Γₖ ≥ k!`;
* `fischerExpSeries`, `hasSum_fischerExpSeries`, `norm_fischerExpSeries_le` —
  `Eₖ(x, u) = ∑ₙ E_{n,k}(x, u)` converges absolutely, `|Eₖ(x, u)| ≤ e^{|x||u|}/k!`;
* `hasSum_fischerExpSeries_exp` — **`exp(⟨x, u⟩) = ∑ₖ xᵏ Eₖ(x, u) uᵏ`**, a convergent series.

## Functionals of exponential type

`IsFischerExpType R C G`: `|G_d[p]| ≤ C Rᵈ ‖p‖/√d!` on every `P_d`.  A functional bounded by
`C sup_{|u| ≤ R} |p(u)|` is one (`isFischerExpType_of_ballBound`).  For such `G`:

* `hasSum_fourierBorelSeries`, `norm_fourierBorelSeries_le` — `F(G)(x) = ∑_d G_u[⟨x, u⟩ᵈ/d!]`
  converges and `|F(G)(x)| ≤ C e^{R|x|}`; the same for `∑_d G_u[E_d(x, u)]`
  (`summable_apply_fischerExp`), the sum of `𝓕[M(G)]` for the monogenic part
  (`hasSum_fourierBorel_monogenicPart`);
* `norm_cliffordFischerInner_le` — `|⟨f, g⟩| ≤ c_m ‖f‖ ‖g‖` for the Clifford-valued form, and
  `sqrt_fischerScalarForm_fourierBorelPolynomial_le` — `‖F_d(G)‖ ≤ C Rᵈ/√d!`;
* `norm_dualFischerTerm_le` — `|(∂ᵤᵏ Mₖ(G))_d[p]| ≤ c_m C Rᵈ ‖p‖/√d!`, uniformly in `k`;
* `hasSum_dualFischer` — **`G[f] = ∑ₖ (∂ᵤᵏ Mₖ(G))[f]`** for every `f = ∑_d f_d` with
  `∑_d (d + 1) Rᵈ ‖f_d‖/√d! < ∞` (an analytic function near the ball of radius `R`), the action of
  each functional on `f` being the series `∑_d` of its actions on the homogeneous parts.

## `∂ᵤ𝒜'(K)` is closed

* `exists_functionalDirac_of_tendsto` — a pointwise limit (on the polynomials) of degree-wise
  functionals `∂ᵤHᵢ` is of the form `∂ᵤH` (no carrier asked or shown), by the characterization of
  `AnalyticFunctional/DualFischer.lean`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝕄" => cliffordMulCoord m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The real Fischer form -/

/-- **The real Fischer form** `⟨⟨f, g⟩⟩₀` on Clifford-valued polynomials: the scalar part of the
Clifford-valued Fischer form. -/
def fischerScalarForm (m : ℕ) : LinearMap.BilinForm ℝ (CliffordPolynomial m) :=
  (cliffordFischerBilin m).compr₂ (cliffordScalarCoord m)

theorem fischerScalarForm_apply (f g : CliffordPolynomial m) :
    fischerScalarForm m f g = cliffordScalarCoord m (cliffordFischerInner f g) :=
  rfl

theorem fischerScalarForm_self_nonneg (f : CliffordPolynomial m) : 0 ≤ fischerScalarForm m f f :=
  cliffordScalarCoord_cliffordFischerInner_self_nonneg f

theorem fischerScalarForm_comm (f g : CliffordPolynomial m) :
    fischerScalarForm m g f = fischerScalarForm m f g := by
  rw [fischerScalarForm_apply, fischerScalarForm_apply, ← cliffordFischerInner_conj,
    cliffordScalarCoord_cliffordConj]

/-- **Cauchy–Schwarz** for the real Fischer form. -/
theorem abs_fischerScalarForm_le (f g : CliffordPolynomial m) :
    |fischerScalarForm m f g| ≤ √(fischerScalarForm m f f) * √(fischerScalarForm m g g) := by
  rw [← Real.sqrt_mul (fischerScalarForm_self_nonneg f)]
  refine Real.abs_le_sqrt ?_
  have h := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le (fischerScalarForm m)
    fischerScalarForm_self_nonneg f g
  rwa [fischerScalarForm_comm f g, ← sq] at h

private theorem fischerInner_coord_le (f : CliffordPolynomial m) (S : Finset (Fin m)) :
    fischerInner (cliffordCoordinate m S f) (cliffordCoordinate m S f) ≤ fischerScalarForm m f f := by
  rw [fischerScalarForm_apply, cliffordScalarCoord_cliffordFischerInner_self]
  exact Finset.single_le_sum (f := fun S => fischerInner (cliffordCoordinate m S f)
    (cliffordCoordinate m S f)) (fun S _ => fischerInner_self_nonneg _) (Finset.mem_univ S)

/-- The real Fischer form is invariant under the conjugation of polynomials. -/
theorem fischerScalarForm_polynomialCliffordConj (f g : CliffordPolynomial m) :
    fischerScalarForm m (polynomialCliffordConj f) (polynomialCliffordConj g) =
      fischerScalarForm m f g := by
  induction f using TensorProduct.inductionOn with
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a p =>
      induction g using TensorProduct.inductionOn with
      | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul b q =>
          change fischerScalarForm m (polynomialCliffordConj (CliffordPolynomial.tmul a p))
              (polynomialCliffordConj (CliffordPolynomial.tmul b q)) =
            fischerScalarForm m (CliffordPolynomial.tmul a p) (CliffordPolynomial.tmul b q)
          rw [polynomialCliffordConj_tmul, polynomialCliffordConj_tmul, fischerScalarForm_apply,
            fischerScalarForm_apply, cliffordFischerInner_tmul, cliffordFischerInner_tmul, map_smul,
            map_smul, cliffordConj_cliffordConj, cliffordScalarCoord_mul_comm,
            show cliffordConj b * a = cliffordConj (cliffordConj a * b) by
              rw [cliffordConj_mul, cliffordConj_cliffordConj],
            cliffordScalarCoord_cliffordConj]

/-! ### Evaluation is bounded by the Fischer norm -/

private theorem eval_eq_fischerInner_innerPowerKernel {d : ℕ} {q : MvPolynomial (Fin m) ℝ}
    (hq : q.IsHomogeneous d) (x : Fin m → ℝ) :
    eval x q = fischerInner q (innerPowerKernel m d x) := by
  rw [innerPowerKernel, fischerInner_smul_right, fischerInner_sum_smul_X_pow hq, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- `‖⟨x, ·⟩ᵈ/d!‖² = |x|^{2d}/d!`. -/
private theorem fischerInner_innerPowerKernel_self (d : ℕ) (x : EuclideanPoint m) :
    fischerInner (innerPowerKernel m d x) (innerPowerKernel m d x) =
      (euclideanNorm x ^ d / √(d.factorial : ℝ)) ^ 2 := by
  rw [← eval_eq_fischerInner_innerPowerKernel (innerPowerKernel_isHomogeneous d x), div_pow,
    Real.sq_sqrt (by positivity), ← pow_mul, mul_comm d 2, pow_mul, sq_euclideanNorm, euclideanNormSq]
  simp [innerPowerKernel, smul_eval, eval_pow, map_sum, div_eq_inv_mul, sq]

private theorem abs_eval_le {d : ℕ} {p : MvPolynomial (Fin m) ℝ} (hp : p.IsHomogeneous d)
    (x : EuclideanPoint m) :
    |eval x p| ≤ √(fischerInner p p) * (euclideanNorm x ^ d / √(d.factorial : ℝ)) := by
  have h0 : 0 ≤ euclideanNorm x ^ d / √(d.factorial : ℝ) := by
    have := euclideanNorm_nonneg x; positivity
  have cs := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le (fischerInnerBilin m)
    fischerInner_self_nonneg p (innerPowerKernel m d x)
  simp only [fischerInnerBilin_apply] at cs
  rw [fischerInner_comm (innerPowerKernel m d x) p, fischerInner_innerPowerKernel_self] at cs
  rw [eval_eq_fischerInner_innerPowerKernel hp, ← Real.sqrt_sq h0,
    ← Real.sqrt_mul (fischerInner_self_nonneg p)]
  exact Real.abs_le_sqrt (by rw [sq]; exact cs)

/-- **Evaluation is bounded by the Fischer norm**: for `f ∈ P_d`, `|f(x)| ≤ ‖f‖ |x|ᵈ/√d!` in the sup
norm of the Clifford coordinates. -/
theorem norm_realize_le_fischerScalarForm {d : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m d) (x : EuclideanPoint m) :
    ‖𝔈 (cliffordPolynomialRealize m f x)‖ ≤
      √(fischerScalarForm m f f) * (euclideanNorm x ^ d / √(d.factorial : ℝ)) := by
  have h0 : 0 ≤ euclideanNorm x ^ d / √(d.factorial : ℝ) := by
    have := euclideanNorm_nonneg x; positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun S => ?_
  rw [euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, cliffordPolynomialCoordinate_apply,
    Real.norm_eq_abs]
  have hS := isHomogeneous_cliffordPolynomialCoordinate hf S
  rw [cliffordPolynomialCoordinate_apply] at hS
  refine (abs_eval_le hS x).trans (mul_le_mul_of_nonneg_right ?_ h0)
  exact Real.sqrt_le_sqrt (fischerInner_coord_le f S)

/-- `‖⟨u, ·⟩ᵈ/d!‖² = |u|^{2d}/d!` for the Clifford-valued kernel. -/
theorem fischerScalarForm_cliffordInnerPowerKernel (d : ℕ) (u : EuclideanPoint m) :
    fischerScalarForm m (cliffordInnerPowerKernel m d u) (cliffordInnerPowerKernel m d u) =
      (euclideanNorm u ^ d / √(d.factorial : ℝ)) ^ 2 := by
  rw [fischerScalarForm_apply, cliffordInnerPowerKernel, CliffordPolynomial.ofMvPolynomial,
    cliffordFischerInner_tmul, cliffordConj_one, one_mul, map_smul, cliffordScalarCoord_one,
    smul_eq_mul, mul_one, fischerInner_innerPowerKernel_self]

/-! ### Orthogonal pieces -/

/-- The real Fischer norm of a sum of mutually orthogonal pieces bounds that of each piece. -/
private theorem fischerScalarForm_le_of_orthogonal {ι : Type*} (s : Finset ι) (a : ι → CliffordPolynomial m)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cliffordFischerInner (a i) (a j) = 0) {i : ι} (hi : i ∈ s) :
    fischerScalarForm m (a i) (a i) ≤ fischerScalarForm m (∑ j ∈ s, a j) (∑ j ∈ s, a j) := by
  have hsum : fischerScalarForm m (∑ j ∈ s, a j) (∑ j ∈ s, a j) =
      ∑ j ∈ s, fischerScalarForm m (a j) (a j) := by
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single j (fun k hk hkj => by
      first
        | rw [fischerScalarForm_apply, horth j hj k hk (Ne.symm hkj), map_zero]
        | rw [fischerScalarForm_apply, horth k hk j hj hkj, map_zero]) (fun h => absurd hj h)]
  rw [hsum]
  exact Finset.single_le_sum (f := fun j => fischerScalarForm m (a j) (a j))
    (fun j _ => fischerScalarForm_self_nonneg _) hi

/-- **A Fischer piece is no larger than the whole**: for `A = ∑_{s ≤ d} xˢ Nₛ`, `Nₛ ∈ M_{d−s}`,
`‖xᵏ Nₖ‖ ≤ ‖A‖`. -/
theorem fischerScalarForm_le_of_pieces {d : ℕ} {N : ℕ → CliffordPolynomial m}
    (hN : ∀ s, N s ∈ homogeneousMonogenicSubmodule m (d - s)) {k : ℕ} (hk : k ≤ d) :
    fischerScalarForm m (polynomialPositionPower k (N k)) (polynomialPositionPower k (N k)) ≤
      fischerScalarForm m (∑ s ∈ range (d + 1), polynomialPositionPower s (N s))
        (∑ s ∈ range (d + 1), polynomialPositionPower s (N s)) := by
  refine fischerScalarForm_le_of_orthogonal _ (fun s => polynomialPositionPower s (N s))
    (fun i hi j hj hij => ?_) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne
    (s := ⟨i, Finset.mem_range.mp hi⟩) (t := ⟨j, Finset.mem_range.mp hj⟩)
    (fun h => hij (Fin.mk.inj_iff.mp h)) (mem_positionMonogenicPiece.mpr ⟨_, hN i, rfl⟩)
    (mem_positionMonogenicPiece.mpr ⟨_, hN j, rfl⟩)

/-! ## The Fischer exponentials -/

/-- **The monogenic kernel is small**: `‖Q_u‖ ≤ ‖⟨u, ·⟩ᵈ/d!‖ = |u|ᵈ/√d!`. -/
theorem fischerScalarForm_fischerExpKernel_le (hm : 0 < m) (d : ℕ) (u : EuclideanPoint m) :
    fischerScalarForm m (fischerExpKernel m d u) (fischerExpKernel m d u) ≤
      (euclideanNorm u ^ d / √(d.factorial : ℝ)) ^ 2 := by
  obtain ⟨hQ, g, -, hk, -⟩ := fischerExpKernel_spec hm d u
  have hQm := (mem_homogeneousMonogenicSubmodule _).mp hQ
  have h0 : fischerScalarForm m (fischerExpKernel m d u) (polynomialPosition g) = 0 := by
    rw [fischerScalarForm_apply, cliffordFischerInner_monogenic_polynomialPosition_eq_zero hQm.2,
      map_zero]
  have h1 := fischerScalarForm_cliffordInnerPowerKernel d u
  rw [hk] at h1
  simp only [map_add, LinearMap.add_apply, h0, fischerScalarForm_comm (fischerExpKernel m d u)
    (polynomialPosition g)] at h1
  nlinarith [fischerScalarForm_self_nonneg (polynomialPosition g)]

/-- **`|E_d(x, u)| = |Q_u(x)| ≤ (|x||u|)ᵈ/d!`**. -/
theorem norm_fischerExpKernel_le (hm : 0 < m) (d : ℕ) (x u : EuclideanPoint m) :
    ‖𝔈 (cliffordPolynomialRealize m (fischerExpKernel m d u) x)‖ ≤
      (euclideanNorm x * euclideanNorm u) ^ d / d.factorial := by
  have hx := euclideanNorm_nonneg x
  have hu := euclideanNorm_nonneg u
  have hd : 0 < √(d.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hB := Real.sqrt_le_sqrt (fischerScalarForm_fischerExpKernel_le hm d u)
  rw [Real.sqrt_sq (by positivity)] at hB
  refine (norm_realize_le_fischerScalarForm
    ((mem_homogeneousMonogenicSubmodule _).mp (fischerExpKernel_mem hm d u)).1 x).trans ?_
  calc √(fischerScalarForm m (fischerExpKernel m d u) (fischerExpKernel m d u)) *
        (euclideanNorm x ^ d / √(d.factorial : ℝ))
      ≤ euclideanNorm u ^ d / √(d.factorial : ℝ) * (euclideanNorm x ^ d / √(d.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (euclideanNorm x * euclideanNorm u) ^ d / d.factorial := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), mul_pow, mul_comm]

private theorem positionDiracProduct_eq_generalizedCKOrderConst (j : ℕ) :
    ∀ k, positionDiracProduct m j k = generalizedCKOrderConst m j k
  | 0 => by simp [positionDiracProduct, generalizedCKOrderConst]
  | k + 1 => by
      rw [positionDiracProduct, prod_range_succ, ← positionDiracProduct,
        positionDiracProduct_eq_generalizedCKOrderConst j k, generalizedCKOrderConst]

/-- **`|E_{n,k}(x, u)| ≤ (|x||u|)^{n−k}/((n − k)! k!)`**, from `Γₖ ≥ k!`. -/
theorem norm_fischerExpComponent_le (hm : 0 < m) (n k : ℕ) (x u : EuclideanPoint m) :
    ‖𝔈 (fischerExpComponent m n k x u)‖ ≤
      (euclideanNorm x * euclideanNorm u) ^ (n - k) / ((n - k).factorial * k.factorial) := by
  have hΓ := generalizedCKOrderConst_ge_factorial hm (n - k) k
  rw [← positionDiracProduct_eq_generalizedCKOrderConst] at hΓ
  have hk : (0 : ℝ) < k.factorial := by positivity
  rw [fischerExpComponent, map_smul, norm_smul, fischerExpConstant, Real.norm_eq_abs, abs_div,
    abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (hk.trans_le hΓ)]
  have hE := norm_fischerExpKernel_le hm (n - k) x u
  calc 1 / positionDiracProduct m (n - k) k * ‖𝔈 (cliffordPolynomialRealize m
        (fischerExpKernel m (n - k) u) x)‖
      ≤ 1 / k.factorial * ((euclideanNorm x * euclideanNorm u) ^ (n - k) / (n - k).factorial) :=
        mul_le_mul (one_div_le_one_div_of_le hk hΓ) hE (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- The **`k`-th Fischer exponential** `Eₖ(x, u) = ∑ₙ E_{n,k}(x, u)`, summed in the Clifford
coordinates. -/
def fischerExpSeries (m k : ℕ) (x u : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm
    (∑' j, euclideanCliffordCoordinateEquiv m (fischerExpComponent m (k + j) k x u))

private theorem summable_fischerExpComponent (hm : 0 < m) (k : ℕ) (x u : EuclideanPoint m) :
    Summable fun j => 𝔈 (fischerExpComponent m (k + j) k x u) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (euclideanNorm x * euclideanNorm u)).div_const
      (k.factorial : ℝ)) fun j => ?_
  have h := norm_fischerExpComponent_le hm (k + j) k x u
  rwa [Nat.add_sub_cancel_left, ← div_div] at h

/-- **`Eₖ(x, u) = ∑ₙ E_{n,k}(x, u)` converges absolutely.** -/
theorem hasSum_fischerExpSeries (hm : 0 < m) (k : ℕ) (x u : EuclideanPoint m) :
    HasSum (fun j => 𝔈 (fischerExpComponent m (k + j) k x u)) (𝔈 (fischerExpSeries m k x u)) := by
  rw [fischerExpSeries, LinearEquiv.apply_symm_apply]
  exact (summable_fischerExpComponent hm k x u).hasSum

private theorem hasSum_exp_div (r : ℝ) (c : ℝ) :
    HasSum (fun j => r ^ j / j.factorial / c) (Real.exp r / c) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.div_const c

/-- **`|Eₖ(x, u)| ≤ e^{|x||u|}/k!`**. -/
theorem norm_fischerExpSeries_le (hm : 0 < m) (k : ℕ) (x u : EuclideanPoint m) :
    ‖𝔈 (fischerExpSeries m k x u)‖ ≤ Real.exp (euclideanNorm x * euclideanNorm u) / k.factorial := by
  rw [← (hasSum_fischerExpSeries hm k x u).tsum_eq]
  refine tsum_of_norm_bounded (hasSum_exp_div _ _) fun j => ?_
  have h := norm_fischerExpComponent_le hm (k + j) k x u
  rwa [Nat.add_sub_cancel_left, ← div_div] at h

private theorem norm_coord_ι_pow_mul_mul_le (x u : EuclideanPoint m) (a : EuclideanCliffordAlgebra m)
    (k : ℕ) :
    ‖𝔈 (ιₘ x ^ k * a * ιₘ u ^ k)‖ ≤
      ‖𝕄‖ * ‖𝔈 1‖ * (‖𝕄‖ * ‖𝔈 (ιₘ x)‖ * (‖𝕄‖ * ‖𝔈 (ιₘ u)‖)) ^ k * ‖𝔈 a‖ := by
  rw [mul_assoc]
  refine (norm_coord_ι_pow_mul_le x _ k).trans ?_
  have h1 := norm_euclideanCliffordCoordinateEquiv_mul_le a (ιₘ u ^ k)
  have h2 := norm_coord_ι_pow_mul_le u 1 k
  rw [mul_one] at h2
  calc (‖𝕄‖ * ‖𝔈 (ιₘ x)‖) ^ k * ‖𝔈 (a * ιₘ u ^ k)‖
      ≤ (‖𝕄‖ * ‖𝔈 (ιₘ x)‖) ^ k * (‖𝕄‖ * ‖𝔈 a‖ * ((‖𝕄‖ * ‖𝔈 (ιₘ u)‖) ^ k * ‖𝔈 1‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (by positivity)
    _ = _ := by ring

/-- **The Fischer-exponential series** [Som08, (ii)]: `exp(⟨x, u⟩) = ∑ₖ xᵏ Eₖ(x, u) uᵏ`, the
series converging in the Clifford coordinates. -/
theorem hasSum_fischerExpSeries_exp (hm : 0 < m) (x u : EuclideanPoint m) :
    HasSum (fun k => 𝔈 (ιₘ x ^ k * fischerExpSeries m k x u * ιₘ u ^ k))
      (𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra m) (Real.exp (∑ i, u i * x i)))) := by
  set F : ℕ × ℕ → EuclideanCliffordCoordinates m := fun p =>
    𝔈 (ιₘ x ^ p.1 * fischerExpComponent m (p.1 + p.2) p.1 x u * ιₘ u ^ p.1) with hF
  set c := ‖𝕄‖ * ‖𝔈 1‖
  set A := ‖𝕄‖ * ‖𝔈 (ιₘ x)‖ * (‖𝕄‖ * ‖𝔈 (ιₘ u)‖)
  set r := euclideanNorm x * euclideanNorm u
  have hsF : Summable F := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => (c * (A ^ p.1 / p.1.factorial)) *
      (r ^ p.2 / p.2.factorial)) ?_ fun p => ?_
    · exact Summable.mul_of_nonneg (((Real.summable_pow_div_factorial A).mul_left c))
        (Real.summable_pow_div_factorial r) (fun k => by positivity)
        (fun j => by have := euclideanNorm_nonneg x; have := euclideanNorm_nonneg u; positivity)
    · refine (norm_coord_ι_pow_mul_mul_le x u _ p.1).trans ?_
      have h := norm_fischerExpComponent_le hm (p.1 + p.2) p.1 x u
      rw [Nat.add_sub_cancel_left] at h
      calc c * A ^ p.1 * ‖𝔈 (fischerExpComponent m (p.1 + p.2) p.1 x u)‖
          ≤ c * A ^ p.1 * (r ^ p.2 / (p.2.factorial * p.1.factorial)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by field_simp
  -- the rows: `∑ⱼ F(k, j) = xᵏ Eₖ uᵏ`
  have hrow : ∀ k, HasSum (fun j => F (k, j)) (𝔈 (ιₘ x ^ k * fischerExpSeries m k x u * ιₘ u ^ k)) := by
    intro k
    let L : EuclideanCliffordCoordinates m →L[ℝ] EuclideanCliffordCoordinates m :=
      LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv m).toLinearMap ∘ₗ
        ((LinearMap.mulRight ℝ (ιₘ u ^ k)) ∘ₗ (LinearMap.mulLeft ℝ (ιₘ x ^ k))) ∘ₗ
          (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)
    have h := (hasSum_fischerExpSeries hm k x u).mapL L
    simpa [L, hF, Function.comp_def, mul_assoc] using h
  -- the antidiagonals: `∑_{k + j = n} F(k, j) = ⟨u, x⟩ⁿ/n!`
  have hdiag : ∀ n, ∑ p ∈ antidiagonal n, F p =
      𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra m) ((∑ i, u i * x i) ^ n / n.factorial)) := by
    intro n
    rw [inner_pow_div_factorial_eq_sum_fischerExpComponent hm n x u, map_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    show 𝔈 (ιₘ x ^ k * fischerExpComponent m (k + (n - k)) k x u * ιₘ u ^ k) = _
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hexp : HasSum (fun n => 𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra m)
      ((∑ i, u i * x i) ^ n / n.factorial)))
      (𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra m) (Real.exp (∑ i, u i * x i)))) := by
    let L : ℝ →L[ℝ] EuclideanCliffordCoordinates m :=
      LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv m).toLinearMap ∘ₗ
        (Algebra.linearMap ℝ (EuclideanCliffordAlgebra m)))
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (∑ i, u i * x i)
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [L] using h.mapL L
  have htot : HasSum (fun n => ∑ p ∈ antidiagonal n, F p) (∑' p, F p) := by
    have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      hsF.hasSum
    refine h.sigma fun n => ?_
    have h := hasSum_fintype (fun p : antidiagonal n => F p)
    rwa [Finset.univ_eq_attach, Finset.sum_attach] at h
  simp only [hdiag] at htot
  rw [hexp.unique htot]
  exact hsF.hasSum.prod_fiberwise hrow

/-! ## The Clifford-valued Cauchy–Schwarz inequality -/

/-- The constant `c_m = ∑_{S,T} |ē_S e_T|` of the Clifford-valued Cauchy–Schwarz inequality. -/
def fischerPairingConst (m : ℕ) : ℝ :=
  ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
    ‖euclideanCliffordCoordinateEquiv m
      (cliffordConj (euclideanCliffordMonomial m S) * euclideanCliffordMonomial m T)‖

theorem fischerPairingConst_nonneg : 0 ≤ fischerPairingConst m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem abs_fischerInner_le (p q : MvPolynomial (Fin m) ℝ) :
    |fischerInner p q| ≤ √(fischerInner p p) * √(fischerInner q q) := by
  rw [← Real.sqrt_mul (fischerInner_self_nonneg p)]
  refine Real.abs_le_sqrt ?_
  have h := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le (fischerInnerBilin m)
    fischerInner_self_nonneg p q
  simp only [fischerInnerBilin_apply] at h
  rwa [fischerInner_comm q p, ← sq] at h

/-- **Cauchy–Schwarz for the Clifford-valued Fischer form**: `|⟨f, g⟩| ≤ c_m ‖f‖ ‖g‖`. -/
theorem norm_cliffordFischerInner_le (f g : CliffordPolynomial m) :
    ‖𝔈 (cliffordFischerInner f g)‖ ≤
      fischerPairingConst m * (√(fischerScalarForm m f f) * √(fischerScalarForm m g g)) := by
  rw [cliffordFischerInner_eq_sum, fischerPairingConst, Finset.sum_mul, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [Finset.sum_mul, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ((abs_fischerInner_le _ _).trans (mul_le_mul
    (Real.sqrt_le_sqrt (fischerInner_coord_le f S)) (Real.sqrt_le_sqrt (fischerInner_coord_le g T))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (norm_nonneg _)

theorem cliffordScalarCoord_le (a : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m a ≤ ‖𝔈 a‖ :=
  (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (𝔈 a) ∅)

/-! ## Functionals of exponential type -/

/-- **A functional of exponential type `R`**, in the Fischer norm: `|G_d[p]| ≤ C Rᵈ ‖p‖/√d!` on
every `P_d`.  Its Fourier–Borel transform is then of exponential type `R`
(`norm_fourierBorelSeries_le`). -/
def IsFischerExpType (R C : ℝ)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    Prop :=
  ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d,
    ‖𝔈 (G d p)‖ ≤ C * (R ^ d * (√(fischerScalarForm m p p) / √(d.factorial : ℝ)))

/-- A functional bounded by `C sup_{|u| ≤ R} |p(u)|` (an analytic functional carried by the closed
ball of radius `R`) is of exponential type `R`. -/
theorem isFischerExpType_of_ballBound {R C : ℝ}
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, ∀ M : ℝ,
      (∀ u, euclideanNorm u ≤ R → ‖𝔈 (cliffordPolynomialRealize m p u)‖ ≤ M) →
        ‖𝔈 (G d p)‖ ≤ C * M) :
    IsFischerExpType R C G := fun d p hp => by
  refine hG d p hp _ fun u hu => (norm_realize_le_fischerScalarForm hp u).trans ?_
  have hu0 := euclideanNorm_nonneg u
  calc √(fischerScalarForm m p p) * (euclideanNorm u ^ d / √(d.factorial : ℝ))
      ≤ √(fischerScalarForm m p p) * (R ^ d / √(d.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu0 hu d)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

variable {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
  {R C : ℝ}

/-- **The Fourier–Borel transform of a functional of exponential type**, summed in the degree:
`F(G)(x) = G_u[exp⟨x, u⟩] = ∑_d G_u[⟨x, u⟩ᵈ/d!]`. -/
def fourierBorelSeries
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm
    (∑' d, euclideanCliffordCoordinateEquiv m (G d (cliffordInnerPowerKernel m d x)))

/-- The degree-`d` term: `|G_u[⟨x, u⟩ᵈ/d!]| ≤ C (R|x|)ᵈ/d!`. -/
private theorem norm_apply_cliffordInnerPowerKernel_le (hG : IsFischerExpType R C G) (d : ℕ)
    (x : EuclideanPoint m) :
    ‖𝔈 (G d (cliffordInnerPowerKernel m d x))‖ ≤ C * ((R * euclideanNorm x) ^ d / d.factorial) := by
  have hx := euclideanNorm_nonneg x
  refine (hG d _ (cliffordInnerPowerKernel_mem d x)).trans_eq ?_
  rw [fischerScalarForm_cliffordInnerPowerKernel, Real.sqrt_sq (by positivity), div_div,
    Real.mul_self_sqrt (by positivity), mul_pow]
  ring

/-- **`F(G)(x) = ∑_d F_d(G)(x)` converges**, `F_d(G)(x) = G_u[⟨x, u⟩ᵈ/d!]`. -/
theorem hasSum_fourierBorelSeries (hG : IsFischerExpType R C G) (x : EuclideanPoint m) :
    HasSum (fun d => 𝔈 (cliffordPolynomialRealize m (fourierBorelPolynomial (G d) d) x))
      (𝔈 (fourierBorelSeries G x)) := by
  simp only [cliffordPolynomialRealize_fourierBorelPolynomial, fourierBorelSeries,
    LinearEquiv.apply_symm_apply]
  exact (Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (R * euclideanNorm x)).mul_left C)
    fun d => norm_apply_cliffordInnerPowerKernel_le hG d x).hasSum

/-- **`F(G)` is of exponential type `R`**: `|F(G)(x)| ≤ C e^{R|x|}`. -/
theorem norm_fourierBorelSeries_le (hG : IsFischerExpType R C G) (x : EuclideanPoint m) :
    ‖𝔈 (fourierBorelSeries G x)‖ ≤ C * Real.exp (R * euclideanNorm x) := by
  rw [fourierBorelSeries, LinearEquiv.apply_symm_apply]
  refine tsum_of_norm_bounded ?_ fun d => norm_apply_cliffordInnerPowerKernel_le hG d x
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (R * euclideanNorm x)
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.mul_left C

/-- The degree-`d` term of `G_u[E(x, u)]`: `|G_u[E_d(x, u)]| ≤ C (R|x|)ᵈ/d!`. -/
theorem norm_apply_fischerExp_le (hm : 0 < m) (hG : IsFischerExpType R C G) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (d : ℕ) (x : EuclideanPoint m) :
    ‖𝔈 (G d (polynomialCliffordConj (fischerExpKernel m d x)))‖ ≤
      C * ((R * euclideanNorm x) ^ d / d.factorial) := by
  have hx := euclideanNorm_nonneg x
  have hB := Real.sqrt_le_sqrt (fischerScalarForm_fischerExpKernel_le hm d x)
  rw [Real.sqrt_sq (by positivity), ← fischerScalarForm_polynomialCliffordConj] at hB
  refine (hG d _ (polynomialCliffordConj_mem_homogeneous
    ((mem_homogeneousMonogenicSubmodule _).mp (fischerExpKernel_mem hm d x)).1)).trans ?_
  calc C * (R ^ d * (√(fischerScalarForm m (polynomialCliffordConj (fischerExpKernel m d x))
        (polynomialCliffordConj (fischerExpKernel m d x))) / √(d.factorial : ℝ)))
      ≤ C * (R ^ d * (euclideanNorm x ^ d / √(d.factorial : ℝ) / √(d.factorial : ℝ))) := by
        gcongr
    _ = _ := by
        rw [div_div, Real.mul_self_sqrt (by positivity), mul_pow]
        ring

/-- **`G_u[E(x, u)] = ∑_d G_u[E_d(x, u)]` converges**, and is of exponential type `R`. -/
theorem summable_apply_fischerExp (hm : 0 < m) (hG : IsFischerExpType R C G) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (x : EuclideanPoint m) :
    Summable (fun d => 𝔈 (G d (polynomialCliffordConj (fischerExpKernel m d x)))) ∧
      ‖∑' d, 𝔈 (G d (polynomialCliffordConj (fischerExpKernel m d x)))‖ ≤
        C * Real.exp (R * euclideanNorm x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (R * euclideanNorm x)
  rw [← Real.exp_eq_exp_ℝ] at h
  exact ⟨Summable.of_norm_bounded (h.mul_left C).summable
      fun d => norm_apply_fischerExp_le hm hG hC hR d x,
    tsum_of_norm_bounded (h.mul_left C) fun d => norm_apply_fischerExp_le hm hG hC hR d x⟩

/-- **[Som08, p. 696], summed in the degree**: for `G` of exponential type and `M(G) = G − ∂ᵤG₁`
its monogenic part, `𝓕[M(G)](x) = ∑_d M(G)_u[⟨x, u⟩ᵈ/d!]` converges to `G_u[E(x, u)] =
∑_d G_u[E_d(x, u)]`. -/
theorem hasSum_fourierBorel_monogenicPart (hm : 0 < m) (hG : IsFischerExpType R C G)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (G₁ : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (h₁ : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      G (d + 1) (polynomialRightPosition f) -
        functionalDirac G₁ (d + 1) (polynomialRightPosition f) = 0)
    (x : EuclideanPoint m) :
    HasSum (fun d => 𝔈 (cliffordPolynomialRealize m
        (fourierBorelPolynomial (G d - functionalDirac G₁ d) d) x))
      (∑' d, 𝔈 (G d (polynomialCliffordConj (fischerExpKernel m d x)))) := by
  have h := ((summable_apply_fischerExp hm hG hC hR x).1).hasSum
  refine h.congr_fun fun d => ?_
  obtain ⟨e₁, e₂, e₃⟩ := fourierBorel_monogenicPart hm G G₁ h₁ d x
  rw [e₁, e₂, e₃]

/-! ## The dual Fischer decomposition, summed in `k` -/

/-- `(∂ᵤᵏ Mₖ(G))_d[p] = ⟨p̄, xᵏ Nₖ⟩` for `k ≤ d`, `Nₖ` the `k`-th Fischer component of `F_d(G)`. -/
theorem functionalDirac_iterate_dualFischerComponent_apply
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    {k d : ℕ} (hk : k ≤ d) {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m d) :
    (functionalDirac^[k] (dualFischerComponent G k)) d p =
      cliffordFischerInner (polynomialCliffordConj p) (polynomialPositionPower k
        (fischerComponents m d (fourierBorelPolynomial (G d) d) k)) := by
  rw [functionalDirac_iterate_apply (B := fun j => ((-1 : ℝ) ^ k) •
    fischerComponents m (j + k) (fourierBorelPolynomial (G (j + k)) (j + k)) k)
    (fun j p _ => rfl) k hp, ite_eq_left hk, Nat.sub_add_cancel hk,
    ← polynomialPositionPowerLinearMap_apply, map_smul, smul_smul, ← mul_pow,
    show ((-1 : ℝ) * -1) = 1 by norm_num, one_pow, one_smul, polynomialPositionPowerLinearMap_apply]

private theorem dualFischerTerm_eq_zero
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    {k d : ℕ} (hk : d < k) {p : CliffordPolynomial m}
    (hp : p ∈ homogeneousCliffordSubmodule m d) :
    (functionalDirac^[k] (dualFischerComponent G k)) d p = 0 := by
  rw [functionalDirac_iterate_apply (B := fun j => ((-1 : ℝ) ^ k) •
    fischerComponents m (j + k) (fourierBorelPolynomial (G (j + k)) (j + k)) k)
    (fun j p _ => rfl) k hp, ite_eq_right (by omega)]

/-- **The transform of a functional of exponential type is small in the Fischer norm**:
`‖F_d(G)‖ ≤ C Rᵈ/√d!`. -/
theorem sqrt_fischerScalarForm_fourierBorelPolynomial_le (hG : IsFischerExpType R C G)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (d : ℕ) :
    √(fischerScalarForm m (fourierBorelPolynomial (G d) d) (fourierBorelPolynomial (G d) d)) ≤
      C * (R ^ d / √(d.factorial : ℝ)) := by
  set F := fourierBorelPolynomial (G d) d
  have hF := fourierBorelPolynomial_mem (G d) d
  have hGF := apply_eq_cliffordFischerInner_fourierBorelPolynomial (G d)
    (polynomialCliffordConj_mem_homogeneous hF)
  rw [polynomialCliffordConj_polynomialCliffordConj] at hGF
  have h1 : fischerScalarForm m F F ≤ C * (R ^ d * (√(fischerScalarForm m F F) /
      √(d.factorial : ℝ))) := by
    have h := hG d _ (polynomialCliffordConj_mem_homogeneous hF)
    rw [hGF, fischerScalarForm_polynomialCliffordConj] at h
    exact (cliffordScalarCoord_le _).trans h
  set s := √(fischerScalarForm m F F)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = fischerScalarForm m F F := Real.mul_self_sqrt (fischerScalarForm_self_nonneg F)
  have ha : 0 ≤ C * (R ^ d / √(d.factorial : ℝ)) := by positivity
  rw [← hss, show C * (R ^ d * (s / √(d.factorial : ℝ))) = C * (R ^ d / √(d.factorial : ℝ)) * s by
    ring] at h1
  nlinarith

/-- **The Fischer-component estimate of the dual Fischer decomposition**: for `G` of exponential
type `R`, `|(∂ᵤᵏ Mₖ(G))_d[p]| ≤ c_m C Rᵈ ‖p‖/√d!`, uniformly in `k`. -/
theorem norm_dualFischerTerm_le (hm : 0 < m) (hG : IsFischerExpType R C G) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (k : ℕ) {d : ℕ} {p : CliffordPolynomial m}
    (hp : p ∈ homogeneousCliffordSubmodule m d) :
    ‖𝔈 ((functionalDirac^[k] (dualFischerComponent G k)) d p)‖ ≤
      fischerPairingConst m * C * (R ^ d * (√(fischerScalarForm m p p) / √(d.factorial : ℝ))) := by
  have hc := fischerPairingConst_nonneg (m := m)
  by_cases hk : k ≤ d
  · rw [functionalDirac_iterate_dualFischerComponent_apply G hk hp]
    refine (norm_cliffordFischerInner_le _ _).trans ?_
    rw [fischerScalarForm_polynomialCliffordConj]
    have hspec := fischerComponents_spec hm (fourierBorelPolynomial_mem (G d) d)
    have hpiece := Real.sqrt_le_sqrt (fischerScalarForm_le_of_pieces hspec.1 hk)
    rw [← hspec.2] at hpiece
    have hF := sqrt_fischerScalarForm_fourierBorelPolynomial_le hG hC hR d
    calc fischerPairingConst m * (√(fischerScalarForm m p p) * √(fischerScalarForm m
          (polynomialPositionPower k (fischerComponents m d (fourierBorelPolynomial (G d) d) k))
          (polynomialPositionPower k (fischerComponents m d (fourierBorelPolynomial (G d) d) k))))
        ≤ fischerPairingConst m * (√(fischerScalarForm m p p) * (C * (R ^ d / √(d.factorial : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpiece.trans hF)
            (Real.sqrt_nonneg _)) hc
      _ = _ := by ring
  · rw [dualFischerTerm_eq_zero G (not_le.mp hk) hp, map_zero, norm_zero]
    positivity

/-- **[Som08, p. 696], the dual Fischer decomposition as a convergent series**:
`G[f] = ∑ₖ (∂ᵤᵏ Mₖ(G))[f]` for `G` of exponential type `R` and `f = ∑_d f_d` with
`∑_d (d + 1) Rᵈ ‖f_d‖/√d! < ∞`, every functional acting on `f` by the series of its actions on the
homogeneous parts `f_d`. -/
theorem hasSum_dualFischer (hm : 0 < m) (hG : IsFischerExpType R C G) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {f : ℕ → CliffordPolynomial m} (hf : ∀ d, f d ∈ homogeneousCliffordSubmodule m d)
    (hsum : Summable fun d : ℕ =>
      ((d : ℝ) + 1) * (R ^ d * (√(fischerScalarForm m (f d) (f d)) / √(d.factorial : ℝ)))) :
    HasSum (fun k => ∑' d, 𝔈 ((functionalDirac^[k] (dualFischerComponent G k)) d (f d)))
      (∑' d, 𝔈 (G d (f d))) := by
  set a : ℕ → ℝ := fun d => R ^ d * (√(fischerScalarForm m (f d) (f d)) / √(d.factorial : ℝ))
    with ha_def
  set c := fischerPairingConst m * C
  set T : ℕ × ℕ → EuclideanCliffordCoordinates m := fun q =>
    𝔈 ((functionalDirac^[q.2] (dualFischerComponent G q.2)) q.1 (f q.1)) with hT
  have hc : 0 ≤ c := mul_nonneg fischerPairingConst_nonneg hC
  have ha : ∀ d, 0 ≤ a d := fun d => by positivity
  -- the bound, indexed by `(d, k)`
  set b : ℕ × ℕ → ℝ := fun q => if q.2 ≤ q.1 then c * a q.1 else 0 with hb_def
  have hb0 : 0 ≤ b := fun q => by
    simp only [hb_def, Pi.zero_apply]
    split_ifs
    · exact mul_nonneg hc (ha _)
    · exact le_rfl
  have hbrow : ∀ d, HasSum (fun k => b (d, k)) (((d : ℝ) + 1) * (c * a d)) := fun d => by
    have h : HasSum (fun k : ℕ => b (d, k)) (∑ k ∈ range (d + 1), b (d, k)) :=
      hasSum_sum_of_ne_finset_zero
      fun k hk => by
        simp only [hb_def, Finset.mem_range, not_lt] at hk ⊢
        split_ifs with h
        · omega
        · rfl
    convert h using 1
    rw [Finset.sum_congr rfl fun k hk => (show b (d, k) = c * a d by
        simp [hb_def, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hbs : Summable b := (summable_prod_of_nonneg hb0).2 ⟨fun d => (hbrow d).summable, by
    simp only [fun d => (hbrow d).tsum_eq]
    exact (hsum.mul_left c).congr fun d => by simp only [ha_def]; ring⟩
  have hTs : Summable T := Summable.of_norm_bounded hbs fun q => by
    simp only [hT, hb_def]
    split_ifs with hk
    · exact norm_dualFischerTerm_le hm hG hC hR q.2 (hf q.1)
    · rw [dualFischerTerm_eq_zero G (not_le.mp hk) (hf q.1), map_zero, norm_zero]
  -- the columns: `∑ₖ T(d, k) = G_d[f_d]`
  have hcol : ∀ d, HasSum (fun k => T (d, k)) (𝔈 (G d (f d))) := fun d => by
    have h : HasSum (fun k : ℕ => T (d, k)) (∑ k ∈ range (d + 1), T (d, k)) :=
      hasSum_sum_of_ne_finset_zero
      fun k hk => by
        simp only [hT, Finset.mem_range, not_lt] at hk ⊢
        rw [dualFischerTerm_eq_zero G (by omega) (hf d), map_zero]
    convert h using 1
    rw [(dualFischer_decomposition hm G).2 d (f d) (hf d), map_sum]
  have htot : HasSum T (∑' d, 𝔈 (G d (f d))) := by
    have h := hTs.hasSum.prod_fiberwise fun d => hcol d
    rw [h.tsum_eq]
    exact hTs.hasSum
  -- the rows, summed over `d`
  have hTs' : Summable (T ∘ Equiv.prodComm ℕ ℕ) := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hTs
  have htot' := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr htot
  exact htot'.prod_fiberwise fun k => (hTs'.prod_factor k).hasSum

/-! ## `∂ᵤ𝒜'(K)` is closed -/

/-- **The image of `∂ᵤ` is closed** for pointwise convergence on the polynomials: a pointwise limit
of degree-wise functionals `∂ᵤHᵢ` is some `∂ᵤH`; no carrier `K` is asked of `Hᵢ`, nor shown for
`H`, so this is the closedness of `∂ᵤ𝒜'(K)` only up to the carrier of the primitive. -/
theorem exists_functionalDirac_of_tendsto (hm : 0 < m) {ι : Type*} {l : Filter ι} [l.NeBot]
    {Gs : ι → ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hlim : ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d,
      Tendsto (fun i => 𝔈 (Gs i d p)) l (𝓝 (𝔈 (G d p))))
    (hGs : ∀ i, ∃ H : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m]
        EuclideanCliffordAlgebra m,
      ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, Gs i d p = functionalDirac H d p) :
    ∃ H : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m,
      ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, G d p = functionalDirac H d p := by
  refine (forall_rightMonogenic_eq_zero_iff hm G).mp fun d f hf => ?_
  have hfd := ((mem_homogeneousRightMonogenicSubmodule f).mp hf).1
  have h0 : ∀ i, 𝔈 (Gs i d f) = 0 := fun i => by
    rw [(forall_rightMonogenic_eq_zero_iff hm (Gs i)).mpr (hGs i) d f hf, map_zero]
  have h := tendsto_nhds_unique (hlim d f hfd) (by simp only [h0]; exact tendsto_const_nhds)
  exact (euclideanCliffordCoordinateEquiv m).injective (by rw [h, map_zero])

end CliffordAnalysis
