/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.ParavectorSphericalDerivative
public import CliffordAnalysis.GeneralizedPower.SliceHarmonicity
public import ClassicalAnalysis.SphericalHarmonics.ZonalLadderChebyshev
public import ClassicalAnalysis.SphericalHarmonics.SolidZonalLaplacian

/-!
# Zonal harmonics from the powers of `x y^c`: the Fueter principle

The Clifford statements of [ADW21, §4, pp. 17–18, and §5, pp. 19–21], assembled from the scalar
computations of `ClassicalAnalysis/SphericalHarmonics/SolidZonalLaplacian.lean` and
`ZonalLadderChebyshev.lean` and the paravector algebra of `ParavectorProductPowers.lean`.
Paravectors `x, y ∈ ℝ^{n+1}` are points of `EuclideanSpace ℝ (Fin (n + 1))`, read in `ℝ_n` as
`ckParavector (ckSpaceEquiv n x)`; `q = x y^c` is `paravectorMulConj x y`, `Δ` is mathlib's
Laplacian, `Δ_y Δ_x` is `laplacianXY`, the Kelvin inversion `K` of (1.4) is `realKelvin`, and the
paper's `y = 1` is `e₀ = EuclideanSpace.single 0 1`.

* **Theorem 4.5** (`laplacianXY_iterate_cliffordScalarCoord_paravectorMulConj_pow`): for
  `n = 2m + 1`, `m ≥ 1`, `(Δ_y Δ_x)^m ((xy^c)^{k+2m})₀ = ½ β̂_k^m Z_k^m(x, y)` with `β̂` of (3.2),
  from Corollary 3.6 and `((xy^c)^p)₀ = (|x||y|)^p T_p(w)`.  The printed (4.5) names `β̃` (of
  Corollary 3.5) where the text after it says `β̂`; the formula holds with `β̂`.
* **Remark 4.6** (`laplacian_iterate_cliffordScalarCoord_ckParavector_pow`, `m = 1`:
  `laplacian_cliffordScalarCoord_ckParavector_pow_add_two`):
  `Δ_x^m (x^{k+2m})₀ = ½ (−1)^m 4^m (k + 2m)/(k + m) (m!)² Z_k^m(x, 1)`.
* **(4.4)** for `n = 3` in the slice model of `SliceSphericalValue.lean`
  (`smoothCKLaplacian_cliffordScalarCoord_ckParavector_pow_add_two`):
  `Δ_4 (x^{k+2})₀ = Δ_4 (x^{k+2})°_s = −2 (∂_c x^{k+2})'_s = −2(k + 2)(x^{k+1})'_s
  = −2 (k + 2)/(k + 1) Z_k^1(x, 1)`.  The printed middle term `−2(k + 2)(x^k)'_s` is wrong (it is
  `0` at `k = 0`; `not_forall_sphericalDerivative_smoothCKTimeDerivative_printed`).
* **The facts of Perotti quoted on p. 17**, `n = 3` for the paper, every `n` here:
  (1) `k (x^k)'_s = Z^1_{k−1}(x, 1)` (`natCast_add_one_smul_sphericalDerivative_ckParavector_pow`,
  with `sphericalDerivative_ckParavector_pow_succ`); (2) for `|y| = 1`,
  `Z^1_{k−1}(x, y) = Z^1_{k−1}(xy^{−1}, 1) = Z^1_{k−1}(xy^c, 1) = k [xy^c − yx^c]^{−1}[(xy^c)^k −
  (yx^c)^k]` (`solidZonal_one_eq_cliffordZonalOne`), where `Z^1_j(z, 1)` at `z ∈ ℝ_n` is
  `(j + 1) C¹_j(z₀/|z|) |z|^j`, `|z|² = (z z^c)₀` (`cliffordZonalOne`, which is (1.13) at
  `y = 1` on paravectors); the printed last member divides by `k` instead of multiplying
  (`not_forall_cliffordZonalOne_eq_inv_smul_paravectorSphericalDerivative_printed`);
  (3) `x^k = Z^1_k(x, 1)/(k + 1) + (x − 2x₀)/k Z^1_{k−1}(x, 1)`
  (`ckParavector_pow_succ_eq_solidZonal`), from the display in the proof of Lemma B.3,
  `(xy^c)^k = Z^1_k/(k + 1) − yx^c Z^1_{k−1}/k` (`paravectorMulConj_pow_succ_eq_solidZonal_sub`).
* **Theorem 5.1, corrected**, odd `n = 2m + 1`, `m ≥ 1`
  (`realKelvin_laplacian_iterate_cliffordScalarCoord_inverse_pow`): for `x, y ≠ 0`, `k ≥ 1`,
  `K[Δ^m ((xy^{−1})^{−k})₀](x) = (−4)^m (m!)² k/(2k + n − 1) Z_k^m(x, y)`; the printed
  `(n − 1)! i^{n−1}` fails (`not_forall_realKelvin_laplacian_iterate_cliffordScalarCoord_printed`).
  For `n = 1` (Remark 5.2, (1.17)):
  `K[((xy^{−1})^{−k})₀](x) = ((xy^c)^k)₀ = k/(2k) Z_k^0(x, y)`
  (`realKelvin_cliffordScalarCoord_inverse_pow_of_one`).
* **Theorem 5.3, corrected** (`laplacianXY_iterate_cliffordScalarCoord_pow_eq_realKelvin`):
  `(Δ_y Δ_x)^m ((xy^c)^{k+2m})₀ = η_k^m K[Δ_x^m ((xy^{−1})^{−k})₀]` with
  `η_k^m = 4^m (k + 2m) m! Γ(k + 2m + 1)/(k Γ(k + m + 1))`; the printed
  `4^{2m}(k + 2m)Γ(m + 1)³Γ(k + 2m + 1)/(k (2m)! Γ(k + m + 1))` is `4^m (m!)²/(2m)!` times too
  large (`not_forall_laplacianXY_iterate_cliffordScalarCoord_pow_eq_realKelvin_printed`).
  Remark 5.4 (`m = 0`) is the case `n = 1` above.
* **Remark 5.5, corrected** (`laplacian_iterate_cliffordScalarCoord_pow_eq_realKelvin`,
  `m = 1`, `y = 1`: `laplacian_cliffordScalarCoord_ckParavector_pow_eq_realKelvin`): for `|y| = 1`,
  `Δ_x^m ((xy^c)^{k+2m})₀ = (k + 2m)/k K[Δ^m ((xy^c)^{−k})₀]`, and `Δ(x^{k+2})₀ =
  (k + 2)/k K[Δ(x^{−k})₀]` in `ℝ⁴`; the printed `4^m (k + 2m)(m!)²/(k (2m)!)` and `2(k + 2)/k`
  fail (`not_forall_laplacian_iterate_cliffordScalarCoord_pow_eq_realKelvin_printed`,
  `not_forall_laplacian_cliffordScalarCoord_ckParavector_pow_eq_realKelvin_printed`).

Negative powers are written with `Ring.inverse`; `((xy^{−1})^{−k})₀` is
`((xy^{−1})^{−1})^k` read through `cliffordScalarCoord_ring_inverse_mul_ring_inverse_pow_eq`
(`= |y|^{2k} |x|^{−k}|y|^{−k} T_k(w)`, also at `x = 0`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis InnerProductSpace Polynomial Laplacian Set Complex ComplexConjugate
open scoped Nat

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## `y = 1`: the paravector `x` as `x e₀^c` -/

/-- **`x 1^c = x`**: `q = x e₀^c` is the paravector `x`. -/
theorem paravectorMulConj_single_zero_right (x : EuclideanSpace ℝ (Fin (n + 1))) :
    paravectorMulConj x (EuclideanSpace.single 0 1) = ckParavector (ckSpaceEquiv n x) := by
  rw [paravectorMulConj, ckSpaceEquiv_single_zero]
  simp [ckParavectorConj]

/-- **`1 x^c = x^c`**: `e₀ x^c` is the conjugate paravector. -/
theorem paravectorMulConj_single_zero_left (x : EuclideanSpace ℝ (Fin (n + 1))) :
    paravectorMulConj (EuclideanSpace.single 0 1) x =
      ckParavector (ckConjMap (ckSpaceEquiv n x)) := by
  rw [paravectorMulConj, ckSpaceEquiv_single_zero]
  simp [ckParavector, ckParavectorConj, ckConjMap_apply, sub_eq_add_neg]

private theorem norm_single_zero :
    ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
  simp

private theorem single_zero_ne_zero :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_single_zero]
  exact one_ne_zero

private theorem inner_single_zero (x : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ x (EuclideanSpace.single 0 1) = x 0 := by
  simp [EuclideanSpace.inner_single_right]

private theorem finrank_eq {m : ℕ} (hn : n = 2 * m + 1) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = 2 * m + 2 := by
  rw [finrank_euclideanSpace_fin]
  omega

/-! ## Theorem 4.5 and Remark 4.6 -/

/-- **Theorem 4.5** [ADW21, Theorem 4.5, (4.5), p. 18]: for `n = 2m + 1`, `m ≥ 1`, and all
paravectors `x, y ∈ ℝ^{n+1}`, `(Δ_y Δ_x)^m ((xy^c)^{k+2m})₀ = ½ β̂_k^m Z_k^m(x, y)` with `β̂` of
(3.2) (the printed (4.5) writes `β̃`, the text `β̂`). -/
theorem laplacianXY_iterate_cliffordScalarCoord_paravectorMulConj_pow {m : ℕ}
    (hn : n = 2 * m + 1) (hm : 1 ≤ m) (k : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    (laplacianXY^[m] (fun x y => cliffordScalarCoord n (paravectorMulConj x y ^ (k + 2 * m)))) x y =
      1 / 2 * ((-1) ^ m * 4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 *
        Real.Gamma (k + 2 * m + 1) / ((k + m) * Real.Gamma (k + m + 1))) * solidZonal m k x y := by
  simp only [cliffordScalarCoord_paravectorMulConj_pow]
  exact laplacianXY_iterate_solidChebyshev hm (finrank_eq hn) k x y

/-- **Remark 4.6** [ADW21, Remark 4.6, p. 18]: for `n = 2m + 1`, `m ≥ 1`,
`Δ_x^m (x^{k+2m})₀ = ½ (−1)^m 4^m (k + 2m)/(k + m) (m!)² Z_k^m(x, 1)`. -/
theorem laplacian_iterate_cliffordScalarCoord_ckParavector_pow {m : ℕ} (hn : n = 2 * m + 1)
    (hm : 1 ≤ m) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (laplacian^[m] (fun x => cliffordScalarCoord n (ckParavector (ckSpaceEquiv n x) ^ (k + 2 * m))))
        x =
      1 / 2 * ((-1) ^ m * 4 ^ m * ((k + 2 * m) / (k + m)) * (m ! : ℝ) ^ 2) *
        solidZonal m k x (EuclideanSpace.single 0 1) := by
  simp only [← paravectorMulConj_single_zero_right, cliffordScalarCoord_paravectorMulConj_pow]
  exact laplacian_iterate_solidChebyshev hm (finrank_eq hn) k norm_single_zero x

/-- **Remark 4.6 at `m = 1`** [ADW21, Remark 4.6 and the end of (4.4), pp. 17–18]: in `ℝ⁴`,
`Δ (x^{k+2})₀ = −2 (k + 2)/(k + 1) Z_k^1(x, 1)`. -/
theorem laplacian_cliffordScalarCoord_ckParavector_pow_add_two (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (3 + 1))) :
    Δ (fun x => cliffordScalarCoord 3 (ckParavector (ckSpaceEquiv 3 x) ^ (k + 2))) x =
      -2 * ((k + 2) / (k + 1)) * solidZonal 1 k x (EuclideanSpace.single 0 1) := by
  have h := laplacian_iterate_cliffordScalarCoord_ckParavector_pow (n := 3) (m := 1) rfl le_rfl k x
  rw [Function.iterate_one, show k + 2 * 1 = k + 2 from rfl] at h
  rw [h]
  push_cast
  ring

/-! ## Slice regularity of the powers -/

/-- `xᵏ` is slice preserving on `ℝ^{n+1}`: the slice function of `zᵏ` [ADW21, §1.1.2, p. 4]. -/
theorem isSlicePreservingOn_ckParavector_pow (k : ℕ) :
    IsSlicePreservingOn (fun p : ℝ × EuclideanPoint n => ckParavector p ^ k) univ :=
  ⟨fun z => z ^ k, (differentiable_pow k).differentiableOn, fun z _ => by simp [map_pow],
    fun p hp => by
      rw [sliceExtension_eq_smoothAxial (fun z _ => by simp [map_pow]) hp,
        smoothAxial_holA_holB_pow]⟩

/-- A slice preserving function is slice regular, with the stem `F e_∅`. -/
theorem IsSlicePreservingOn.isSliceRegularOn {D : Set ℂ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsSlicePreservingOn f D) :
    IsSliceRegularOn f D := by
  classical
  obtain ⟨F, hFd, hFc, hfF⟩ := hf
  refine ⟨fun A => if A = ∅ then F else 0, fun A => ?_, fun p hp => ?_⟩
  · by_cases hA : A = ∅
    · simp only [hA, ↓reduceIte]
      exact ⟨hFd, hFc⟩
    · simp only [hA, ↓reduceIte]
      exact ⟨differentiableOn_const 0, fun z _ => by simp⟩
  · rw [hfF hp, sliceFunction, Finset.sum_eq_single ∅]
    · simp [euclideanCliffordBasis_empty]
    · intro A _ hA
      simp [hA, sliceExtension]
    · simp

private theorem mem_axialSliceDomain_univ (p : ℝ × EuclideanPoint n) :
    p ∈ axialSliceDomain (univ : Set ℂ) :=
  mem_univ _

/-- `f'_s` is real-linear in `f`. -/
private theorem sphericalDerivative_const_smul (c : ℝ)
    (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    sphericalDerivative (fun q => c • f q) p = c • sphericalDerivative f p := by
  by_cases hp : p.2 = 0
  · rw [sphericalDerivative_of_eq_zero _ hp, sphericalDerivative_of_eq_zero _ hp]
    simp only [smoothCKTimeDerivative, map_smul]
    rw [← map_smul]
    congr 1
    funext s
    simp only [Pi.smul_apply, smul_eq_mul]
    exact deriv_const_mul_field c
  · rw [sphericalDerivative_of_ne _ hp, sphericalDerivative_of_ne _ hp, ← smul_sub, mul_smul_comm,
      smul_comm]

/-! ## The spherical derivative of `xᵏ` -/

/-- **`(x^{k+1})'_s = (|x|)ᵏ C¹_k(x₀/|x|)`**, `= Z^1_k(x, 1)/(k + 1)`, on all of `ℝ^{n+1}`, the axis
included [ADW21, p. 17, and Lemma B.1 at `y = 1`, p. 23]. -/
theorem sphericalDerivative_ckParavector_pow_succ (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    sphericalDerivative (fun q => ckParavector q ^ (k + 1)) (ckSpaceEquiv n x) =
      solidGegenbauer 1 k x (EuclideanSpace.single 0 1) • 1 := by
  by_cases hp : (ckSpaceEquiv n x).2 = 0
  · rw [sphericalDerivative_of_eq_zero _ hp, smoothCKTimeDerivative_ckParavector_pow,
      Nat.add_sub_cancel]
    beta_reduce
    have hX : ckParavector (ckSpaceEquiv n x) = (x 0) • (1 : EuclideanCliffordAlgebra n) := by
      simp only [ckParavector, hp, map_zero, add_zero, Algebra.algebraMap_eq_smul_one]
      rfl
    have hn : ‖x‖ ^ 2 = x 0 ^ 2 := by
      rw [← ckNormSq_ckSpaceEquiv, ckNormSq, hp]
      simp [euclideanNormSq]
    rw [hX, _root_.smul_pow, one_pow, solidGegenbauer_eq_weightedHomogenization, inner_single_zero,
      norm_single_zero, one_pow, mul_one, hn]
    have hw := weightedHomogenization_gegenbauerPolynomial_mul_sq 1 k (x 0) 1
    rw [mul_one] at hw
    rw [hw, gegenbauerPolynomial_one_eq_chebyshev_U, Chebyshev.U_eval_one,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    ring
  · have hu : IsUnit (paravectorMulConj x (EuclideanSpace.single 0 1) -
        paravectorMulConj (EuclideanSpace.single 0 1) x) := by
      rw [isUnit_paravectorMulConj_sub_iff, inner_single_zero, norm_single_zero, one_pow, mul_one,
        ← ckNormSq_ckSpaceEquiv, ckNormSq]
      have := euclideanNormSq_pos hp
      simp only [ckSpaceEquiv_apply] at this ⊢
      linarith
    have h := paravectorSphericalDerivative_succ hu k
    rw [paravectorSphericalDerivative, paravectorMulConj_single_zero_right,
      paravectorMulConj_single_zero_left] at h
    rw [sphericalDerivative_eq_ring_inverse _ hp, h, solidZonal, Algebra.algebraMap_eq_smul_one]
    congr 1
    field_simp

/-- **Perotti's (1)** [ADW21, p. 17], `k ≥ 1` (written `k + 1`), every `n`:
`k (xᵏ)'_s = Z^1_{k−1}(x, 1)`. -/
theorem natCast_add_one_smul_sphericalDerivative_ckParavector_pow (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ((k : ℝ) + 1) • sphericalDerivative (fun q => ckParavector q ^ (k + 1)) (ckSpaceEquiv n x) =
      solidZonal 1 k x (EuclideanSpace.single 0 1) • 1 := by
  rw [sphericalDerivative_ckParavector_pow_succ, smul_smul, solidZonal, div_one]

/-! ## (4.4) -/

/-- **(4.4)** of [ADW21, p. 18], corrected, in `ℝ⁴` (`n = 3`) and the slice model:
`Δ_4 (x^{k+2})₀ = Δ_4 (x^{k+2})°_s = −2 (∂_c x^{k+2})'_s = −2(k + 2)(x^{k+1})'_s
= −2 (k + 2)/(k + 1) Z_k^1(x, 1)`, at every point; the printed third member has `(xᵏ)'_s`. -/
theorem smoothCKLaplacian_cliffordScalarCoord_ckParavector_pow_add_two (k : ℕ)
    (p : ℝ × EuclideanPoint 3) :
    smoothCKLaplacian (fun q => cliffordScalarCoord 3 (ckParavector q ^ (k + 2)) •
        (1 : EuclideanCliffordAlgebra 3)) p =
      smoothCKLaplacian (sphericalValue fun q => ckParavector q ^ (k + 2)) p ∧
    smoothCKLaplacian (sphericalValue fun q => ckParavector q ^ (k + 2)) p =
      (-2 : ℝ) • sphericalDerivative (smoothCKTimeDerivative fun q => ckParavector q ^ (k + 2)) p ∧
    (-2 : ℝ) • sphericalDerivative (smoothCKTimeDerivative fun q => ckParavector q ^ (k + 2)) p =
      (-2 * ((k : ℝ) + 2)) • sphericalDerivative (fun q => ckParavector q ^ (k + 1)) p ∧
    (-2 * ((k : ℝ) + 2)) • sphericalDerivative (fun q => ckParavector q ^ (k + 1)) p =
      (-2 * (((k : ℝ) + 2) / ((k : ℝ) + 1)) *
        solidZonal 1 k ((ckSpaceEquiv 3).symm p) (EuclideanSpace.single 0 1)) • 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1
    funext q
    exact (sphericalValue_eq_cliffordScalarCoord (isSlicePreservingOn_ckParavector_pow (k + 2))
      (mem_axialSliceDomain_univ q)).symm
  · rw [smoothCKLaplacian_sphericalValue isOpen_univ (fun _ _ => mem_univ _)
      (isSlicePreservingOn_ckParavector_pow (k + 2)).isSliceRegularOn
      (mem_axialSliceDomain_univ p)]
    norm_num
  · rw [smoothCKTimeDerivative_ckParavector_pow, show k + 2 - 1 = k + 1 from rfl]
    simp only [← Nat.cast_smul_eq_nsmul ℝ]
    rw [sphericalDerivative_const_smul, smul_smul]
    push_cast
    ring_nf
  · have h := sphericalDerivative_ckParavector_pow_succ k ((ckSpaceEquiv 3).symm p)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [h, smul_smul, solidZonal]
    congr 1
    push_cast
    field_simp

/-- **The printed middle of (4.4) is false** [ADW21, (4.4), p. 18]: `−2(∂_c x^{k+2})'_s =
−2(k + 2)(xᵏ)'_s` fails at `k = 0`, where `(x⁰)'_s = 0` but `−2(∂_c x²)'_s = −4`. -/
theorem not_forall_sphericalDerivative_smoothCKTimeDerivative_printed :
    ¬ ∀ (k : ℕ) (p : ℝ × EuclideanPoint 3),
      (-2 : ℝ) • sphericalDerivative (smoothCKTimeDerivative fun q => ckParavector q ^ (k + 2)) p =
        (-2 * ((k : ℝ) + 2)) • sphericalDerivative (fun q => ckParavector q ^ k) p := by
  intro h
  have h0 := h 0 0
  have hc := smoothCKLaplacian_cliffordScalarCoord_ckParavector_pow_add_two 0 0
  rw [hc.2.2.1, hc.2.2.2] at h0
  have hz : sphericalDerivative (fun q : ℝ × EuclideanPoint 3 => ckParavector q ^ 0) 0 = 0 := by
    rw [sphericalDerivative_of_eq_zero _ rfl]
    simp [smoothCKTimeDerivative]
    rfl
  rw [hz, smul_zero, solidZonal, map_zero, solidGegenbauer_one_zero] at h0
  norm_num at h0

/-! ## Perotti's (2): `Z^1` at a point of `ℝ_n` -/

/-- **`Z^1_k(z, 1)` at `z ∈ ℝ_n`** [ADW21, p. 17]: `(k + 1) C¹_k(z₀/|z|) |z|ᵏ` with
`|z| = √((z z^c)₀)`, the formula (1.13) of `Z^1_k(x, 1)` read at `z` in place of the paravector
`x` (`cliffordZonalOne_ckParavector`). -/
def cliffordZonalOne (k : ℕ) (z : EuclideanCliffordAlgebra n) : ℝ :=
  ((k : ℝ) + 1) * ((gegenbauerPolynomial 1 k).eval (cliffordScalarCoord n z /
      Real.sqrt (cliffordScalarCoord n (z * cliffordConj z))) *
    Real.sqrt (cliffordScalarCoord n (z * cliffordConj z)) ^ k)

/-- `Z^1_k(xy^c, 1) = Z^1_k(x, y)` for all paravectors `x`, `y`. -/
theorem cliffordZonalOne_paravectorMulConj (k : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordZonalOne k (paravectorMulConj x y) = solidZonal 1 k x y := by
  rw [cliffordZonalOne, paravectorMulConj_mul_cliffordConj, cliffordScalarCoord_paravectorMulConj,
    Algebra.algebraMap_eq_smul_one, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one,
    show ‖x‖ ^ 2 * ‖y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 by ring,
    Real.sqrt_sq (by positivity), solidZonal, solidGegenbauer, div_one]

/-- `Z^1_k(x, 1)` of `cliffordZonalOne` at a paravector is the zonal harmonic `Z^1_k(x, e₀)`. -/
theorem cliffordZonalOne_ckParavector (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordZonalOne k (ckParavector (ckSpaceEquiv n x)) =
      solidZonal 1 k x (EuclideanSpace.single 0 1) := by
  rw [← paravectorMulConj_single_zero_right, cliffordZonalOne_paravectorMulConj]

/-- **Perotti's (2)** [ADW21, p. 17], corrected, `k ≥ 1` (written `k + 1`), every `n`: for
`|y| = 1`, `Z^1_k(x, y) = Z^1_k(xy^{−1}, 1) = Z^1_k(xy^c, 1)`, and, where `xy^c − yx^c` is
invertible, `Z^1_k(xy^c, 1) = (k + 1)[xy^c − yx^c]^{−1}[(xy^c)^{k+1} − (yx^c)^{k+1}]`; the paper
divides by `k + 1`. -/
theorem solidZonal_one_eq_cliffordZonalOne {x y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1)
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    solidZonal 1 k x y = cliffordZonalOne k
        (ckParavector (ckSpaceEquiv n x) * Ring.inverse (ckParavector (ckSpaceEquiv n y))) ∧
    cliffordZonalOne k
        (ckParavector (ckSpaceEquiv n x) * Ring.inverse (ckParavector (ckSpaceEquiv n y))) =
      cliffordZonalOne k (paravectorMulConj x y) ∧
    cliffordZonalOne k (paravectorMulConj x y) • (1 : EuclideanCliffordAlgebra n) =
      ((k : ℝ) + 1) • (Ring.inverse (paravectorMulConj x y - paravectorMulConj y x) *
        (paravectorMulConj x y ^ (k + 1) - paravectorMulConj y x ^ (k + 1))) := by
  have hy0 : y ≠ 0 := by rw [← norm_ne_zero_iff, hy]; exact one_ne_zero
  have hxy : ckParavector (ckSpaceEquiv n x) * Ring.inverse (ckParavector (ckSpaceEquiv n y)) =
      paravectorMulConj x y := by
    rw [ckParavector_mul_ring_inverse_ckParavector x hy0, hy, one_pow, inv_one, one_smul]
  refine ⟨by rw [hxy, cliffordZonalOne_paravectorMulConj], by rw [hxy], ?_⟩
  rw [← paravectorSphericalDerivative, paravectorSphericalDerivative_succ hu,
    cliffordZonalOne_paravectorMulConj, Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  field_simp

/-- **The printed last member of Perotti's (2) is false** [ADW21, p. 17]: `Z^1_{k−1}(xy^c, 1) =
[xy^c − yx^c]^{−1}[(xy^c)^k − (yx^c)^k]/k` fails in `ℝ⁴` at `k = 2`, `y = 1`, `x = 1 + e₁`
(left `4⟨x, y⟩ = 4`, right `⟨x, y⟩ = 1`). -/
theorem not_forall_cliffordZonalOne_eq_inv_smul_paravectorSphericalDerivative_printed :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin (3 + 1))), ‖y‖ = 1 →
      IsUnit (paravectorMulConj x y - paravectorMulConj y x) → ∀ k : ℕ,
        cliffordZonalOne k (paravectorMulConj x y) • (1 : EuclideanCliffordAlgebra 3) =
          ((k : ℝ) + 1)⁻¹ • (Ring.inverse (paravectorMulConj x y - paravectorMulConj y x) *
            (paravectorMulConj x y ^ (k + 1) - paravectorMulConj y x ^ (k + 1))) := by
  intro h
  set x : EuclideanSpace ℝ (Fin (3 + 1)) := WithLp.toLp 2 ![1, 1, 0, 0]
  set y : EuclideanSpace ℝ (Fin (3 + 1)) := EuclideanSpace.single 0 1
  have hy : ‖y‖ = 1 := norm_single_zero
  have hxy : inner ℝ x y = 1 := by simp [x, y, EuclideanSpace.inner_single_right]
  have hx : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Fin.sum_univ_four]
    norm_num
  have hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x) := by
    rw [isUnit_paravectorMulConj_sub_iff, hxy, hx, hy]
    norm_num
  have h1 := h x y hy hu 1
  have h2 := (solidZonal_one_eq_cliffordZonalOne hy hu 1).2.2
  set D := Ring.inverse (paravectorMulConj x y - paravectorMulConj y x) *
    (paravectorMulConj x y ^ (1 + 1) - paravectorMulConj y x ^ (1 + 1))
  have h3 : ((((1 : ℕ) : ℝ) + 1) - (((1 : ℕ) : ℝ) + 1)⁻¹) • D = 0 := by
    rw [sub_smul, ← h2, ← h1, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  · rw [h4, smul_zero, cliffordZonalOne_paravectorMulConj, solidZonal, solidGegenbauer_one_one,
      hxy, smul_eq_zero] at h1
    rcases h1 with h5 | h5
    · norm_num at h5
    · exact euclideanClifford_one_ne_zero h5

/-! ## Perotti's (3) and the display in the proof of Lemma B.3 -/

/-- **The display in the proof of Lemma B.3** [ADW21, p. 26], `k ≥ 1` (written `k + 1`):
`(xy^c)^{k+1} = Z^1_{k+1}(x, y)/(k + 2) − yx^c Z^1_k(x, y)/(k + 1)`, every `n`, all `x`, `y`. -/
theorem paravectorMulConj_pow_succ_eq_solidZonal_sub (x y : EuclideanSpace ℝ (Fin (n + 1)))
    (k : ℕ) :
    paravectorMulConj x y ^ (k + 1) =
      (((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x y) • 1 -
        (((k : ℝ) + 1)⁻¹ * solidZonal 1 k x y) • paravectorMulConj y x := by
  have h1 : ((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x y = solidGegenbauer 1 (k + 1) x y := by
    rw [solidZonal]; push_cast; field_simp; ring
  have h2 : ((k : ℝ) + 1)⁻¹ * solidZonal 1 k x y = solidGegenbauer 1 k x y := by
    rw [solidZonal]; field_simp
  rw [h1, h2]
  have hsum := paravectorMulConj_add_cliffordConj x y
  rw [cliffordConj_paravectorMulConj, Algebra.algebraMap_eq_smul_one] at hsum
  have hc : paravectorMulConj y x = (2 * inner ℝ x y) • 1 - paravectorMulConj x y :=
    eq_sub_of_add_eq' hsum
  rw [hc]
  rcases k with _ | k
  · rw [zero_add, pow_one, solidGegenbauer_one_one, solidGegenbauer_one_zero]
    module
  · rw [show k + 1 + 1 = k + 2 from rfl, paravectorMulConj_pow_add_two,
      solidGegenbauer_one_add_two]
    module

/-- **Perotti's (3)** [ADW21, p. 17], `k ≥ 1` (written `k + 1`), every `n`:
`x^{k+1} = Z^1_{k+1}(x, 1)/(k + 2) + (x − 2x₀)/(k + 1) Z^1_k(x, 1)`. -/
theorem ckParavector_pow_succ_eq_solidZonal (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ckParavector (ckSpaceEquiv n x) ^ (k + 1) =
      (((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x (EuclideanSpace.single 0 1)) • 1 +
        (((k : ℝ) + 1)⁻¹ * solidZonal 1 k x (EuclideanSpace.single 0 1)) •
          (ckParavector (ckSpaceEquiv n x) - (2 * x 0) • 1) := by
  have hsum := paravectorMulConj_add_cliffordConj x (EuclideanSpace.single 0 1)
  rw [cliffordConj_paravectorMulConj, Algebra.algebraMap_eq_smul_one, inner_single_zero] at hsum
  have hc : paravectorMulConj (EuclideanSpace.single 0 1) x =
      (2 * x 0) • 1 - paravectorMulConj x (EuclideanSpace.single 0 1) := eq_sub_of_add_eq' hsum
  rw [← paravectorMulConj_single_zero_right, paravectorMulConj_pow_succ_eq_solidZonal_sub, hc]
  module

/-! ## Theorem 5.1 in Clifford terms -/

/-- **`((xy^{−1})^{−k})₀ = |y|^{2k} |x|^{−k}|y|^{−k} T_k(w)`** for `y ≠ 0` and every `x` (both sides
`0` at `x = 0`, `k ≥ 1`) [ADW21, §5, p. 19]. -/
theorem cliffordScalarCoord_ring_inverse_mul_ring_inverse_pow_eq
    (z : EuclideanSpace ℝ (Fin (n + 1))) {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0)
    (k : ℕ) :
    cliffordScalarCoord n (Ring.inverse (ckParavector (ckSpaceEquiv n z) *
        Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k) =
      ‖y‖ ^ (2 * k) * solidChebyshevInv k z y := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases k with _ | k
    · simp [solidChebyshevInv, solidChebyshev]
    · rw [map_zero]
      simp [solidChebyshevInv, ckParavector]
  · rw [cliffordScalarCoord_ring_inverse_mul_ring_inverse_pow z hy,
      cliffordScalarCoord_ring_inverse_paravectorMulConj_pow hz hy, solidChebyshevInv]

/-- **`((xy^c)^{−k})₀ = |x|^{−k}|y|^{−k} T_k(w)`** for `y ≠ 0` and every `x`. -/
theorem cliffordScalarCoord_ring_inverse_paravectorMulConj_pow_eq
    (z : EuclideanSpace ℝ (Fin (n + 1))) {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0)
    (k : ℕ) :
    cliffordScalarCoord n (Ring.inverse (paravectorMulConj z y) ^ k) = solidChebyshevInv k z y := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases k with _ | k
    · simp [solidChebyshevInv, solidChebyshev]
    · rw [paravectorMulConj, map_zero]
      simp [solidChebyshevInv, ckParavector]
  · rw [cliffordScalarCoord_ring_inverse_paravectorMulConj_pow hz hy, solidChebyshevInv]

/-- **Theorem 5.1, corrected**, odd `n = 2m + 1`, `m ≥ 1` [ADW21, Theorem 5.1, (5.2), p. 20]: for
`x, y ≠ 0` and `k ≥ 1`, `K[Δ^m ((xy^{−1})^{−k})₀](x) = (−4)^m (m!)² k/(2k + n − 1) Z_k^m(x, y)`;
the paper prints the constant `(n − 1)! i^{n−1}`. -/
theorem realKelvin_laplacian_iterate_cliffordScalarCoord_inverse_pow {m : ℕ} (hn : n = 2 * m + 1)
    (hm : 0 < m) {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    realKelvin (laplacian^[m] fun z => cliffordScalarCoord n
        (Ring.inverse (ckParavector (ckSpaceEquiv n z) *
          Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k)) x =
      (-4) ^ m * (m ! : ℝ) ^ 2 * ((k : ℝ) / (2 * k + n - 1)) * solidZonal m k x y := by
  simp only [cliffordScalarCoord_ring_inverse_mul_ring_inverse_pow_eq _ hy]
  rw [realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal hm (finrank_eq hn) hx hy hk]
  subst hn
  push_cast
  ring

/-- **Theorem 5.1 at `|y| = 1`**, `(xy^c)^{−k}` in place of `(xy^{−1})^{−k}`: for odd
`n = 2m + 1`, `m ≥ 1`, `x ≠ 0`, `k ≥ 1`,
`K[Δ^m ((xy^c)^{−k})₀](x) = (−4)^m (m!)² k/(2k + n − 1) Z_k^m(x, y)`. -/
theorem realKelvin_laplacian_iterate_cliffordScalarCoord_inverse_paravectorMulConj_pow {m : ℕ}
    (hn : n = 2 * m + 1) (hm : 0 < m) {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0)
    (hy : ‖y‖ = 1) {k : ℕ} (hk : 0 < k) :
    realKelvin (laplacian^[m] fun z => cliffordScalarCoord n
        (Ring.inverse (paravectorMulConj z y) ^ k)) x =
      (-4) ^ m * (m ! : ℝ) ^ 2 * ((k : ℝ) / (2 * k + n - 1)) * solidZonal m k x y := by
  have hy0 : y ≠ 0 := by rw [← norm_ne_zero_iff, hy]; exact one_ne_zero
  have hf : (fun z => cliffordScalarCoord n (Ring.inverse (paravectorMulConj z y) ^ k)) =
      fun z => ‖y‖ ^ (2 * k) * solidChebyshevInv k z y := by
    funext z
    rw [cliffordScalarCoord_ring_inverse_paravectorMulConj_pow_eq z hy0, hy, one_pow, one_mul]
  rw [hf, realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal hm (finrank_eq hn) hx hy0 hk]
  subst hn
  push_cast
  ring

/-- **The printed Theorem 5.1 is false** [ADW21, Theorem 5.1, (5.2), p. 20]: the constant
`(n − 1)! i^{n−1} k/(2k + n − 1)` fails at `n = 3`, `k = 1`, `x = y = 1`. -/
theorem not_forall_realKelvin_laplacian_iterate_cliffordScalarCoord_printed :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin (3 + 1))), x ≠ 0 → y ≠ 0 → ∀ k : ℕ, 0 < k →
      ((realKelvin (laplacian^[1] fun z => cliffordScalarCoord 3
          (Ring.inverse (ckParavector (ckSpaceEquiv 3 z) *
            Ring.inverse (ckParavector (ckSpaceEquiv 3 y))) ^ k)) x : ℝ) : ℂ) =
        (((3 - 1) ! : ℕ) : ℂ) * I ^ (3 - 1) * ((k : ℂ) / (2 * k + 3 - 1)) *
          (solidZonal ((3 - 1) / 2 : ℝ) k x y : ℂ) := by
  intro h
  have he := single_zero_ne_zero (n := 3)
  have h1 := h _ _ he he 1 one_pos
  rw [realKelvin_laplacian_iterate_cliffordScalarCoord_inverse_pow (m := 1) rfl one_pos he he
    one_pos] at h1
  have hZ : solidZonal (1 : ℝ) 1 (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (3 + 1)))
      (EuclideanSpace.single 0 1) = 4 := by
    simp [solidZonal, solidGegenbauer]
    norm_num
  norm_num [hZ] at h1


/-! ## Remarks 5.2 and 5.4: the plane, `n = 1` -/

/-- **Remark 5.2 and (1.17)** [ADW21, Remark 5.2, p. 20, and (1.17), p. 7]: in the plane
(`n = 1`, no Laplacian), for `x, y ≠ 0` and `k ≥ 1`,
`K[((xy^{−1})^{−k})₀](x) = k/(2k + 1 − 1) Z_k^0(x, y) = ((xy^c)^k)₀`, `Z_k^0 = 2(|x||y|)ᵏ T_k(w)`,
with `K f(x) = f(x/|x|²)`. -/
theorem realKelvin_cliffordScalarCoord_inverse_pow_of_one {x y : EuclideanSpace ℝ (Fin (1 + 1))}
    (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ} (hk : 0 < k) :
    realKelvin (fun z => cliffordScalarCoord 1 (Ring.inverse (ckParavector (ckSpaceEquiv 1 z) *
        Ring.inverse (ckParavector (ckSpaceEquiv 1 y))) ^ k)) x =
      (k : ℝ) / (2 * k + 1 - 1) * (2 * solidChebyshev k x y) ∧
    realKelvin (fun z => cliffordScalarCoord 1 (Ring.inverse (ckParavector (ckSpaceEquiv 1 z) *
        Ring.inverse (ckParavector (ckSpaceEquiv 1 y))) ^ k)) x =
      cliffordScalarCoord 1 (paravectorMulConj x y ^ k) := by
  simp only [cliffordScalarCoord_ring_inverse_mul_ring_inverse_pow_eq _ hy]
  rw [realKelvin_solidChebyshevInv_of_finrank_eq_two (by rw [finrank_euclideanSpace_fin]) hx hy,
    cliffordScalarCoord_paravectorMulConj_pow]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨?_, rfl⟩
  field_simp
  ring

/-- **Remark 5.4** [ADW21, Remark 5.4, p. 20]: for `m = 0` (the plane), `η_k^0 = 1` and
`((xy^c)^k)₀ = η_k^0 K[((xy^{−1})^{−k})₀]`, `x, y ≠ 0`, `k ≥ 1`. -/
theorem cliffordScalarCoord_paravectorMulConj_pow_eq_eta_zero_mul_realKelvin
    {x y : EuclideanSpace ℝ (Fin (1 + 1))} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ} (hk : 0 < k) :
    cliffordScalarCoord 1 (paravectorMulConj x y ^ k) =
      4 ^ 0 * (k + 2 * 0) * (0 ! : ℝ) * Real.Gamma (k + 2 * 0 + 1) /
          (k * Real.Gamma (k + 0 + 1)) *
        realKelvin (fun z => cliffordScalarCoord 1 (Ring.inverse (ckParavector (ckSpaceEquiv 1 z) *
          Ring.inverse (ckParavector (ckSpaceEquiv 1 y))) ^ k)) x ∧
    4 ^ 0 * (k + 2 * 0) * (0 ! : ℝ) * Real.Gamma (k + 2 * 0 + 1) / (k * Real.Gamma (k + 0 + 1)) =
      1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hΓ := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + 0 + 1)).ne'
  have h1 : 4 ^ 0 * (k + 2 * 0) * (0 ! : ℝ) * Real.Gamma (k + 2 * 0 + 1) /
      (k * Real.Gamma (k + 0 + 1)) = 1 := by
    simp only [pow_zero, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
    field_simp
  refine ⟨?_, h1⟩
  rw [h1, one_mul, (realKelvin_cliffordScalarCoord_inverse_pow_of_one hx hy hk).2]

/-! ## Theorem 5.3 -/

private theorem neg_four_pow (m : ℕ) : (-4 : ℝ) ^ m = (-1) ^ m * 4 ^ m := by
  rw [← mul_pow]
  norm_num

/-- **Theorem 5.3, corrected** [ADW21, Theorem 5.3, p. 20]: for `n = 2m + 1`, `m ≥ 1`, `x, y ≠ 0`,
`k ≥ 1`, `(Δ_y Δ_x)^m ((xy^c)^{k+2m})₀ = η_k^m K[Δ_x^m ((xy^{−1})^{−k})₀]` with
`η_k^m = 4^m (k + 2m) m! Γ(k + 2m + 1)/(k Γ(k + m + 1))`, from Theorem 4.5 and the corrected
Theorem 5.1. -/
theorem laplacianXY_iterate_cliffordScalarCoord_pow_eq_realKelvin {m : ℕ} (hn : n = 2 * m + 1)
    (hm : 0 < m) {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    (laplacianXY^[m] (fun x y => cliffordScalarCoord n (paravectorMulConj x y ^ (k + 2 * m)))) x y =
      4 ^ m * (k + 2 * m) * (m ! : ℝ) * Real.Gamma (k + 2 * m + 1) / (k * Real.Gamma (k + m + 1)) *
        realKelvin (laplacian^[m] fun z => cliffordScalarCoord n
          (Ring.inverse (ckParavector (ckSpaceEquiv n z) *
            Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k)) x := by
  rw [laplacianXY_iterate_cliffordScalarCoord_paravectorMulConj_pow hn hm k x y,
    realKelvin_laplacian_iterate_cliffordScalarCoord_inverse_pow hn hm hx hy hk,
    Real.Gamma_nat_eq_factorial, neg_four_pow, two_mul m, pow_add]
  subst hn
  rw [show 2 * (k : ℝ) + ((2 * m + 1 : ℕ) : ℝ) - 1 = 2 * (k + m) by push_cast; ring]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hΓ := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + m + 1)).ne'
  have h1 : (k : ℝ) + m ≠ 0 := by positivity
  field_simp

private theorem gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private theorem gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private theorem solidZonal_single_zero :
    solidZonal ((1 : ℕ) : ℝ) 1 (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (2 * 1 + 1 + 1)))
      (EuclideanSpace.single 0 1) = 4 := by
  simp [solidZonal, solidGegenbauer]
  norm_num

/-- **The printed Theorem 5.3 is false** [ADW21, Theorem 5.3, p. 20]: with the printed
`η_k^m = 4^{2m}(k + 2m)Γ(m + 1)³Γ(k + 2m + 1)/(k (2m)! Γ(k + m + 1))` the identity fails at
`m = 1` (`ℝ⁴`), `k = 1`, `x = y = 1`: the printed `η = 72`, the true `η = 36`. -/
theorem not_forall_laplacianXY_iterate_cliffordScalarCoord_pow_eq_realKelvin_printed :
    ¬ ∀ m : ℕ, 0 < m → ∀ (x y : EuclideanSpace ℝ (Fin (2 * m + 1 + 1))), x ≠ 0 → y ≠ 0 →
      ∀ k : ℕ, 0 < k →
        (laplacianXY^[m] (fun x y => cliffordScalarCoord (2 * m + 1)
            (paravectorMulConj x y ^ (k + 2 * m)))) x y =
          4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 * Real.Gamma (k + 2 * m + 1) /
              (k * ((2 * m) ! : ℝ) * Real.Gamma (k + m + 1)) *
            realKelvin (laplacian^[m] fun z => cliffordScalarCoord (2 * m + 1)
              (Ring.inverse (ckParavector (ckSpaceEquiv (2 * m + 1) z) *
                Ring.inverse (ckParavector (ckSpaceEquiv (2 * m + 1) y))) ^ k)) x := by
  intro h
  have he := single_zero_ne_zero (n := 2 * 1 + 1)
  have h1 := h 1 one_pos _ _ he he 1 one_pos
  rw [laplacianXY_iterate_cliffordScalarCoord_pow_eq_realKelvin rfl one_pos he he one_pos,
    realKelvin_laplacian_iterate_cliffordScalarCoord_inverse_pow rfl one_pos he he one_pos,
    solidZonal_single_zero] at h1
  norm_num [gamma_three, gamma_four] at h1

/-! ## Remark 5.5 -/

/-- **Remark 5.5, corrected** [ADW21, Remark 5.5, p. 21]: for `n = 2m + 1`, `m ≥ 1`, `|y| = 1`,
`x ≠ 0`, `k ≥ 1`, `Δ_x^m ((xy^c)^{k+2m})₀ = (k + 2m)/k K[Δ^m ((xy^c)^{−k})₀]`; the paper prints
`4^m (k + 2m)(m!)²/(k (2m)!)`. -/
theorem laplacian_iterate_cliffordScalarCoord_pow_eq_realKelvin {m : ℕ} (hn : n = 2 * m + 1)
    (hm : 0 < m) {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : ‖y‖ = 1) {k : ℕ}
    (hk : 0 < k) :
    (laplacian^[m] (fun x => cliffordScalarCoord n (paravectorMulConj x y ^ (k + 2 * m)))) x =
      ((k : ℝ) + 2 * m) / k * realKelvin (laplacian^[m] fun z => cliffordScalarCoord n
        (Ring.inverse (paravectorMulConj z y) ^ k)) x := by
  rw [realKelvin_laplacian_iterate_cliffordScalarCoord_inverse_paravectorMulConj_pow hn hm hx hy
    hk]
  simp only [cliffordScalarCoord_paravectorMulConj_pow]
  rw [laplacian_iterate_solidChebyshev hm (finrank_eq hn) k hy x, neg_four_pow]
  subst hn
  rw [show 2 * (k : ℝ) + ((2 * m + 1 : ℕ) : ℝ) - 1 = 2 * (k + m) by push_cast; ring]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : (k : ℝ) + m ≠ 0 := by positivity
  field_simp

private theorem realKelvin_single_zero :
    realKelvin (laplacian^[1] fun z => cliffordScalarCoord (2 * 1 + 1)
        (Ring.inverse (paravectorMulConj z
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (2 * 1 + 1 + 1)))) ^ 1))
        (EuclideanSpace.single 0 1) = -4 := by
  rw [realKelvin_laplacian_iterate_cliffordScalarCoord_inverse_paravectorMulConj_pow rfl one_pos
    single_zero_ne_zero norm_single_zero one_pos, solidZonal_single_zero]
  norm_num

/-- **The printed Remark 5.5 is false** [ADW21, Remark 5.5, p. 21]: the coefficient
`4^m (k + 2m)(m!)²/(k (2m)!)` fails at `m = 1`, `k = 1`, `x = y = 1` (printed `6`, true `3`). -/
theorem not_forall_laplacian_iterate_cliffordScalarCoord_pow_eq_realKelvin_printed :
    ¬ ∀ m : ℕ, 0 < m → ∀ (x y : EuclideanSpace ℝ (Fin (2 * m + 1 + 1))), x ≠ 0 → ‖y‖ = 1 →
      ∀ k : ℕ, 0 < k →
        (laplacian^[m] (fun x => cliffordScalarCoord (2 * m + 1)
            (paravectorMulConj x y ^ (k + 2 * m)))) x =
          4 ^ m * ((k : ℝ) + 2 * m) / (k * ((2 * m) ! : ℝ)) * (m ! : ℝ) ^ 2 *
            realKelvin (laplacian^[m] fun z => cliffordScalarCoord (2 * m + 1)
              (Ring.inverse (paravectorMulConj z y) ^ k)) x := by
  intro h
  have h1 := h 1 one_pos _ _ single_zero_ne_zero norm_single_zero 1 one_pos
  rw [laplacian_iterate_cliffordScalarCoord_pow_eq_realKelvin rfl one_pos single_zero_ne_zero
    norm_single_zero one_pos, realKelvin_single_zero] at h1
  norm_num [Nat.factorial] at h1

/-- **Remark 5.5 at `m = 1`, `y = 1`, corrected** [ADW21, Remark 5.5, p. 21]: in `ℝ⁴`, for `x ≠ 0`,
`k ≥ 1`, `Δ(x^{k+2})₀ = (k + 2)/k K[Δ(x^{−k})₀]`; the paper prints `2(k + 2)/k`. -/
theorem laplacian_cliffordScalarCoord_ckParavector_pow_eq_realKelvin
    {x : EuclideanSpace ℝ (Fin (3 + 1))} (hx : x ≠ 0) {k : ℕ} (hk : 0 < k) :
    Δ (fun x => cliffordScalarCoord 3 (ckParavector (ckSpaceEquiv 3 x) ^ (k + 2))) x =
      ((k : ℝ) + 2) / k * realKelvin (Δ fun z => cliffordScalarCoord 3
        (Ring.inverse (ckParavector (ckSpaceEquiv 3 z)) ^ k)) x := by
  have h := laplacian_iterate_cliffordScalarCoord_pow_eq_realKelvin (n := 3) (m := 1) rfl one_pos
    hx norm_single_zero hk
  simp only [Function.iterate_one, paravectorMulConj_single_zero_right,
    show k + 2 * 1 = k + 2 from rfl] at h
  rw [h]
  push_cast
  ring

/-- **The printed `m = 1` case of Remark 5.5 is false** [ADW21, Remark 5.5, p. 21]:
`Δ(x^{k+2})₀ = 2(k + 2)/k K[Δ(x^{−k})₀]` fails in `ℝ⁴` at `k = 1`, `x = 1`. -/
theorem not_forall_laplacian_cliffordScalarCoord_ckParavector_pow_eq_realKelvin_printed :
    ¬ ∀ x : EuclideanSpace ℝ (Fin (3 + 1)), x ≠ 0 → ∀ k : ℕ, 0 < k →
      Δ (fun x => cliffordScalarCoord 3 (ckParavector (ckSpaceEquiv 3 x) ^ (k + 2))) x =
        2 * ((k : ℝ) + 2) / k * realKelvin (Δ fun z => cliffordScalarCoord 3
          (Ring.inverse (ckParavector (ckSpaceEquiv 3 z)) ^ k)) x := by
  intro h
  have h1 := h _ single_zero_ne_zero 1 one_pos
  rw [laplacian_cliffordScalarCoord_ckParavector_pow_eq_realKelvin single_zero_ne_zero one_pos]
    at h1
  have hK := realKelvin_single_zero
  simp only [Function.iterate_one, paravectorMulConj_single_zero_right] at hK
  rw [hK] at h1
  norm_num at h1

end CliffordAnalysis
