/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.CKInversion
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic
public import CliffordAnalysis.GeneralizedPower.FueterSceNegativePower
public import ClassicalAnalysis.Fourier.RieszFourier

/-!
# The Fueter–Sce–Qian map on negative powers through the Fourier transform

[DDG23, (3.1)–(3.3), Theorem 4.4, p. 11, `ℓ = −k`] in every dimension, even `n` included, where `τₙ` is
the Fourier multiplier `(2π|ξ|)^{n−1}`: the Fourier analysis of `ClassicalAnalysis/Fourier/RieszFourier.lean`, on an
abstract inner product space, applied to the coordinates of the slice powers `(x₀ + x)^{−k}`.

* `ckParavectorInv`, `ckParavector_mul_ckParavectorInv`, `ckParavectorConj_sq` — `x^{−1} = x̄/|x|²`, with
  `x̄² = 2x₀ x̄ − |x|²`;
* `ckDirDeriv_ckParavectorInv`, `ckDirDeriv_ckParavectorInv_pow` — **`∂₀ x^{−j} = −j x^{−j−1}`** off `0`;
* `smoothAxial_holA_holB_zpow_neg_eq` — the slice power `(x₀ + x)^{−(j+1)}` is `(x̄/|x|²)^{j+1}` off `0`;
* `CKInner`, `ckInnerEquiv`, `ckCoordVec`, `inner_ckCoordVec` — `ℝ^{n+1}` as the inner product space
  `WithLp 2 (ℝ × ℝⁿ)`, with `⟨x, m_S⟩` the `S`-th coordinate of `x̄`;
* `innerNormSqInvDeriv_ckCoordVec` — **the coordinates of `x^{−k}`**: `∂₀^j(⟨x, m_S⟩/|x|²) =
  (−1)^j j! [x^{−(j+1)}]_S` off `0`;
* `fueterSceQian_zpow_neg_coordinate`, `fueterSceQian_zpow_neg_coordinate_of_eq_zero_near` — **Theorem 4.4
  for `ℓ = −k`, `1 ≤ k ≤ n`, in the library's terms**: the Fourier transform of `[(x₀ + x)^{−k}]_S`, and
  `F⁻¹[(2π|ξ|)^{n−1} F[[(x₀ + x)^{−k}]_S]] = λₙ ((−1)^{k−1}/(k−1)!) ∂₀^{k−1}(⟨x, m_S⟩/|x|^{n+1})` off the
  origin, the `S`-th coordinate of `P^{(−k)}`, `λₙ = 2^{n−1} Γ((n+1)/2)²`.

* `fueterSceQian_zpow_neg_coordinate_distrib` — **Theorem 4.4 for every `ℓ = −k`, as distributions**:
  with `[x^{−k}]_S` the distribution `((−1)^{k−1}/(k−1)!) ∂₀^{k−1}[x^{−1}]_S`, its Fourier transform and
  `τₙ` of it, `λₙ ((−1)^{k−1}/(k−1)!) ∂₀^{k−1}(⟨x, m_S⟩/|x|^{n+1})` as a distributional derivative.

The source's factor `(−1)^{(1−n)/2} sgn(−x₀)^{n−1}` is left out, as in the library's other Theorem 4.4
statements. For `k > n` the function `x^{−k}` is not locally integrable, and the distributions are the
derivatives above; that they are the finite-part regularizations of [BDKS05, §5] is not proved here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The paravector inverse `x^{−1} = x̄/|x|²`. -/
def ckParavectorInv (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (ckNormSq p)⁻¹ • ckParavectorConj p

theorem ckParavector_mul_ckParavectorInv {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    ckParavector p * ckParavectorInv p = 1 := by
  rw [ckParavectorInv, mul_smul_comm, ckParavector_mul_conj, Algebra.algebraMap_eq_smul_one,
    smul_smul, inv_mul_cancel₀ (ckNormSq_pos hp).ne', one_smul]

theorem ckParavectorInv_mul_ckParavector {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    ckParavectorInv p * ckParavector p = 1 := by
  rw [ckParavectorInv, smul_mul_assoc, ckParavectorConj_mul, Algebra.algebraMap_eq_smul_one,
    smul_smul, inv_mul_cancel₀ (ckNormSq_pos hp).ne', one_smul]

/-- `x̄² = 2x₀ x̄ − |x|²`. -/
theorem ckParavectorConj_sq (p : ℝ × EuclideanPoint n) :
    ckParavectorConj p * ckParavectorConj p =
      (2 * p.1) • ckParavectorConj p - algebraMap ℝ _ (ckNormSq p) := by
  have h := congrArg (fun A => ckParavectorConj p * A) (ckParavectorConj_sub p)
  simp only [mul_sub, mul_smul_comm, mul_one, mul_neg, ckParavectorConj_mul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

/-- `x ↦ x̄` in coordinates is continuous linear. -/
def ckParavectorConjCoord (n : ℕ) : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => euclideanCliffordCoordinateEquiv n (ckParavectorConj q)
      map_add' := fun q r => by
        rw [← map_add]; congr 1
        simp only [ckParavectorConj, Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c q => by
        rw [RingHom.id_apply, ← map_smul]; congr 1
        simp only [ckParavectorConj, Prod.smul_fst, Prod.smul_snd, map_smul,
          Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, smul_eq_mul] }

theorem ckCoordinates_ckParavectorInv (q : ℝ × EuclideanPoint n) :
    ckCoordinates ckParavectorInv q = (ckNormSq q)⁻¹ • ckParavectorConjCoord n q := by
  simp [ckCoordinates, ckParavectorInv, ckParavectorConjCoord]

theorem contDiffAt_ckCoordinates_ckParavectorInv {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (ckCoordinates ckParavectorInv) p := by
  have hρ : ContDiff ℝ ∞ (ckNormSq (n := n)) :=
    (contDiff_fst.pow 2).add (contDiff_euclideanNormSq.comp contDiff_snd)
  have : ckCoordinates (ckParavectorInv (n := n)) =
      fun q => (ckNormSq q)⁻¹ • ckParavectorConjCoord n q := funext ckCoordinates_ckParavectorInv
  rw [this]
  exact (hρ.contDiffAt.inv (ckNormSq_pos hp).ne').smul (ckParavectorConjCoord n).contDiff.contDiffAt

/-- **`∂₀ x^{−1} = −x^{−2}`**, off `0`. -/
theorem ckDirDeriv_ckParavectorInv {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    ckDirDeriv ckParavectorInv ((1 : ℝ), (0 : EuclideanPoint n)) p =
      -(ckParavectorInv p * ckParavectorInv p) := by
  set e : ℝ × EuclideanPoint n := ((1 : ℝ), (0 : EuclideanPoint n)) with he
  have hs := ckNormSq_pos hp
  set s := ckNormSq p with hsdef
  -- along the line `t ↦ p + t e`
  have hline : ∀ t : ℝ, ckNormSq (p + t • e) = (p.1 + t) ^ 2 + euclideanNormSq p.2 := fun t => by
    simp [ckNormSq, he]
  have hconj : ∀ t : ℝ, ckParavectorConjCoord n (p + t • e) =
      ckParavectorConjCoord n p + t • 𝔈 1 := fun t => by
    rw [map_add, map_smul]
    congr 2
    simp [ckParavectorConjCoord, ckParavectorConj, he, Algebra.algebraMap_eq_smul_one]
  have hd1 : HasDerivAt (fun t : ℝ => ckNormSq (p + t • e)) (2 * p.1) 0 := by
    simp_rw [hline]
    have := ((hasDerivAt_id (0 : ℝ)).const_add p.1).pow 2
    simpa using this.add_const (euclideanNormSq p.2)
  have hd1' : HasDerivAt (fun t : ℝ => (ckNormSq (p + t • e))⁻¹) (-(2 * p.1) / s ^ 2) 0 := by
    have h0 : ckNormSq (p + (0 : ℝ) • e) = s := by simp [hsdef]
    have := hd1.inv (by rw [h0]; exact hs.ne')
    rwa [h0] at this
  have hd2 : HasDerivAt (fun t : ℝ => ckParavectorConjCoord n (p + t • e)) (𝔈 1) 0 := by
    simp_rw [hconj]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (𝔈 1)).const_add (ckParavectorConjCoord n p)
  have hd := hd1'.smul hd2
  simp only [zero_smul, add_zero] at hd
  have hcomp : HasDerivAt (fun t : ℝ => ckCoordinates ckParavectorInv (p + t • e))
      (fderiv ℝ (ckCoordinates ckParavectorInv) p e) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
    have := ((contDiffAt_ckCoordinates_ckParavectorInv hp).differentiableAt (by simp)).hasFDerivAt
    exact this.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hval : fderiv ℝ (ckCoordinates ckParavectorInv) p e =
      (-(2 * p.1) / s ^ 2) • ckParavectorConjCoord n p + s⁻¹ • 𝔈 1 := by
    refine hcomp.unique ?_
    have hf : (fun t : ℝ => ckCoordinates ckParavectorInv (p + t • e)) =
        fun t => (ckNormSq (p + t • e))⁻¹ • ckParavectorConjCoord n (p + t • e) :=
      funext fun t => ckCoordinates_ckParavectorInv _
    rw [hf]
    convert hd using 1
    rw [add_comm]
  apply (𝔈).injective
  rw [ckDirDeriv, LinearEquiv.apply_symm_apply, hval, map_neg, ckParavectorInv, smul_mul_smul_comm,
    ckParavectorConj_sq, map_smul, map_sub, map_smul, Algebra.algebraMap_eq_smul_one, map_smul]
  have hcc : 𝔈 (ckParavectorConj p) = ckParavectorConjCoord n p := rfl
  rw [hcc]
  have hs0 : s ≠ 0 := hs.ne'
  have hss : (ckNormSq p)⁻¹ * (ckNormSq p)⁻¹ * ckNormSq p = s⁻¹ := by rw [← hsdef]; field_simp
  rw [smul_sub, smul_smul, smul_smul, hss, ← hsdef]
  have h2 : -(2 * p.1) / s ^ 2 = -(s⁻¹ * s⁻¹ * (2 * p.1)) := by field_simp
  rw [h2]
  module

theorem contDiffAt_ckCoordinates_ckParavectorInv_pow {p : ℝ × EuclideanPoint n} (hp : p ≠ 0)
    (j : ℕ) : ContDiffAt ℝ ∞ (ckCoordinates fun q => ckParavectorInv q ^ j) p := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact contDiffAt_const
  | succ j ih =>
    simp only [pow_succ]
    exact contDiffAt_ckCoordinates_mul ih (contDiffAt_ckCoordinates_ckParavectorInv hp)

/-- **`∂₀ x^{−j} = −j x^{−j−1}`**, off `0`. -/
theorem ckDirDeriv_ckParavectorInv_pow {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) (j : ℕ) :
    ckDirDeriv (fun q => ckParavectorInv q ^ j) ((1 : ℝ), (0 : EuclideanPoint n)) p =
      -((j : ℝ) • ckParavectorInv p ^ (j + 1)) := by
  induction j with
  | zero =>
    simp only [pow_zero, CharP.cast_eq_zero, zero_smul, neg_zero]
    apply (𝔈).injective
    rw [ckDirDeriv, LinearEquiv.apply_symm_apply, map_zero]
    have : ckCoordinates (fun _ : ℝ × EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) =
      fun _ => 𝔈 1 := rfl
    rw [this]
    simp
  | succ j ih =>
    rw [show (fun q => ckParavectorInv q ^ (j + 1)) = fun q => ckParavectorInv q ^ j * ckParavectorInv q
      from funext fun q => pow_succ _ _]
    rw [ckDirDeriv_mul ((contDiffAt_ckCoordinates_ckParavectorInv_pow hp j).differentiableAt
      (by simp)) ((contDiffAt_ckCoordinates_ckParavectorInv hp).differentiableAt (by simp)),
      ih, ckDirDeriv_ckParavectorInv hp]
    set X := ckParavectorInv p
    have e1 : (X ^ (j + 1)) * X = X ^ (j + 1 + 1) := (pow_succ X (j + 1)).symm
    have e2 : X ^ j * (X * X) = X ^ (j + 1 + 1) := by rw [← mul_assoc, ← pow_succ, ← pow_succ]
    rw [neg_mul, smul_mul_assoc, e1, mul_neg, e2]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- **The slice power `(x₀ + x)^{−(j+1)}` is `(x̄/|x|²)^{j+1}`** off `0`. -/
theorem smoothAxial_holA_holB_zpow_neg_eq {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) (j : ℕ) :
    smoothAxial n (holA fun z => z ^ (-((j : ℤ) + 1))) (holB fun z => z ^ (-((j : ℤ) + 1))) p =
      ckParavectorInv p ^ (j + 1) := by
  have hp' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Prod.ext h.1 h.2)
  have h1 := smoothAxial_holA_holB_zpow_neg_mul_pow j hp'
  have hc : Commute (ckParavector p) (ckParavectorInv p) :=
    (ckParavector_mul_ckParavectorInv hp).trans (ckParavectorInv_mul_ckParavector hp).symm
  have h2 : ckParavector p ^ (j + 1) * ckParavectorInv p ^ (j + 1) = 1 := by
    rw [← hc.mul_pow, ckParavector_mul_ckParavectorInv hp, one_pow]
  have h3 : (algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 +
      CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) = ckParavector p := rfl
  rw [h3] at h1
  calc _ = smoothAxial n (holA fun z => z ^ (-((j : ℤ) + 1))) (holB fun z => z ^ (-((j : ℤ) + 1))) p *
        (ckParavector p ^ (j + 1) * ckParavectorInv p ^ (j + 1)) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

/-! ## The inner-product model of `ℝ^{n+1}` -/

/-- `ℝ^{n+1}` as the real inner product space `ℝ × ℝⁿ` with the Euclidean norm. -/
abbrev CKInner (n : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-- The identification of `CKInner n` with the library's `ℝ × ℝⁿ`. -/
def ckInnerEquiv (n : ℕ) : CKInner n ≃L[ℝ] ℝ × EuclideanPoint n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ))

theorem ckInnerEquiv_apply (p : CKInner n) :
    ckInnerEquiv n p = (p.ofLp.1, fun i => p.ofLp.2 i) := rfl

theorem ckNormSq_ckInnerEquiv (p : CKInner n) : ckNormSq (ckInnerEquiv n p) = ‖p‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, ckInnerEquiv_apply, ckNormSq]
  simp [euclideanNormSq, Real.norm_eq_abs, sq_abs]

@[deprecated (since := "2026-11-18")] alias ckSqNorm_ckInnerEquiv := ckNormSq_ckInnerEquiv

/-- The vector `m_S` with `⟨p, m_S⟩` the `S`-th coordinate of `x̄`: `e₀` for `S = ∅`, `−eᵢ` for
`S = {i}`, `0` otherwise. -/
def ckCoordVec (S : Finset (Fin n)) : CKInner n :=
  (ckInnerEquiv n).symm ((if S = ∅ then 1 else 0), fun i => if S = {i} then -1 else 0)

theorem euclideanCliffordCoordinateEquiv_ckParavectorConj (q : ℝ × EuclideanPoint n)
    (S : Finset (Fin n)) :
    𝔈 (ckParavectorConj q) S = (if S = ∅ then q.1 else 0) - ∑ i, if S = {i} then q.2 i else 0 := by
  classical
  have hv : q.2 = ∑ i, q.2 i • standardBasisVector i := by
    funext k; simp [standardBasisVector, Pi.single_apply]
  rw [ckParavectorConj, map_sub, Algebra.algebraMap_eq_smul_one, map_smul,
    euclideanCliffordCoordinateEquiv_one]
  conv_lhs => rw [hv]
  rw [map_sum, map_sum]
  simp only [map_smul, euclideanCliffordCoordinateEquiv_ι_standardBasisVector, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem inner_ckCoordVec (p : CKInner n) (S : Finset (Fin n)) :
    ⟪p, ckCoordVec S⟫_ℝ = 𝔈 (ckParavectorConj (ckInnerEquiv n p)) S := by
  rw [euclideanCliffordCoordinateEquiv_ckParavectorConj, WithLp.prod_inner_apply, ckCoordVec,
    ckInnerEquiv_apply]
  have h1 : ∀ q : ℝ × EuclideanPoint n, ((ckInnerEquiv n).symm q).ofLp.1 = q.1 := fun q => rfl
  have h2 : ∀ q : ℝ × EuclideanPoint n, ((ckInnerEquiv n).symm q).ofLp.2 =
      (EuclideanSpace.equiv (Fin n) ℝ).symm q.2 := fun q => rfl
  rw [h1, h2, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have h3 : ∀ (v : EuclideanPoint n) (i : Fin n), ((EuclideanSpace.equiv (Fin n) ℝ).symm v) i = v i :=
    fun v i => rfl
  simp only [h3]
  split_ifs with hS
  · subst hS
    simp
  · rw [zero_mul, zero_add, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

open scoped Nat in
/-- **The coordinates of `x^{−k}`**: on the inner-product model of `ℝ^{n+1}`, with `e` the real axis,
`∂_e^j(⟨x, m_S⟩/|x|²) = (−1)^j j! [x^{−(j+1)}]_S` off `0`, `x^{−1} = x̄/|x|²`. -/
theorem innerNormSqInvDeriv_ckCoordVec (S : Finset (Fin n)) (j : ℕ) {p : CKInner n} (hp : p ≠ 0) :
    innerNormSqInvDeriv ((ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))) (ckCoordVec S) j p =
      ((-1) ^ j * (j ! : ℂ)) * ((𝔈 (ckParavectorInv (ckInnerEquiv n p) ^ (j + 1)) S : ℝ) : ℂ) := by
  set e : CKInner n := (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n)) with he
  induction j generalizing p with
  | zero =>
    simp only [innerNormSqInvDeriv, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
      zero_add, pow_one]
    congr 1
    rw [ckParavectorInv, map_smul, Pi.smul_apply, smul_eq_mul, ckNormSq_ckInnerEquiv, inner_ckCoordVec,
      mul_comm]
  | succ j ih =>
    have hq : ckInnerEquiv n p ≠ 0 := fun h => hp ((ckInnerEquiv n).map_eq_zero_iff.1 h)
    -- the explicit form near `p`
    set G : CKInner n → ℂ := fun p' =>
      ((-1) ^ j * (j ! : ℂ)) * ((𝔈 (ckParavectorInv (ckInnerEquiv n p') ^ (j + 1)) S : ℝ) : ℂ) with hG
    have hev : innerNormSqInvDeriv e (ckCoordVec S) j =ᶠ[𝓝 p] G := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with p' hp'
      exact ih hp'
    have hdef : innerNormSqInvDeriv e (ckCoordVec S) (j + 1) p =
        fderiv ℝ (innerNormSqInvDeriv e (ckCoordVec S) j) p e := rfl
    rw [hdef, hev.fderiv_eq]
    -- the derivative of `G`
    set F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun q => ckParavectorInv q ^ (j + 1)
    have hF : DifferentiableAt ℝ (ckCoordinates F) (ckInnerEquiv n p) :=
      (contDiffAt_ckCoordinates_ckParavectorInv_pow hq (j + 1)).differentiableAt (by simp)
    set πS : EuclideanCliffordCoordinates n →L[ℝ] ℝ := ContinuousLinearMap.proj S with hπS
    have hcomp : HasFDerivAt (fun p' => (πS
        (ckCoordinates F (ckInnerEquiv n p')) : ℂ))
        (Complex.ofRealCLM.comp ((πS).comp
          ((fderiv ℝ (ckCoordinates F) (ckInnerEquiv n p)).comp
            (ckInnerEquiv n : CKInner n →L[ℝ] ℝ × EuclideanPoint n)))) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p ((πS).hasFDerivAt.comp p
        (hF.hasFDerivAt.comp p (ckInnerEquiv n : CKInner n →L[ℝ] ℝ × EuclideanPoint n).hasFDerivAt))
    have hGd : HasFDerivAt G (((-1) ^ j * (j ! : ℂ)) • (Complex.ofRealCLM.comp
        ((πS).comp ((fderiv ℝ (ckCoordinates F) (ckInnerEquiv n p)).comp
          (ckInnerEquiv n : CKInner n →L[ℝ] ℝ × EuclideanPoint n))))) p :=
      hcomp.const_mul _
    rw [hGd.fderiv]
    have he' : (ckInnerEquiv n) e = ((1 : ℝ), (0 : EuclideanPoint n)) := by
      rw [he, ContinuousLinearEquiv.apply_symm_apply]
    have hdd : fderiv ℝ (ckCoordinates F) (ckInnerEquiv n p) ((1 : ℝ), (0 : EuclideanPoint n)) =
        𝔈 (-(((j + 1 : ℕ) : ℝ) • ckParavectorInv (ckInnerEquiv n p) ^ (j + 1 + 1))) := by
      rw [← ckDirDeriv_ckParavectorInv_pow hq (j + 1), ckDirDeriv, LinearEquiv.apply_symm_apply]
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, he', hdd, hπS, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, map_neg, map_smul]
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    ring

theorem finrank_ckInner (n : ℕ) : Module.finrank ℝ (CKInner n) = n + 1 := by
  rw [(ckInnerEquiv n).toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun, add_comm]

open scoped Nat SchwartzMap FourierTransform in
open Complex in
/-- **[DDG23, Theorem 4.4] for `ℓ = −k`, in the library's terms**, `1 ≤ k = j + 1 ≤ n`, every `n`: on the
inner-product model of `ℝ^{n+1}`, the `S`-th coordinate of the slice power `(x₀ + x)^{−k}` has Fourier
transform `((−1)^j/j!) (−i π^{(1−n)/2} Γ((n+1)/2)) (2πiξ₀)^j ⟨ξ, m_S⟩/|ξ|^{n+1}` (i), and against test
functions vanishing near `0` the multiplier `(2π|ξ|)^{n−1}` sends it to `λₙ ((−1)^j/j!) ∂₀^j(⟨x, m_S⟩/|x|^{n+1})`
(ii), the `S`-th coordinate of `P^{(−k)}`. -/
theorem fueterSceQian_zpow_neg_coordinate (S : Finset (Fin n)) {j : ℕ} (hj : j + 1 ≤ n)
    (g : 𝓢(CKInner n, ℂ)) :
    (∫ x, ((𝔈 (smoothAxial n (holA fun z => z ^ (-((j : ℤ) + 1))) (holB fun z => z ^ (-((j : ℤ) + 1)))
        (ckInnerEquiv n x)) S : ℝ) : ℂ) * 𝓕 (⇑g) x =
      ∫ ξ, (((-1) ^ j / (j ! : ℂ)) * ((-I * ((π ^ (1 - (n + 1 : ℝ) / 2) * Real.Gamma ((n + 1 : ℝ) / 2) : ℝ) : ℂ)) *
        (2 * π * I * ⟪ξ, (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))⟫_ℝ) ^ j *
          ((⟪ξ, ckCoordVec S⟫_ℝ * ‖ξ‖ ^ (-((n + 1 : ℝ))) : ℝ) : ℂ))) * g ξ) := by
  set e : CKInner n := (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n)) with he
  have hfr : (Module.finrank ℝ (CKInner n) : ℝ) = n + 1 := by rw [finrank_ckInner]; push_cast; ring
  have hd : (j : ℝ) + 1 < Module.finrank ℝ (CKInner n) := by
    rw [hfr]; have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    linarith
  have hT := (integral_fourierMultiplier_innerNormSqInvDeriv e (ckCoordVec S) hd g).1
  rw [hfr] at hT
  have hjf : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hm1 : ((-1 : ℂ) ^ j) * ((-1) ^ j) = 1 := by rw [← mul_pow]; norm_num
  have : Nontrivial (CKInner n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_ckInner]; omega)
  have hae : ∀ᵐ x : CKInner n, x ≠ 0 := by
    rw [ae_iff]; simp
  have hcoord : ∀ x : CKInner n, x ≠ 0 →
      ((𝔈 (smoothAxial n (holA fun z => z ^ (-((j : ℤ) + 1))) (holB fun z => z ^ (-((j : ℤ) + 1)))
        (ckInnerEquiv n x)) S : ℝ) : ℂ) =
        ((-1) ^ j / (j ! : ℂ)) * innerNormSqInvDeriv e (ckCoordVec S) j x := fun x hx => by
    have hq : ckInnerEquiv n x ≠ 0 := fun h => hx ((ckInnerEquiv n).map_eq_zero_iff.1 h)
    rw [smoothAxial_holA_holB_zpow_neg_eq hq, innerNormSqInvDeriv_ckCoordVec S j hx]
    set X : ℂ := ((𝔈 (ckParavectorInv (ckInnerEquiv n x) ^ (j + 1)) S : ℝ) : ℂ)
    rw [show (-1 : ℂ) ^ j / (j ! : ℂ) * ((-1) ^ j * (j ! : ℂ) * X) =
      ((-1) ^ j * (-1) ^ j) * ((j ! : ℂ) / j !) * X by ring, hm1, div_self hjf, one_mul, one_mul]
  calc _ = ∫ x, ((-1) ^ j / (j ! : ℂ)) * (innerNormSqInvDeriv e (ckCoordVec S) j x * 𝓕 (⇑g) x) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [hcoord x hx, mul_assoc]
    _ = _ := by
        rw [integral_const_mul, hT, ← integral_const_mul]
        congr 1
        funext ξ
        push_cast
        ring

open scoped Nat SchwartzMap FourierTransform in
open LineDeriv Complex in
/-- **[DDG23, Theorem 4.4] for every `ℓ = −k`, as distributions**: with the `S`-th coordinate of
`x^{−(j+1)}` taken as the distribution `((−1)^j/j!) ∂₀^j [x^{−1}]_S`, `χ ↦ ((−1)^j/j!)(−1)^j ∫ [x^{−1}]_S
∂₀^j χ` (by `∂₀ x^{−i} = −i x^{−i−1}`, `ckDirDeriv_ckParavectorInv_pow`), its Fourier transform is the
function of `fueterSceQian_zpow_neg_coordinate`, and `F⁻¹[(2π|ξ|)^{n−1} F[·]]` is
`λₙ ((−1)^j/j!) ∂₀^j(⟨x, m_S⟩/|x|^{n+1})`, again a distributional derivative, the `S`-th coordinate of
`P^{(−(j+1))}`; every `j`, `n ≥ 1`. For `j + 1 ≤ n` the distributions are the functions. -/
theorem fueterSceQian_zpow_neg_coordinate_distrib (S : Finset (Fin n)) (j : ℕ) (hn : 1 ≤ n)
    (g : 𝓢(CKInner n, ℂ)) :
    (((-1) ^ j / (j ! : ℂ)) * ((-1) ^ j * ∫ x, ((𝔈 (ckParavectorInv (ckInnerEquiv n x)) S : ℝ) : ℂ) *
        ((fun ψ : 𝓢(CKInner n, ℂ) => ∂_{(ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))} ψ)^[j]
          (𝓕 g)) x) =
      ∫ ξ, (((-1) ^ j / (j ! : ℂ)) * ((-I * ((π ^ (1 - (n + 1 : ℝ) / 2) *
        Real.Gamma ((n + 1 : ℝ) / 2) : ℝ) : ℂ)) *
        (2 * π * I * ⟪ξ, (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))⟫_ℝ) ^ j *
          ((⟪ξ, ckCoordVec S⟫_ℝ * ‖ξ‖ ^ (-((n + 1 : ℝ))) : ℝ) : ℂ))) * g ξ) ∧
    ∫ ξ, ((2 * π * ‖ξ‖) ^ ((n : ℝ) - 1) : ℝ) •
        ((((-1) ^ j / (j ! : ℂ)) * ((-I * ((π ^ (1 - (n + 1 : ℝ) / 2) *
          Real.Gamma ((n + 1 : ℝ) / 2) : ℝ) : ℂ)) *
          (2 * π * I * ⟪ξ, (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))⟫_ℝ) ^ j *
            ((⟪ξ, ckCoordVec S⟫_ℝ * ‖ξ‖ ^ (-((n + 1 : ℝ))) : ℝ) : ℂ))) * 𝓕⁻ (⇑g) ξ) =
      ((2 ^ ((n : ℝ) - 1) * Real.Gamma ((n + 1 : ℝ) / 2) ^ 2 : ℝ) : ℂ) * ((-1) ^ j / (j ! : ℂ)) *
        ((-1) ^ j * ∫ x, (⟪x, ckCoordVec S⟫_ℝ * ‖x‖ ^ (-((n + 1 : ℝ)))) •
          ((fun ψ : 𝓢(CKInner n, ℂ) => ∂_{(ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))} ψ)^[j]
            g) x) := by
  set e : CKInner n := (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n)) with he
  have hfr : (Module.finrank ℝ (CKInner n) : ℝ) = n + 1 := by rw [finrank_ckInner]; push_cast; ring
  have hd : 2 ≤ Module.finrank ℝ (CKInner n) := by rw [finrank_ckInner]; omega
  obtain ⟨h1, h2⟩ := integral_fourierMultiplier_innerNormSqInvDeriv_distrib e (ckCoordVec S) j hd g
  rw [hfr] at h1 h2
  have : Nontrivial (CKInner n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hae : ∀ᵐ x : CKInner n, x ≠ 0 := by
    rw [ae_iff]; simp
  have hw : ∫ x, ((𝔈 (ckParavectorInv (ckInnerEquiv n x)) S : ℝ) : ℂ) *
      ((fun ψ : 𝓢(CKInner n, ℂ) => ∂_{e} ψ)^[j] (𝓕 g)) x =
      ∫ x, innerNormSqInvDeriv e (ckCoordVec S) 0 x *
        ((fun ψ : 𝓢(CKInner n, ℂ) => ∂_{e} ψ)^[j] (𝓕 g)) x := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [innerNormSqInvDeriv_ckCoordVec S 0 hx]
    simp
  refine ⟨?_, ?_⟩
  · rw [hw, h1, ← integral_const_mul]
    congr 1; funext ξ; ring
  · have hfr' : ((n : ℝ) + 1 - 2) = (n : ℝ) - 1 := by ring
    rw [hfr'] at h2
    rw [show ∀ c : ℂ, ∀ F : CKInner n → ℂ, (∫ ξ, ((2 * π * ‖ξ‖) ^ ((n : ℝ) - 1) : ℝ) •
        (c * F ξ * 𝓕⁻ (⇑g) ξ)) = c * ∫ ξ, ((2 * π * ‖ξ‖) ^ ((n : ℝ) - 1) : ℝ) • (F ξ * 𝓕⁻ (⇑g) ξ) from
      fun c F => by
        rw [← integral_const_mul]; congr 1; funext ξ; simp only [Complex.real_smul]; ring]
    simp only [mul_assoc] at h2 ⊢
    rw [h2]
    ring

open scoped Nat SchwartzMap FourierTransform in
open Complex in
/-- **[DDG23, Theorem 4.4] for `ℓ = −k` off the origin, in the library's terms**, `1 ≤ k = j + 1 ≤ n`:
against Schwartz `g` vanishing on `{‖x‖ < r}`, `F⁻¹[(2π|ξ|)^{n−1} F[[(x₀ + x)^{−k}]_S]]` is the function
`λₙ ((−1)^j/j!) ∂₀^j(⟨x, m_S⟩/|x|^{n+1})`, `λₙ = 2^{n−1} Γ((n+1)/2)²`, the `S`-th coordinate of `P^{(−k)}`. -/
theorem fueterSceQian_zpow_neg_coordinate_of_eq_zero_near (S : Finset (Fin n)) {j : ℕ} (hj : j + 1 ≤ n)
    {r : ℝ} (hr : 0 < r) (g : 𝓢(CKInner n, ℂ)) (hg : ∀ x : CKInner n, ‖x‖ < r → g x = 0) :
    ∫ ξ, ((2 * π * ‖ξ‖) ^ ((n : ℝ) - 1) : ℝ) •
        ((((-1) ^ j / (j ! : ℂ)) * ((-I * ((π ^ (1 - (n + 1 : ℝ) / 2) * Real.Gamma ((n + 1 : ℝ) / 2) : ℝ) : ℂ)) *
          (2 * π * I * ⟪ξ, (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))⟫_ℝ) ^ j *
            ((⟪ξ, ckCoordVec S⟫_ℝ * ‖ξ‖ ^ (-((n + 1 : ℝ))) : ℝ) : ℂ))) * 𝓕⁻ (⇑g) ξ) =
      ((2 ^ ((n : ℝ) - 1) * Real.Gamma ((n + 1 : ℝ) / 2) ^ 2 : ℝ) : ℂ) * ((-1) ^ j / (j ! : ℂ)) *
        ∫ x, innerNormRpowDeriv ((n : ℝ) + 1) ((ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n)))
          (ckCoordVec S) j x * g x := by
  set e : CKInner n := (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n)) with he
  have hfr : (Module.finrank ℝ (CKInner n) : ℝ) = n + 1 := by rw [finrank_ckInner]; push_cast; ring
  have hd : (j : ℝ) + 1 < Module.finrank ℝ (CKInner n) := by
    rw [hfr]; have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    linarith
  have hT := integral_fourierMultiplier_innerNormSqInvDeriv_of_eq_zero_near e (ckCoordVec S) hd hr g hg
  rw [hfr, show (n : ℝ) + 1 - 2 = n - 1 by ring] at hT
  have hint : ∀ ξ : CKInner n, ((2 * π * ‖ξ‖) ^ ((n : ℝ) - 1) : ℝ) •
      ((((-1) ^ j / (j ! : ℂ)) * ((-I * ((π ^ (1 - (n + 1 : ℝ) / 2) * Real.Gamma ((n + 1 : ℝ) / 2) : ℝ) : ℂ)) *
        (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * ((⟪ξ, ckCoordVec S⟫_ℝ * ‖ξ‖ ^ (-((n + 1 : ℝ))) : ℝ) : ℂ))) *
          𝓕⁻ (⇑g) ξ) =
      ((-1) ^ j / (j ! : ℂ)) * (((2 * π * ‖ξ‖) ^ ((n : ℝ) - 1) : ℝ) •
        ((-I * ((π ^ (1 - (n + 1 : ℝ) / 2) * Real.Gamma ((n + 1 : ℝ) / 2) : ℝ) : ℂ)) *
          (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * ((⟪ξ, ckCoordVec S⟫_ℝ * ‖ξ‖ ^ (-((n + 1 : ℝ))) : ℝ) : ℂ) *
            𝓕⁻ (⇑g) ξ)) := fun ξ => by
    simp only [Complex.real_smul]; ring
  simp_rw [hint]
  rw [integral_const_mul, hT]
  ring

end CliffordAnalysis
