/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedPlaneWaveExamples
public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialCK

/-!
# Two-sided monogenic polynomials as sums of plane-wave integrals

[PSS17b, Remark 3, p. 14]: "every two-sided monogenic homogeneous polynomial in `ℝ^{m+1}` can always
be written as a finite sum of functions `I_h` where `h(x, y) = (x + iy)^{k+2n}` or
`(x + iy)^{k+2n+1}`". With `I_h` read through its real and imaginary parts
(`twoSidedPlaneWaveRe`, `twoSidedPlaneWaveIm`) and `twoSidedPlaneWavePowers m` the set of these
functions for all `k, l, n` and homogeneous monogenic `l`-vector valued `Pₖ,ₗ`:

* `ckRealize_mem_span_twoSidedPlaneWavePowers` — for `m ≥ 3`, every homogeneous two-sided
  monogenic CK polynomial is a finite sum of such functions and of constant pseudoscalars;
* `not_forall_ckRealize_mem_span_twoSidedPlaneWavePowers_printed` — the constant pseudoscalar
  cannot be dropped: for `m = 4` the two-sided monogenic constant `e₁e₂e₃e₄` is not such a sum. In
  even dimension `I_h` with `h = 1` and `Pₖ,ₗ = e_M` vanishes (`t e_M t = e_M`,
  `t e_M + e_M t = 0`), and at the origin every other `I_h` has no pseudoscalar part.

## The argument

Corollary 1 (`mem_span_twoSidedAxialCK`) and Example 2 (`exists_twoSidedPlaneWave_pow_even`,
`_odd`, `_zero`): each basic polynomial (17) is `c⁻¹ I_h`, `c ≠ 0`, except `Pₖ,ₗ` with
`μₗ = 2k + m`, i.e. `k = 0`, `l = m` even, a constant pseudoscalar. For the refutation, the
pseudoscalar part of the value at the origin vanishes on every `I_h` and not on `e_M`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Complex

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- The real and imaginary parts of `I_h` for `h = (x + iy)^{k+2n}`, `(x + iy)^{k+2n+1}` and
`Pₖ,ₗ` a homogeneous monogenic polynomial with `l`-vector values [PSS17b, Remark 3]. -/
def twoSidedPlaneWavePowers (m : ℕ) : Set (ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) :=
  {F | ∃ k l n : ℕ, ∃ Pp ∈ homogeneousMonogenicSubmodule m k,
    (∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) ∧
    ∃ N : ℕ, (N = k + 2 * n ∨ N = k + 2 * n + 1) ∧
      (F = twoSidedPlaneWaveRe m (fun z => z ^ N) (cliffordPolynomialRealize m Pp) ∨
        F = twoSidedPlaneWaveIm m (fun z => z ^ N) (cliffordPolynomialRealize m Pp))}

/-- If `Re = c.re G` and `Im = c.im G` with `c ≠ 0`, then `G` lies in every subspace containing
`Re` and `Im`. -/
private theorem mem_of_re_im {S : Submodule ℝ (ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m)}
    {G R J : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {c : ℂ} (hc : c ≠ 0) (hR : R ∈ S)
    (hJ : J ∈ S) (h : ∀ p, R p = c.re • G p ∧ J p = c.im • G p) : G ∈ S := by
  have hn : c.re * c.re + c.im * c.im ≠ 0 := by
    have := Complex.normSq_pos.2 hc
    rw [Complex.normSq_apply] at this
    exact this.ne'
  have hG : G = (c.re / (c.re * c.re + c.im * c.im)) • R + (c.im / (c.re * c.re + c.im * c.im)) • J := by
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, (h p).1, (h p).2, smul_smul, ← add_smul]
    rw [show c.re / (c.re * c.re + c.im * c.im) * c.re + c.im / (c.re * c.re + c.im * c.im) * c.im = 1
      by field_simp; exact div_self (by rwa [sq, sq]), one_smul]
  rw [hG]
  exact S.add_mem (S.smul_mem _ hR) (S.smul_mem _ hJ)

/-- `μₗ = 2k + m` only for `k = 0`, `l = m`. -/
private theorem eq_of_twoSidedMu_eq {k l : ℕ} (hl : l ≤ m) (h : twoSidedMu m l = 2 * k + m) :
    k = 0 ∧ l = m := by
  unfold twoSidedMu at h
  rcases neg_one_pow_eq_or ℝ l with h1 | h1 <;> rw [h1] at h
  · have : (l : ℝ) = k + m := by linarith
    have hl' : (l : ℝ) ≤ m := by exact_mod_cast hl
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    constructor
    · exact_mod_cast (show (k : ℝ) = 0 by linarith)
    · exact_mod_cast (show (l : ℝ) = m by linarith)
  · have : (l : ℝ) = -k := by linarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hk0 : (k : ℝ) = 0 := by linarith
    have hl00 : (l : ℝ) = 0 := by linarith
    have hl0' : l = 0 := by exact_mod_cast hl00
    subst hl0'
    norm_num at h1

private theorem eq_zero_of_mem_euclideanGrade_of_lt {l : ℕ} (hl : m < l)
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m l) : a = 0 := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [map_zero]
  have := A.card_le_univ
  simp only [Fintype.card_fin] at this
  exact repr_eq_zero_of_mem_euclideanGrade ha (by omega)

/-- The CK extension of a monogenic polynomial `P` realizes to `P` of the spatial variable. -/
private theorem ckRealize_ckExtension_of_polynomialDirac {P : CliffordPolynomial m}
    (hP : polynomialDirac P = 0) (p : ℝ × EuclideanPoint m) :
    ckRealize m (ckExtension P) p = cliffordPolynomialRealize m P p.2 := by
  have h : ckExtension P = ckBoundaryLift P :=
    (ckExtension_unique P (ckBoundaryLift P) (by rw [ckDirac_boundaryLift, hP, map_zero])
      (ckBoundaryEval_boundaryLift P)).symm
  rw [h, ckRealize_ckBoundaryLift]

/-- **[PSS17b, Remark 3], p. 14**, corrected: for `m ≥ 3` every homogeneous two-sided monogenic CK
polynomial is a finite sum of the real and imaginary parts of functions `I_h`,
`h = (x + iy)^{k+2n}` or `(x + iy)^{k+2n+1}`, and of constant pseudoscalars. -/
theorem ckRealize_mem_span_twoSidedPlaneWavePowers (hm : 3 ≤ m) {k : ℕ} {M : CKPolynomial m}
    (hMk : M ∈ homogeneousCKSubmodule m k) (hM : ckDirac M = 0) (hMr : ckRightDirac M = 0) :
    ckRealize m M ∈ Submodule.span ℝ
      (twoSidedPlaneWavePowers m ∪ {F | ∃ a ∈ euclideanGrade m m, F = fun _ => a}) := by
  set T := Submodule.span ℝ
    (twoSidedPlaneWavePowers m ∪ {F | ∃ a ∈ euclideanGrade m m, F = fun _ => a})
  have hle : Submodule.span ℝ (twoSidedAxialCK m) ≤ T.comap (ckRealize m).toLinearMap := by
    refine Submodule.span_le.2 fun F hF => ?_
    obtain ⟨g, ⟨d, l, P, hP, hPl, hg⟩, rfl⟩ := hF
    have hgr := polyGradeProj_eq_self_iff.1 hPl
    have mem : ∀ {N : ℕ} {n : ℕ}, (N = d + 2 * n ∨ N = d + 2 * n + 1) →
        twoSidedPlaneWaveRe m (fun z => z ^ N) (cliffordPolynomialRealize m P) ∈ T ∧
          twoSidedPlaneWaveIm m (fun z => z ^ N) (cliffordPolynomialRealize m P) ∈ T :=
      fun {N n} hN => ⟨Submodule.subset_span (Or.inl ⟨d, l, n, P, hP, hgr, N, hN, Or.inl rfl⟩),
        Submodule.subset_span (Or.inl ⟨d, l, n, P, hP, hgr, N, hN, Or.inr rfl⟩)⟩
    change ckRealize m (ckExtension g) ∈ T
    rcases hg with rfl | ⟨n, hn, rfl⟩ | ⟨n, rfl⟩
    · by_cases hμ : twoSidedMu m l = 2 * d + m
      · have hD := ((mem_homogeneousMonogenicSubmodule g).1 hP).2
        by_cases hlm : m < l
        · have h0 : ckRealize m (ckExtension g) = 0 := by
            funext p
            rw [ckRealize_ckExtension_of_polynomialDirac hD]
            exact eq_zero_of_mem_euclideanGrade_of_lt hlm (hgr p.2)
          rw [h0]
          exact T.zero_mem
        have hl : l ≤ m := by omega
        obtain ⟨rfl, hlm'⟩ := eq_of_twoSidedMu_eq hl hμ
        rw [hlm'] at hgr
        refine Submodule.subset_span (Or.inr ⟨cliffordPolynomialRealize m g 0, hgr 0, ?_⟩)
        funext p
        rw [ckRealize_ckExtension_of_polynomialDirac hD]
        have := cliffordPolynomialRealize_smul_of_mem_homogeneous
          ((mem_homogeneousMonogenicSubmodule g).1 hP).1 0 p.2
        rw [zero_smul, pow_zero, one_smul] at this
        exact this.symm
      · obtain ⟨c, hc, h⟩ := exists_twoSidedPlaneWave_pow_zero hm hμ hP hgr
        have hm' := mem (N := d) (n := 0) (Or.inl (by ring))
        exact mem_of_re_im hc hm'.1 hm'.2 h
    · obtain ⟨c, hc, h⟩ := exists_twoSidedPlaneWave_pow_even hm hn hP hgr
      have hm' := mem (N := d + 2 * n) (n := n) (Or.inl rfl)
      exact mem_of_re_im hc hm'.1 hm'.2 h
    · obtain ⟨c, hc, h⟩ := exists_twoSidedPlaneWave_pow_odd hm (l := l) (n := n) hP hgr
      have hm' := mem (N := d + 2 * n + 1) (n := n) (Or.inr rfl)
      exact mem_of_re_im hc hm'.1 hm'.2 h
  exact hle (mem_span_twoSidedAxialCK (by omega) hMk hM hMr)

/-- At the origin, `I_h` for `h = z^N`, `N ≥ 1`, vanishes: `h(0) = 0`. -/
private theorem twoSidedPlaneWaveRe_pow_zero_point {N : ℕ} (hN : N ≠ 0)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    twoSidedPlaneWaveRe m (fun z => z ^ N) P 0 = 0 := by
  simp only [twoSidedPlaneWaveRe, twoSidedPlaneWaveKernel, map_zero, zero_pow hN, zero_re, zero_im,
    zero_smul, add_zero]
  rw [sphereIntegral_zero, smul_zero]

private theorem twoSidedPlaneWaveIm_pow_zero_point {N : ℕ} (hN : N ≠ 0)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    twoSidedPlaneWaveIm m (fun z => z ^ N) P 0 = 0 := by
  simp only [twoSidedPlaneWaveIm, twoSidedPlaneWaveRe, twoSidedPlaneWaveKernel, map_zero,
    zero_pow hN, mul_zero, zero_re, zero_im, zero_smul, add_zero]
  rw [sphereIntegral_zero, smul_zero]

/-- **[PSS17b, Remark 3], p. 14, as printed, is false**: for `m = 4` the constant pseudoscalar
`e₁e₂e₃e₄`, a homogeneous two-sided monogenic polynomial of degree `0`, is not a finite sum of the
real and imaginary parts of functions `I_h`, `h = (x + iy)^{k+2n}` or `(x + iy)^{k+2n+1}`. -/
theorem not_forall_ckRealize_mem_span_twoSidedPlaneWavePowers_printed :
    ¬ ∀ (k : ℕ) (M : CKPolynomial 4), M ∈ homogeneousCKSubmodule 4 k → ckDirac M = 0 →
      ckRightDirac M = 0 → ckRealize 4 M ∈ Submodule.span ℝ (twoSidedPlaneWavePowers 4) := by
  intro h
  set a : EuclideanCliffordAlgebra 4 := pseudoscalar 3
  set g : CliffordPolynomial 4 := CliffordPolynomial.ofClifford a
  have hgD : polynomialDirac g = 0 := polynomialDirac_ofClifford a
  have hgR : polynomialRightDirac g = 0 := by
    rw [polynomialRightDirac_eq_sum]
    simp [g, CliffordPolynomial.ofClifford]
  have hM := h 0 (ckExtension g) (ckExtension_mem_homogeneous (CliffordPolynomial.ofClifford_mem_degree_zero a))
    (ckDirac_ckExtension g) ((ckRightDirac_ckExtension_eq_zero_iff g).2 (by rw [hgD, hgR]))
  -- the pseudoscalar part of the value at the origin
  let φ : (ℝ × EuclideanPoint 4 → EuclideanCliffordAlgebra 4) →ₗ[ℝ] EuclideanCliffordAlgebra 4 :=
    (gradeProj 4 4).comp (LinearMap.proj (R := ℝ) (φ := fun _ => EuclideanCliffordAlgebra 4) 0)
  have hle : Submodule.span ℝ (twoSidedPlaneWavePowers 4) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 fun F hF => ?_
    obtain ⟨k, l, n, Pp, hPp, hgr, N, hN, hF⟩ := hF
    simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.comp_apply, LinearMap.proj_apply]
    by_cases hN0 : N = 0
    · have hk : k = 0 := by omega
      subst hN0 hk
      have hval : ∀ c : ℝ, gradeProj 4 4 (c • ckRealize 4 (ckExtension Pp) 0) = 0 ∨
          twoSidedPlaneWaveZeroConstant 4 0 l = 0 := fun c => by
        by_cases hl : l = 4
        · subst hl
          right
          simp only [twoSidedPlaneWaveZeroConstant, twoSidedMu]
          norm_num
        · left
          rw [map_smul, show (0 : ℝ × EuclideanPoint 4) = (0, 0) from rfl, ckRealize_zero_fst,
            ckBoundaryEval_ckExtension, gradeProj_of_mem_of_ne (hgr 0) hl, smul_zero]
      rcases hF with rfl | rfl
      · rw [twoSidedPlaneWaveRe_pow_zero (by norm_num) hPp hgr]
        rcases hval (twoSidedPlaneWaveZeroConstant 4 0 l * (I ^ 0).re) with h0 | h0
        · exact h0
        · rw [h0, zero_mul, zero_smul, map_zero]
      · rw [twoSidedPlaneWaveIm_pow_zero (by norm_num) hPp hgr]
        simp
    · rcases hF with rfl | rfl
      · rw [twoSidedPlaneWaveRe_pow_zero_point hN0, map_zero]
      · rw [twoSidedPlaneWaveIm_pow_zero_point hN0, map_zero]
  have h0 := hle hM
  simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, LinearMap.proj_apply] at h0
  rw [show (0 : ℝ × EuclideanPoint 4) = (0, 0) from rfl, ckRealize_zero_fst,
    ckBoundaryEval_ckExtension, show g = CliffordPolynomial.tmul a 1 from rfl,
    cliffordPolynomialRealize_tmul] at h0
  simp only [map_one, one_smul] at h0
  have ha : a ∈ euclideanGrade 4 4 := by
    simpa using euclideanCliffordMonomial_mem_euclideanGrade (n := 4) Finset.univ
  rw [gradeProj_of_mem ha] at h0
  exact euclideanCliffordMonomial_ne_zero _ h0

end CliffordAnalysis
