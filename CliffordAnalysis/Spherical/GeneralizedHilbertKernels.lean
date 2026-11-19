/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicConvolution
public import ClassicalAnalysis.DistributionTheory.HomogeneousLocalIntegrability

/-!
# The generalized Hilbert kernels as Dirac derivatives

[BDKD05bb, §5]. With `∂T*_{λ,p} = λU*_{λ−1,p}` and `∂U*_{λ,p} = −2πT*_{λ−1,p}`:

* `iterate_two_mul_cliffordDiracLeft_tStar`, `…_uStar`, `iterate_odd_cliffordDiracLeft_tStar` —
  `∂^{2j}T*_λ = ∏_{i<j}(−2π(λ − 2i)) T*_{λ−2j}`, `∂^{2j}U*_λ = ∏_{i<j}(−2π(λ − 1 − 2i)) U*_{λ−2j}`,
  `∂^{2j+1}T*_λ = λ∏_{i<j}(−2π(λ − 2 − 2i)) U*_{λ−2j−1}`;
* `hilbertPFamily_eq_iterate_tStar`, `hilbertPFamily_eq_iterate_uStar` (together
  `hilbertPFamily_eq_iterate`) — **[BDKD05bb, Remark 5.6] corrected**:
  `H_p = −Γ((m + p)/2)/(π^{m/2}Γ(p/2)) ∂ᵖT_{−m−p,p}` for odd `p`,
  `H_p = −Γ((m + p + 1)/2)/(π^{m/2}Γ((p + 1)/2)) ∂ᵖU_{−m−p,p}` for even `p`;
  `not_forall_hilbertPFamily_eq_iterate_printed` — the printed constants of (5.37) fail (at `m = 2`,
  `p = 1`: printed `−1/3`, true `−1/(2π)`), through
  `exists_hilbertPFamily_gradientProductPlane_ne_zero`;
* `isFunctionDist_fourier_tStar_adjoint` — the symbol of `T_{−m−p,p}` for vector-valued `P_p` is
  `(−1)^{p+1}` times its adjoint (complex and Clifford conjugate) [BDKD05bb, p. 13];
* `isCliffordConvolution_gradientProductPlane_tStar` — for `m = 2`, `P = (x₁, x₀)`,
  `(T_{−3,1}/(2π)) ∗ (T_{−3,1}/(2π)) = δ`, so the claim of [BDKD05bb, p. 13] that `T_{−m−p,p} ∗ ·`
  has no analogue of `P(4)` fails for this `P`
  (`not_forall_not_isCliffordConvolution_tStar_printed`);
* `not_forall_locallyIntegrable_generalizedCauchyKernel_printed` — [BDKD05bb, Proposition 5.1 (i)]'s
  `C_p ∈ L₁^loc(ℝ^{m+1})` fails for `p ≥ 1`: at `m = 2`, `p = 1`, `P = x₂e₁ + x₁e₂`, a coordinate of
  `C_p` is homogeneous of degree `−3` on `ℝ³` and nonzero (`not_locallyIntegrable_of_homogeneous`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝐠" => euclideanCliffordGenerator

theorem iterate_cliffordDiracLeft_smul (n : ℕ) (c : ℂ)
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    cliffordDiracLeft^[n] (fun ℓ => c • A ℓ) = fun ℓ => c • cliffordDiracLeft^[n] A ℓ := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cliffordDiracLeft_smul, ih]

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- `∂²T*_λ = −2πλ T*_{λ−2}`. -/
theorem cliffordDiracLeft_two_tStar (hm : 0 < m) (s : ℂ) :
    cliffordDiracLeft (cliffordDiracLeft fun ℓ => sphericalTStarDual m p P b ℓ s) =
      fun ℓ => (-(2 * Real.pi : ℂ) * s) • sphericalTStarDual m p P b ℓ (s - 2) := by
  rw [hP.cliffordDiracLeft_sphericalTStar hb hm s, cliffordDiracLeft_smul,
    hP.cliffordDiracLeft_sphericalUStar hb hm (s - 1)]
  funext ℓ
  rw [smul_smul, show s - 1 - 1 = s - 2 by ring, mul_comm]

/-- `∂²U*_λ = −2π(λ − 1) U*_{λ−2}`. -/
theorem cliffordDiracLeft_two_uStar (hm : 0 < m) (s : ℂ) :
    cliffordDiracLeft (cliffordDiracLeft fun ℓ => sphericalUStarCoord m p P b ℓ s) =
      fun ℓ => (-(2 * Real.pi : ℂ) * (s - 1)) • sphericalUStarCoord m p P b ℓ (s - 2) := by
  rw [hP.cliffordDiracLeft_sphericalUStar hb hm s, cliffordDiracLeft_smul,
    hP.cliffordDiracLeft_sphericalTStar hb hm (s - 1)]
  funext ℓ
  rw [smul_smul, show s - 1 - 1 = s - 2 by ring]

/-- `∂^{2j}T*_λ = ∏_{i<j}(−2π(λ − 2i)) T*_{λ−2j}`. -/
theorem iterate_two_mul_cliffordDiracLeft_tStar (hm : 0 < m) (j : ℕ) (s : ℂ) :
    cliffordDiracLeft^[2 * j] (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      (∏ i ∈ Finset.range j, (-(2 * Real.pi : ℂ) * (s - 2 * (i : ℂ)))) •
        sphericalTStarDual m p P b ℓ (s - 2 * (j : ℂ)) := by
  induction j generalizing s with
  | zero => funext ℓ; simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, Function.iterate_add_apply,
      show cliffordDiracLeft^[2] (fun ℓ => sphericalTStarDual m p P b ℓ s) =
        cliffordDiracLeft (cliffordDiracLeft fun ℓ => sphericalTStarDual m p P b ℓ s) from rfl,
      hP.cliffordDiracLeft_two_tStar hb hm s, iterate_cliffordDiracLeft_smul, ih]
    funext ℓ
    rw [smul_smul, Finset.prod_range_succ']
    congr 1
    · rw [mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
      · simp
    · push_cast; ring_nf

/-- `∂^{2j}U*_λ = ∏_{i<j}(−2π(λ − 1 − 2i)) U*_{λ−2j}`. -/
theorem iterate_two_mul_cliffordDiracLeft_uStar (hm : 0 < m) (j : ℕ) (s : ℂ) :
    cliffordDiracLeft^[2 * j] (fun ℓ => sphericalUStarCoord m p P b ℓ s) = fun ℓ =>
      (∏ i ∈ Finset.range j, (-(2 * Real.pi : ℂ) * (s - 1 - 2 * (i : ℂ)))) •
        sphericalUStarCoord m p P b ℓ (s - 2 * (j : ℂ)) := by
  induction j generalizing s with
  | zero => funext ℓ; simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, Function.iterate_add_apply,
      show cliffordDiracLeft^[2] (fun ℓ => sphericalUStarCoord m p P b ℓ s) =
        cliffordDiracLeft (cliffordDiracLeft fun ℓ => sphericalUStarCoord m p P b ℓ s) from rfl,
      hP.cliffordDiracLeft_two_uStar hb hm s, iterate_cliffordDiracLeft_smul, ih]
    funext ℓ
    rw [smul_smul, Finset.prod_range_succ']
    congr 1
    · rw [mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
      · simp
    · push_cast; ring_nf

/-- `∂^{2j+1}T*_λ = λ∏_{i<j}(−2π(λ − 2 − 2i)) U*_{λ−2j−1}`. -/
theorem iterate_odd_cliffordDiracLeft_tStar (hm : 0 < m) (j : ℕ) (s : ℂ) :
    cliffordDiracLeft^[2 * j + 1] (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      (s * ∏ i ∈ Finset.range j, (-(2 * Real.pi : ℂ) * (s - 2 - 2 * (i : ℂ)))) •
        sphericalUStarCoord m p P b ℓ (s - 1 - 2 * (j : ℂ)) := by
  rw [Function.iterate_succ_apply, hP.cliffordDiracLeft_sphericalTStar hb hm s,
    iterate_cliffordDiracLeft_smul, hP.iterate_two_mul_cliffordDiracLeft_uStar hb hm j]
  funext ℓ
  rw [smul_smul]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by ring

end IsCliffordMonogenicHomogeneous

/-! ## [BDKD05bb, Remark 5.6]: the constants -/

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **[BDKD05bb, Remark 5.6, (5.37)] corrected, odd `p`**: `H_p = −Γ((m + p)/2)/(π^{m/2}Γ(p/2))
∂ᵖT_{−m−p,p}`, `T_{−m−p,p} = Γ(p/2)/π^{p/2} T*_{−m−p,p}`, read through every `ℓ`. -/
theorem hilbertPFamily_eq_iterate_tStar (hm : 0 < m) (hp : Odd p) :
    hilbertPFamily m p P b = fun ℓ =>
      ((-(Real.Gamma (((m : ℝ) + p) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2))) : ℝ) : ℂ) •
        cliffordDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
            sphericalTStarDual m p P b ℓ (-m - p)) ℓ := by
  obtain ⟨j, rfl⟩ := hp
  rw [iterate_cliffordDiracLeft_smul, hP.iterate_odd_cliffordDiracLeft_tStar hb hm j]
  funext ℓ
  simp only [hilbertPFamily, smul_smul]
  congr 1
  · have := congrArg (fun x : ℝ => (x : ℂ)) (neg_two_div_cauchyConst_odd m j)
    push_cast at this ⊢
    linear_combination this
  · congr 1; push_cast; ring

/-- **[BDKD05bb, Remark 5.6, (5.37)] corrected, even `p`**: `H_p = −Γ((m + p + 1)/2)/
(π^{m/2}Γ((p + 1)/2)) ∂ᵖU_{−m−p,p}`, `U_{−m−p,p} = Γ((p + 1)/2)/π^{(p+1)/2} U*_{−m−p,p}`. -/
theorem hilbertPFamily_eq_iterate_uStar (hm : 0 < m) (hp : Even p) :
    hilbertPFamily m p P b = fun ℓ =>
      ((-(Real.Gamma (((m : ℝ) + p + 1) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2))) : ℝ) : ℂ) •
        cliffordDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
            sphericalUStarCoord m p P b ℓ (-m - p)) ℓ := by
  obtain ⟨j, hj⟩ := hp
  rw [← two_mul] at hj
  subst hj
  rw [iterate_cliffordDiracLeft_smul, hP.iterate_two_mul_cliffordDiracLeft_uStar hb hm j]
  funext ℓ
  simp only [hilbertPFamily, smul_smul]
  congr 1
  · have := congrArg (fun x : ℝ => (x : ℂ)) (neg_two_div_cauchyConst_even m j)
    push_cast at this ⊢
    linear_combination this
  · congr 1; push_cast; ring

/-- **[BDKD05bb, Remark 5.6, (5.37)] corrected**: `H_p` as `∂ᵖT_{−m−p,p}` for odd `p` and as
`∂ᵖU_{−m−p,p}` for even `p`. -/
theorem hilbertPFamily_eq_iterate (hm : 0 < m) :
    (Odd p → hilbertPFamily m p P b = fun ℓ =>
      ((-(Real.Gamma (((m : ℝ) + p) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2))) : ℝ) : ℂ) •
        cliffordDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
            sphericalTStarDual m p P b ℓ (-m - p)) ℓ) ∧
    (Even p → hilbertPFamily m p P b = fun ℓ =>
      ((-(Real.Gamma (((m : ℝ) + p + 1) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2))) : ℝ) : ℂ) •
        cliffordDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
            sphericalUStarCoord m p P b ℓ (-m - p)) ℓ) :=
  ⟨hP.hilbertPFamily_eq_iterate_tStar hb hm, hP.hilbertPFamily_eq_iterate_uStar hb hm⟩

end IsCliffordMonogenicHomogeneous

/-! ## The printed constants of (5.37) -/

/-- The continuous function `c|ξ|^a ℓ(R(ξ))` off `0`. -/
theorem continuousOn_cpow_norm_mul_dual {c a : ℂ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : Continuous g) :
    ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin m) => c * ((‖ξ‖ : ℂ) ^ a * (g ξ : ℂ)))
      {ξ | ξ ≠ 0} := by
  intro ξ hξ
  have hpow : ContinuousAt (fun ξ : EuclideanSpace ℝ (Fin m) => (‖ξ‖ : ℂ) ^ a) ξ :=
    (Complex.continuous_ofReal.comp continuous_norm).continuousAt.cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hξ))
  exact (continuousAt_const.mul (hpow.mul
    (Complex.continuous_ofReal.comp hg).continuousAt)).continuousWithinAt

/-- **`H₁ ≠ 0` for `m = 2`, `P = (x₁, x₀)`**: `F[H₁]` is the function `c|ξ|^{−1}ℓ(ξP(ξ))`,
continuous off `0` and nonzero at `ξ = (1, 1)`, where `P(ξ) = ξ` and `ξP(ξ) = −2`. -/
theorem exists_hilbertPFamily_gradientProductPlane_ne_zero :
    ∃ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra 2),
      hilbertPFamily 2 1 gradientProductPlane 𝐠 ℓ ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ
    (euclideanClifford_one_ne_zero (n := 2))
  refine ⟨ℓ, fun h0 => ?_⟩
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  have hb := linearIndependent_euclideanCliffordGenerator (m := 2)
  have hf := hP.isFunctionDist_fourier_uStar hb two_pos ℓ
    (s := -((2 : ℕ) : ℂ) - 2 * ((1 : ℕ) : ℂ)) (by norm_num)
  have hc : (-(2 / (cauchyConst (2 + 1) 1 : ℂ))) ≠ 0 := by
    have := cauchyConst_ne_zero (n := 2 + 1) (by norm_num) 1
    simp only [ne_eq, neg_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, false_or]
    exact_mod_cast this
  have hU : sphericalUStarCoord 2 1 gradientProductPlane 𝐠 ℓ
      (-((2 : ℕ) : ℂ) - 2 * ((1 : ℕ) : ℂ)) = 0 := by
    rw [hilbertPFamily] at h0
    exact (smul_eq_zero.1 h0).resolve_left hc
  rw [hU] at hf
  have h0f : IsFunctionDist (𝓕 (0 : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)))
      (fun _ => (0 : ℂ)) := fun φ => by
    refine ⟨by simp, ?_⟩
    simp
  have hae := hf.ae_eq h0f
  have hcont := continuousOn_cpow_norm_mul_dual (m := 2)
    (c := (-Complex.I) ^ (1 + 1) * radialNormalizer (EuclideanSpace ℝ (Fin 2))
      (-(-((2 : ℕ) : ℂ) - 2 * ((1 : ℕ) : ℂ)) - (2 : ℕ) + 1))
    (a := -(-((2 : ℕ) : ℂ) - 2 * ((1 : ℕ) : ℂ)) - (2 : ℕ) - 2 * ((1 : ℕ) : ℂ) - 1)
    (hP.continuous_dual_vecAt_mul_polyAt hb ℓ)
  have heq := Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae hae)
    (isOpen_ne : IsOpen {ξ : EuclideanSpace ℝ (Fin 2) | ξ ≠ 0}) hcont continuousOn_const
  set ξ₀ : EuclideanSpace ℝ (Fin 2) := (euclideanSpaceEquiv 2).symm (fun _ => 1)
  have he : euclideanSpaceEquiv 2 ξ₀ = fun _ => 1 := by simp [ξ₀]
  have hξ₀ : ξ₀ ≠ 0 := fun h => by
    have := congrFun he 0
    rw [h, map_zero] at this
    simp at this
  have hpv : polyAt 2 gradientProductPlane 𝐠 ξ₀ = vecAt 2 ξ₀ := by
    rw [polyAt, vecAt, he, ι_eq_sum_smul_generator]
    simp [gradientProductPlane, Fin.sum_univ_two, euclideanCliffordGenerator]
  have hv := heq hξ₀
  simp only at hv
  rw [hpv, vecAt_mul_vecAt, map_smul, smul_eq_mul] at hv
  have hn : (‖ξ₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ₀
  refine (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero))
    (radialNormalizer_ne_zero_of_re_pos (V := EuclideanSpace ℝ (Fin 2)) (by simp; norm_num)))
      (mul_ne_zero ?_ ?_)) hv
  · rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  · have : -(‖ξ₀‖ ^ 2) * ℓ 1 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 hξ₀))) hℓ
    exact_mod_cast this

/-- **The printed constants of [BDKD05b, §3], p. 914; [BDKD05bb, Remark 5.6, (5.37)], p. 18 fail**:
`H_p = −1/(2^{(p+1)/2}(p − 2)!!) Γ((m + p)/2)/Γ((m + 2p + 1)/2) ∂ᵖT_{−m−p,p}` for odd `p` (and the
even form) is false at `m = 2`, `p = 1`, `P = (x₁, x₀)`: the true constant is `−1/(2π)`
(`hilbertPFamily_eq_iterate_tStar`), the printed one `−1/3`, and `H₁ ≠ 0`. -/
theorem not_forall_hilbertPFamily_eq_iterate_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      (Odd p → hilbertPFamily 2 p P 𝐠 = fun ℓ =>
        ((-(1 / (2 ^ ((p + 1) / 2) * ((p - 2).doubleFactorial : ℝ))) *
            (Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2) /
              Real.Gamma ((((2 : ℕ) : ℝ) + 2 * p + 1) / 2)) : ℝ) : ℂ) •
          cliffordDiracLeft^[p] (fun ℓ =>
            ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
              sphericalTStarDual 2 p P 𝐠 ℓ (-((2 : ℕ) : ℂ) - p)) ℓ) ∧
      (Even p → hilbertPFamily 2 p P 𝐠 = fun ℓ =>
        (((1 / (2 ^ (p / 2) * ((p - 1).doubleFactorial : ℝ))) *
            (Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) /
              Real.Gamma ((((2 : ℕ) : ℝ) + 2 * p + 1) / 2)) : ℝ) : ℂ) •
          cliffordDiracLeft^[p] (fun ℓ =>
            ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
              sphericalUStarCoord 2 p P 𝐠 ℓ (-((2 : ℕ) : ℂ) - p)) ℓ) := by
  intro h
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  have hb := linearIndependent_euclideanCliffordGenerator (m := 2)
  have h1 := (h 1 gradientProductPlane hP).1 odd_one
  have h2 := hP.hilbertPFamily_eq_iterate_tStar hb two_pos odd_one
  obtain ⟨ℓ, hℓ⟩ := exists_hilbertPFamily_gradientProductPlane_ne_zero
  have e1 := congrFun h1 ℓ
  have e2 := congrFun h2 ℓ
  set X := cliffordDiracLeft^[1] (fun ℓ =>
    ((Real.Gamma (((1 : ℕ) : ℝ) / 2) / Real.pi ^ (((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) •
      sphericalTStarDual 2 1 gradientProductPlane 𝐠 ℓ (-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))) ℓ
  have hX : X ≠ 0 := fun hX => hℓ (by rw [e2, hX]; ext φ; simp)
  have hsub := e1.symm.trans e2
  have hc := smul_left_injective ℂ hX hsub
  have hc' := Complex.ofReal_injective hc
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have h32 : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h52 : Real.Gamma (5 / 2) = 3 / 2 * Real.Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  norm_num at hc'
  rw [h52, h32] at hc'
  field_simp at hc'
  linarith [Real.two_le_pi]

/-! ## [BDKD05bb, p. 13]: the adjoint of `T_{−m−p,p}` and the analogue of `P(4)` -/

/-- **`T_{−m−p,p}` coincides with its adjoint up to the sign `(−1)^{p+1}`** [BDKD05bb, §5.1, p. 13],
on the symbol, for vector-valued `P_p`: `F[T*_{−m−p,p}]` is the function
`σ_ℓ(ξ) = (−i)ᵖ π^{(m+p)/2}/Γ((m + p)/2) |ξ|^{−p} ℓ(P_p(ξ))`, and the symbol of the adjoint, complex
and Clifford conjugate, `conj σ_{ℓ ∘ conj}`, is `(−1)^{p+1}σ_ℓ`. -/
theorem IsCliffordMonogenicHomogeneous.isFunctionDist_fourier_tStar_adjoint {p : ℕ}
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P) (hm : 0 < m) :
    (∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsFunctionDist (𝓕 (sphericalTStarDual m p P 𝐠 ℓ (-m - p)))
        (fun ξ => ((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) * (ℓ (polyAt m P 𝐠 ξ) : ℂ)))) ∧
    ∀ (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (ξ : EuclideanSpace ℝ (Fin m)),
      starRingEnd ℂ (((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) * ((ℓ ∘ₗ cliffordConj) (polyAt m P 𝐠 ξ) : ℂ))) =
        (-1) ^ (p + 1) * (((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) * (ℓ (polyAt m P 𝐠 ξ) : ℂ))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun ℓ => ?_, fun ℓ ξ => ?_⟩
  · refine (hP.isFunctionDist_fourier_tStar linearIndependent_euclideanCliffordGenerator hm ℓ
      (s := -m - p) (by simp; linarith)).congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [show -(-(m : ℂ) - p) - m = p by ring, show (p : ℂ) - 2 * p = -(p : ℂ) by ring]
  · have hc : cliffordConj (polyAt m P 𝐠 ξ) = -polyAt m P 𝐠 ξ := by
      simp only [polyAt, map_sum, map_smul, cliffordConj_generator, smul_neg,
        Finset.sum_neg_distrib]
    have hN : radialNormalizer (EuclideanSpace ℝ (Fin m)) (p : ℂ) =
        ((Real.pi ^ (((p : ℝ) + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) /
          Real.Gamma (((p : ℝ) + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) : ℝ) : ℂ) := by
      rw [← radialNormalizer_ofReal]; push_cast; rfl
    have hr : (‖ξ‖ : ℂ) ^ (-(p : ℂ)) = ((‖ξ‖ ^ (-(p : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (norm_nonneg _)]; push_cast; rfl
    have hI : Complex.I ^ p = (-1) ^ p * (-Complex.I) ^ p := by
      rw [← mul_pow, neg_one_mul, neg_neg]
    rw [LinearMap.comp_apply, hc, map_neg, hN, hr]
    simp only [map_mul, map_pow, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
      Complex.ofReal_neg]
    rw [hI]
    ring

/-- **The symbol of `T*_{−3,1}/(2π)`** for `m = 2`, `P = (x₁, x₀)`: `−iℓ(P(ξ))/|ξ|`
(`π^{3/2}/Γ(3/2) = 2π`). -/
theorem isFunctionDist_fourier_gradientProductPlane_tStar
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra 2)) :
    IsFunctionDist (𝓕 (((1 / (2 * Real.pi) : ℝ) : ℂ) •
      sphericalTStarDual 2 1 gradientProductPlane 𝐠 ℓ (-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))))
      (fun ξ => -Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) *
        (ℓ (polyAt 2 gradientProductPlane 𝐠 ξ) : ℂ))) := by
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  have hb := linearIndependent_euclideanCliffordGenerator (m := 2)
  have hπ : 0 < Real.pi := Real.pi_pos
  -- the normalizer `π^{3/2}/Γ(3/2) = 2π`
  have hN : radialNormalizer (EuclideanSpace ℝ (Fin 2))
      (-(-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) - (2 : ℕ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [show -(-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) - (2 : ℕ) = ((1 : ℝ) : ℂ) by push_cast; ring,
      radialNormalizer_ofReal, finrank_euclideanSpace_fin]
    congr 1
    have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [show ((1 : ℝ) + (2 : ℕ)) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.rpow_add hπ, Real.rpow_one, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hπ
    field_simp
  rw [FourierTransform.fourier_smul]
  refine ((hP.isFunctionDist_fourier_tStar hb two_pos ℓ (by norm_num)).smul _).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [hN, show -(-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) - (2 : ℕ) - 2 * ((1 : ℕ) : ℂ) = -1 by
    push_cast; ring]
  have : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hπ.ne')
  push_cast
  field_simp

/-- **`P(ξ)² = −|ξ|²`** for `P = (x₁, x₀)`. -/
theorem polyAt_gradientProductPlane_mul_self (ξ : EuclideanSpace ℝ (Fin 2)) :
    polyAt 2 gradientProductPlane 𝐠 ξ * polyAt 2 gradientProductPlane 𝐠 ξ =
      -(‖ξ‖ ^ 2) • (1 : EuclideanCliffordAlgebra 2) := by
  set w : EuclideanSpace ℝ (Fin 2) := (euclideanSpaceEquiv 2).symm ![ξ 1, ξ 0]
  have hw : euclideanSpaceEquiv 2 w = ![ξ 1, ξ 0] := by simp [w]
  have hpw : polyAt 2 gradientProductPlane 𝐠 ξ = vecAt 2 w := by
    rw [polyAt, vecAt, hw, ι_eq_sum_smul_generator]
    simp [gradientProductPlane, Fin.sum_univ_two, euclideanCliffordGenerator]
  have hn : ‖w‖ = ‖ξ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      show w 0 = ξ 1 from congrFun hw 0, show w 1 = ξ 0 from congrFun hw 1, add_comm]
  rw [hpw, vecAt_mul_vecAt, hn]

/-- **The symbol of `δ` as the square of that of `T*_{−3,1}/(2π)`**: `(−i)²|ξ|⁻²ℓ(P(ξ)²) = ℓ(1)`. -/
theorem isFunctionDist_fourier_deltaFamily_gradientProductPlane
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra 2)) :
    IsFunctionDist (𝓕 (deltaFamily 2 ℓ)) fun ξ => -Complex.I * -Complex.I *
      ((‖ξ‖ : ℂ) ^ ((-1 : ℂ) + -1) * (ℓ (polyAt 2 gradientProductPlane 𝐠 ξ *
        polyAt 2 gradientProductPlane 𝐠 ξ) : ℂ)) := by
  rw [deltaFamily, FourierTransform.fourier_smul]
  refine (isFunctionDist_fourier_delta.smul _).congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
  rw [polyAt_gradientProductPlane_mul_self, map_smul, smul_eq_mul]
  have hcp := cpow_norm_mul_sq hξ (-1 + -1)
  rw [show (-1 + -1 : ℂ) + 2 = 0 by ring, Complex.cpow_zero] at hcp
  push_cast
  linear_combination (-(ℓ 1 : ℂ)) * hcp + (‖ξ‖ : ℂ) ^ (-1 + -1 : ℂ) * (‖ξ‖ : ℂ) ^ 2 *
    (ℓ 1 : ℂ) * Complex.I_sq

/-- **`(T_{−3,1}/(2π)) ∗ (T_{−3,1}/(2π)) = δ`** for `m = 2`, `P = (x₁, x₀)`, `T_{−3,1} = T*_{−3,1}`:
the symbol of `T*_{−3,1}/(2π)` is `−iℓ(P(ξ))/|ξ|`, and `P(ξ)² = −|ξ|²`. -/
theorem isCliffordConvolution_gradientProductPlane_tStar :
    IsCliffordConvolution 2
      (fun ℓ => ((1 / (2 * Real.pi) : ℝ) : ℂ) •
        sphericalTStarDual 2 1 gradientProductPlane 𝐠 ℓ (-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)))
      (fun ℓ => ((1 / (2 * Real.pi) : ℝ) : ℂ) •
        sphericalTStarDual 2 1 gradientProductPlane 𝐠 ℓ (-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)))
      (deltaFamily 2) :=
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  isBasisConvolution_of_fourier (hP.continuous_dual_polyAt) (hP.continuous_dual_polyAt)
    (fun t ξ => hP.polyAt_smul t ξ) (fun t ξ => hP.polyAt_smul t ξ)
    isFunctionDist_fourier_gradientProductPlane_tStar
    isFunctionDist_fourier_gradientProductPlane_tStar
    isFunctionDist_fourier_deltaFamily_gradientProductPlane two_pos (by norm_num)

/-- **[BDKD05b, §3], p. 913; [BDKD05bb, §5.1], p. 13, as printed**: "`T_{−m−p,p} ∗ f` does not
satisfy an analogue of `P(4)`" — no multiple `cT_{−m−p,p}`, `c ≠ 0`, is its own convolution inverse
— fails for `m = 2`, `p = 1`, `P = (x₁, x₀)`
(`isCliffordConvolution_gradientProductPlane_tStar`). -/
theorem not_forall_not_isCliffordConvolution_tStar_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      1 ≤ p → ¬ ∃ c : ℂ, c ≠ 0 ∧
        IsCliffordConvolution 2 (fun ℓ => c • sphericalTStarDual 2 p P 𝐠 ℓ (-((2 : ℕ) : ℂ) - p))
          (fun ℓ => c • sphericalTStarDual 2 p P 𝐠 ℓ (-((2 : ℕ) : ℂ) - p)) (deltaFamily 2) := fun h =>
  h 1 gradientProductPlane isVectorMonogenicHomogeneous_gradientProductPlane le_rfl
    ⟨_, by exact_mod_cast (one_div_pos.2 (mul_pos two_pos Real.pi_pos)).ne',
      isCliffordConvolution_gradientProductPlane_tStar⟩

/-! ## [BDKD05bb, Proposition 5.1 (i)]: `C_p ∉ L₁^loc` for `p ≥ 1` -/

/-- The gradient `P = (0, x₂, x₁)` of the harmonic `x₁x₂` on `ℝ³`, a vector-valued homogeneous
monogenic of degree `1` not depending on `x₀`. -/
def gradientProductSpace : Fin 3 → EuclideanPoint 3 → ℝ :=
  ![fun _ => 0, fun x => x 2, fun x => x 1]

theorem coordDeriv_gradientProductSpace (i k : Fin 3) (x : EuclideanPoint 3) :
    coordDeriv i (gradientProductSpace k) x =
      if k = 1 then (if i = 2 then 1 else 0)
      else if k = 2 then (if i = 1 then 1 else 0) else 0 := by
  fin_cases k
  · simp [gradientProductSpace, coordDeriv]
  · simpa [gradientProductSpace] using coordDeriv_apply_coord i 2 x
  · simpa [gradientProductSpace] using coordDeriv_apply_coord i 1 x

theorem isVectorMonogenicHomogeneous_gradientProductSpace :
    IsVectorMonogenicHomogeneous 1 gradientProductSpace := by
  have hP : ∀ k, Differentiable ℝ (gradientProductSpace k) := fun k => by
    fin_cases k
    · exact differentiable_const _
    · exact differentiable_apply 2
    · exact differentiable_apply 1
  have hanti := euclideanCliffordGenerator_anticommute (n := 3) (i := 1) (j := 2) (by decide)
  refine ⟨fun k => ?_, fun k t x => ?_, ?_, ?_⟩
  · fin_cases k
    · exact contDiff_const
    · exact contDiff_apply ℝ (fun _ => ℝ) 2
    · exact contDiff_apply ℝ (fun _ => ℝ) 1
  · fin_cases k <;> simp [gradientProductSpace]
  · funext x
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i) = 𝐠 i :=
      fun i => rfl
    simp only [smoothDirac, Pi.zero_apply, hgen]
    simp only [smoothPartial_vector hP]
    simp [coordDeriv_gradientProductSpace, Fin.sum_univ_three, hanti]
  · funext x
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i) = 𝐠 i :=
      fun i => rfl
    simp only [smoothRightDirac, Pi.zero_apply, hgen]
    simp only [smoothPartial_vector hP]
    simp [coordDeriv_gradientProductSpace, Fin.sum_univ_three, add_comm (𝐠 2 * 𝐠 1), hanti]

/-- **[BDKD05b, Proposition 3.1 (i)], p. 913; [BDKD05bb, Proposition 5.1 (i)], p. 13, as printed**:
`C_p = (1/a_{m+1,p}) x̄e₀P_p(x)/|x|^{m+1+2p} ∈ L₁^loc(ℝ^{m+1})` for every `p` fails: at `m = 2`,
`p = 1`, `P = (0, x₂, x₁)`, a coordinate `ℓ(C₁)` with `ℓ(−e₁e₀e₂) ≠ 0` is homogeneous of degree `−3`
on `ℝ³` and nonzero at `e₁` (`not_locallyIntegrable_of_homogeneous`). -/
theorem not_forall_locallyIntegrable_generalizedCauchyKernel_printed :
    ¬ ∀ (p : ℕ) (ι : Type) [Fintype ι] (P : ι → EuclideanPoint (2 + 1) → ℝ)
      (b : ι → EuclideanCliffordAlgebra (2 + 1)), IsCliffordMonogenicHomogeneous p P b →
      LinearIndependent ℝ b → (∀ k x, coordDeriv 0 (P k) x = 0) →
      ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (2 + 1)),
        LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin (2 + 1)) => 1 / cauchyConst (2 + 1) p *
          (‖x‖ ^ (-((2 + 1 + 2 * p : ℕ) : ℝ)) *
            ℓ (-vecAt (2 + 1) x * 𝐠 0 * polyAt (2 + 1) P b x))) volume := by
  intro h
  have hP := isVectorMonogenicHomogeneous_gradientProductSpace
  have hb := linearIndependent_euclideanCliffordGenerator (m := 3)
  have h0 : ∀ k x, coordDeriv 0 (gradientProductSpace k) x = 0 := fun k x => by
    rw [coordDeriv_gradientProductSpace]; simp
  set x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hx₀n : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀ : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hx₀n]; exact one_ne_zero)
  have hpx : polyAt 3 gradientProductSpace 𝐠 x₀ = 𝐠 2 := by
    simp [polyAt, gradientProductSpace, Fin.sum_univ_three, x₀]
  have hvx : vecAt 3 x₀ * vecAt 3 x₀ = -1 := by
    rw [vecAt_mul_vecAt, hx₀n]; simp
  have hv : -vecAt 3 x₀ * 𝐠 0 * 𝐠 2 ≠ 0 :=
    ((((isUnit_of_mul_self_eq_neg_one hvx).neg).mul
      (isUnit_of_mul_self_eq_neg_one (euclideanCliffordGenerator_sq 0))).mul
      (isUnit_of_mul_self_eq_neg_one (euclideanCliffordGenerator_sq 2))).ne_zero
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ hv
  have hl := h 1 (Fin 3) gradientProductSpace 𝐠 hP hb h0 ℓ
  have ha : cauchyConst (2 + 1) 1 ≠ 0 := cauchyConst_ne_zero (by norm_num) 1
  -- the coordinate through the vector `x`
  have hexp : ∀ x : EuclideanSpace ℝ (Fin 3),
      ℓ (-vecAt 3 x * 𝐠 0 * polyAt 3 gradientProductSpace 𝐠 x) =
        ∑ k, gradientProductSpace k (euclideanSpaceEquiv 3 x) *
          (ℓ ∘ₗ LinearMap.mulRight ℝ (-(𝐠 0 * 𝐠 k))) (vecAt 3 x) := fun x => by
    simp only [polyAt, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      LinearMap.comp_apply, LinearMap.mulRight_apply, mul_neg, neg_mul, mul_assoc]
  refine not_locallyIntegrable_of_homogeneous volume (x₀ := x₀) ?_ hx₀ ?_ ?_ hl
  · intro t ht x hx
    simp only [finrank_euclideanSpace_fin]
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _), vecAt_smul,
      hP.polyAt_smul, pow_one,
      show -(t • vecAt 3 x) * 𝐠 0 * (t • polyAt 3 gradientProductSpace 𝐠 x) =
        (t * t) • (-vecAt 3 x * 𝐠 0 * polyAt 3 gradientProductSpace 𝐠 x) by
        rw [← smul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul],
      map_smul, smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
  · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
        ℓ (-vecAt 3 x * 𝐠 0 * polyAt 3 gradientProductSpace 𝐠 x) := by
      simp only [hexp]
      exact continuous_finsetSum _ fun k _ =>
        ((hP.contDiff k).continuous.comp (euclideanSpaceEquiv 3).continuous).mul
          (continuous_dual_vecAt _)
    exact continuousAt_const.mul ((continuous_norm.continuousAt.rpow_const
      (Or.inl (by rw [hx₀n]; exact one_ne_zero))).mul hcont.continuousAt)
  · rw [hpx, hx₀n, Real.one_rpow, one_mul]
    exact mul_ne_zero (one_div_ne_zero ha) hℓ

end CliffordAnalysis
