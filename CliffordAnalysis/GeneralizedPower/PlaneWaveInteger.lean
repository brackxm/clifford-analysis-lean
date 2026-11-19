/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveCK
public import CliffordAnalysis.CKSmooth.GeneralizedPowerPolynomial
public import CliffordAnalysis.CKSmooth.ExponentialPlaneWave

/-!
# The plane-wave integrals at natural exponents

[DSS92, III.4.3, Lemma 4.3.5 and Theorem 4.3.6, pp. 345–346]. For a natural exponent `j` the
plane-wave integrals `C_j(Pₖ) = ∫ ψ_ω((⟨x, ω⟩ + i x₀)ʲ) Pₖ dσ` and `S_j(Pₖ) = ∫ ψ_ω((⟨x, ω⟩ + i
x₀)ʲ) ω Pₖ dσ` are monogenic on all of `ℝ^{n+1}`, and `t ↦ tʲ` is real, so the imaginary constants
vanish (`funkHeckeCoefficient_im_pow`, the source's `S_k(t) = 0`). With (4.11) on `{0 < x₀ < |x|}`
(`GeneralizedPower/PlaneWaveCK.lean`), the generalized powers at even integers being polynomial
(`CKSmooth/GeneralizedPowerPolynomial.lean`), and the identity theorem, for `n ≥ 2` and every `s`,
on all of `ℝ^{n+1}`,

`C_{k+2s}(Pₖ) = (−1)ˢ λ_k(t^{k+2s}) CK(x^{2s} Pₖ)`   (`planeWaveIntegral_pow_add_two_mul`),
`S_{k+2s+1}(Pₖ) = (−1)ˢ λ_{k+1}(t^{k+2s+1}) CK(x^{2s+1} Pₖ)`
  (`planeWaveIntegral_pow_sphereMulWeight_add_two_mul`),

the source's `C_{k+2s}^±(Pₖ) = (−1)ˢ A_{m−1} C_k(k + 2s) X_k^{2s} Pₖ` and its `S` companion: the
CK extensions of `x^{2s} Pₖ` and `x^{2s+1} Pₖ` as plane-wave integrals. For `j < k`,
`λ_k(tʲ) = 0` (the source's `C_k(t) = 0` for `t < k`) and `C_j(Pₖ) = 0` everywhere
(`planeWaveIntegral_pow_eq_zero_of_lt`); the Funk–Hecke constants have the parity of `k`,
`λ_k(F(−·)) = (−1)ᵏ λ_k(F)` (`funkHeckeCoefficient_comp_neg`), so `C_j(Pₖ) = 0` also for `k + j`
odd (`planeWaveIntegral_pow_eq_zero_of_odd`, the source's `C_k(t) = 0` for `k + t` odd).
Together, with `j = 0` read off the Funk–Hecke formula for the constant profile, `C_l(Pₖ) = 0` for
every `l ∈ ℕ` not of the form `k + 2s` and `S_l(Pₖ) = 0` for every `l` not of the form `k + 2s + 1`
(`planeWaveIntegral_pow_eq_zero_of_ne`, `planeWaveIntegral_pow_sphereMulWeight_eq_zero_of_ne`):
the vanishing in [Som88, Proposition 4, p. 110].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- `Re (t^j) = tʲ` for the principal power at a natural exponent. -/
theorem re_ofReal_cpow_natCast (t : ℝ) (j : ℕ) : ((t : ℂ) ^ ((j : ℝ) : ℂ)).re = t ^ j := by
  rw [ofReal_natCast, cpow_natCast, ← ofReal_pow, ofReal_re]

theorem im_ofReal_cpow_natCast (t : ℝ) (j : ℕ) : ((t : ℂ) ^ ((j : ℝ) : ℂ)).im = 0 := by
  rw [ofReal_natCast, cpow_natCast, ← ofReal_pow, ofReal_im]

/-- **`S_k(j) = 0`** [DSS92, III.4.3, Lemma 4.3.5 (i), p. 345]: at a natural exponent the
imaginary Funk–Hecke constants vanish. -/
theorem funkHeckeCoefficient_im_pow (k j : ℕ) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((j : ℝ) : ℂ)).im) = 0 := by
  simp only [im_ofReal_cpow_natCast]
  simpa using funkHeckeCoefficient_const_mul 0 (fun _ => (1 : ℝ)) k

/-- Plane-wave integrals of `zʲ` are monogenic on all of `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_planeWaveIntegral_pow (j : ℕ)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    SmoothCKMonogenicOnNhd (planeWaveIntegral n (fun z => z ^ j) h) univ :=
  smoothCKMonogenicOnNhd_planeWaveIntegral isOpen_univ (differentiable_pow j).differentiableOn h
    isOpen_univ fun _ _ _ => mem_univ _

/-- The point `(1/2, e₀)` of `{0 < x₀ < |x|}`. -/
theorem half_mem_generalizedPowerDomain_inter_pos (hn : 1 ≤ n) :
    (((1 : ℝ) / 2, (Pi.single ⟨0, by omega⟩ 1 : EuclideanPoint n)) : ℝ × EuclideanPoint n) ∈
      axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1} := by
  have he : euclideanNormSq (Pi.single ⟨0, by omega⟩ 1 : EuclideanPoint n) = 1 := by
    simp only [euclideanNormSq]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  refine ⟨?_, show (0 : ℝ) < 1 / 2 by norm_num⟩
  rw [mem_axialDomain_generalizedPowerDomain, he]
  norm_num

/-- Two functions monogenic on `ℝ^{n+1}` that agree on `{0 < x₀ < |x|}` agree everywhere. -/
theorem eq_of_smoothCKMonogenicOnNhd_univ_of_eqOn (hn : 2 ≤ n)
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F univ) (hG : SmoothCKMonogenicOnNhd G univ)
    (h : EqOn F G (axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1})) :
    F = G := by
  have hU : IsOpen (axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1}) :=
    (isOpen_axialDomain isOpen_generalizedPowerDomain).inter
        (isOpen_lt continuous_const continuous_fst)
  have hp := half_mem_generalizedPowerDomain_inter_pos (n := n) (by omega)
  have hev : F =ᶠ[𝓝 _] G := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h
  funext p
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) isOpen_univ
    isPreconnected_univ hF hG (mem_univ _) hev (mem_univ p)

/-- **The plane-wave integrals `C_{k+2s}(Pₖ)` are polynomial** [DSS92, III.4.3, Theorem 4.3.6 (i),
p. 345], `n ≥ 2`, `k + 2s > 0`: on all of `ℝ^{n+1}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^{k+2s}) Pₖ(ω) dσ(ω) = (−1)ˢ λ_k(t^{k+2s}) CK(x^{2s} Pₖ)`. -/
theorem planeWaveIntegral_pow_add_two_mul (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) (hks : 0 < k + 2 * s) :
    planeWaveIntegral n (fun z => z ^ (k + 2 * s)) (sphereRestrictCoord n M) = fun p =>
      ((-1 : ℝ) ^ s * funkHeckeCoefficient n k (fun t => t ^ (k + 2 * s))) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * s) M)) p := by
  set N := k + 2 * s
  have hα : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hks
  have hrep := eqOn_planeWaveIntegral_cpow_generalizedPower_of_pos hn hα hM
  have hfun : (fun z : ℂ => z ^ ((N : ℝ) : ℂ)) = fun z => z ^ N := by
    funext z; rw [ofReal_natCast, cpow_natCast]
  rw [hfun] at hrep
  simp only [re_ofReal_cpow_natCast, funkHeckeCoefficient_im_pow, zero_smul, sub_zero] at hrep
  have he : (N : ℝ) - k = 2 * (s : ℝ) := by simp only [N]; push_cast; ring
  rw [he] at hrep
  refine eq_of_smoothCKMonogenicOnNhd_univ_of_eqOn hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_pow N _)
    (smoothCKMonogenicOnNhd_smul_ckRealize_ckExtension _ _) fun p hp => ?_
  rw [hrep hp]
  dsimp only
  rw [eqOn_innerGeneralizedPower_two_mul hn s hM hp.1, smul_smul, mul_comm]

/-- **The plane-wave integrals `S_{k+2s+1}(Pₖ)` are polynomial** [DSS92, III.4.3, Theorem 4.3.6
(ii), p. 346], `n ≥ 2`: on all of `ℝ^{n+1}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^{k+2s+1}) ω Pₖ(ω) dσ(ω) = (−1)ˢ λ_{k+1}(t^{k+2s+1}) CK(x^{2s+1} Pₖ)`. -/
theorem planeWaveIntegral_pow_sphereMulWeight_add_two_mul (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) :
    planeWaveIntegral n (fun z => z ^ (k + 2 * s + 1)) (sphereMulWeight (sphereRestrictCoord n M)) =
      fun p => ((-1 : ℝ) ^ s * funkHeckeCoefficient n (k + 1) (fun t => t ^ (k + 2 * s + 1))) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * s + 1) M)) p := by
  set N := k + 2 * s + 1
  have hα : (0 : ℝ) < (N : ℝ) := by positivity
  have hrep := eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_pos hn hα hM
  have hfun : (fun z : ℂ => z ^ ((N : ℝ) : ℂ)) = fun z => z ^ N := by
    funext z; rw [ofReal_natCast, cpow_natCast]
  rw [hfun] at hrep
  simp only [re_ofReal_cpow_natCast, funkHeckeCoefficient_im_pow, zero_smul, add_zero] at hrep
  have he : (N : ℝ) - k - 1 = 2 * (s : ℝ) := by simp only [N]; push_cast; ring
  rw [he] at hrep
  refine eq_of_smoothCKMonogenicOnNhd_univ_of_eqOn hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_pow N _)
    (smoothCKMonogenicOnNhd_smul_ckRealize_ckExtension _ _) fun p hp => ?_
  rw [hrep hp]
  dsimp only
  rw [eqOn_outerGeneralizedPower_two_mul hn s hM hp.1, smul_smul, mul_comm]

/-- If `λ_k(tʲ) = 0`, `0 < j`, then `∫ ψ_ω((⟨x, ω⟩ + i x₀)ʲ) Pₖ(ω) dσ(ω)` vanishes on all of
`ℝ^{n+1}`, `n ≥ 2`. -/
theorem planeWaveIntegral_pow_eq_zero_of_funkHecke (hn : 2 ≤ n) {k j : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (hj : 0 < j)
    (hlam : funkHeckeCoefficient n k (fun t => t ^ j) = 0) :
    planeWaveIntegral n (fun z => z ^ j) (sphereRestrictCoord n M) = 0 := by
  have hα : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hrep := eqOn_planeWaveIntegral_cpow_generalizedPower_of_pos hn hα hM
  have hfun : (fun z : ℂ => z ^ ((j : ℝ) : ℂ)) = fun z => z ^ j := by
    funext z; rw [ofReal_natCast, cpow_natCast]
  rw [hfun] at hrep
  simp only [re_ofReal_cpow_natCast, funkHeckeCoefficient_im_pow, zero_smul, sub_zero, hlam]
    at hrep
  have h0 : SmoothCKMonogenicOnNhd (fun p => (0 : ℝ) • planeWaveIntegral n (fun z => z ^ j)
      (sphereRestrictCoord n M) p) univ :=
    (smoothCKMonogenicOnNhd_planeWaveIntegral_pow j _).const_smul isOpen_univ 0
  have := eq_of_smoothCKMonogenicOnNhd_univ_of_eqOn hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_pow j _) h0 fun p hp => by
      rw [hrep hp, zero_smul]
  rw [this]
  funext p
  simp

/-- **`C_j(Pₖ) = 0` for `j < k`** [DSS92, III.4.3, Lemma 4.3.5 (iii), p. 345], `n ≥ 2`, `0 < j`:
`λ_k(tʲ) = 0`, so `∫ ψ_ω((⟨x, ω⟩ + i x₀)ʲ) Pₖ(ω) dσ(ω)` vanishes on all of `ℝ^{n+1}`. -/
theorem planeWaveIntegral_pow_eq_zero_of_lt (hn : 2 ≤ n) {k j : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hj : 0 < j) (hjk : j < k) :
    planeWaveIntegral n (fun z => z ^ j) (sphereRestrictCoord n M) = 0 :=
  planeWaveIntegral_pow_eq_zero_of_funkHecke hn hM hj (funkHeckeCoefficient_pow_eq_zero hjk)

/-! ## Parity -/

/-- **The Funk–Hecke constants have the parity of `k`**: `λ_k(F(−·)) = (−1)ᵏ λ_k(F)`, `n ≥ 2`, `F`
continuous on `[−1, 1]` — the Gegenbauer (Chebyshev, for `n = 2`) polynomial has the parity of
its degree and the weight is even. -/
theorem funkHeckeCoefficient_comp_neg (hn : 2 ≤ n) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1))
    (k : ℕ) :
    funkHeckeCoefficient n k (fun t => F (-t)) = (-1) ^ k * funkHeckeCoefficient n k F := by
  have hF' : ContinuousOn (fun t => F (-t)) (Icc (-1) 1) :=
    hF.comp continuous_neg.continuousOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · rw [funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn hF',
      funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn hF]
    have hT : ∀ t : ℝ, (Polynomial.Chebyshev.T ℝ k).eval t =
        (-1) ^ k * (Polynomial.Chebyshev.T ℝ k).eval (-t) := fun t => by
      have h := Polynomial.Chebyshev.T_eval_neg (R := ℝ) (k : ℤ) t
      rw [Int.coe_negOnePow_natCast] at h
      push_cast at h
      rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    have hint : ∀ t : ℝ, F (-t) * (Polynomial.Chebyshev.T ℝ k).eval t *
        (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) = (-1) ^ k * (F (-t) *
          (Polynomial.Chebyshev.T ℝ k).eval (-t) * (1 - (-t) ^ 2) ^ (-(1 / 2 : ℝ))) := fun t => by
      rw [hT t, neg_sq]; ring
    simp_rw [hint]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun u => F u * (Polynomial.Chebyshev.T ℝ k).eval u *
        (1 - u ^ 2) ^ (-(1 / 2 : ℝ)))]
    norm_num
    ring
  · rw [funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn h3 hF',
      funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn h3 hF]
    set G := gegenbauerPolynomial (((n : ℝ) - 2) / 2) k
    have hG : ∀ t : ℝ, G.eval t = (-1) ^ k * G.eval (-t) := fun t => by
      rw [gegenbauerPolynomial_eval_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
      rfl
    have hint : ∀ t : ℝ, F (-t) * (G.eval t / G.eval 1) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) =
        (-1) ^ k * (F (-t) * (G.eval (-t) / G.eval 1) *
          (1 - (-t) ^ 2) ^ (((n : ℝ) - 3) / 2)) := fun t => by
      rw [hG t, neg_sq]; ring
    simp_rw [hint]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun u => F u * (G.eval u / G.eval 1) *
        (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2))]
    norm_num
    ring

/-- **`λ_k(tʲ) = 0` for `k + j` odd**, `n ≥ 2`. -/
theorem funkHeckeCoefficient_pow_eq_zero_of_odd (hn : 2 ≤ n) {k j : ℕ} (hkj : Odd (k + j)) :
    funkHeckeCoefficient n k (fun t => t ^ j) = 0 := by
  have h := funkHeckeCoefficient_comp_neg hn (F := fun t => t ^ j) (continuous_pow j).continuousOn k
  have h' : (fun t : ℝ => (-t) ^ j) = fun t => (-1) ^ j * t ^ j := by
    funext t; rw [neg_pow]
  simp only [h', funkHeckeCoefficient_const_mul] at h
  set lam := funkHeckeCoefficient n k (fun t => t ^ j)
  have h1 : ((-1 : ℝ)) ^ k * (-1) ^ j = -1 := by rw [← pow_add]; exact hkj.neg_one_pow
  have h2 : ((-1 : ℝ)) ^ k * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-(1 / 2 : ℝ) * (-1) ^ k) * h + (lam / 2) * h1 - (lam / 2) * h2

/-- **`C_j(Pₖ) = 0` for `k + j` odd** [DSS92, III.4.3, Lemma 4.3.5 (ii), p. 345], `n ≥ 2`, `0 < j`:
`∫ ψ_ω((⟨x, ω⟩ + i x₀)ʲ) Pₖ(ω) dσ(ω)` vanishes on all of `ℝ^{n+1}`. -/
theorem planeWaveIntegral_pow_eq_zero_of_odd (hn : 2 ≤ n) {k j : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hj : 0 < j) (hkj : Odd (k + j)) :
    planeWaveIntegral n (fun z => z ^ j) (sphereRestrictCoord n M) = 0 :=
  planeWaveIntegral_pow_eq_zero_of_funkHecke hn hM hj
    (funkHeckeCoefficient_pow_eq_zero_of_odd hn hkj)

/-! ## The vanishing of [Som88, Proposition 4] -/

/-- **`C_0(Pₖ) = 0` for `k ≥ 1`**, `n ≥ 1`: `∫ Pₖ dσ = λ_k(1) Pₖ(η) = 0`. -/
theorem planeWaveIntegral_pow_zero_eq_zero (hn : 1 ≤ n) {k : ℕ} (hk : 0 < k)
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    planeWaveIntegral n (fun z => z ^ 0) (sphereRestrictCoord n M) = 0 := by
  obtain ⟨η⟩ : Nonempty (unitSphere n) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  have h := sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic
    (F := fun t => t ^ 0) continuousOn_const hM η
  rw [funkHeckeCoefficient_pow_eq_zero hk, zero_smul] at h
  funext p
  simp only [planeWaveIntegral, pow_zero, map_one, one_mul, sphereRestrictCoord_apply,
    sphereCoordinates_apply, LinearEquiv.symm_apply_apply, Pi.zero_apply]
  simpa using h

/-- **`S_0(Pₖ) = 0`**, `n ≥ 1`: `∫ ω Pₖ(ω) dσ(ω) = λ_{k+1}(1) η Pₖ(η) = 0`. -/
theorem planeWaveIntegral_pow_zero_sphereMulWeight_eq_zero (hn : 1 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    planeWaveIntegral n (fun z => z ^ 0) (sphereMulWeight (sphereRestrictCoord n M)) = 0 := by
  obtain ⟨η⟩ : Nonempty (unitSphere n) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  have h := sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic
    (F := fun t => t ^ 0) continuousOn_const hM η
  rw [funkHeckeCoefficient_pow_eq_zero (Nat.succ_pos k), zero_smul] at h
  funext p
  simp only [planeWaveIntegral, pow_zero, map_one, one_mul, sphereMulWeight, ContinuousMap.coe_mk,
    cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, spherePoint,
    sphereRestrictCoord_apply, sphereCoordinates_apply, Pi.zero_apply]
  simpa using h

/-- If `λ_{k+1}(tʲ) = 0`, `0 < j`, then `∫ ψ_ω((⟨x, ω⟩ + i x₀)ʲ) ω Pₖ(ω) dσ(ω)` vanishes on all of
`ℝ^{n+1}`, `n ≥ 2`. -/
theorem planeWaveIntegral_pow_sphereMulWeight_eq_zero_of_funkHecke (hn : 2 ≤ n) {k j : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (hj : 0 < j)
    (hlam : funkHeckeCoefficient n (k + 1) (fun t => t ^ j) = 0) :
    planeWaveIntegral n (fun z => z ^ j) (sphereMulWeight (sphereRestrictCoord n M)) = 0 := by
  have hα : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hrep := eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_pos hn hα hM
  have hfun : (fun z : ℂ => z ^ ((j : ℝ) : ℂ)) = fun z => z ^ j := by
    funext z; rw [ofReal_natCast, cpow_natCast]
  rw [hfun] at hrep
  simp only [re_ofReal_cpow_natCast, funkHeckeCoefficient_im_pow, zero_smul, add_zero, hlam]
    at hrep
  have h0 : SmoothCKMonogenicOnNhd (fun p => (0 : ℝ) • planeWaveIntegral n (fun z => z ^ j)
      (sphereMulWeight (sphereRestrictCoord n M)) p) univ :=
    (smoothCKMonogenicOnNhd_planeWaveIntegral_pow j _).const_smul isOpen_univ 0
  have := eq_of_smoothCKMonogenicOnNhd_univ_of_eqOn hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_pow j _) h0 fun p hp => by
      rw [hrep hp, zero_smul]
  rw [this]
  funext p
  simp

/-- `λ_k(tˡ) = 0` unless `l = k + 2s`, `n ≥ 2`. -/
theorem funkHeckeCoefficient_pow_eq_zero_of_ne (hn : 2 ≤ n) {k l : ℕ}
    (hl : ∀ s : ℕ, l ≠ k + 2 * s) : funkHeckeCoefficient n k (fun t => t ^ l) = 0 := by
  rcases lt_or_ge l k with h | h
  · exact funkHeckeCoefficient_pow_eq_zero h
  · refine funkHeckeCoefficient_pow_eq_zero_of_odd hn ?_
    rcases Nat.even_or_odd (l - k) with ⟨s, hs⟩ | ho
    · exact absurd (by omega) (hl s)
    · obtain ⟨s, hs⟩ := ho
      exact ⟨k + s, by omega⟩

/-- **`C_l(Pₖ) = 0` unless `l = k + 2s`** [Som88, Proposition 4, p. 110; DSS92, III.4.3,
Lemma 4.3.5 (ii)–(iii), p. 345], `n ≥ 2`: on all of `ℝ^{n+1}`. -/
theorem planeWaveIntegral_pow_eq_zero_of_ne (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {l : ℕ} (hl : ∀ s : ℕ, l ≠ k + 2 * s) :
    planeWaveIntegral n (fun z => z ^ l) (sphereRestrictCoord n M) = 0 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · exact planeWaveIntegral_pow_zero_eq_zero (by omega)
      (Nat.pos_of_ne_zero fun hk => hl 0 (by omega)) hM
  · exact planeWaveIntegral_pow_eq_zero_of_funkHecke hn hM hl0
      (funkHeckeCoefficient_pow_eq_zero_of_ne hn hl)

/-- **`S_l(Pₖ) = 0` unless `l = k + 2s + 1`** [Som88, Proposition 4, p. 110], `n ≥ 2`: on all of
`ℝ^{n+1}`. -/
theorem planeWaveIntegral_pow_sphereMulWeight_eq_zero_of_ne (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {l : ℕ}
    (hl : ∀ s : ℕ, l ≠ k + 2 * s + 1) :
    planeWaveIntegral n (fun z => z ^ l) (sphereMulWeight (sphereRestrictCoord n M)) = 0 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · exact planeWaveIntegral_pow_zero_sphereMulWeight_eq_zero (by omega) hM
  · exact planeWaveIntegral_pow_sphereMulWeight_eq_zero_of_funkHecke hn hM hl0
      (funkHeckeCoefficient_pow_eq_zero_of_ne hn fun s h => hl s (by omega))

end CliffordAnalysis
