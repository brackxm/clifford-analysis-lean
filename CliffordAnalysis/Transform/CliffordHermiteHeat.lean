/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteWaveletEquation
public import ClassicalAnalysis.Fourier.HeatKernel

/-!
# The heat kernel and the Clifford–Hermite wavelets

[BS00, §§3.1–3.2]: the derivatives `∂ˣⁿ h_t(x − b)` of the heat kernel
`h_t(x) = (4πt)^{−m/2} e^{−|x|²/(4t)}` (`ClassicalAnalysis/Fourier/HeatKernel.lean`) are, up to a
power of `t`, the wavelets `ψ_n^{√(2t), b}`:

`∂ˣⁿ h_t(x − b) = (−1)ⁿ 2^{−(2m+n)/2} π^{−m/2} t^{−(m+n)/2} ψ_n((x − b)/√(2t))
               = (−1)ⁿ 2^{−(3m+2n)/4} π^{−m/2} t^{−(m+2n)/4} ψ_n^{√(2t), b}(x)`

(`iterate_smoothDirac_euclideanHeatKernel`, `iterate_smoothDirac_euclideanHeatKernel_eq_family`); so the wavelet
equation gives the heat equation for `∂ˣⁿ h_t(x − b)` (`hasDerivAt_iterate_smoothDirac_euclideanHeatKernel`),
`n = 0` included.  The source prints the last constant as `2^{−(2m+n)/2}`
(`iterate_smoothDirac_euclideanHeatKernel_printed`, using `cliffordHermiteWaveletC_ne_zero`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- `h_t(x − b) = (4πt)^{−m/2} e^{−|(2t)^{−1/2}(x − b)|²/2}`. -/
theorem euclideanHeatKernel_sub_eq (t : ℝ) (ht : 0 < t) (x b : EuclideanPoint m) :
    euclideanHeatKernel m t (x - b) = (4 * π * t) ^ (-(m : ℝ) / 2) *
      Real.exp (-euclideanNormSq (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) / 2) := by
  rw [euclideanHeatKernel]
  congr 2
  have hs : ((2 * t) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * t)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]; norm_num
  rw [euclideanNormSq_smul, hs, sqSum, euclideanNormSq]
  field_simp
  ring

/-- `∂ˣⁿ [G(c(x − b))] = cⁿ (∂ⁿG)(c(x − b))`. -/
theorem iterate_smoothDirac_comp_smul_sub_left (k : ℕ) (G : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (c : ℝ) (b x : EuclideanPoint m) :
    smoothDirac^[k] (fun x' => G (c • (x' - b))) x = c ^ k • smoothDirac^[k] G (c • (x - b)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show smoothDirac^[k] (fun x' => G (c • (x' - b))) = c ^ k • fun x' => smoothDirac^[k] G (c • (x' - b)) from
        funext ih, smoothDirac_real_smul, Pi.smul_apply, smoothDirac_comp_smul_sub_left, smul_smul, pow_succ]

/-- **The first three lines of the display of [BS00, §3.2]**:
`∂ˣⁿ [2^{−m} π^{−m/2} t^{−m/2} e^{−|x − b|²/(4t)}]
 = (−1)ⁿ 2^{−(m+n/2)} π^{−m/2} t^{−(m+n)/2} e^{−|x − b|²/(4t)} H_n((x − b)/√(2t))
 = (−1)ⁿ 2^{−(2m+n)/2} π^{−m/2} t^{−(m+n)/2} ψ_n((x − b)/√(2t))`, `t > 0`. -/
theorem iterate_smoothDirac_euclideanHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
        ((-1) ^ n * (2 : ℝ) ^ (-((m : ℝ) + n / 2)) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + n) / 2) *
          Real.exp (-euclideanNormSq (x - b) / (4 * t))) •
            cliffordHermiteRadial m 0 n (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) ∧
      smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
        ((-1) ^ n * (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + n) / 2)) •
          cliffordHermiteWavelet m n (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) := by
  set c := (2 * t) ^ (-(1 : ℝ) / 2)
  have hfun : (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) =
      ((4 * π * t) ^ (-(m : ℝ) / 2)) • fun x' =>
        (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) (c • (x' - b)) := by
    funext x'
    rw [Pi.smul_apply, euclideanHeatKernel_sub_eq t ht, smul_smul]
  have hD : smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
      ((4 * π * t) ^ (-(m : ℝ) / 2) * c ^ n * ((-1) ^ n * Real.exp (-euclideanNormSq (c • (x - b)) / 2))) •
        cliffordHermiteRadial m 0 n (c • (x - b)) := by
    rw [hfun, iterate_smoothDirac_real_smul, Pi.smul_apply,
      iterate_smoothDirac_comp_smul_sub_left n (fun y => Real.exp (-euclideanNormSq y / 2) • 1) c b x,
      iterate_smoothDirac_gaussian, smul_smul, smul_smul, mul_assoc]
  have hcn : (4 * π * t) ^ (-(m : ℝ) / 2) * c ^ n =
      (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + n) / 2) := by
    rw [show 4 * π * t = 2 ^ (2 : ℝ) * π * t by norm_num, Real.mul_rpow (by positivity) ht.le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast c,
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) ht.le]
    have h2 : (2 : ℝ) ^ (2 * (-(m : ℝ) / 2)) * (2 : ℝ) ^ (-(1 : ℝ) / 2 * n) =
        (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have h3 : t ^ (-(m : ℝ) / 2) * t ^ (-(1 : ℝ) / 2 * n) = t ^ (-((m : ℝ) + n) / 2) := by
      rw [← Real.rpow_add ht]; ring_nf
    rw [← h2, ← h3]
    ring
  have hexp : Real.exp (-euclideanNormSq (c • (x - b)) / 2) = Real.exp (-euclideanNormSq (x - b) / (4 * t)) := by
    have := euclideanHeatKernel_sub_eq t ht x b
    rw [euclideanHeatKernel] at this
    have hpos : (4 * π * t) ^ (-(m : ℝ) / 2) ≠ 0 := by positivity
    have h := mul_left_cancel₀ hpos this
    rw [← h, sqSum, euclideanNormSq]
  refine ⟨?_, ?_⟩
  · rw [hD, ← mul_assoc, hcn, hexp]
    congr 1
    rw [show -((m : ℝ) + n / 2) = -(2 * (m : ℝ) + n) / 2 by ring]
    ring
  · rw [hD, ← mul_assoc, hcn, cliffordHermiteWavelet, smul_smul]
    congr 1
    ring

/-- **The fourth line of the display, corrected**:
`∂ˣⁿ h_t(x − b) = (−1)ⁿ 2^{−(3m+2n)/4} π^{−m/2} t^{−(m+2n)/4} ψ_n^{√(2t), b}(x)`. -/
theorem iterate_smoothDirac_euclideanHeatKernel_eq_family (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
      ((-1) ^ n * (2 : ℝ) ^ (-(3 * (m : ℝ) + 2 * n) / 4) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + 2 * n) / 4)) •
        cliffordHermiteWaveletFamily n √(2 * t) b x := by
  rw [(iterate_smoothDirac_euclideanHeatKernel n ht b x).2, cliffordHermiteWaveletFamily_sqrt_eq n ht, smul_smul]
  congr 1
  have h2t : 0 < 2 * t := by positivity
  rw [Real.mul_rpow (by norm_num) ht.le]
  have e1 : (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) =
      (2 : ℝ) ^ (-(3 * (m : ℝ) + 2 * n) / 4) * (2 : ℝ) ^ (-(m : ℝ) / 4) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have e2 : t ^ (-((m : ℝ) + n) / 2) = t ^ (-((m : ℝ) + 2 * n) / 4) * t ^ (-(m : ℝ) / 4) := by
    rw [← Real.rpow_add ht]; ring_nf
  rw [e1, e2]
  ring

/-- `ψ_n` is not identically zero, `m ≥ 1`. -/
theorem exists_cliffordHermiteWavelet_ne_zero (hm : 0 < m) (n : ℕ) :
    ∃ z : EuclideanPoint m, cliffordHermiteWavelet m n z ≠ 0 := by
  by_contra h
  push Not at h
  set u : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  have h0 : cliffordHat (cliffordHermiteWaveletC m n) u = 0 := by
    rw [cliffordHat]
    simp [cliffordHermiteWaveletC_apply, h]
  have hn := norm_cliffordHat_cliffordHermiteWaveletC hm n u
  rw [h0, norm_zero, hu] at hn
  have : 0 < (2 * π) ^ ((m : ℝ) / 2) * Real.exp (-1 ^ 2 / 2) * 1 ^ n := by positivity
  linarith

/-- `ψ_n ≠ 0` in `𝓢(ℝᵐ; ℂ_m)`. -/
theorem cliffordHermiteWaveletC_ne_zero (hm : 0 < m) (n : ℕ) : cliffordHermiteWaveletC m n ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := exists_cliffordHermiteWavelet_ne_zero hm n
  have h1 := congrArg (fun f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) => f (WithLp.toLp 2 z)) h
  simp only [cliffordHermiteWaveletC_apply, zero_apply] at h1
  exact hz (cliffordC_injective (h1.trans (map_zero _).symm))

/-- **The fourth line of the display as printed is false** (p. 13): with `2^{−(2m+n)/2}` in place of
`2^{−(3m+2n)/4}` it fails for every `m ≥ 1` and `n`. -/
theorem iterate_smoothDirac_euclideanHeatKernel_printed (hm : 0 < m) (n : ℕ) :
    ¬ ∀ t : ℝ, 0 < t → ∀ b x : EuclideanPoint m,
      smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
        ((-1) ^ n * (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + 2 * n) / 4)) •
          cliffordHermiteWaveletFamily n √(2 * t) b x := by
  intro h
  obtain ⟨z, hz⟩ := exists_cliffordHermiteWavelet_ne_zero hm n
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := h (1 / 2) ht 0 z
  rw [iterate_smoothDirac_euclideanHeatKernel_eq_family n ht] at h1
  have hfam : cliffordHermiteWaveletFamily n √(2 * (1 / 2)) 0 z = cliffordHermiteWavelet m n z := by
    simp [cliffordHermiteWaveletFamily]
  rw [hfam, ← sub_eq_zero, ← sub_smul] at h1
  rcases smul_eq_zero.1 h1 with h2 | h2
  · have hA : (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) = (2 : ℝ) ^ (-(3 * (m : ℝ) + 2 * n) / 4) * (2 : ℝ) ^ (-(m : ℝ) / 4) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    rw [hA] at h2
    have hlt : (2 : ℝ) ^ (-(m : ℝ) / 4) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.2 hm)) (by norm_num))
    have hK : (-1 : ℝ) ^ n * (2 : ℝ) ^ (-(3 * (m : ℝ) + 2 * n) / 4) * π ^ (-(m : ℝ) / 2) *
        (1 / 2 : ℝ) ^ (-((m : ℝ) + 2 * n) / 4) ≠ 0 := by
      have : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      positivity
    have h3 : ((-1 : ℝ) ^ n * (2 : ℝ) ^ (-(3 * (m : ℝ) + 2 * n) / 4) * π ^ (-(m : ℝ) / 2) *
        (1 / 2 : ℝ) ^ (-((m : ℝ) + 2 * n) / 4)) * (1 - (2 : ℝ) ^ (-(m : ℝ) / 4)) = 0 := by
      rw [← h2]; ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hK h4
    · linarith
  · exact hz h2

/-- **`∂ˣⁿ h_t(x − b)` is a null-solution of the heat operator** [BS00, §§3.1–3.2]:
`∂_t ∂ˣⁿ h_t(x − b) = Δ_x ∂ˣⁿ h_t(x − b)`, `t > 0`; `n = 0` is the heat equation for `h_t`. -/
theorem hasDerivAt_iterate_smoothDirac_euclideanHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 (smoothDirac^[n] (fun x' => euclideanHeatKernel m s (x' - b) • (1 : EuclideanCliffordAlgebra m)) x))
      (𝔈 (smoothLaplacian (fun x'' => smoothDirac^[n]
        (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x'') x)) t := by
  set A : ℝ := (-1) ^ n * (2 : ℝ) ^ (-(3 * (m : ℝ) + 2 * n) / 4) * π ^ (-(m : ℝ) / 2)
  have hK : HasDerivAt (fun s : ℝ => A * s ^ (-((m : ℝ) + 2 * n) / 4))
      (A * ((-((m : ℝ) + 2 * n) / 4) * t ^ (-((m : ℝ) + 2 * n) / 4 - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul A
  have hΦ := hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht b x
  have hprod := hK.smul hΦ
  have hev : (fun s => 𝔈 (smoothDirac^[n] (fun x' => euclideanHeatKernel m s (x' - b) • (1 : EuclideanCliffordAlgebra m)) x))
      =ᶠ[nhds t] fun s => (A * s ^ (-((m : ℝ) + 2 * n) / 4)) • 𝔈 (cliffordHermiteWaveletFamily n √(2 * s) b x) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [iterate_smoothDirac_euclideanHeatKernel_eq_family n hs, map_smul]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hψ := cliffordSmooth_cliffordHermiteWavelet (m := m) n
  have hfun : (fun x'' => smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x'') =
      (A * t ^ (-((m : ℝ) + 2 * n) / 4)) • fun x'' => cliffordHermiteWaveletFamily n √(2 * t) b x'' :=
    funext fun x'' => iterate_smoothDirac_euclideanHeatKernel_eq_family n ht b x''
  have hsm : CliffordSmooth fun x'' => cliffordHermiteWaveletFamily n √(2 * t) b x'' :=
    (hψ.comp_smul_sub' _ b).real_smul _
  rw [hfun, smoothLaplacian_real_smul hsm, Pi.smul_apply, smoothLaplacian_cliffordHermiteWaveletFamily_left_eq_right,
    map_add, smul_add, map_smul, smul_smul]
  rw [Real.rpow_sub_one ht.ne', add_assoc, ← add_smul]
  have : t ≠ 0 := ht.ne'
  rw [show A * t ^ (-((m : ℝ) + 2 * n) / 4) * (((m : ℝ) + 2 * n) / (4 * t)) +
      A * (-((m : ℝ) + 2 * n) / 4 * (t ^ (-((m : ℝ) + 2 * n) / 4) / t)) = 0 by field_simp; ring, zero_smul,
    add_zero, map_smul]

/-- **The wavelets are no longer null-solutions of the heat operator** [BS00, §3.2]: for `m ≥ 1`,
`(∂_t − Δ_b) ψ_n^{√(2t), b}(x) = ((m + 2n)/(4t)) ψ_n^{√(2t), b}(x)` does not vanish identically. -/
theorem not_forall_hasDerivAt_cliffordHermiteWaveletFamily_heat (hm : 0 < m) (n : ℕ) :
    ¬ ∀ t : ℝ, 0 < t → ∀ b x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 (cliffordHermiteWaveletFamily n √(2 * s) b x))
        (𝔈 (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b)) t := by
  intro h
  obtain ⟨z, hz⟩ := exists_cliffordHermiteWavelet_ne_zero hm n
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := (h (1 / 2) ht 0 z).unique (hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht 0 z)
  rw [map_add, left_eq_add, map_smul, smul_eq_zero] at h1
  have hfam : cliffordHermiteWaveletFamily n √(2 * (1 / 2)) 0 z = cliffordHermiteWavelet m n z := by
    simp [cliffordHermiteWaveletFamily]
  rw [hfam, LinearEquiv.map_eq_zero_iff] at h1
  rcases h1 with h2 | h2
  · have : (0 : ℝ) < ((m : ℝ) + 2 * n) / (4 * (1 / 2)) := by
      have : (0 : ℝ) < m := Nat.cast_pos.2 hm
      positivity
    linarith
  · exact hz h2

end CliffordAnalysis
