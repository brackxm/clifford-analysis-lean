/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HarmonicKernelFourier
public import ClassicalAnalysis.Fourier.ConvolutionKernelSymbols

/-!
# The spherical means of spherical harmonics and the distributions `Y`, `Z`

[BDeS04cb, §4] (F. Brackx and H. De Schepper, *Convolution kernels in Clifford analysis: old and
new*). For a spherical harmonic `S_q` of degree `q` the spherical means of the paper,

`Ξ⁰_{2k}[φ] = (r/a_m)∫ S_{2k}(ω)φ(rω) dσ`, `Ξ⁰_{2k+1}[φ] = (1/a_m)∫ S_{2k+1}(ω)φ(rω) dσ`,
`Ξ¹_{2k}[φ] = (r/a_m)∫ ωS_{2k}(ω)φ(rω) dσ`, `Ξ¹_{2k+1}[φ] = (1/a_m)∫ ωS_{2k+1}(ω)φ(rω) dσ`,

times `a_m` are `rᵉM_w[φ]` with `w = S_q` or `xⱼS_q` (`sphereIntegralRadialWeight`):

* `pow_mul_sphereIntegralRadialWeight_taylor` — for `w` smooth and homogeneous of degree `q ≥ e`,
  `rᵉM_w[φ]` has the parity of `e + q`, and its Taylor coefficients at `0` are those of the
  mean of `wφ` shifted by `q − e`, `n!/((2N)! C(N)) a_mΔᴺ(wφ)(0)` for `n + q − e = 2N`;
* `harmonicMean_odd_taylor`, `harmonicMean_even_taylor`, `harmonicVectorMean_odd_taylor`,
  `harmonicVectorMean_even_taylor` — **[BDeS04cb, Propositions 4.3–4.6]**, with the pairings
  `⟨S∂^{2N}δ, φ⟩ = (−1)ᴺΔᴺ(Sφ)(0)` and `⟨S∂^{2N+1}δ, φ⟩ⱼ = −(−1)ᴺ∂ⱼΔᴺ(Sφ)(0)`;
* `harmonicY_eq`, `harmonicZ_eq` — **[BDeS04cb, Theorem 4.7]**: `Y_{λ,p+1} = Fp r^λS_{p+1}` and
  `Z_{λ,p+1} = Fp r^λωS_{p+1}` defined through `Ξ⁰_{p+1}`, `Ξ¹_{p+1}` are
  `−(U_{λ+1,p} + V_{λ+1,p})/(2(p + 1))` and `−(W_{λ+1,p} − T_{λ+1,p})/(2(p + 1))`;
* `IsVectorMonogenicHomogeneous.dual_sum_solidMul_lineDerivOp_negLapPowDelta` — **[BDeS04cb,
  Lemma 4.1 (ii)–(iii)]**, `P_p(x)∂^{2l+1}δ` and `∂^{2l+1}δP_p(x)` read through every functional `ℓ`;
* `principalValue_kernel_homogeneous` — the kernels `Ω(ω)/r^m` are homogeneous of degree `−m`;
* `tendsto_principalValue_uStar` — `U*_{−m} = Pv ω/r^m`, coordinatewise, on test functions;
* the witnesses of two errata: `not_forall_solidMul_lineDerivOp_negLapPowDelta_printed`
  ([BDeS04cb, Lemma 4.2 (ii)] with `∂^{2l−2p}δ` for `∂^{2l−2p−1}δ`) and
  `not_forall_hilbertDirac_even_printed` ([BDeS04c, §3], `U*_{−m−2k−1}` for `U*_{−m−2k}`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝐠" => euclideanCliffordGenerator
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The kernels are homogeneous of degree `−m` -/

/-- **`Ω(ω)/r^m` is homogeneous of degree `−m`**: `K(tx) = t^{−m}K(x)`, `t > 0`. -/
theorem principalValue_kernel_homogeneous (Ω : EuclideanPoint m → ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanPoint m) :
    euclideanNorm (t • x) ^ (-(m : ℝ)) * Ω ((euclideanNorm (t • x))⁻¹ • (t • x)) =
      t ^ (-(m : ℝ)) * (euclideanNorm x ^ (-(m : ℝ)) * Ω ((euclideanNorm x)⁻¹ • x)) := by
  rw [euclideanNorm_smul, abs_of_pos ht, Real.mul_rpow ht.le (euclideanNorm_nonneg x), smul_smul,
    mul_inv, show t⁻¹ * (euclideanNorm x)⁻¹ * t = (euclideanNorm x)⁻¹ by field_simp, mul_assoc]

/-! ## The Taylor coefficients of the weighted means -/

/-- **The weighted mean `rᵉM_w[φ]` at `0`**, `w` smooth and homogeneous of degree `q ≥ e`: it has the
parity of `e + q`, its derivatives of order `n` vanish at `0` when `n + q − e` is odd, and for
`n + q − e = 2N` they are `n!/((2N)! C(N)) a_mΔᴺ(wφ)(0)`. -/
theorem pow_mul_sphereIntegralRadialWeight_taylor (hm : 0 < m) {q e : ℕ} (he : e ≤ q)
    {w : EuclideanPoint m → ℝ} (hw : ContDiff ℝ ∞ w) (hh : ∀ (t : ℝ) x, w (t • x) = t ^ q * w x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∀ r, (-r) ^ e * sphereIntegralRadialWeight m w φ (-r) =
      (-1) ^ (e + q) * (r ^ e * sphereIntegralRadialWeight m w φ r)) ∧
    (∀ n, Odd (n + (q - e)) →
      iteratedDeriv n (fun r => r ^ e * sphereIntegralRadialWeight m w φ r) 0 = 0) ∧
    ∀ n N, n + (q - e) = 2 * N →
      iteratedDeriv n (fun r => r ^ e * sphereIntegralRadialWeight m w φ r) 0 =
        n.factorial / ((2 * N).factorial * sphericalMeanCoeff m N) *
          ((sphereMeasure m).real univ * (hessianTrace^[N] (fun x => w x * φ x)) 0) := by
  have hdiv := iteratedDeriv_pow_mul_sphereIntegralRadialWeight_div he hw
    (fun t _ x => hh t x) hφ
  refine ⟨fun r => ?_, fun n hn => ?_, fun n N hN => ?_⟩
  · rw [sphereIntegralRadialWeight_neg (d := q) (fun x => by
      have := hh (-1) x; rwa [neg_one_smul] at this) φ r, neg_pow, pow_add]
    ring
  · have h := hdiv n
    rw [iteratedDeriv_sphereIntegralRadial_zero_of_odd (hw.mul hφ) hn, zero_div,
      div_eq_zero_iff] at h
    exact h.resolve_right (by positivity)
  · have h := hdiv n
    rw [hN, iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div hm (hw.mul hφ) N,
      div_eq_iff (by positivity)] at h
    rw [h, sphericalMeanCoeff]
    have h1 : ((2 * N).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (2 * N) * N.factorial / (2 * N).factorial *
        (Real.Gamma (m / 2 + N) / Real.Gamma (m / 2)) ≠ 0 := by
      have := sphericalMeanCoeff_pos hm N
      rw [sphericalMeanCoeff] at this
      exact this.ne'
    field_simp

/-- `Δᴸ(wφ)(0) = 0` and `∂ⱼΔᴸ(Sφ)(0) = 0` below the degree: the vanishing part of [BDeS04cb,
Propositions 4.3–4.6 (iii)]. -/
theorem coordDeriv_hessianTrace_iterate_mul_apply_zero (hm : 0 < m) {p : ℕ}
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) (hSΔ : hessianTrace S = 0)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m)
    {L : ℕ} (hL : L < p) :
    coordDeriv j (hessianTrace^[L] (fun x => S x * φ x)) 0 = 0 := by
  have hd : coordDeriv j (fun x => S x * φ x) =
      fun x => P j x * φ x + 1 * (S x * coordDeriv j φ x) := by
    funext x
    rw [hS j, coordDeriv, fderiv_fun_mul ((hSs.differentiable (by simp)) x)
      ((hφ.differentiable (by simp)) x)]
    simp only [coordDeriv, add_apply, smul_apply,
      smul_eq_mul]
    ring
  have hPφ : ContDiff ℝ ∞ (fun x => P j x * φ x) := (hP.contDiff j).mul hφ
  have hSφ : ContDiff ℝ ∞ (fun x => S x * coordDeriv j φ x) := hSs.mul (contDiff_coordDeriv hφ j)
  have hiter : ∀ L : ℕ, hessianTrace^[L] (fun x => P j x * φ x + 1 * (S x * coordDeriv j φ x)) =
      fun x => hessianTrace^[L] (fun x => P j x * φ x) x +
        1 * hessianTrace^[L] (fun x => S x * coordDeriv j φ x) x := fun L => by
    induction L with
    | zero => rfl
    | succ L ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply', hessianTrace_add_const_mul (contDiff_hessianTrace_iterate hPφ L)
          (contDiff_hessianTrace_iterate hSφ L)]
  rw [coordDeriv_hessianTrace_iterate (hSs.mul hφ), hd, hiter]
  simp only [one_mul]
  rw [hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic hm (hP.contDiff j)
      (hP.isSolidHarmonic_coord linearIndependent_euclideanCliffordGenerator j) hφ hcs hL,
    hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic hm hSs
      (isSolidHarmonic_comp hSs hSh hSΔ) (contDiff_coordDeriv hφ j)
      (hcs.fderiv_apply (𝕜 := ℝ) _) (by omega), add_zero]

/-! ## [BDeS04cb, Propositions 4.3–4.6] -/

section Means

variable {S : EuclideanPoint m → ℝ} {φ : EuclideanPoint m → ℝ}

/-- **[BDeS04cb, Proposition 4.3]**, times `a_m`: for `S_{2k+1}` harmonic and homogeneous of degree
`2k + 1`, `a_mΞ⁰_{2k+1}[φ] = M_S[φ]` is odd, its even derivatives vanish at `0`, its derivatives of
order `2l + 1` vanish at `0` for `l < k`, and
`{∂_r^{2l+1}Ξ⁰_{2k+1}[φ]}_{r=0} = (−1)^{k+l+1}(2l + 1)!/((2k + 2l + 2)! C(k + l + 1))
⟨S_{2k+1}∂^{2k+2l+2}δ, φ⟩`, `⟨S∂^{2N}δ, φ⟩ = (−1)ᴺΔᴺ(Sφ)(0)`. -/
theorem harmonicMean_odd_taylor (hm : 0 < m) {k : ℕ} (hS : ContDiff ℝ ∞ S)
    (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k + 1) * S x) (hΔ : hessianTrace S = 0)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    (∀ r, sphereIntegralRadialWeight m S φ (-r) = -sphereIntegralRadialWeight m S φ r) ∧
    (∀ n, Even n → iteratedDeriv n (sphereIntegralRadialWeight m S φ) 0 = 0) ∧
    (∀ l, l < k → iteratedDeriv (2 * l + 1) (sphereIntegralRadialWeight m S φ) 0 = 0) ∧
    ∀ l, iteratedDeriv (2 * l + 1) (sphereIntegralRadialWeight m S φ) 0 =
      (-1) ^ (k + l + 1) * (2 * l + 1).factorial /
        ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
        ((sphereMeasure m).real univ *
          ((-1) ^ (k + l + 1) * (hessianTrace^[k + l + 1] (fun x => S x * φ x)) 0)) := by
  obtain ⟨h1, h2, h3⟩ := pow_mul_sphereIntegralRadialWeight_taylor hm (Nat.zero_le _) hS hh hφ
  simp only [pow_zero, one_mul, Nat.sub_zero] at h1 h2 h3
  have hval : ∀ l, iteratedDeriv (2 * l + 1) (sphereIntegralRadialWeight m S φ) 0 =
      (2 * l + 1).factorial / ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
        ((sphereMeasure m).real univ * (hessianTrace^[k + l + 1] (fun x => S x * φ x)) 0) :=
    fun l => h3 (2 * l + 1) (k + l + 1) (by ring)
  refine ⟨fun r => by rw [h1 r, zero_add, (odd_two_mul_add_one k).neg_one_pow]; ring,
    fun n hn => h2 n (by rw [Nat.odd_add']; simp [hn, parity_simps]), fun l hl => ?_,
    fun l => ?_⟩
  · rw [hval, hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic hm hS
      (isSolidHarmonic_comp hS hh hΔ) hφ hcs (by omega), mul_zero, mul_zero]
  · rw [hval]
    have : ((-1 : ℝ) ^ (k + l + 1)) * (-1) ^ (k + l + 1) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (-((2 * l + 1).factorial /
      ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
        ((sphereMeasure m).real univ * (hessianTrace^[k + l + 1] (fun x => S x * φ x)) 0))) * this

/-- **[BDeS04cb, Proposition 4.4]**, times `a_m`: for `S_{2k}` harmonic and homogeneous of degree `2k`,
`k ≥ 1`, `a_mΞ⁰_{2k}[φ] = rM_S[φ]` is odd, its even derivatives vanish at `0`, its derivatives of
order `2l + 1` vanish at `0` for `l < k`, and `{∂_r^{2l+1}Ξ⁰_{2k}[φ]}_{r=0} =
(−1)^{k+l}(2l + 1)!/((2k + 2l)! C(k + l)) ⟨S_{2k}∂^{2k+2l}δ, φ⟩`. -/
theorem harmonicMean_even_taylor (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) (hS : ContDiff ℝ ∞ S)
    (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k) * S x) (hΔ : hessianTrace S = 0)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    (∀ r, (-r) * sphereIntegralRadialWeight m S φ (-r) = -(r * sphereIntegralRadialWeight m S φ r)) ∧
    (∀ n, Even n → iteratedDeriv n (fun r => r * sphereIntegralRadialWeight m S φ r) 0 = 0) ∧
    (∀ l, l < k →
      iteratedDeriv (2 * l + 1) (fun r => r * sphereIntegralRadialWeight m S φ r) 0 = 0) ∧
    ∀ l, iteratedDeriv (2 * l + 1) (fun r => r * sphereIntegralRadialWeight m S φ r) 0 =
      (-1) ^ (k + l) * (2 * l + 1).factorial /
        ((2 * (k + l)).factorial * sphericalMeanCoeff m (k + l)) *
        ((sphereMeasure m).real univ *
          ((-1) ^ (k + l) * (hessianTrace^[k + l] (fun x => S x * φ x)) 0)) := by
  obtain ⟨h1, h2, h3⟩ := pow_mul_sphereIntegralRadialWeight_taylor hm (by omega : 1 ≤ 2 * k) hS hh hφ
  simp only [pow_one] at h1 h2 h3
  have hval : ∀ l, iteratedDeriv (2 * l + 1) (fun r => r * sphereIntegralRadialWeight m S φ r) 0 =
      (2 * l + 1).factorial / ((2 * (k + l)).factorial * sphericalMeanCoeff m (k + l)) *
        ((sphereMeasure m).real univ * (hessianTrace^[k + l] (fun x => S x * φ x)) 0) :=
    fun l => h3 (2 * l + 1) (k + l) (by omega)
  refine ⟨fun r => by
      rw [h1 r, show 1 + 2 * k = 2 * k + 1 by ring, (odd_two_mul_add_one k).neg_one_pow]; ring,
    fun n hn => h2 n ?_, fun l hl => ?_, fun l => ?_⟩
  · obtain ⟨a, rfl⟩ := hn
    exact ⟨a + k - 1, by omega⟩
  · rw [hval, hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic hm hS
      (isSolidHarmonic_comp hS hh hΔ) hφ hcs (by omega), mul_zero, mul_zero]
  · rw [hval]
    have : ((-1 : ℝ) ^ (k + l)) * (-1) ^ (k + l) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (-((2 * l + 1).factorial /
      ((2 * (k + l)).factorial * sphericalMeanCoeff m (k + l)) *
        ((sphereMeasure m).real univ * (hessianTrace^[k + l] (fun x => S x * φ x)) 0))) * this

/-- `(2l)!/((2N)! C(N)) · 2N = (2l)!Γ(m/2)/(2^{2N−1}(N − 1)!Γ(m/2 + N))`, `N = L + 1`. -/
theorem factorial_div_sphericalMeanCoeff_mul (hm : 0 < m) (n L : ℕ) :
    (n.factorial : ℝ) / ((2 * (L + 1)).factorial * sphericalMeanCoeff m (L + 1)) *
        (2 * ((L + 1 : ℕ) : ℝ)) =
      n.factorial * Real.Gamma ((m : ℝ) / 2) /
        (2 ^ (2 * L + 1) * L.factorial * Real.Gamma ((m : ℝ) / 2 + L + 1)) := by
  have hm' : (0 : ℝ) < m / 2 := by positivity
  have hG0 : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm').ne'
  have hG : Real.Gamma ((m : ℝ) / 2 + L + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [sphericalMeanCoeff, Nat.factorial_succ L, show (m : ℝ) / 2 + ((L + 1 : ℕ) : ℝ) =
    (m : ℝ) / 2 + L + 1 by push_cast; ring]
  have hf : ((2 * (L + 1)).factorial : ℝ) ≠ 0 := by positivity
  have hL : (L.factorial : ℝ) ≠ 0 := by positivity
  rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, pow_succ]
  push_cast
  field_simp

/-- **[BDeS04cb, Proposition 4.5]**, times `a_m`, in the coordinate `j`: for `P_{2k} = ∂S_{2k+1}`,
`S_{2k+1}` harmonic and homogeneous of degree `2k + 1`, `a_mΞ¹_{2k+1}[φ]ⱼ = M_{xⱼS}[φ]` is even, its odd
derivatives vanish at `0`, its derivatives of order `2l` vanish at `0` for `l < k`, and
`{∂_r^{2l}Ξ¹_{2k+1}[φ]}_{r=0} = (−1)^{k+l+1}(2l)!/2^{2k+2l+1}(k + l)! · Γ(m/2)/Γ(m/2 + k + l + 1)
⟨S_{2k+1}∂^{2k+2l+1}δ, φ⟩`, `⟨S∂^{2N+1}δ, φ⟩ⱼ = −(−1)ᴺ∂ⱼΔᴺ(Sφ)(0)`. -/
theorem harmonicVectorMean_odd_taylor (hm : 0 < m) {k : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous (2 * k) P) (hS : ∀ i, P i = coordDeriv i S)
    (hSs : ContDiff ℝ ∞ S) (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k + 1) * S x)
    (hΔ : hessianTrace S = 0) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    (∀ r, sphereIntegralRadialWeight m (fun x => x j * S x) φ (-r) =
      sphereIntegralRadialWeight m (fun x => x j * S x) φ r) ∧
    (∀ n, Odd n → iteratedDeriv n (sphereIntegralRadialWeight m (fun x => x j * S x) φ) 0 = 0) ∧
    (∀ l, l < k →
      iteratedDeriv (2 * l) (sphereIntegralRadialWeight m (fun x => x j * S x) φ) 0 = 0) ∧
    ∀ l, iteratedDeriv (2 * l) (sphereIntegralRadialWeight m (fun x => x j * S x) φ) 0 =
      (-1) ^ (k + l + 1) * (2 * l).factorial /
        (2 ^ (2 * k + 2 * l + 1) * (k + l).factorial) *
          (Real.Gamma ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + k + l + 1)) *
        ((sphereMeasure m).real univ *
          (-(-1) ^ (k + l) * coordDeriv j (hessianTrace^[k + l] (fun x => S x * φ x)) 0)) := by
  have hw : ContDiff ℝ ∞ (fun x : EuclideanPoint m => x j * S x) :=
    (contDiff_apply ℝ (fun _ => ℝ) j).mul hSs
  have hwh : ∀ (t : ℝ) x, (fun x : EuclideanPoint m => x j * S x) (t • x) =
      t ^ (2 * k + 2) * (fun x : EuclideanPoint m => x j * S x) x := fun t x => by
    simp only [Pi.smul_apply, smul_eq_mul, hh]; ring
  obtain ⟨h1, h2, h3⟩ := pow_mul_sphereIntegralRadialWeight_taylor hm (Nat.zero_le _) hw hwh hφ
  simp only [pow_zero, one_mul, Nat.sub_zero] at h1 h2 h3
  have hD : ∀ l, (hessianTrace^[k + l + 1] (fun x => x j * S x * φ x)) 0 =
      2 * ((k + l + 1 : ℕ) : ℝ) * coordDeriv j (hessianTrace^[k + l] (fun x => S x * φ x)) 0 :=
    fun l => by
      rw [show (fun x : EuclideanPoint m => x j * S x * φ x) = fun x => x j * (S x * φ x) from
        funext fun x => mul_assoc _ _ _]
      exact hessianTrace_iterate_coord_mul_zero (hSs.mul hφ) j (k + l)
  have hval : ∀ l, iteratedDeriv (2 * l) (sphereIntegralRadialWeight m (fun x => x j * S x) φ) 0 =
      (2 * l).factorial / ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
        ((sphereMeasure m).real univ * (2 * ((k + l + 1 : ℕ) : ℝ) *
          coordDeriv j (hessianTrace^[k + l] (fun x => S x * φ x)) 0)) := fun l => by
    rw [h3 (2 * l) (k + l + 1) (by ring), hD]
  refine ⟨fun r => by rw [h1 r, zero_add, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; simp,
    fun n hn => h2 n ?_, fun l hl => ?_, fun l => ?_⟩
  · obtain ⟨a, rfl⟩ := hn
    exact ⟨a + k + 1, by ring⟩
  · rw [hval, coordDeriv_hessianTrace_iterate_mul_apply_zero hm hP hS hSs hh hΔ hφ hcs j
      (by omega), mul_zero, mul_zero, mul_zero]
  · rw [hval]
    have e := factorial_div_sphericalMeanCoeff_mul hm (2 * l) (k + l)
    have hsign : ((-1 : ℝ) ^ (k + l + 1)) * (-(-1) ^ (k + l)) = 1 := by
      have h := (Even.neg_one_pow ⟨k + l, rfl⟩ : (-1 : ℝ) ^ ((k + l) + (k + l)) = 1)
      rw [pow_add] at h
      rw [pow_succ]; linear_combination h
    set D := coordDeriv j (hessianTrace^[k + l] (fun x => S x * φ x)) 0
    set A := (sphereMeasure m).real univ
    rw [show 2 * k + 2 * l + 1 = 2 * (k + l) + 1 by ring, show (m : ℝ) / 2 + k + l + 1 =
      (m : ℝ) / 2 + ((k + l : ℕ) : ℝ) + 1 by push_cast; ring]
    calc (2 * l).factorial / ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
          (A * (2 * ((k + l + 1 : ℕ) : ℝ) * D))
        = ((2 * l).factorial / ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
          (2 * ((k + l + 1 : ℕ) : ℝ))) * (A * D) := by ring
      _ = _ := by
        rw [e]
        linear_combination (-(((2 * l).factorial : ℝ) * Real.Gamma ((m : ℝ) / 2) /
          (2 ^ (2 * (k + l) + 1) * ((k + l).factorial : ℝ) *
            Real.Gamma ((m : ℝ) / 2 + ((k + l : ℕ) : ℝ) + 1)) * (A * D))) * hsign

/-- **[BDeS04cb, Proposition 4.6]**, times `a_m`, in the coordinate `j`: for `P_{2k−1} = ∂S_{2k}`,
`S_{2k}` harmonic and homogeneous of degree `2k`, `k ≥ 1`, `a_mΞ¹_{2k}[φ]ⱼ = rM_{xⱼS}[φ]` is even, its
odd derivatives vanish at `0`, its derivatives of order `2l` vanish at `0` for `l < k`, and
`{∂_r^{2l}Ξ¹_{2k}[φ]}_{r=0} = (−1)^{k+l}(2l)!/2^{2k+2l−1}(k + l − 1)! · Γ(m/2)/Γ(m/2 + k + l)
⟨S_{2k}∂^{2k+2l−1}δ, φ⟩`. -/
theorem harmonicVectorMean_even_taylor (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous (2 * k - 1) P)
    (hS : ∀ i, P i = coordDeriv i S) (hSs : ContDiff ℝ ∞ S)
    (hh : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k) * S x) (hΔ : hessianTrace S = 0)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    (∀ r, (-r) * sphereIntegralRadialWeight m (fun x => x j * S x) φ (-r) =
      r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) ∧
    (∀ n, Odd n →
      iteratedDeriv n (fun r => r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) 0 = 0) ∧
    (∀ l, l < k → iteratedDeriv (2 * l)
      (fun r => r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) 0 = 0) ∧
    ∀ l, iteratedDeriv (2 * l)
        (fun r => r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) 0 =
      (-1) ^ (k + l) * (2 * l).factorial /
        (2 ^ (2 * k + 2 * l - 1) * (k + l - 1).factorial) *
          (Real.Gamma ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + k + l)) *
        ((sphereMeasure m).real univ *
          (-(-1) ^ (k + l - 1) * coordDeriv j (hessianTrace^[k + l - 1] (fun x => S x * φ x)) 0)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 * (1 + k) - 1 = 2 * k + 1 by omega] at hP
  have hh' : ∀ (t : ℝ) x, S (t • x) = t ^ (2 * k + 1 + 1) * S x := fun t x => by
    rw [hh]; ring_nf
  have hw : ContDiff ℝ ∞ (fun x : EuclideanPoint m => x j * S x) :=
    (contDiff_apply ℝ (fun _ => ℝ) j).mul hSs
  have hwh : ∀ (t : ℝ) x, (fun x : EuclideanPoint m => x j * S x) (t • x) =
      t ^ (2 * (1 + k) + 1) * (fun x : EuclideanPoint m => x j * S x) x := fun t x => by
    simp only [Pi.smul_apply, smul_eq_mul, hh]; ring
  obtain ⟨h1, h2, h3⟩ := pow_mul_sphereIntegralRadialWeight_taylor hm (by omega : 1 ≤ 2 * (1 + k) + 1)
    hw hwh hφ
  simp only [pow_one] at h1 h2 h3
  have hD : ∀ l, (hessianTrace^[k + l + 1] (fun x => x j * S x * φ x)) 0 =
      2 * ((k + l + 1 : ℕ) : ℝ) * coordDeriv j (hessianTrace^[k + l] (fun x => S x * φ x)) 0 :=
    fun l => by
      rw [show (fun x : EuclideanPoint m => x j * S x * φ x) = fun x => x j * (S x * φ x) from
        funext fun x => mul_assoc _ _ _]
      exact hessianTrace_iterate_coord_mul_zero (hSs.mul hφ) j (k + l)
  have hval : ∀ l, iteratedDeriv (2 * l)
      (fun r => r * sphereIntegralRadialWeight m (fun x => x j * S x) φ r) 0 =
      (2 * l).factorial / ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
        ((sphereMeasure m).real univ * (2 * ((k + l + 1 : ℕ) : ℝ) *
          coordDeriv j (hessianTrace^[k + l] (fun x => S x * φ x)) 0)) := fun l => by
    rw [h3 (2 * l) (k + l + 1) (by omega), hD]
  refine ⟨fun r => by rw [h1 r, show 1 + (2 * (1 + k) + 1) = 2 * (k + 2) by ring, pow_mul]; simp,
    fun n hn => h2 n ?_, fun l hl => ?_, fun l => ?_⟩
  · obtain ⟨a, rfl⟩ := hn
    exact ⟨a + k + 1, by omega⟩
  · rw [hval, coordDeriv_hessianTrace_iterate_mul_apply_zero hm hP hS hSs hh' hΔ hφ hcs j
      (by omega), mul_zero, mul_zero, mul_zero]
  · rw [hval, show 1 + k + l - 1 = k + l by omega, show 2 * (1 + k) + 2 * l - 1 = 2 * (k + l) + 1 by
      omega]
    have e := factorial_div_sphericalMeanCoeff_mul hm (2 * l) (k + l)
    have hsign : ((-1 : ℝ) ^ (1 + k + l)) * (-(-1) ^ (k + l)) = 1 := by
      have h := (Even.neg_one_pow ⟨k + l, rfl⟩ : (-1 : ℝ) ^ ((k + l) + (k + l)) = 1)
      rw [pow_add] at h
      rw [show 1 + k + l = k + l + 1 by ring, pow_succ]; linear_combination h
    set D := coordDeriv j (hessianTrace^[k + l] (fun x => S x * φ x)) 0
    set A := (sphereMeasure m).real univ
    rw [show (m : ℝ) / 2 + ((1 + k : ℕ) : ℝ) + l = (m : ℝ) / 2 + ((k + l : ℕ) : ℝ) + 1 by
      push_cast; ring]
    calc (2 * l).factorial / ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
          (A * (2 * ((k + l + 1 : ℕ) : ℝ) * D))
        = ((2 * l).factorial / ((2 * (k + l + 1)).factorial * sphericalMeanCoeff m (k + l + 1)) *
          (2 * ((k + l + 1 : ℕ) : ℝ))) * (A * D) := by ring
      _ = _ := by
        rw [e]
        linear_combination (-(((2 * l).factorial : ℝ) * Real.Gamma ((m : ℝ) / 2) /
          (2 ^ (2 * (k + l) + 1) * ((k + l).factorial : ℝ) *
            Real.Gamma ((m : ℝ) / 2 + ((k + l : ℕ) : ℝ) + 1)) * (A * D))) * hsign

end Means

/-! ## [BDeS04cb, Theorem 4.7]: `Y_{λ,p+1}` and `Z_{λ,p+1}` -/

/-- The exponent of `Y_{λ,p+1}`, `Z_{λ,p+1}`: `λ + m + p_e + e = λ + (p + 1) + m − 1`. -/
theorem harmonicYZ_exponent (s : ℝ) (p m : ℕ) :
    s + m + ((2 * (p / 2) : ℕ) : ℝ) + ((p % 2 : ℕ) : ℝ) = s + ((p + 1 : ℕ) : ℝ) + m - 1 := by
  have := natCast_two_mul_div_two_add_mod_two (R := ℝ) p
  push_cast at this ⊢
  linarith

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
  {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
  (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) {φ : EuclideanPoint m → ℝ}
  (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hP hS hSs hSh hφ hcs

/-- **[BDeS04cb, Theorem 4.7]**, the first identity: `⟨Y_{λ,p+1}, φ⟩ = a_m⟨Fp r₊^{λ+m+p_e},
Ξ⁰_{p+1}[φ]⟩ = −(1/(2(p + 1)))(U_{λ+1,p} + V_{λ+1,p})`, `Ξ⁰_{p+1}` the mean `r^{p%2}M_{S_{p+1}}`. -/
theorem harmonicY_eq (s : ℝ) :
    weightedFinitePart m (p % 2) (s + m + ((2 * (p / 2) : ℕ) : ℝ)) S φ •
        (1 : EuclideanCliffordAlgebra m) =
      (-(1 / (2 * ((p : ℝ) + 1)))) •
        (sphericalMonogenicU m p P (s + 1) φ + sphericalMonogenicV m p P (s + 1) φ) := by
  have h := sphericalHarmonicT_eq (p := p + 1) (by omega) (by simpa using hP) hS hSs hSh hφ hcs s
  rw [sphericalHarmonicT, Nat.add_sub_cancel] at h
  rw [weightedFinitePart_eq_zero_add hSs.continuous hφ hcs, harmonicYZ_exponent, ← h]
  push_cast
  rfl

/-- **[BDeS04cb, Theorem 4.7]**, the second identity: `⟨Z_{λ,p+1}, φ⟩ = a_m⟨Fp r₊^{λ+m+p_e},
Ξ¹_{p+1}[φ]⟩ = −(1/(2(p + 1)))(W_{λ+1,p} − T_{λ+1,p})`, `Ξ¹_{p+1}` the mean `r^{p%2}M_{ωS_{p+1}}`, in
the coordinates `eⱼ`. -/
theorem harmonicZ_eq (s : ℝ) :
    ∑ j, weightedFinitePart m (p % 2) (s + m + ((2 * (p / 2) : ℕ) : ℝ)) (fun x => x j * S x) φ •
        𝐠 j =
      (-(1 / (2 * ((p : ℝ) + 1)))) •
        (sphericalMonogenicW m p P (s + 1) φ - sphericalMonogenicT m p P (s + 1) φ) := by
  have h := sphericalHarmonicU_eq (p := p + 1) (by omega) (by simpa using hP) hS hSs hSh hφ hcs s
  rw [sphericalHarmonicU, Nat.add_sub_cancel] at h
  rw [Finset.sum_congr rfl fun j _ => by
    rw [weightedFinitePart_eq_zero_add (w := fun x => x j * S x)
      ((continuous_apply j).mul hSs.continuous) hφ hcs,
      harmonicYZ_exponent], ← h]
  push_cast
  rfl

end IsVectorMonogenicHomogeneous

/-! ## [BDeS04cb, Lemma 4.1 (ii)–(iii)] in Clifford form -/

theorem dirDeriv_comp_euclideanSpaceEquiv (w : EuclideanPoint m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    dirDeriv (EuclideanSpace.single i 1) (w ∘ euclideanSpaceEquiv m) x =
      coordDeriv i w (euclideanSpaceEquiv m x) := by
  rw [dirDeriv, (euclideanSpaceEquiv m).comp_right_fderiv]
  simp [coordDeriv, euclideanSpaceEquiv_single]

/-- **[BDeS04cb, Lemma 4.1 (ii)–(iii)]**: for a vector-valued homogeneous monogenic `P_p`, read through
every functional `ℓ`: `P_p(x)∂^{2l+1}δ = ∑ₖᵢ eₖeᵢ Pₖ(x)∂ᵢ∂^{2l}δ` is
`2ᵖ l!/(l − p)! P_p(∂)∂^{2l−2p+1}δ` for `l ≥ p` and `0` for `l < p`, and the same for
`∂^{2l+1}δP_p(x) = ∑ₖᵢ eᵢeₖ Pₖ(x)∂ᵢ∂^{2l}δ`, by `P_p∂ = 0` and `∂P_p = 0`. -/
theorem IsVectorMonogenicHomogeneous.dual_sum_solidMul_lineDerivOp_negLapPowDelta (hm : 0 < m)
    {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    (∑ k, ∑ i, (ℓ (𝐠 k * 𝐠 i) : ℂ) • solidMul (EuclideanSpace ℝ (Fin m))
        (P k ∘ euclideanSpaceEquiv m)
        (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) l)) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        ∑ k, ∑ i, (ℓ (𝐠 k * 𝐠 i) : ℂ) • polyDerivOp (EuclideanSpace ℝ (Fin m))
          (P k ∘ euclideanSpaceEquiv m) p
          (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) (l - p)))
      else 0) ∧
    (∑ k, ∑ i, (ℓ (𝐠 i * 𝐠 k) : ℂ) • solidMul (EuclideanSpace ℝ (Fin m))
        (P k ∘ euclideanSpaceEquiv m)
        (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) l)) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        ∑ k, ∑ i, (ℓ (𝐠 i * 𝐠 k) : ℂ) • polyDerivOp (EuclideanSpace ℝ (Fin m))
          (P k ∘ euclideanSpaceEquiv m) p
          (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) (l - p)))
      else 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hQ := hP.isSolidHarmonic_coord linearIndependent_euclideanCliffordGenerator
  have hd : ∀ k i x, dirDeriv (EuclideanSpace.single i (1 : ℝ)) (P k ∘ euclideanSpaceEquiv m) x =
      coordDeriv i (P k) (euclideanSpaceEquiv m x) := fun k i x =>
    dirDeriv_comp_euclideanSpaceEquiv (P k) i x
  refine ⟨sum_solidMul_lineDerivOp_negLapPowDelta hQ _ _ (fun x => ?_) l,
    sum_solidMul_lineDerivOp_negLapPowDelta hQ _ _ (fun x => ?_) l⟩
  · simp only [hd]
    have h := congrArg ℓ (hP.right_coord (euclideanSpaceEquiv m x))
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    rw [Finset.sum_comm] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · simp only [hd]
    have h := congrArg ℓ (hP.left_coord (euclideanSpaceEquiv m x))
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    rw [Finset.sum_comm] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ## `U*_{−m} = Pv ω/r^m` on test functions -/

/-- **`U*_{−m}` is the principal value `Pv ω/r^m`** in each coordinate:
`⟨U*_{−m}, φ⟩ⱼ = lim_{ε→0⁺} ∫_{|x|>ε} (xⱼ/|x|) φ(x)/|x|^m dx` (for `m = 1`, `Pv 1/x`). -/
theorem tendsto_principalValue_uStar (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ))
        (testSchwartz hφ hcs))) := by
  have h := uStar_testSchwartz_eq_radialFinitePartCoord hm hφ hcs j (s := -(m : ℝ))
    (fun l h => by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  rw [show ((-(m : ℝ) : ℝ) : ℂ) = -(m : ℂ) by push_cast; ring,
    show (-(m : ℂ)) + 1 = (((1 : ℝ) - m : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    finrank_euclideanSpace_fin, show ((1 : ℝ) - m + m) / 2 = 1 / 2 by ring,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.2 Real.pi_pos).ne',
    Complex.ofReal_one, one_mul] at h
  rw [h]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_setIntegral_coord_div_rpow_neg hm hφ hcs j)

/-! ## The errata -/

/-- **Erratum to [BDeS04cb, Lemma 4.2 (ii)], p. 2178**: the printed
`S_{p+1}(x)∂^{2l+1}δ = 2^{p+1} l!/(l − 1 − p)! [S_{p+1}(∂) − P_p(∂)∂/(2(l − p))] ∂^{2l−2p}δ`, `l > p`,
fails (the exponent is `2l − 2p − 1`, `IsSolidHarmonic.solidMul_lineDerivOp_negLapPowDelta`): read
through the scalar part at `m = 1`, `p = 0`, `S₁(x) = x₁`, `l = 1`, its left side is `0` and its right
side `3∂∂²δ ≠ 0`. -/
theorem not_forall_solidMul_lineDerivOp_negLapPowDelta_printed :
    ¬ ∀ (m p : ℕ) (S : EuclideanSpace ℝ (Fin m) → ℝ), IsSolidHarmonic (p + 1) S →
      ∀ l, p < l → ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
        ∑ i, (ℓ (euclideanCliffordGenerator i) : ℂ) • solidMul (EuclideanSpace ℝ (Fin m)) S
            (∂_{EuclideanSpace.single i (1 : ℝ)} (negLapPowDelta (EuclideanSpace ℝ (Fin m)) l)) =
          ((2 : ℂ) ^ (p + 1) * (l.factorial / (l - 1 - p).factorial : ℂ)) •
            ((ℓ 1 : ℂ) • polyDerivOp (EuclideanSpace ℝ (Fin m)) S (p + 1)
                (negLapPowDelta (EuclideanSpace ℝ (Fin m)) (l - p)) -
              (1 / (2 * ((l : ℂ) - p))) • ∑ k, ∑ i,
                (ℓ (euclideanCliffordGenerator k * euclideanCliffordGenerator i) : ℂ) •
                  polyDerivOp (EuclideanSpace ℝ (Fin m))
                    (dirDeriv (EuclideanSpace.single k (1 : ℝ)) S) p
                    (∂_{EuclideanSpace.single i (1 : ℝ)}
                      (negLapPowDelta (EuclideanSpace ℝ (Fin m)) (l - p)))) := by
  intro h
  set w : EuclideanPoint 1 → ℝ := fun x => x 0
  have hw : ContDiff ℝ ∞ w := contDiff_apply ℝ (fun _ => ℝ) 0
  have hh : ∀ (t : ℝ) x, w (t • x) = t ^ (0 + 1) * w x := fun t x => by simp [w]
  have h1c : hessianTrace (fun _ : EuclideanPoint 1 => (1 : ℝ)) = 0 := by
    funext y; simp [hessianTrace, iteratedFDeriv_const_of_ne]
  have hΔ : hessianTrace w = 0 := by
    have := hessianTrace_coord_mul (contDiff_const (c := (1 : ℝ))) (0 : Fin 1)
    simp only [mul_one, h1c, Pi.zero_apply, mul_zero, zero_add] at this
    rw [show w = fun y => y 0 from rfl, this]
    funext y
    simp [coordDeriv]
  have hQ := isSolidHarmonic_comp hw hh hΔ
  set b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hb : ‖b‖ = 1 := by simp [b]
  have hS : w ∘ euclideanSpaceEquiv 1 = fun x => ⟪x, b⟫_ℝ := by
    funext x; simp [w, b, EuclideanSpace.inner_single_right]
  have hdS : dirDeriv b (w ∘ euclideanSpaceEquiv 1) = fun _ => 1 := by
    funext x
    rw [dirDeriv_comp_euclideanSpaceEquiv w 0 x, coordDeriv, (hasFDerivAt_apply 0 _).fderiv]
    simp
  have h1 := h 1 0 (w ∘ euclideanSpaceEquiv 1) hQ 1 one_pos (cliffordScalarCoord 1)
  simp only [Fin.sum_univ_one, cliffordScalarCoord_euclideanCliffordGenerator,
    cliffordScalarCoord_euclideanCliffordGenerator_mul, cliffordScalarCoord_one, ↓reduceIte,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, one_smul,
    Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, zero_add,
    pow_one, div_one, Nat.cast_zero, sub_zero, mul_one] at h1
  rw [hS] at hdS
  rw [hS, polyDerivOp_inner, show (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) = b
    from rfl, hdS, polyDerivOp_one] at h1
  have h3 : (3 : ℂ) • ∂_{b} (negLapPowDelta (EuclideanSpace ℝ (Fin 1)) 1) = 0 := by
    calc (3 : ℂ) • ∂_{b} (negLapPowDelta (EuclideanSpace ℝ (Fin 1)) 1)
        = (2 : ℂ) • (∂_{b} (negLapPowDelta (EuclideanSpace ℝ (Fin 1)) 1) -
          (1 / 2 : ℂ) • (-1 : ℂ) • ∂_{b} (negLapPowDelta (EuclideanSpace ℝ (Fin 1)) 1)) := by
          module
      _ = _ := h1.symm
      _ = 0 := by ext φ; simp
  exact lineDerivOp_negLapPowDelta_one_ne_zero hb
    ((smul_eq_zero.1 h3).resolve_left (by norm_num))

/-- **Erratum to [BDeS04c, §3], p. 488**: the printed Hilbert–Dirac kernel
`𝓗∂^{2k} = ∂^{2k}𝓗 = −2(2π)ᵏ/a_{m+1} (m + 1)(m + 3)⋯(m + 2k − 1) U*_{−m−2k−1}` fails; the index is
`−m − 2k` ([BDeS05, Proposition 4.2], `hilbertDirac_even`). At `k = 0` it would make the Hilbert
kernel `−(2/a_{m+1})U*_{−m}` equal to `−(2/a_{m+1})U*_{−m−1}`, a multiple of `∂δ`; for a test
function `φ ≥ 0` about `eⱼ`, vanishing near `0`, the first is `−(2/a_{m+1})` times a positive
integral and the second is `0`. -/
theorem not_forall_hilbertDirac_even_printed (hm : 0 < m) :
    ¬ ∀ (φ : EuclideanPoint m → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ (j : Fin m) (k : ℕ),
      (-1) ^ k * (2 / (sphereMeasure (m + 1)).real univ *
          -normalizedRadialUCoord m j (-(m : ℝ)) (hessianTrace^[k] φ)) =
        -(2 * (2 * Real.pi) ^ k / (sphereMeasure (m + 1)).real univ *
          (∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
            normalizedRadialUCoord m j (-(m : ℝ) - 2 * k - 1) φ) := by
  intro h
  set j : Fin m := ⟨0, hm⟩
  set c : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have hc : ‖c‖ = 1 := by simp [c]
  set φ : EuclideanPoint m → ℝ := fun x => quarterBump c ((euclideanSpaceEquiv m).symm x)
  have hφ : ContDiff ℝ ∞ φ := (quarterBump c).contDiff.comp (euclideanSpaceEquiv m).symm.contDiff
  have hcs : HasCompactSupport φ :=
    (quarterBump c).hasCompactSupport.comp_homeomorph (euclideanSpaceEquiv m).symm.toHomeomorph
  -- `φ` vanishes on `|x| < 1/2`
  have hφ0 : ∀ y, euclideanNorm y < 1 / 2 → φ y = 0 := fun y hy => by
    refine quarterBump_eq_zero ?_
    have h1 := norm_sub_norm_le c ((euclideanSpaceEquiv m).symm y)
    rw [hc, ← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  -- `U*_{−m−1}φ = 0`: `∂ⱼφ(0) = 0`
  have hd : coordDeriv j φ 0 = 0 := by
    have hev : φ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [(continuous_euclideanNorm.isOpen_preimage _ isOpen_Iio).mem_nhds
        (show (0 : EuclideanPoint m) ∈ euclideanNorm ⁻¹' Iio (1 / 2) by
          simp [euclideanNorm, euclideanNormSq])] with y hy
      exact hφ0 y hy
    rw [coordDeriv, hev.fderiv_eq]
    simp
  have hU1 := diracPow_odd_delta hm j 0 φ
  simp only [pow_zero, Function.iterate_zero, id, hd, mul_zero, Nat.cast_zero, sub_zero] at hU1
  have hcpos : 0 < (2 * Real.pi) ^ (2 * 0 + 1) * Real.Gamma ((m : ℝ) / 2 + 0 + 1) /
      Real.pi ^ ((m : ℝ) / 2 + 0 + 1) :=
    div_pos (mul_pos (pow_pos (by positivity) _) (Real.Gamma_pos_of_pos (by positivity)))
      (Real.rpow_pos_of_pos Real.pi_pos _)
  have hU1' : normalizedRadialUCoord m j (-(m : ℝ) - 1) φ = 0 := by
    have := hU1.symm
    rw [neg_mul, neg_eq_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using hcpos.ne')
  -- `U*_{−m}φ ≠ 0`: the principal value is the positive integral `∫ xⱼ|x|^{−m−1}φ`
  set F : EuclideanPoint m → ℝ := fun y => y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y)
  have hPv := tendsto_setIntegral_coord_div_rpow_neg hm hφ hcs j
  have hconst : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y}, F y =
      ∫ y, F y := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    simp only [mem_ofPred_eq, not_lt] at hy
    simp only [F, hφ0 y (lt_of_le_of_lt hy hε.2), mul_zero]
  have hR : radialFinitePartCoord m j (-(m : ℝ)) φ = ∫ y, F y :=
    tendsto_nhds_unique hPv (tendsto_const_nhds.congr' (hconst.mono fun ε hε => hε.symm))
  have hIpos : 0 < ∫ y, F y := by
    rw [← integral_euclideanSpaceEquiv]
    have hfun : (fun ξ => F (euclideanSpaceEquiv m ξ)) =
        fun ξ => ⟪ξ, c⟫_ℝ / ‖ξ‖ * ‖ξ‖ ^ (-(m : ℝ)) * quarterBump c ξ := by
      funext ξ
      simp only [F, φ, ContinuousLinearEquiv.symm_apply_apply, euclideanNorm_euclideanSpaceEquiv,
        c, EuclideanSpace.inner_single_right]
      simp
      ring
    rw [hfun]
    refine integral_mul_quarterBump_pos hc (fun ξ hξ => ((continuousAt_id.inner continuousAt_const).div
      continuousAt_id.norm (norm_ne_zero_iff.2 hξ)).mul
        (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.2 hξ)))) fun ξ hξ => ?_
    have h1 := inner_gt_of_dist_lt hc hξ
    exact mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
  have hU0 : normalizedRadialUCoord m j (-(m : ℝ)) φ ≠ 0 := by
    intro h0
    have := hilbertKernel_eq_normalizedRadialUCoord j φ
    rw [h0, mul_zero, hR] at this
    have ha : 0 < (sphereMeasure (m + 1)).real univ := sphereMeasure_real_univ_pos (by omega)
    have : (∫ y, F y) = 0 := by
      have h2 : 2 / (sphereMeasure (m + 1)).real univ ≠ 0 := by positivity
      linarith [(mul_eq_zero.1 this).resolve_left h2]
    linarith
  have h1 := h φ hφ hcs j 0
  simp only [pow_zero, one_mul, Function.iterate_zero, id, Finset.range_zero, Finset.prod_empty,
    mul_one, Nat.cast_zero, mul_zero, sub_zero, hU1', neg_zero] at h1
  have ha : 0 < (sphereMeasure (m + 1)).real univ := sphereMeasure_real_univ_pos (by omega)
  have h2 : 2 / (sphereMeasure (m + 1)).real univ ≠ 0 := by positivity
  exact hU0 (neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2))

end CliffordAnalysis
