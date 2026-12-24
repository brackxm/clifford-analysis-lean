/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordFourierClassSpectrum
public import CliffordAnalysis.Transform.CliffordFourierClassOperators

/-!
# The class of Clifford–Fourier transforms: inverses, the Clifford–Fourier kernel, `L²`

[DBDS11, §4.2, (1.1), (2.6)–(2.9), (6.1), Theorems 4.3 (`m = 2`), 6.3].  The kernels
`a f̃ + b f̂ + (x ∧ y) a g` act on the Clifford–Hermite functions `φ_{s,P}` by the eigenvalues
`cfClassEigen` of (4.12) (`isCliffordHermiteEigen_cfClassKernelOf`).  Two kernels of temperate
growth with the same eigenvalues coincide (`eq_of_isCliffordHermiteEigen`); with the
Clifford–Fourier eigenvalues of [BDeSS05b] this identifies the middle kernel of the class with
the Clifford–Fourier kernel, up to sign, **(6.1)** `K^{(m−2)/2}_{+,m} = −K_+`
(`cfClassKernelEven_half_eq`), and gives the case `m = 2` of Theorem 4.3.  The eigenvalues of
`F^i` and `F^{m−2−i}` are inverse to each other for even `m`, so `F^i F^{m−2−i} = id` on 𝓢
(Theorem 6.3); their size decides the `L²` boundedness and the unitarity of Theorem 6.4.
Through (6.1), the system (4.1) and the profiles (4.6) give the system (1.1) and the closed form
(2.7)–(2.8) of the Clifford–Fourier kernel in even dimension.

## Main results

* `cfClassEigen`, `isCliffordHermiteEigen_cfClassKernelOf`, `eq_of_isCliffordHermiteEigen`.
* `cfClassKernelEven_two_eq`, `isCliffordHermiteEigen_cfClassKernelEven_two` — `m = 2`.
* `cfClassKernelEven_half_eq` — **(6.1)**.
* `cfClassTransform_cfClassKernelEven_comp` — Theorem 6.3, `F^i F^{m−2−i} = id`.
* `evenCliffordFourierKernel_system`, `evenCliffordFourierKernel_eq_profiles` — (1.1), (2.7)–(2.8).
* `evenCliffordFourierKernel_neg_one_eq`, `evenCliffordFourierKernel_eq_conj`,
  `evenCliffordFourierKernel_system_pm` — `K_−(x, y) = K_+(x, −y)`, (2.9), (2.6).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace Nat ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The eigenvalues as functions of `(s, k)` -/

variable (m) in
/-- **The eigenvalues of (4.12)** on `φ_{s,P}`, `P` of degree `k`:
`2^{1−m/2}/Γ(m/2) (λ/(λ+k) α_k − k/(2(λ+k)) β_k) (−1)^{s/2}` for even `s`, and the factor with
`α_{k+1}`, `β_{k+1}` for odd `s`. -/
def cfClassEigen (a b : ℂ) (i s k : ℕ) : ℂ :=
  cfEigenConst m * (if Even s then cfEigenEvenIdx m a b i k else cfEigenOddIdx m a b i k) *
    (-1) ^ (s / 2)

/-- **The kernels act diagonally on the Clifford–Hermite functions**, `m ≥ 3`, `i ≤ m − 2`. -/
theorem isCliffordHermiteEigen_cfClassKernelOf (hm : 3 ≤ m) (a b : ℂ) {i : ℕ}
    (hi : i ≤ m - 2) :
    IsCliffordHermiteEigen (cfClassKernelOf (m := m) a b i (((m : ℝ) - 3) / 2))
      (cfClassEigen m a b i) := by
  intro s k P hP y
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · rw [congrFun (cfClassTransform_cliffordHermiteFunction_two_mul hm a b hi hP p) y]
    simp [cfClassEigen, Nat.mul_div_cancel_left p two_pos]
  · rw [congrFun (cfClassTransform_cliffordHermiteFunction_two_mul_add_one hm a b hi hP p) y]
    simp [cfClassEigen, Nat.not_even_iff_odd.2 (odd_two_mul_add_one p),
      show (2 * p + 1) / 2 = p by omega]

/-! ## Kernels with the same eigenvalues coincide -/

private theorem cfClassTransform_zero_fun (K : E × E → CliffordCoordVec m) (y : E) :
    cfClassTransform m K (⇑(0 : CliffordSchwartz m)) y = 0 := by
  simp [cfClassTransform, cliffordCoordMul]

/-- Two kernels of temperate growth with the same eigenvalues give the same transform on the span
of the Clifford–Hermite functions. -/
theorem cfClassTransform_eq_of_isCliffordHermiteEigen {K₁ K₂ : E × E → CliffordCoordVec m}
    (h₁ : K₁.HasTemperateGrowth) (h₂ : K₂.HasTemperateGrowth) {ev : ℕ → ℕ → ℂ}
    (e₁ : IsCliffordHermiteEigen K₁ ev) (e₂ : IsCliffordHermiteEigen K₂ ev) :
    ∀ f ∈ cliffordHermiteSpan m, ∀ y, cfClassTransform m K₁ f y = cfClassTransform m K₂ f y := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, k, P, hP, rfl⟩ := hf
    intro y
    rw [e₁ s k P hP y, e₂ s k P hP y]
  | zero => intro y; rw [cfClassTransform_zero_fun, cfClassTransform_zero_fun]
  | add f g _ _ hf hg =>
    intro y; rw [cfClassTransform_add h₁, cfClassTransform_add h₂, hf y, hg y]
  | smul c f _ hf => intro y; rw [cfClassTransform_smul, cfClassTransform_smul, hf y]

/-- **Two kernels of temperate growth with the same eigenvalues are equal**. -/
theorem eq_of_isCliffordHermiteEigen (hm : 0 < m) {K₁ K₂ : E × E → CliffordCoordVec m}
    (h₁ : K₁.HasTemperateGrowth) (h₂ : K₂.HasTemperateGrowth) {ev : ℕ → ℕ → ℂ}
    (e₁ : IsCliffordHermiteEigen K₁ ev) (e₂ : IsCliffordHermiteEigen K₂ ev) : K₁ = K₂ :=
  kernel_eq_of_cfClassTransform_eq hm h₁ h₂ (cfClassTransform_eq_of_isCliffordHermiteEigen h₁ h₂ e₁
      e₂)

/-- The negated kernel has the negated eigenvalues. -/
theorem IsCliffordHermiteEigen.neg {K : E × E → CliffordCoordVec m} {ev : ℕ → ℕ → ℂ}
    (h : IsCliffordHermiteEigen K ev) :
    IsCliffordHermiteEigen (fun p => -K p) (fun s k => -ev s k) := by
  intro s k P hP y
  have hn : ∀ x, cliffordCoordMul (-K (x, y)) (cliffordHermiteFunction m s P x) =
      -cliffordCoordMul (K (x, y)) (cliffordHermiteFunction m s P x) := fun x => by
    rw [← neg_one_smul ℂ (K (x, y)), cliffordCoordMul_smul_left, neg_one_smul]
  have := h s k P hP y
  simp only [cfClassTransform] at this ⊢
  simp_rw [hn, integral_neg, smul_neg, this, neg_smul]

/-- **The Clifford–Fourier kernel of [BDeSS10] acts by the eigenvalues of `𝓕_{𝓗^σ}`**, even
`m ≥ 2`, `σ = ±1`. -/
theorem isCliffordHermiteEigen_evenCliffordFourierKernel (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    IsCliffordHermiteEigen (evenCliffordFourierKernel m σ) (evenCliffordFourierEigen m σ) := by
  intro s k P hP y
  have h := evenCliffordFourierSeries_apply_eq_integral hme hm hσ
    (cliffordHermiteFunction_mem_span (s := s) hP) y
  rw [evenCliffordFourierSeries_cliffordHermiteFunction σ hP] at h
  exact h.symm

/-! ## `m = 2` -/

/-- **`K^0_{+,2} = −K_+`**: in dimension two the only kernel of the class is minus the
Clifford–Fourier kernel `exp(−(x ∧ y))` of [BDeSS06]. -/
theorem cfClassKernelEven_two_eq :
    cfClassKernelEven 2 0 = fun p => -evenCliffordFourierKernel 2 1 p := by
  funext p
  obtain ⟨x, ξ⟩ := p
  rw [evenCliffordFourierKernel_two_eq, cfClassKernelEven, cfClassKernelOf]
  simp only [besselRatioProfile, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.zero_sub, CharP.cast_eq_zero,
    sub_zero, div_one, one_mul, neg_zero, zero_mul, Nat.reduceDiv]
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have h1 : (-1 : ℝ) ^ 1 * √(π / 2) * besselRatio (((2 : ℕ) - 3 : ℝ) / 2) (wedgeNormSq x ξ) =
      -besselProfile (-1 / 2) (wedgeNormSq x ξ) := by
    rw [besselRatio, besselProfile, show (((2 : ℕ) - 3 : ℝ) / 2) = -1 / 2 by norm_num,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by norm_num)]
    field_simp
  have h2 : √(π / 2) * besselRatio (((2 : ℕ) - 3 : ℝ) / 2 + 1) (wedgeNormSq x ξ) =
      besselProfile (1 / 2) (wedgeNormSq x ξ) := by
    rw [besselRatio, besselProfile, show (((2 : ℕ) - 3 : ℝ) / 2 + 1) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 from rfl, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_div' _ (by norm_num)]
    have h2' : √(2 : ℝ) ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, ← Complex.ofReal_mul, h2]
  simp only [mul_zero, Complex.ofReal_zero, zero_add, map_sub, map_smul, Complex.coe_smul,
    Complex.ofReal_neg, neg_smul]
  abel

/-- The eigenvalues of `F^0_{+,2}`: minus those of the Clifford–Fourier transform. -/
theorem isCliffordHermiteEigen_cfClassKernelEven_two :
    IsCliffordHermiteEigen (cfClassKernelEven 2 0) (fun s k => -evenCliffordFourierEigen 2 1 s
        k) := by
  rw [cfClassKernelEven_two_eq]
  exact (isCliffordHermiteEigen_evenCliffordFourierKernel even_two le_rfl (Or.inl rfl)).neg

/-! ## Even `m`: the eigenvalues as real numbers -/

/-- The eigenvalue of `F^i_{+,2L+2}` on `φ_{s,P}`, `P` of degree `k` (Theorem 4.3):
`(−1)^{s/2}` times `σ_i (k+i−1)‼/(k+2L−1−i)‼` (`s` even, `k ≡ i`), `−(k+i)‼/(k+2L−i)‼` (`s` even,
`k ≢ i`), `σ_i (k+i)‼/(k+2L−i)‼` (`s` odd, `k + 1 ≡ i`), `(k+i−1)‼/(k+2L−1−i)‼` (`s` odd,
`k + 1 ≢ i`), `σ_i = (−1)^{L+1+i}`. -/
def cfEvenEigenReal (L i s k : ℕ) : ℝ :=
  (-1) ^ (s / 2) * (if Even s then
      (if k % 2 = i % 2 then (-1) ^ (L + 1 + i) * ((((k + i - 1)‼ : ℕ) : ℝ) /
          (((k + 2 * L - 1 - i)‼ : ℕ) : ℝ)) else -((((k + i)‼ : ℕ) : ℝ) /
          (((k + 2 * L - i)‼ : ℕ) : ℝ)))
    else (if (k + 1) % 2 = i % 2 then (-1) ^ (L + 1 + i) * ((((k + i)‼ : ℕ) : ℝ) /
          (((k + 2 * L - i)‼ : ℕ) : ℝ)) else ((((k + i - 1)‼ : ℕ) : ℝ) /
          (((k + 2 * L - 1 - i)‼ : ℕ) : ℝ))))

private theorem sqrt_pi_half_mul_sqrt' :
    ((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  rw [show π / 2 * (2 / π) = 1 by field_simp]; simp

theorem cfClassEigen_even {L i : ℕ} (hL : 1 ≤ L) (hi : i ≤ 2 * L) (s k : ℕ) :
    cfClassEigen (2 * L + 2) ((√(π / 2) : ℝ) : ℂ)
        ((((-1) ^ ((2 * L + 2) / 2 + i) * √(π / 2)) : ℝ) : ℂ) i s k =
      (cfEvenEigenReal L i s k : ℂ) := by
  have hsq := sqrt_pi_half_mul_sqrt'
  have hdiv : (2 * L + 2) / 2 + i = L + 1 + i := by omega
  rw [hdiv]
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · have hp : (2 * p) / 2 = p := by omega
    simp only [cfClassEigen, cfEvenEigenReal, even_two_mul, ↓reduceIte, hp]
    by_cases h : k % 2 = i % 2
    · rw [cfEigen_even_same hL _ _ hi h]
      simp only [h, ↓reduceIte]
      push_cast
      linear_combination ((-1 : ℂ) ^ (L + 1 + i) * (((k + i - 1)‼ : ℕ) : ℂ) /
        (((k + 2 * L - 1 - i)‼ : ℕ) : ℂ) * (-1) ^ p) * hsq
    · rw [cfEigen_even_diff hL _ _ hi h]
      simp only [h, ↓reduceIte]
      push_cast
      linear_combination (-((((k + i)‼ : ℕ) : ℂ) / (((k + 2 * L - i)‼ : ℕ) : ℂ) * (-1) ^ p)) *
        hsq
  · have hp : (2 * p + 1) / 2 = p := by omega
    have hne : ¬ Even (2 * p + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one p)
    simp only [cfClassEigen, cfEvenEigenReal, hne, ↓reduceIte, hp]
    by_cases h : (k + 1) % 2 = i % 2
    · rw [cfEigen_even_odd_same hL _ _ hi h]
      simp only [h, ↓reduceIte]
      push_cast
      linear_combination ((-1 : ℂ) ^ (L + 1 + i) * (((k + i)‼ : ℕ) : ℂ) /
        (((k + 2 * L - i)‼ : ℕ) : ℂ) * (-1) ^ p) * hsq
    · rw [cfEigen_even_odd_diff hL _ _ hi h]
      simp only [h, ↓reduceIte]
      push_cast
      linear_combination ((((k + i - 1)‼ : ℕ) : ℂ) / (((k + 2 * L - 1 - i)‼ : ℕ) : ℂ) *
        (-1) ^ p) * hsq

/-- **The eigenvalues of `F^i_{+,m}`, even `m = 2L + 2 ≥ 4`**, `i ≤ m − 2`. -/
theorem isCliffordHermiteEigen_cfClassKernelEven {L i : ℕ} (hL : 1 ≤ L) (hi : i ≤ 2 * L) :
    IsCliffordHermiteEigen (cfClassKernelEven (2 * L + 2) i)
      (fun s k => (cfEvenEigenReal L i s k : ℂ)) := by
  have h := isCliffordHermiteEigen_cfClassKernelOf (m := 2 * L + 2) (by omega)
    ((√(π / 2) : ℝ) : ℂ) ((((-1) ^ ((2 * L + 2) / 2 + i) * √(π / 2)) : ℝ) : ℂ)
    (i := i) (by omega)
  intro s k P hP y
  beta_reduce
  rw [← cfClassEigen_even hL hi s k]
  exact h s k P hP y

/-! ## (6.1): the middle kernel is the Clifford–Fourier kernel -/

private theorem df_pos (n : ℕ) : (0 : ℝ) < ((n‼ : ℕ) : ℝ) := by
  exact_mod_cast doubleFactorial_pos n

private theorem neg_I_pow_even_dim (L : ℕ) : (-Complex.I) ^ (2 * L + 2) = (-1) ^ (L + 1) := by
  rw [show 2 * L + 2 = 2 * (L + 1) by ring, pow_mul]; simp

/-- At `i = L = m/2 − 1` the eigenvalues are minus those of the Clifford–Fourier transform. -/
theorem cfEvenEigenReal_half (L s k : ℕ) :
    (cfEvenEigenReal L L s k : ℂ) = -evenCliffordFourierEigen (2 * L + 2) 1 s k := by
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · have hp : (2 * p) / 2 = p := by omega
    rw [evenCliffordFourierEigen_one_two_mul]
    simp only [cfEvenEigenReal, even_two_mul, ↓reduceIte, hp]
    by_cases h : k % 2 = L % 2
    · simp only [h, ↓reduceIte, show k + 2 * L - 1 - L = k + L - 1 by omega,
        div_self (df_pos (k + L - 1)).ne', mul_one,
        show L + 1 + L = 2 * L + 1 by ring, pow_succ, pow_mul]
      push_cast; ring
    · simp only [h, ↓reduceIte, show k + 2 * L - L = k + L by omega,
        div_self (df_pos (k + L)).ne']
      push_cast; ring
  · have hp : (2 * p + 1) / 2 = p := by omega
    have hne : ¬ Even (2 * p + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one p)
    rw [evenCliffordFourierEigen_one_two_mul_add_one, neg_I_pow_even_dim]
    simp only [cfEvenEigenReal, hne, ↓reduceIte, hp]
    by_cases h : (k + 1) % 2 = L % 2
    · obtain ⟨r, hr⟩ : ∃ r, k + L + 1 = 2 * r := ⟨(k + L + 1) / 2, by omega⟩
      have hs : ((-1 : ℂ)) ^ (p + k) * (-1) ^ (L + 1) = (-1) ^ p := by
        rw [← pow_add, show p + k + (L + 1) = p + 2 * r by omega, pow_add, pow_mul]; simp
      have hL2 : ((-1 : ℂ)) ^ (L + 1 + L) = -1 := by
        rw [show L + 1 + L = 2 * L + 1 by ring, pow_succ, pow_mul]; simp
      simp only [h, ↓reduceIte, show k + 2 * L - L = k + L by omega,
        div_self (df_pos (k + L)).ne', mul_one]
      push_cast
      rw [hL2]
      linear_combination hs
    · obtain ⟨r, hr⟩ : ∃ r, k + L + 1 = 2 * r + 1 := ⟨(k + L) / 2, by omega⟩
      have hs : ((-1 : ℂ)) ^ (p + k) * (-1) ^ (L + 1) = -(-1) ^ p := by
        rw [← pow_add, show p + k + (L + 1) = p + 2 * r + 1 by omega, pow_succ, pow_add,
          pow_mul]; simp
      simp only [h, ↓reduceIte, show k + 2 * L - 1 - L = k + L - 1 by omega,
        div_self (df_pos (k + L - 1)).ne']
      push_cast
      rw [hs]; ring

/-- **(6.1)**, the note of §4.2 and Remark 4.4: for even `m ≥ 2`,
`K^{(m−2)/2}_{+,m}(x, y) = −K_+(x, y)`, `K_+` the Clifford–Fourier kernel of [BDeSS10] (`σ = 1`). -/
theorem cfClassKernelEven_half_eq (hme : Even m) (hm : 2 ≤ m) :
    cfClassKernelEven m (m / 2 - 1) = fun p => -evenCliffordFourierKernel m 1 p := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact cfClassKernelEven_two_eq
  rw [show (2 * L + 2) / 2 - 1 = L by omega]
  have e₁ := isCliffordHermiteEigen_cfClassKernelEven (L := L) (i := L) hL (by omega)
  simp_rw [cfEvenEigenReal_half] at e₁
  exact eq_of_isCliffordHermiteEigen (by omega)
    (hasTemperateGrowth_cfClassKernelEven (2 * L + 2) hm (by omega))
    (hasTemperateGrowth_evenCliffordFourierKernel hm 1).neg e₁
    (isCliffordHermiteEigen_evenCliffordFourierKernel hme hm (Or.inl rfl)).neg

/-! ## Theorem 6.3: `F^i F^{m−2−i} = id` for even `m` -/

theorem cfEvenEigenReal_mul_cfEvenEigenReal {L i : ℕ} (hi : i ≤ 2 * L) (s k : ℕ) :
    cfEvenEigenReal L i s k * cfEvenEigenReal L (2 * L - i) s k = 1 := by
  have hpar : (2 * L - i) % 2 = i % 2 := by omega
  have hsg : ((-1 : ℝ)) ^ (L + 1 + i) * (-1) ^ (L + 1 + (2 * L - i)) = 1 := by
    rw [← pow_add, show L + 1 + i + (L + 1 + (2 * L - i)) = 2 * (2 * L + 1) by omega, pow_mul]
    norm_num
  have hss2 : (((-1 : ℝ)) ^ (s / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e1 : k + (2 * L - i) - 1 = k + 2 * L - 1 - i := by omega
  have e2 : k + 2 * L - 1 - (2 * L - i) = k + i - 1 := by omega
  have e3 : k + (2 * L - i) = k + 2 * L - i := by omega
  have e4 : k + 2 * L - (2 * L - i) = k + i := by omega
  have a1 := (df_pos (k + i - 1)).ne'
  have a2 := (df_pos (k + 2 * L - 1 - i)).ne'
  have a3 := (df_pos (k + i)).ne'
  have a4 := (df_pos (k + 2 * L - i)).ne'
  unfold cfEvenEigenReal
  rw [hpar, e1, e2, e3, e4]
  split_ifs
  · field_simp; rw [hss2, one_mul, hsg]
  · field_simp; rw [hss2]
  · field_simp; rw [hss2, one_mul, hsg]
  · field_simp; rw [hss2]

private theorem evenCliffordFourierEigen_two_sq (s k : ℕ) :
    (-evenCliffordFourierEigen 2 1 s k) * (-evenCliffordFourierEigen 2 1 s k) = 1 := by
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · rw [evenCliffordFourierEigen_one_two_mul, neg_mul_neg, ← pow_add, ← two_mul, pow_mul]; simp
  · rw [evenCliffordFourierEigen_one_two_mul_add_one, neg_mul_neg]
    have : ((-Complex.I) ^ 2 : ℂ) = -1 := by simp
    rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, ← pow_add, show 2 + 2 = 2 * 2 by rfl,
      pow_mul, this]; simp

/-- **[DBDS11, Theorem 6.3], the inverse**: for even `m ≥ 2` and `i ≤ m − 2`,
`F^i_{+,m} F^{m−2−i}_{+,m} f = f` for every `f ∈ 𝓢(ℝᵐ) ⊗ Cl_{0,m}`. -/
theorem cfClassTransform_cfClassKernelEven_comp (hme : Even m) (hm : 2 ≤ m) {i : ℕ}
    (hi : i ≤ m - 2) (f : CliffordSchwartz m) :
    cfClassTransform m (cfClassKernelEven m i)
      (cfClassSchwartzEven m hm (Nat.sub_le (m - 2) i) f) = f := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  have hi' : 2 * L + 2 - 2 - i ≤ 2 * L + 2 - 2 := by omega
  have hT := fun g y => cfClassSchwartzEven_apply hm hi' g y
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain rfl : i = 0 := by omega
    exact cfClassTransform_comp_eq_self (by omega) (hasTemperateGrowth_cfClassKernelEven 2 hm hi)
      (hasTemperateGrowth_cfClassKernelEven 2 hm hi) (hasTemperateGrowth_cfClassKernelEven 2 hm hi')
      (hasTemperateGrowth_cfClassKernelEven 2 hm hi') (isKernelAdjoint_cfClassKernelEven 2 0)
      (isKernelAdjoint_cfClassKernelEven 2 0) isCliffordHermiteEigen_cfClassKernelEven_two
      isCliffordHermiteEigen_cfClassKernelEven_two evenCliffordFourierEigen_two_sq _ hT f
  · have e : 2 * L + 2 - 2 - i = 2 * L - i := by omega
    simp only [e] at hT ⊢
    have hi'' : 2 * L - i ≤ 2 * L + 2 - 2 := by omega
    exact cfClassTransform_comp_eq_self (by omega)
      (hasTemperateGrowth_cfClassKernelEven _ hm hi) (hasTemperateGrowth_cfClassKernelEven _ hm hi)
      (hasTemperateGrowth_cfClassKernelEven _ hm hi'') (hasTemperateGrowth_cfClassKernelEven _ hm
          hi'')
      (isKernelAdjoint_cfClassKernelEven (2 * L + 2) i)
      (isKernelAdjoint_cfClassKernelEven (2 * L + 2) (2 * L - i))
      (isCliffordHermiteEigen_cfClassKernelEven hL (by omega))
      (isCliffordHermiteEigen_cfClassKernelEven hL (by omega))
      (fun s k => by
        rw [← Complex.ofReal_mul, cfEvenEigenReal_mul_cfEvenEigenReal (by omega)]; simp) _ hT f

/-! ## The Clifford–Fourier kernel in even dimension: (1.1), (2.7)–(2.8) -/

/-- **[DBDS11, (4.6)]**, even `m`: `K^i_{+,m}(x, y) = f̃^i_m(s, t) + f̂^i_m(s, t) + (x ∧ y) g^i_m(s,
t)`,
`s = ⟨x, y⟩`, `t = |x ∧ y|`. -/
theorem cfClassKernelEven_apply_eq (hme : Even m) (i : ℕ) (x y : E) :
    cfClassKernelEven m i (x, y) =
      ((cfClassTilde m i ⟪x, y⟫ √(wedgeNormSq x y) + cfClassHat m i ⟪x, y⟫ √(wedgeNormSq x y) :
        ℝ) : ℂ) • cliffordC m 1 +
      ((cfClassG m i ⟪x, y⟫ √(wedgeNormSq x y) : ℝ) : ℂ) • cliffordC m (euclideanWedge x y) := by
  have hc : cfClassConst m = √(π / 2) := by simp [cfClassConst, hme]
  have ht : √(wedgeNormSq x y) ^ 2 = wedgeNormSq x y := Real.sq_sqrt (wedgeNormSq_nonneg x y)
  have hm1 : (m + 1) / 2 = m / 2 := by obtain ⟨r, hr⟩ := hme; omega
  have hν : ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 := by ring
  simp only [cfClassKernelEven, cfClassKernelOf, cfClassTilde, cfClassHat, cfClassG, hc, ht, hm1,
    hν]
  congr 2 <;> push_cast <;> ring

private theorem cliffordCoordConj_neg (v : CliffordCoordVec m) :
    cliffordCoordConj (-v) = -cliffordCoordConj v := by
  rw [← neg_one_smul ℂ v, cliffordCoordConj_smul]; simp

/-- **[DBDS11, (2.7)–(2.8)]**, even `m ≥ 2`, read through (4.6) and (6.1):
`K_+(x, y) = −(f̃^{(m−2)/2}_m + f̂^{(m−2)/2}_m)(s, t) − (x ∧ y) g^{(m−2)/2}_m(s, t)`, i.e.
`A = −f̃/c_m`, `B = −f̂/c_m`, `C = −g/c_m` with `c_m = √(π/2)`. -/
theorem evenCliffordFourierKernel_eq_profiles (hme : Even m) (hm : 2 ≤ m) (x y : E) :
    evenCliffordFourierKernel m 1 (x, y) =
      -(((cfClassTilde m (m / 2 - 1) ⟪x, y⟫ √(wedgeNormSq x y) +
        cfClassHat m (m / 2 - 1) ⟪x, y⟫ √(wedgeNormSq x y) : ℝ) : ℂ) • cliffordC m 1 +
      ((cfClassG m (m / 2 - 1) ⟪x, y⟫ √(wedgeNormSq x y) : ℝ) : ℂ) •
        cliffordC m (euclideanWedge x y)) := by
  rw [← cfClassKernelEven_apply_eq hme, cfClassKernelEven_half_eq hme hm, neg_neg]

/-- **[DBDS11, (1.1)]**, even `m ≥ 2`: the Clifford–Fourier kernel solves
`∂_y[K_+(x, y)] = (−I)^m K_+(x, −y)ᶜ x` and `[K_+(x, y)]∂_x = (−I)^m y K_+(x, −y)ᶜ`. -/
theorem evenCliffordFourierKernel_system (hme : Even m) (hm : 2 ≤ m) (x y : E) :
    kernelDiracLeft (evenCliffordFourierKernel m 1) (x, y) =
        ((-Complex.I) ^ m) • cliffordCoordMul
          (cliffordCoordConj (evenCliffordFourierKernel m 1 (x, -y))) (cliffordC m (euclideanVec
              x)) ∧
      kernelDiracRight (evenCliffordFourierKernel m 1) (x, y) =
        ((-Complex.I) ^ m) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cliffordCoordConj (evenCliffordFourierKernel m 1 (x, -y))) := by
  have hK : evenCliffordFourierKernel m 1 = fun p => -cfClassKernelEven m (m / 2 - 1) p := by
    rw [cfClassKernelEven_half_eq hme hm]; funext p; simp
  have hI : (-Complex.I) ^ m = (-1) ^ (m / 2) := by
    obtain ⟨r, hr⟩ := hme
    rw [show m = 2 * r by omega, pow_mul, show 2 * r / 2 = r by omega, neg_sq, Complex.I_sq]
  obtain ⟨h1, h2⟩ := cfClassKernelEven_system m hm (i := m / 2 - 1) (by omega) x y
  rw [hK, hI]
  simp only [kernelDiracLeft, kernelDiracRight, fderiv_fun_neg, neg_apply,
    map_neg, Finset.sum_neg_distrib, cliffordCoordConj_neg]
  rw [kernelDiracLeft] at h1
  rw [kernelDiracRight] at h2
  rw [h1, h2, cfClassKernelMinus]
  constructor
  · rw [← neg_one_smul ℂ (cliffordCoordConj _), cliffordCoordMul_smul_left, smul_comm, neg_one_smul]
  · rw [← neg_one_smul ℂ (cliffordCoordConj _), cliffordCoordMul_smul_right, smul_comm,
      neg_one_smul]

/-! ## The pair `K_±` in even dimension: (2.6), (2.9) -/

/-- Reflecting `y` multiplies the eigenvalue on `φ_{s,P}`, `P ∈ M⁺(k)`, by `(−1)^{s+k}`. -/
theorem IsCliffordHermiteEigen.comp_neg_snd {K : E × E → CliffordCoordVec m} {ev : ℕ → ℕ → ℂ}
    (h : IsCliffordHermiteEigen K ev) :
    IsCliffordHermiteEigen (fun p => K (p.1, -p.2)) (fun s k => (-1) ^ (s + k) * ev s k) := by
  intro s k P hP y
  have h1 := h s k P hP (-y)
  have h2 := congrArg (fun f : CliffordSchwartz m => f y)
    (schwartzReflect_cliffordHermiteFunction (m := m)
      ((mem_homogeneousMonogenicSubmodule P).1 hP).1 s)
  simp only [schwartzReflect_apply, smul_apply] at h2
  simp only [cfClassTransform] at h1 ⊢
  rw [h1, h2, smul_smul, mul_comm]

/-- `𝓕_{𝓗^−}` and `𝓕_{𝓗^+}` differ on `φ_{s,P}` by `(−1)^{s+k}`, `m` even. -/
private theorem evenCliffordFourierEigen_neg_one_eq (hme : Even m) (s k : ℕ) :
    evenCliffordFourierEigen m (-1) s k = (-1) ^ (s + k) * evenCliffordFourierEigen m 1 s k := by
  have hI : (-Complex.I) ^ m = Complex.I ^ m := by
    obtain ⟨r, hr⟩ := hme; rw [hr, ← two_mul, pow_mul, pow_mul, neg_sq]
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · rw [evenCliffordFourierEigen_neg_one_two_mul, evenCliffordFourierEigen_one_two_mul, ← pow_add,
      show 2 * p + k + p = p + k + 2 * p by ring, pow_add _ (p + k) (2 * p), pow_mul]
    simp
  · rw [evenCliffordFourierEigen_neg_one_two_mul_add_one,
      evenCliffordFourierEigen_one_two_mul_add_one,
      hI, ← mul_assoc, ← pow_add, show 2 * p + 1 + k + (p + k) = p + 1 + 2 * (p + k) by ring,
      pow_add _ (p + 1), pow_mul]
    simp

/-- **`K_−(x, y) = K_+(x, −y)`**, even `m ≥ 2`, from the eigenvalues of `𝓕_{𝓗^±}`. -/
theorem evenCliffordFourierKernel_neg_one_eq (hme : Even m) (hm : 2 ≤ m) :
    evenCliffordFourierKernel m (-1) = fun p => evenCliffordFourierKernel m 1 (p.1, -p.2) := by
  refine eq_of_isCliffordHermiteEigen (by omega) (hasTemperateGrowth_evenCliffordFourierKernel hm _)
    (hasTemperateGrowth_comp_neg_snd (hasTemperateGrowth_evenCliffordFourierKernel hm _))
    (isCliffordHermiteEigen_evenCliffordFourierKernel hme hm (Or.inr rfl)) ?_
  have h := (isCliffordHermiteEigen_evenCliffordFourierKernel hme hm (Or.inl rfl)).comp_neg_snd
  rwa [show (fun s k => (-1) ^ (s + k) * evenCliffordFourierEigen m 1 s k) =
    evenCliffordFourierEigen m (-1) from funext fun s => funext fun k =>
      (evenCliffordFourierEigen_neg_one_eq hme s k).symm] at h

/-- The kernels `K^i_{+,m}` of even `m` are real: `K^i_{+,m}(x, y)ᶜ = K^i_{+,m}(x, y)`. -/
theorem cliffordCoordConj_cfClassKernelEven (hme : Even m) (i : ℕ) (x y : E) :
    cliffordCoordConj (cfClassKernelEven m i (x, y)) = cfClassKernelEven m i (x, y) := by
  rw [cfClassKernelEven_apply_eq hme, cliffordCoordConj_add, cliffordCoordConj_smul,
    cliffordCoordConj_smul, cliffordCoordConj_cliffordC, cliffordCoordConj_cliffordC,
    Complex.conj_ofReal, Complex.conj_ofReal]

/-- **[DBDS11, (2.9)]**, even `m ≥ 2`: `K_+(x, y) = K_−(x, −y)ᶜ`. -/
theorem evenCliffordFourierKernel_eq_conj (hme : Even m) (hm : 2 ≤ m) (x y : E) :
    evenCliffordFourierKernel m 1 (x, y) =
      cliffordCoordConj (evenCliffordFourierKernel m (-1) (x, -y)) := by
  have hK : evenCliffordFourierKernel m 1 = fun p => -cfClassKernelEven m (m / 2 - 1) p := by
    rw [cfClassKernelEven_half_eq hme hm]; funext p; simp
  rw [evenCliffordFourierKernel_neg_one_eq hme hm]
  simp only [neg_neg]
  rw [hK, cliffordCoordConj_neg, cliffordCoordConj_cfClassKernelEven hme]

/-- **[DBDS11, (2.6)]**, even `m ≥ 2`: `∂_y[K_∓(x, y)] = ∓(±I)^m K_±(x, y) x` and
`[K_±(x, y)]∂_x = ±(∓I)^m y K_∓(x, y)`, `K_± = evenCliffordFourierKernel m (±1)`. -/
theorem evenCliffordFourierKernel_system_pm (hme : Even m) (hm : 2 ≤ m) (x y : E) :
    kernelDiracLeft (evenCliffordFourierKernel m (-1)) (x, y) =
        (-Complex.I ^ m) • cliffordCoordMul (evenCliffordFourierKernel m 1 (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracLeft (evenCliffordFourierKernel m 1) (x, y) =
        ((-Complex.I) ^ m) • cliffordCoordMul (evenCliffordFourierKernel m (-1) (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (evenCliffordFourierKernel m 1) (x, y) =
        ((-Complex.I) ^ m) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (evenCliffordFourierKernel m (-1) (x, y)) ∧
      kernelDiracRight (evenCliffordFourierKernel m (-1)) (x, y) =
        (-Complex.I ^ m) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (evenCliffordFourierKernel m 1 (x, y)) := by
  have hI : (-Complex.I) ^ m = Complex.I ^ m := by
    obtain ⟨r, hr⟩ := hme; rw [hr, ← two_mul, pow_mul, pow_mul, neg_sq]
  have hK : evenCliffordFourierKernel m 1 = fun p => -cfClassKernelEven m (m / 2 - 1) p := by
    rw [cfClassKernelEven_half_eq hme hm]; funext p; simp
  have hreal : ∀ p, cliffordCoordConj (evenCliffordFourierKernel m 1 p) =
      evenCliffordFourierKernel m 1 p := fun p => by
    rw [hK, cliffordCoordConj_neg, cliffordCoordConj_cfClassKernelEven hme]
  have hneg := evenCliffordFourierKernel_neg_one_eq hme hm
  -- the reflected kernel and its derivatives
  set R : E × E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prodMap (-ContinuousLinearMap.id ℝ E)
  have hd : ∀ p, DifferentiableAt ℝ (evenCliffordFourierKernel m 1) p := fun p =>
    ((hasTemperateGrowth_evenCliffordFourierKernel hm 1).1.differentiable (by simp)) p
  have hfd : ∀ p v, fderiv ℝ (evenCliffordFourierKernel m (-1)) p v =
      fderiv ℝ (evenCliffordFourierKernel m 1) (p.1, -p.2) (v.1, -v.2) := fun p v => by
    rw [hneg, show (fun p : E × E => evenCliffordFourierKernel m 1 (p.1, -p.2)) =
      evenCliffordFourierKernel m 1 ∘ R from rfl, fderiv_comp p (hd _) R.differentiableAt,
      R.fderiv]
    rfl
  have hfdy : ∀ v : E, fderiv ℝ (evenCliffordFourierKernel m (-1)) (x, y) (0, v) =
      -fderiv ℝ (evenCliffordFourierKernel m 1) (x, -y) (0, v) := fun v => by
    rw [hfd]
    rw [show (((0 : E), v).1, -((0 : E), v).2) = -((0 : E), v) by ext <;> simp, map_neg]
  have hfdx : ∀ v : E, fderiv ℝ (evenCliffordFourierKernel m (-1)) (x, y) (v, 0) =
      fderiv ℝ (evenCliffordFourierKernel m 1) (x, -y) (v, 0) := fun v => by
    rw [hfd]; simp
  have hneg' : evenCliffordFourierKernel m 1 (x, -y) = evenCliffordFourierKernel m (-1) (x, y) := by
    rw [hneg]
  have h11 := evenCliffordFourierKernel_system hme hm x y
  have h11' := evenCliffordFourierKernel_system hme hm x (-y)
  rw [hreal, hneg'] at h11
  rw [neg_neg, hreal] at h11'
  refine ⟨?_, h11.1, h11.2, ?_⟩
  · have := h11'.1
    simp only [kernelDiracLeft] at this ⊢
    simp_rw [hfdy, map_neg, Finset.sum_neg_distrib]
    rw [this, hI, neg_smul]
  · have := h11'.2
    simp only [kernelDiracRight] at this ⊢
    simp_rw [hfdx]
    rw [this, hI, euclideanVec_neg, map_neg, ← neg_one_smul ℂ (cliffordC m (euclideanVec y)),
      cliffordCoordMul_smul_left, smul_smul, mul_neg_one, neg_smul]

end CliffordAnalysis
