/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.GeneralizedCKMonomialPlaneWave
public import CliffordAnalysis.Axial.AppellPolynomial

/-!
# The Fueter–Sce map on powers and the Kelvin inversion, globally

The identities of `GeneralizedPower/FueterSceNegativePower.lean`,
`GeneralizedPower/FueterScePositivePower.lean` and `GeneralizedPower/GeneralizedCKKelvin.lean` are
proved near the axis, where the generalized CK extension is defined. Both sides of each are
monogenic on all of `ℝ^{n+1}` or on `ℝ^{n+1} ∖ {0}`, which is connected for `n ≥ 1`
(`isPreconnected_ne_zero`), so the identity theorem for monogenic functions
(`eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq`) carries them everywhere [DDG23, Theorem 4.4, p.
11; Proposition 4.6 (4.4), p. 12], `n = 2m + 1` for the first two:

* `Δᵐ [(x₀ + x)ˡ] = γ_m ∏_{i<2m}(ℓ − i) Q_{ℓ−2m}` on `ℝ^{n+1}`, `0` for `ℓ ≤ n − 2`
  (`smoothCKLaplacian_iterate_pow_eq`, `smoothCKLaplacian_iterate_pow_eq_zero`);
* `Δᵐ [(x₀ + x)^{−(j+1)}] = (−4)ᵐ (m!)² (−1)ʲ/j! ∂₀ʲ (x̄/|x|^{n+1})` off the origin
  (`eqOn_smoothCKLaplacian_iterate_zpow_neg_global`);
* `I[∂₀ʲ (x̄/|x|^{n+1})] = ∏_{i<j}(−n − i) Q_j` off the origin, a polynomial
  (`eqOn_ckInversion_iterate_ckCauchyKernel_global`).

On the way, `∂₀` preserves monogenicity on open sets
(`SmoothCKMonogenicOnNhd.smoothCKTimeDerivative`), `∂₀ F = ½ (∂₀ − D) F` there. Together they show
that for odd `n` the source's definition (3.3) of `τₙ[xˡ]`, `ℓ ≥ n − 1`, through the Kelvin
inversion agrees with `Δᵐ` (`eqOn_smoothCKLaplacian_iterate_pow_ckInversion`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Complex ComplexConjugate
open scoped ContDiff Nat

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Monogenicity -/

/-- **`∂₀` preserves monogenicity on open sets**, `n ≥ 1`: `∂₀ F = ½ (∂₀ − D) F`. -/
theorem SmoothCKMonogenicOnNhd.smoothCKTimeDerivative (hn : n ≠ 0)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) :
    SmoothCKMonogenicOnNhd (CliffordAnalysis.smoothCKTimeDerivative F) Ω := by
  have hconj : SmoothCKMonogenicOnNhd (smoothCKConjugateDirac F) Ω :=
    smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) hΩ
      (harmonicOnNhd_ckCoordinates_comp hΩ hF)
  have hT : ∀ p ∈ Ω, CliffordAnalysis.smoothCKTimeDerivative F p =
      (1 / 2 : ℝ) • smoothCKConjugateDirac F p := by
    intro p hp
    have h0 := (hF p hp).2
    rw [smoothCKDirac] at h0
    rw [smoothCKConjugateDirac, eq_neg_of_add_eq_zero_right h0]
    rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  exact fun p hp => ((hconj.const_smul hΩ (1 / 2 : ℝ)) p hp).congr_of_eventuallyEq (by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    exact (hT q hq).symm)

theorem SmoothCKMonogenicOnNhd.iterate_smoothCKTimeDerivative (hn : n ≠ 0)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (j : ℕ) :
    SmoothCKMonogenicOnNhd (CliffordAnalysis.smoothCKTimeDerivative^[j] F) Ω := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.smoothCKTimeDerivative hn hΩ

/-- The CK–Appell polynomials are monogenic on `ℝ^{n+1}`, `n ≥ 1`. -/
theorem smoothCKMonogenicAt_ckAppellPolynomial (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    SmoothCKMonogenicAt (ckRealize n (ckAppellPolynomial n k)) p := by
  have h := smoothCKMonogenicAt_generalizedCKTerm hn 0 1 k p
  have hfun : generalizedCKTerm (0 : ℝ) (1 : EuclideanCliffordAlgebra n) k =
      ckRealize n (ckAppellPolynomial n k) := by
    funext q
    simp [generalizedCKTerm]
  rwa [hfun] at h

/-- A real multiple of a monogenic function is monogenic. -/
theorem SmoothCKMonogenicAt.const_smul {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : SmoothCKMonogenicAt F p) (c : ℝ) :
    SmoothCKMonogenicAt (fun q => c • F q) p := by
  have h := hF.mul_const (algebraMap ℝ (EuclideanCliffordAlgebra n) c)
  have hfun : (fun q => F q * algebraMap ℝ (EuclideanCliffordAlgebra n) c) = fun q => c • F q := by
    funext q
    rw [← Algebra.commutes, Algebra.smul_def]
  rwa [hfun] at h

/-- **`ℝ^{n+1} ∖ {0}` is connected**, `n ≥ 1`. -/
theorem isPreconnected_ne_zero (hn : n ≠ 0) :
    IsPreconnected {p : ℝ × EuclideanPoint n | p ≠ 0} := by
  have hE : 1 < Module.finrank ℝ (ℝ × EuclideanPoint n) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  have hrank : 1 < Module.rank ℝ (ℝ × EuclideanPoint n) := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hE
  exact (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected

theorem axialDomain_ball_mem_nhds (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    axialDomain n (Metric.ball ((t₀, 0) : ℝ × ℝ) ε) ∈ 𝓝 ((t₀, 0) : ℝ × EuclideanPoint n) :=
  (isOpen_axialDomain (n := n) (Metric.isOpen_ball (x := ((t₀, 0) : ℝ × ℝ)) (ε := ε))).mem_nhds (by
    show ((t₀, euclideanSqNorm (0 : EuclideanPoint n)) : ℝ × ℝ) ∈ Metric.ball ((t₀, 0) : ℝ × ℝ) ε
    simpa [euclideanSqNorm, euclideanNormSq] using Metric.mem_ball_self (x := ((t₀, 0) : ℝ × ℝ)) hε)

/-! ## Nonnegative powers on `ℝ^{n+1}` -/

/-- **`Δᵐ [(x₀ + x)ˡ] = γ_m ∏_{i<2m}(ℓ − i) Q_{ℓ−2m}` on `ℝ^{n+1}`** [DDG23, Theorem 4.4, p. 11],
`n = 2m + 1`. -/
theorem smoothCKLaplacian_iterate_pow_eq (m ℓ : ℕ) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ)) =
      fun p => (fueterSceConst m * ∏ i ∈ Finset.range (2 * m), ((ℓ : ℝ) - i)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (ℓ - 2 * m)) p := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ ℓ) univ := (differentiable_pow ℓ).differentiableOn
  have hint : ∀ z ∈ (univ : Set ℂ), (fun z : ℂ => z ^ ℓ) (conj z) =
      conj ((fun z : ℂ => z ^ ℓ) z) := fun z _ => (map_pow (starRingEnd ℂ) z ℓ).symm
  have h₁ : SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m]
      (smoothAxial (2 * m + 1) (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ))) univ :=
    (smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m isOpen_univ hf hint).mono
      (fun p _ => by simp [axialDomain, holDomain])
  have h₂ : SmoothCKMonogenicOnNhd (fun p => (fueterSceConst m *
      ∏ i ∈ Finset.range (2 * m), ((ℓ : ℝ) - i)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (ℓ - 2 * m)) p) univ :=
    fun p _ => (smoothCKMonogenicAt_ckAppellPolynomial (by omega) _ p).const_smul _
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKLaplacian_iterate_pow m ℓ 0
  funext p
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) isOpen_univ isPreconnected_univ
    h₁ h₂ (mem_univ (0, 0)) (Filter.eventuallyEq_of_mem (axialDomain_ball_mem_nhds 0 hε) h)
    (mem_univ p)

/-- **`Δᵐ (x₀ + x)ˡ = 0` on `ℝ^{n+1}` for `ℓ ≤ n − 2`** [DDG23, Theorem 4.4, p. 11],
`n = 2m + 1`. -/
theorem smoothCKLaplacian_iterate_pow_eq_zero {m ℓ : ℕ} (hℓ : ℓ < 2 * m) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ)) =
      0 := by
  rw [smoothCKLaplacian_iterate_pow_eq]
  funext p
  rw [Finset.prod_eq_zero (Finset.mem_range.2 hℓ) (sub_self _), mul_zero, zero_smul]
  rfl

/-! ## Off the origin -/

theorem mem_axialDomain_holDomain_ne_zero {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    p ∈ axialDomain n (holDomain {z : ℂ | z ≠ 0}) := by
  have hs := euclideanSqNorm_nonneg p.2
  have hw : holW (euclideanSqNorm p.2) = (Real.sqrt (euclideanSqNorm p.2) : ℂ) * I := by
    simp [holW, hs]
  show ((p.1 : ℂ) + holW (euclideanSqNorm p.2) ≠ 0) ∧ ((p.1 : ℂ) - holW (euclideanSqNorm p.2) ≠ 0)
  rw [hw]
  rcases eq_or_ne p.2 0 with h2 | h2
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    simp [h2, euclideanSqNorm, euclideanNormSq, h1]
  · have hpos : 0 < Real.sqrt (euclideanSqNorm p.2) := Real.sqrt_pos.2
      ((euclideanSqNorm_nonneg _).lt_of_ne' fun h => h2 (euclideanSqNorm_eq_zero_iff.1 h))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg Complex.im h
      simp at this
      exact hpos.ne' this
    · have := congrArg Complex.im h
      simp at this
      exact hpos.ne' this

/-- **`Δᵐ [(x₀ + x)^{−(j+1)}] = (−4)ᵐ (m!)² (−1)ʲ/j! ∂₀ʲ (x̄/|x|^{n+1})` off the origin**
[DDG23, Theorem 4.4, p. 11, `ℓ < 0`], `n = 2m + 1`. -/
theorem eqOn_smoothCKLaplacian_iterate_zpow_neg_global (m j : ℕ) :
    EqOn
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ (-((j : ℤ) + 1)))
        (holB fun z => z ^ (-((j : ℤ) + 1)))))
      (fun p => ((-4) ^ m * (m ! : ℝ) ^ 2 * (-1) ^ j / (j ! : ℝ)) •
        (smoothCKTimeDerivative^[j] (ckCauchyKernel (2 * m + 1))) p)
      {p | p ≠ 0} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint (2 * m + 1) | p ≠ 0} := isOpen_ne
  have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ (-((j : ℤ) + 1))) {z : ℂ | z ≠ 0} :=
    fun z hz => (differentiableAt_zpow.2 (Or.inl hz)).differentiableWithinAt
  have hint : ∀ z ∈ {z : ℂ | z ≠ 0}, (fun z : ℂ => z ^ (-((j : ℤ) + 1))) (conj z) =
      conj ((fun z : ℂ => z ^ (-((j : ℤ) + 1))) z) := fun z _ =>
    (map_zpow₀ (starRingEnd ℂ) z _).symm
  have h₁ := (smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m isOpen_ne hf
    hint).mono fun p hp => mem_axialDomain_holDomain_ne_zero hp
  have hE : SmoothCKMonogenicOnNhd (ckCauchyKernel (2 * m + 1)) {p | p ≠ 0} :=
    smoothCKMonogenicOnNhd_ckCauchyKernel.mono fun p hp => mem_ckKernelDomain hp
  have h₂ : SmoothCKMonogenicOnNhd (fun p => ((-4) ^ m * (m ! : ℝ) ^ 2 * (-1) ^ j / (j ! : ℝ)) •
      (smoothCKTimeDerivative^[j] (ckCauchyKernel (2 * m + 1))) p) {p | p ≠ 0} :=
    fun p hp => ((hE.iterate_smoothCKTimeDerivative (by omega) hΩ j) p hp).const_smul _
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKLaplacian_iterate_zpow_neg m j (t₀ := 1) one_ne_zero
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hΩ (isPreconnected_ne_zero
    (by omega)) h₁ h₂ (show ((1 : ℝ), (0 : EuclideanPoint (2 * m + 1))) ≠ 0 by simp)
    (Filter.eventuallyEq_of_mem (axialDomain_ball_mem_nhds 1 hε) h)

/-- **The inversions of the monogenic monomials of negative order are polynomials**
[DDG23, Proposition 4.6 (4.4), p. 12], `n ≥ 1`: off the origin,
`I[∂₀ʲ (x̄/|x|^{n+1})] = ∏_{i<j}(−n − i) Q_j`. -/
theorem eqOn_ckInversion_iterate_ckCauchyKernel_global (hn : n ≠ 0) (j : ℕ) :
    EqOn (ckInversion (smoothCKTimeDerivative^[j] (ckCauchyKernel n)))
      (fun p => (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) • ckRealize n (ckAppellPolynomial n j) p)
      {p | p ≠ 0} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint n | p ≠ 0} := isOpen_ne
  have hE : SmoothCKMonogenicOnNhd (ckCauchyKernel n) {p | p ≠ 0} :=
    smoothCKMonogenicOnNhd_ckCauchyKernel.mono fun p hp => mem_ckKernelDomain hp
  have hEj := hE.iterate_smoothCKTimeDerivative hn hΩ j
  have h₁ : SmoothCKMonogenicOnNhd (ckInversion (smoothCKTimeDerivative^[j] (ckCauchyKernel n)))
      {p | p ≠ 0} := by
    refine hEj.ckInversion.mono fun p hp => ⟨hp, ?_⟩
    show ckInversionMap p ≠ 0
    intro h0
    have h := ckSqNorm_ckInversionMap p
    rw [h0] at h
    have : ckSqNorm (0 : ℝ × EuclideanPoint n) = 0 := by
      simp [ckSqNorm, euclideanSqNorm, euclideanNormSq]
    rw [this] at h
    exact (inv_ne_zero (ckSqNorm_pos hp).ne') h.symm
  have h₂ : SmoothCKMonogenicOnNhd (fun p => (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) •
      ckRealize n (ckAppellPolynomial n j) p) {p | p ≠ 0} :=
    fun p _ => (smoothCKMonogenicAt_ckAppellPolynomial hn j p).const_smul _
  obtain ⟨ε, hε, h⟩ := eqOn_ckInversion_iterate_ckCauchyKernel hn (t₀ := 1) one_ne_zero j
  have h' : EqOn (ckInversion (smoothCKTimeDerivative^[j] (ckCauchyKernel n)))
      (fun p => (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) • ckRealize n (ckAppellPolynomial n j) p)
      (axialDomain n (Metric.ball (1, 0) ε)) := fun p hp => by
    have := h hp
    simp only at this ⊢
    rw [this, generalizedCKAnalytic_pow_smul_one hn]
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hΩ (isPreconnected_ne_zero hn)
    h₁ h₂ (show ((1 : ℝ), (0 : EuclideanPoint n)) ≠ 0 by simp)
    (Filter.eventuallyEq_of_mem (axialDomain_ball_mem_nhds 1 hε) h')

/-- **The Kelvin inversions of the CK–Appell polynomials are the monogenic monomials of negative
order** [DDG23, Definition 4.3, p. 10, `P^{(k−1)} = I[P^{(−k)}]` read backwards], `n ≥ 1`: off the
origin, `∏_{i<j}(−n − i) I[Q_j] = ∂₀ʲ (x̄/|x|^{n+1})`, by `I² = id`. -/
theorem eqOn_ckInversion_ckAppellPolynomial (hn : n ≠ 0) (j : ℕ) :
    EqOn (fun p => (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) •
        ckInversion (ckRealize n (ckAppellPolynomial n j)) p)
      (smoothCKTimeDerivative^[j] (ckCauchyKernel n)) {p | p ≠ 0} := by
  intro p hp
  have hφ : ckInversionMap p ≠ 0 := by
    intro h0
    have h := ckSqNorm_ckInversionMap p
    rw [h0] at h
    have : ckSqNorm (0 : ℝ × EuclideanPoint n) = 0 := by
      simp [ckSqNorm, euclideanSqNorm, euclideanNormSq]
    rw [this] at h
    exact (inv_ne_zero (ckSqNorm_pos hp).ne') h.symm
  have h := eqOn_ckInversion_iterate_ckCauchyKernel_global hn j (show ckInversionMap p ≠ 0 from hφ)
  simp only at h
  rw [← ckInversion_ckInversion (smoothCKTimeDerivative^[j] (ckCauchyKernel n)) hp]
  show _ • (ckCauchyKernel n p * _) =
    ckCauchyKernel n p * ckInversion (smoothCKTimeDerivative^[j] (ckCauchyKernel n))
      (ckInversionMap p)
  rw [h, mul_smul_comm]

/-- `∏_{i<r} (j + r − i) = ∏_{i<r} (−(j + 1) − i)` for even `r`. -/
theorem prod_range_add_sub_eq_prod_neg {r : ℕ} (hr : Even r) (j : ℕ) :
    ∏ i ∈ Finset.range r, (((j + r : ℕ) : ℝ) - i) = ∏ i ∈ Finset.range r, (-((j : ℝ) + 1) - i) := by
  rw [prod_neg_sub_eq, hr.neg_one_pow, one_mul,
    ← Finset.prod_range_reflect (fun i => (j : ℝ) + 1 + i) r]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  push_cast
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **For odd `n` the Fueter–Sce–Qian map on high powers agrees with `Δᵐ`** [DDG23, (3.3) and the
remark after it, p. 8]: for `n = 2m + 1` and `ℓ = j + 2m ≥ n − 1`, off the origin,
`Δᵐ [(x₀ + x)ˡ] = I[Δᵐ [(x₀ + x)^{−ℓ+n−2}]]`, the source's definition of `τₙ[xˡ]` through the Kelvin
inversion; both sides are `(−4)ᵐ (m!)² (j + 2m)!/(j! (2m)!) Q_j`. -/
theorem eqOn_smoothCKLaplacian_iterate_pow_ckInversion (m j : ℕ) :
    EqOn
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ (j + 2 * m))
        (holB fun z => z ^ (j + 2 * m))))
      (ckInversion (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1)
        (holA fun z => z ^ (-((j : ℤ) + 1))) (holB fun z => z ^ (-((j : ℤ) + 1))))))
      {p | p ≠ 0} := by
  set N := 2 * m + 1
  set C : ℝ := (-4) ^ m * (m ! : ℝ) ^ 2 * (-1) ^ j / (j ! : ℝ)
  set B : ℝ := ∏ i ∈ Finset.range j, (-(N : ℝ) - i)
  intro p hp
  have hφ : ckInversionMap p ≠ 0 := by
    intro h0
    have h := ckSqNorm_ckInversionMap p
    rw [h0] at h
    have : ckSqNorm (0 : ℝ × EuclideanPoint N) = 0 := by
      simp [ckSqNorm, euclideanSqNorm, euclideanNormSq]
    rw [this] at h
    exact (inv_ne_zero (ckSqNorm_pos hp).ne') h.symm
  -- the right side
  have hR : ckInversion (smoothCKLaplacian^[m] (smoothAxial N
      (holA fun z => z ^ (-((j : ℤ) + 1))) (holB fun z => z ^ (-((j : ℤ) + 1))))) p =
      (C * B) • ckRealize N (ckAppellPolynomial N j) p := by
    have h1 :=
      eqOn_smoothCKLaplacian_iterate_zpow_neg_global m j (show ckInversionMap p ≠ 0 from hφ)
    have h2 := eqOn_ckInversion_iterate_ckCauchyKernel_global (n := N) (by omega) j hp
    simp only at h1 h2
    simp only [ckInversion] at h2 ⊢
    rw [h1, mul_smul_comm, h2, smul_smul]
  rw [hR, smoothCKLaplacian_iterate_pow_eq, Nat.add_sub_cancel]
  dsimp only
  congr 1
  rw [prod_range_add_sub_eq_prod_neg (even_two_mul m) j]
  exact (fueterSce_zpow_neg_const m j).symm

/-- **The Fueter–Sce map on `x^{n−1+k}`** [DDG23, Corollary 4.9, p. 14], `n = 2m + 1`, on `ℝ^{n+1}`:
`Δᵐ [(x₀ + x)^{2m+k}] = γ_m (2m + k)!/k! Q_k`. -/
theorem smoothCKLaplacian_iterate_pow_add_eq (m k : ℕ) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ (2 * m + k))
        (holB fun z => z ^ (2 * m + k))) =
      fun p => (fueterSceConst m * ((2 * m + k) ! / k ! : ℝ)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p := by
  rw [smoothCKLaplacian_iterate_pow_eq, Nat.add_sub_cancel_left]
  funext p
  congr 2
  have h := factorial_mul_prod_add_one_add k (2 * m)
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hk, show 2 * m + k = k + 2 * m by ring,
    prod_range_add_sub_eq_prod_neg (even_two_mul m) k, prod_neg_sub_eq,
    (even_two_mul m).neg_one_pow, one_mul, mul_comm, ← h]

/-- The realization of `(x₀ + x)ˡ` is the slice function of `zˡ`. -/
theorem ckRealize_ckPosition_pow_eq_smoothAxial_holA_holB (ℓ : ℕ) :
    ckRealize n (ckPosition n ^ ℓ) =
      smoothAxial n (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ) := by
  funext p
  rw [smoothAxial_holA_holB_pow, map_pow, Pi.pow_apply, ckRealize_ckPosition, ckParavector,
    Algebra.algebraMap_eq_smul_one]

/-- **The two computations of the Fueter–Sce constant agree**, `n = 2(m + 1) + 1`: the polynomial
model's `c(m + 1, k) P(k)/k!` (`ckLaplacian_iterate_ckPosition_pow_eq_smul_ckAppellPolynomial`) is
`γ_{m+1} (2(m + 1) + k)!/k!` [DDG23, Corollary 4.9, p. 14]. -/
theorem fueterSceConstant_mul_appellDenominator (m k : ℕ) :
    fueterSceConstant (m + 1) k * (appellDenominator (2 * (m + 1) + 1) k / k.factorial) =
      fueterSceConst (m + 1) * ((2 * (m + 1) + k) ! / k ! : ℝ) := by
  have hpoly := congrArg (ckRealize (2 * (m + 1) + 1))
    (ckLaplacian_iterate_ckPosition_pow_eq_smul_ckAppellPolynomial m k)
  rw [← smoothCKLaplacian_iterate_ckRealize, ckRealize_ckPosition_pow_eq_smoothAxial_holA_holB,
    add_comm k, smoothCKLaplacian_iterate_pow_add_eq, map_smul] at hpoly
  have h := congrFun hpoly ((1 : ℝ), 0)
  simp only [Pi.smul_apply, ckRealize_ckAppellPolynomial_axis, one_pow, one_smul] at h
  have h1 : (1 : EuclideanCliffordAlgebra (2 * (m + 1) + 1)) ≠ 0 := by
    rw [← euclideanCliffordBasis_empty]
    exact (euclideanCliffordBasis _).ne_zero ∅
  exact (smul_left_injective ℝ h1 h).symm

end CliffordAnalysis
