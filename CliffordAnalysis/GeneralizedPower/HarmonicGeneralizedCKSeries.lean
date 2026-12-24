/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.HarmonicGeneralizedCK

/-!
# The harmonic generalized CK extension as a series in `x`

[DG26, Theorem 3.1, (3.1), (3.5), (3.6), p. 9–10]. Near every axis point where `A₀`, `A₁` are
analytic, `HGCK[A₀, A₁](x₀, x) = ∑ⱼ xʲ Aⱼ(x₀)` with

`A_{2j} = Γ(m/2)/(2^{2j} j! Γ(m/2 + j)) ∂₀^{2j} A₀`,
`A_{2j+1} = Γ(m/2 + 1)/(2^{2j} j! Γ(m/2 + j + 1)) ∂₀^{2j} A₁`

(`hasSum_harmonicGeneralizedCK`): the even terms are those of `GCK[A₀]`, `1/P(2j)` being the first
coefficient (`four_pow_mul_factorial_mul_Gamma`), and the odd ones `m` times those of `GCK[𝒜₁]` for a
primitive `𝒜₁` of `A₁`, `m/P(2j + 1)` the second (`two_mul_four_pow_mul_factorial_mul_Gamma`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Real

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The coefficients (3.5), (3.6)** [DG26, p. 10]: `A_{2j} = Γ(m/2)/(2^{2j} j! Γ(m/2 + j)) A₀^{(2j)}`,
`A_{2j+1} = Γ(m/2 + 1)/(2^{2j} j! Γ(m/2 + j + 1)) A₁^{(2j)}`. -/
def harmonicGeneralizedCKCoeff (n : ℕ) (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n) (j : ℕ)
    (t : ℝ) : EuclideanCliffordCoordinates n :=
  if j % 2 = 0 then
    (Gamma ((n : ℝ) / 2) / (2 ^ j * (j / 2).factorial * Gamma ((n : ℝ) / 2 + (j / 2 : ℕ)))) •
      iteratedDeriv j A₀ t
  else
    (Gamma ((n : ℝ) / 2 + 1) /
        (2 ^ (j - 1) * (j / 2).factorial * Gamma ((n : ℝ) / 2 + (j / 2 : ℕ) + 1))) •
      iteratedDeriv (j - 1) A₁ t

private theorem harmonicGeneralizedCKCoeff_two_mul (hn : n ≠ 0) (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n)
    (k : ℕ) (t : ℝ) :
    harmonicGeneralizedCKCoeff n A₀ A₁ (2 * k) t =
      (appellDenominator n (2 * k))⁻¹ • iteratedDeriv (2 * k) A₀ t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hG := four_pow_mul_factorial_mul_Gamma hn k
  have hΓ0 : Gamma ((n : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hX : (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) * Gamma ((n : ℝ) / 2 + k) =
      Gamma ((n : ℝ) / 2) * appellDenominator n (2 * k) := by
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, add_comm ((n : ℝ) / 2)]
    exact hG
  have hk : 2 * k % 2 = 0 := by omega
  have hk2 : 2 * k / 2 = k := by omega
  simp only [harmonicGeneralizedCKCoeff, hk, hk2, ite_true]
  rw [hX, div_mul_cancel_left₀ hΓ0]

private theorem harmonicGeneralizedCKCoeff_two_mul_add_one (hn : n ≠ 0)
    (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n) (k : ℕ) (t : ℝ) :
    harmonicGeneralizedCKCoeff n A₀ A₁ (2 * k + 1) t =
      (n : ℝ) • ((appellDenominator n (2 * k + 1))⁻¹ • iteratedDeriv (2 * k) A₁ t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hG := two_mul_four_pow_mul_factorial_mul_Gamma hn k
  have hΓ0 : Gamma ((n : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hP := appellDenominator_ne_zero hn (2 * k + 1)
  have hΓ1 : Gamma ((n : ℝ) / 2 + 1) = (n / 2) * Gamma ((n : ℝ) / 2) :=
    Gamma_add_one (by positivity)
  have hX : (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) * Gamma ((n : ℝ) / 2 + k + 1) =
      Gamma ((n : ℝ) / 2) * appellDenominator n (2 * k + 1) / 2 := by
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, show (n : ℝ) / 2 + k + 1 = k + n / 2 + 1 by ring,
      ← hG]
    ring
  have hk : (2 * k + 1) % 2 = 1 := by omega
  have hk2 : (2 * k + 1) / 2 = k := by omega
  have hk3 : 2 * k + 1 - 1 = 2 * k := by omega
  simp only [harmonicGeneralizedCKCoeff, hk, hk2, hk3, one_ne_zero, ite_false, smul_smul]
  rw [hX, hΓ1]
  congr 1
  field_simp

/-- **The harmonic generalized CK extension is the series (3.1)** [DG26, Theorem 3.1, (3.1), (3.5),
(3.6), (3.7), pp. 9–10], `n ≥ 1`: near `(t₀, 0)`, `A₀`, `A₁` analytic at `t₀`,
`HGCK[A₀, A₁](x₀, x) = ∑ⱼ xʲ Aⱼ(x₀)`, in coordinates. -/
theorem hasSum_harmonicGeneralizedCK (hn : n ≠ 0) {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n}
    {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀) (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ R > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < R →
      HasSum (fun j => 𝔈 (ιₙ p.2 ^ j * (𝔈).symm (harmonicGeneralizedCKCoeff n A₀ A₁ j p.1)))
        (𝔈 (harmonicGeneralizedCK n A₀ A₁ p)) := by
  obtain ⟨R, hR, c, d, hc, hd, hfc, hgd, -⟩ :=
    exists_harmonicGeneralizedCK_eq_generalizedCKSeries hn h₀ h₁
  refine ⟨R, hR, fun p hp => ?_⟩
  have hp1 : |p.1 - t₀| < R := lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp
  have hI : IsOpen {s : ℝ | |s - t₀| < R} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : ℝ → EuclideanCliffordCoordinates n,
      f₀ = fun s => ∑' k, (s - t₀) ^ k • 𝔈 (c k) := ⟨_, rfl⟩
  obtain ⟨g, hg₀⟩ : ∃ g : ℝ → EuclideanCliffordCoordinates n,
      g = fun s => ∑' k, (s - t₀) ^ k • 𝔈 (d k) := ⟨_, rfl⟩
  have hf : f₀ =ᶠ[𝓝 p.1] A₀ := by
    filter_upwards [hI.mem_nhds hp1] with s hs
    rw [hf₀]; exact (hfc s hs).symm
  have hg : deriv g =ᶠ[𝓝 p.1] A₁ := by
    filter_upwards [hI.mem_nhds hp1] with s hs
    rw [hg₀]; exact (hgd s hs).deriv
  have hfD : ∀ j, iteratedDeriv j f₀ p.1 = iteratedDeriv j A₀ p.1 := fun j => by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      (hf.iteratedFDeriv ℝ j).eq_of_nhds]
  have hgD : ∀ j, iteratedDeriv j (deriv g) p.1 = iteratedDeriv j A₁ p.1 := fun j => by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      (hg.iteratedFDeriv ℝ j).eq_of_nhds]
  have hs0 : Summable (generalizedCKAxisTerm f₀ p.1 p.2) := by
    rw [hf₀]; exact summable_generalizedCKAxisTerm hn t₀ hc hp
  have hs1 : Summable (generalizedCKAxisTerm g p.1 p.2) := by
    rw [hg₀]; exact summable_generalizedCKAxisTerm hn t₀ hd hp
  have he : ∀ k, 𝔈 (ιₙ p.2 ^ (2 * k) *
      (𝔈).symm (harmonicGeneralizedCKCoeff n A₀ A₁ (2 * k) p.1)) =
      generalizedCKAxisTerm f₀ p.1 p.2 (2 * k) := fun k => by
    rw [harmonicGeneralizedCKCoeff_two_mul hn, generalizedCKAxisTerm, hfD]
  have ho : ∀ k, 𝔈 (ιₙ p.2 ^ (2 * k + 1) *
      (𝔈).symm (harmonicGeneralizedCKCoeff n A₀ A₁ (2 * k + 1) p.1)) =
      (n : ℝ) • generalizedCKAxisTerm g p.1 p.2 (2 * k + 1) := fun k => by
    rw [harmonicGeneralizedCKCoeff_two_mul_add_one hn, generalizedCKAxisTerm,
      iteratedDeriv_succ', hgD, map_smul, mul_smul_comm, map_smul]
  have hE : HasSum (fun k => 𝔈 (ιₙ p.2 ^ (2 * k) *
      (𝔈).symm (harmonicGeneralizedCKCoeff n A₀ A₁ (2 * k) p.1)))
      (generalizedCKBesselEvenOp n (euclideanNorm p.2) A₀ p.1) := by
    simp only [he]
    have h := (hs0.comp_injective (mul_right_injective₀ (two_ne_zero (α := ℕ)))).hasSum
    have e : ∑' k, generalizedCKAxisTerm f₀ p.1 p.2 (2 * k) =
        generalizedCKBesselEvenOp n (euclideanNorm p.2) A₀ p.1 := by
      unfold generalizedCKBesselEvenOp
      refine tsum_congr fun k => ?_
      rw [generalizedCKAxisTerm_two_mul, hfD]
    rw [← e]
    exact h
  have hO : HasSum (fun k => 𝔈 (ιₙ p.2 ^ (2 * k + 1) *
      (𝔈).symm (harmonicGeneralizedCKCoeff n A₀ A₁ (2 * k + 1) p.1)))
      ((n : ℝ) • 𝔈 (ιₙ p.2 * (𝔈).symm
        (generalizedCKBesselOddOp n (euclideanNorm p.2) A₁ p.1))) := by
    simp only [ho]
    have hso := hs1.comp_injective (Nat.succ_injective.comp
      (mul_right_injective₀ (two_ne_zero (α := ℕ))))
    have e : ∑' k, generalizedCKAxisTerm g p.1 p.2 (2 * k + 1) =
        𝔈 (ιₙ p.2 * (𝔈).symm (generalizedCKBesselOddOp n (euclideanNorm p.2) A₁ p.1)) := by
      have h := tsum_generalizedCK_eq_bessel g p.1 p.2 hs1
      have hev := (hs1.comp_injective (mul_right_injective₀ (two_ne_zero (α := ℕ))))
      have h' := tsum_even_add_odd (f := generalizedCKAxisTerm g p.1 p.2) hev hso
      rw [← h'] at h
      have e2 : ∑' k, generalizedCKAxisTerm g p.1 p.2 (2 * k) =
          generalizedCKBesselEvenOp n (euclideanNorm p.2) g p.1 := by
        unfold generalizedCKBesselEvenOp
        exact tsum_congr fun k => generalizedCKAxisTerm_two_mul g p.1 p.2 k
      have e3 : generalizedCKBesselOddOp n (euclideanNorm p.2) (deriv g) p.1 =
          generalizedCKBesselOddOp n (euclideanNorm p.2) A₁ p.1 :=
        generalizedCKBesselOddOp_congr hg _
      rw [e2, e3] at h
      exact add_left_cancel h
    rw [← e]
    exact hso.hasSum.const_smul (n : ℝ)
  rw [euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK]
  exact HasSum.even_add_odd hE hO

end CliffordAnalysis
