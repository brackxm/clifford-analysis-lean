/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.RadonKernel

/-!
# The regions (A) and (B) are optimal

[BDS82, 15.7.5, Remark, p. 130] states without proof that the regions of 15.7.4 are optimal:
(A), `⟨x, t⟩² + x₀² |t|² < ρ²`, where `∑ ψ_u(cₖ) p(x, t)ᵏ` converges for every `f = ∑ cₖ ζᵏ`
holomorphic in `|ζ| < ρ` (`CKSmooth/PlaneWavePolySeries.lean`), and (B),
`|x₀| |t| + |x₁| |t₁| + ⋯ + |xₙ| |tₙ| < ρ`, where its multiple power series converges absolutely
(`CKSmooth/PlaneWavePolyMultiple.lean`). Here this is read as: neither region can be enlarged for
all such `f`. The witness is `f(ζ) = (1 − ζ/ρ)⁻¹`, holomorphic in `|ζ| < ρ`
(`differentiableOn_geometric`) with Taylor coefficients `cₖ = ρ⁻ᵏ` (`taylorCoeff_geometric`):

* `not_summable_planeWavePoly_pow` — outside (A), `∑ ψ_u(ρ⁻ᵏ) p(x, t)ᵏ` diverges: its terms are
  `ψ_u((ζ/ρ)ᵏ)`, `|ζ|² = ⟨x, t⟩² + x₀² |t|² ≥ ρ²`, and `ψ_u` is bounded below in coordinates
  (`exists_pos_mul_norm_le_norm_planeWaveHom`), so they do not tend to `0`;
* `not_summable_planeWaveMonomial_smul_planeWaveMultiCoeff` — outside (B), the multiple power
  series is not absolutely convergent: grouped by degree its norms dominate a multiple of
  `ρ⁻ᵏ (|x₀| |t| + ∑ⱼ |xⱼ tⱼ|)ᵏ ≥ 1`.

The geometric interpretation as a cylinder and a pyramid is `CKSmooth/PlaneWaveRegions.lean`.

[BDS82, 33.6, Definition, p. 287] calls an open neighbourhood `Ω` of the origin optimal with
respect to absolute convergence if for every `u ∉ Ω` some monogenic function on `Ω` has a multiple
Taylor series about the origin converging absolutely in `Ω` but not at `u`, and concludes from
33.4 that the domains `|x₀| |R| + ∑ⱼ |xⱼ| Rⱼ < 1`, `Rⱼ > 0`, are optimal. `radonKernel_optimal`
proves it with the witness the source goes on to use in 33.7, the Radon kernel
`P(x, R) = (1 − p(x, R))⁻¹` (`CKSmooth/RadonKernel.lean`), the same for every `u`: monogenic on
`Ω`, its multiple power series, with coefficients `1` (`taylorCoeff_one_sub_inv`), absolutely
convergent there, and not at `u` by the case `ρ = 1` above.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set Finset
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- `ψ_u`, in coordinates, is bounded below: `κ |z| ≤ ‖ψ_u(z)‖` for some `κ > 0`. -/
theorem exists_pos_mul_norm_le_norm_planeWaveHom (η : unitSphere n) :
    ∃ κ > 0, ∀ z : ℂ, κ * ‖z‖ ≤ ‖𝔈 (planeWaveHom η z)‖ := by
  have hne : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
    rw [← euclideanCliffordBasis_empty]
    exact (euclideanCliffordBasis n).ne_zero ∅
  have : Nontrivial (EuclideanCliffordAlgebra n) := ⟨⟨1, 0, hne⟩⟩
  set L : ℂ →ₗ[ℝ] EuclideanCliffordCoordinates n := (𝔈).toLinearMap ∘ₗ (planeWaveHom η).toLinearMap
  have hinj : Function.Injective L :=
    (𝔈).injective.comp (planeWaveHom η).toRingHom.injective
  obtain ⟨K, hK, hA⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 (by exact_mod_cast hK), fun z => ?_⟩
  have h := (LinearMap.toContinuousLinearMap L).bound_of_antilipschitz hA z
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [inv_mul_le_iff₀ hK']
  exact h

/-- Outside the region (A), `ρ ≤ |⟨x, t⟩ + i x₀ |t||`. -/
theorem le_norm_norm_mul_planeWaveCoord {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ} {p : ℝ × EuclideanPoint n}
    (hp : ρ ^ 2 ≤ (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2) :
    ρ ≤ ‖((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p‖ := by
  rw [norm_mul_planeWaveCoord_unitSphereNormalize]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  linarith [show (p.1 * ‖t‖) ^ 2 = p.1 ^ 2 * ‖t‖ ^ 2 by ring]

/-- `(1 − ζ/ρ)⁻¹` is holomorphic in `|ζ| < ρ`. -/
theorem differentiableOn_geometric {ρ : ℝ} (hρ : 0 < ρ) :
    DifferentiableOn ℂ (fun z : ℂ => (-(ρ : ℂ)⁻¹ * z + 1)⁻¹) (Metric.ball 0 ρ) := by
  intro z hz
  refine ((((differentiableAt_id).const_mul _).add_const _).inv ?_).differentiableWithinAt
  intro h0
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hz' : z = ρ := by
    field_simp at h0
    linear_combination -h0
  rw [mem_ball_zero_iff, hz', Complex.norm_real, Real.norm_of_nonneg hρ.le] at hz
  exact lt_irrefl _ hz

/-- The Taylor coefficients of `(1 − ζ/ρ)⁻¹` at `0` are `ρ⁻ᵏ`. -/
theorem taylorCoeff_geometric {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (-(ρ : ℂ)⁻¹ * z + 1)⁻¹) 0 = ((ρ : ℂ) ^ k)⁻¹ := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv_linear]
  simp only [mul_zero, zero_add, one_zpow, mul_one]
  have h1 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [neg_pow ((ρ : ℂ)⁻¹), inv_pow, show (-1 : ℂ) ^ k * k ! * ((-1) ^ k * ((ρ : ℂ) ^ k)⁻¹) =
    k ! * ((ρ : ℂ) ^ k)⁻¹ by linear_combination (k ! : ℂ) * ((ρ : ℂ) ^ k)⁻¹ * h1]
  field_simp

/-- **The region (A) is optimal** [BDS82, 15.7.5, p. 130]: for `ρ > 0` and `cₖ = ρ⁻ᵏ`, the
coefficients of `(1 − ζ/ρ)⁻¹`, holomorphic in `|ζ| < ρ`, the series `∑ ψ_u(cₖ) p(x, t)ᵏ` diverges
at every point outside (A), `⟨x, t⟩² + x₀² |t|² ≥ ρ²`, in coordinates. -/
theorem not_summable_planeWavePoly_pow {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ × EuclideanPoint n}
    (hp : ρ ^ 2 ≤ (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2) :
    ¬ Summable (fun k : ℕ => 𝔈 (planeWaveHom (unitSphereNormalize ht) (((ρ : ℂ) ^ k)⁻¹) *
      planeWavePoly t p ^ k)) := by
  intro hs
  obtain ⟨κ, hκ, hb⟩ := exists_pos_mul_norm_le_norm_planeWaveHom (unitSphereNormalize ht)
  set ζ := ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p
  have hζ : ρ ≤ ‖ζ‖ := le_norm_norm_mul_planeWaveCoord ht hp
  have hterm : ∀ k : ℕ, κ ≤ ‖𝔈 (planeWaveHom (unitSphereNormalize ht) (((ρ : ℂ) ^ k)⁻¹) *
      planeWavePoly t p ^ k)‖ := fun k => by
    rw [← planeWaveHom_norm_mul_planeWaveCoord ht p, ← map_pow, ← map_mul]
    refine le_trans ?_ (hb _)
    rw [norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have h1 : 1 ≤ (ρ ^ k)⁻¹ * ‖ζ‖ ^ k := by
      rw [inv_mul_eq_div, one_le_div (pow_pos hρ k)]
      exact pow_le_pow_left₀ hρ.le hζ k
    nlinarith
  have h0 := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at h0
  have := ge_of_tendsto' h0 hterm
  linarith

/-- **The region (B) is optimal** [BDS82, 15.7.5, p. 130]: for `ρ > 0` and `cₖ = ρ⁻ᵏ`, the
multiple power series `∑_β x^β a_β` of `∑ ψ_u(cₖ) p(x, t)ᵏ` does not converge absolutely at any
point outside (B), `|x₀| |t| + |x₁| |t₁| + ⋯ + |xₙ| |tₙ| ≥ ρ`, in coordinates. -/
theorem not_summable_planeWaveMonomial_smul_planeWaveMultiCoeff {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) {p : ℝ × EuclideanPoint n}
    (hp : ρ ≤ |p.1| * ‖t‖ + ∑ j, |p.2 j * euclideanSpaceEquiv n t j|) :
    ¬ Summable (fun β : Fin (n + 1) → ℕ => ‖𝔈 (planeWaveMonomial p β •
      planeWaveMultiCoeff ht (fun k => ((ρ : ℂ) ^ k)⁻¹) β)‖) := by
  intro hs
  obtain ⟨κ, hκ, hb⟩ := exists_pos_mul_norm_le_norm_planeWaveHom (unitSphereNormalize ht)
  set c : ℕ → ℂ := fun k => ((ρ : ℂ) ^ k)⁻¹
  set z := planeWaveMultiVar t p
  set S := ∑ j, ‖z j‖
  have hS : ρ ≤ S := by rw [show S = _ from sum_norm_planeWaveMultiVar t p]; exact hp
  set h : (Fin (n + 1) → ℕ) → ℝ := fun β =>
    ‖c (∑ j, β j) * (Nat.multinomial univ β : ℂ) * ∏ j, z j ^ β j‖
  have hκh : ∀ β, κ * h β ≤ ‖𝔈 (planeWaveMonomial p β • planeWaveMultiCoeff ht c β)‖ :=
    fun β => by rw [planeWaveMonomial_smul_planeWaveMultiCoeff ht c p β]; exact hb _
  have hh : Summable h :=
    ((Summable.of_nonneg_of_le (fun β => by positivity) hκh hs).mul_left κ⁻¹).congr
      fun β => inv_mul_cancel_left₀ hκ.ne' _
  have hinner : ∀ k, ∑ β ∈ (univ : Finset (Fin (n + 1))).piAntidiag k, h β =
      (ρ ^ k)⁻¹ * S ^ k := fun k => by
    show _ = _ * (∑ j, ‖z j‖) ^ k
    rw [Finset.sum_pow_eq_sum_piAntidiag, mul_sum]
    refine sum_congr rfl fun β hβ => ?_
    have hk : ∑ j, β j = k := by simpa [mem_piAntidiag] using hβ
    simp only [h, c, hk, norm_mul, norm_inv, norm_pow, norm_prod, Complex.norm_real,
      Complex.norm_natCast, Real.norm_of_nonneg hρ.le]
    ring
  have hsig := (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).1
    ((piAntidiagSigmaEquiv (n + 1)).summable_iff.2 hh)
  have hg : Summable fun k : ℕ => (ρ ^ k)⁻¹ * S ^ k := by
    refine hsig.2.congr fun k => ?_
    rw [← hinner k, ← Finset.tsum_subtype]
    rfl
  have h1 : ∀ k : ℕ, 1 ≤ (ρ ^ k)⁻¹ * S ^ k := fun k => by
    rw [inv_mul_eq_div, one_le_div (pow_pos hρ k)]
    exact pow_le_pow_left₀ hρ.le hS k
  have h0 := hg.tendsto_atTop_zero
  have := ge_of_tendsto' h0 h1
  linarith

/-- The Taylor coefficients of `(1 − ζ)⁻¹` at `0` are `1 = 1⁻ᵏ`. -/
theorem taylorCoeff_one_sub_inv (k : ℕ) :
    (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0 = (((1 : ℝ) : ℂ) ^ k)⁻¹ := by
  rw [← taylorCoeff_geometric one_pos k]
  congr 3
  funext z
  push_cast
  ring_nf

/-- **The domains `|x₀| |R| + ∑ⱼ |xⱼ| Rⱼ < 1` are optimal with respect to absolute convergence**
[BDS82, 33.6, Definition, p. 287; 33.4, Proposition, p. 286]: for `Rⱼ > 0` and every `u` outside
`Ω = {|x₀| |R| + ∑ⱼ |xⱼ| Rⱼ < 1}`, the Radon kernel `P(·, R)` of 33.7 is monogenic on `Ω`, its
multiple power series about the origin converges absolutely on `Ω`, to it, and not at `u`. -/
theorem radonKernel_optimal {R : 𝔼} (hR : ∀ j, 0 < euclideanSpaceEquiv n R j)
    {u : ℝ × EuclideanPoint n} (hu : 1 ≤ |u.1| * ‖R‖ + ∑ j, |u.2 j| * euclideanSpaceEquiv n R j) :
    ∃ hR0 : R ≠ 0,
      SmoothCKMonogenicOnNhd (radonKernel R)
        {p | |p.1| * ‖R‖ + ∑ j, |p.2 j| * euclideanSpaceEquiv n R j < 1} ∧
      (∀ p : ℝ × EuclideanPoint n, |p.1| * ‖R‖ + ∑ j, |p.2 j| * euclideanSpaceEquiv n R j < 1 →
        Summable (fun β : Fin (n + 1) → ℕ => ‖𝔈 (planeWaveMonomial p β • planeWaveMultiCoeff hR0
          (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0) β)‖) ∧
        HasSum (fun β : Fin (n + 1) → ℕ => 𝔈 (planeWaveMonomial p β • planeWaveMultiCoeff hR0
          (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0) β))
          (𝔈 (radonKernel R p))) ∧
      ¬ Summable (fun β : Fin (n + 1) → ℕ => ‖𝔈 (planeWaveMonomial u β • planeWaveMultiCoeff hR0
          (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0) β)‖) := by
  have habs : ∀ p : ℝ × EuclideanPoint n, ∑ j, |p.2 j * euclideanSpaceEquiv n R j| =
      ∑ j, |p.2 j| * euclideanSpaceEquiv n R j := fun p =>
    Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos (hR j)]
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp at hu
    linarith
  refine ⟨hR0, ?_, fun p hp => hasSum_planeWaveMonomial_radonKernel hR0 (habs p ▸ hp), ?_⟩
  · refine (smoothCKMonogenicOnNhd_radonKernel hR0).mono fun p hp => ?_
    simp only [Set.mem_ofPred_eq] at hp ⊢
    have hle : radonInner R p < 1 := by
      have h1 : radonInner R p ≤ ∑ j, |p.2 j| * euclideanSpaceEquiv n R j := by
        rw [radonInner]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← abs_of_pos (hR j), ← abs_mul, abs_of_pos (hR j)]
        exact le_abs_self _
      nlinarith [abs_nonneg p.1, norm_nonneg R]
    rw [radonDen]
    nlinarith [sq_nonneg (p.1 * ‖R‖)]
  · rw [show (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0) =
      fun k => (((1 : ℝ) : ℂ) ^ k)⁻¹ from funext taylorCoeff_one_sub_inv]
    exact not_summable_planeWaveMonomial_smul_planeWaveMultiCoeff hR0 one_pos (habs u ▸ hu)

end CliffordAnalysis
