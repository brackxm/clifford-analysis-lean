/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.PlaneWavePolySeries
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Series in powers of `p(x, t)` as multiple power series

[BDS82, 15.7.4, Proposition (ii), pp. 129–130]. For `f = ∑ cₖ ζᵏ` holomorphic in `|ζ| < ρ`, the
series `∑ₖ ψ_u(cₖ) p(x, t)ᵏ` of `CKSmooth/PlaneWavePolySeries.lean`, expanded multinomially in
`p(x, t) = ⟨x, t⟩ − x₀ t = ∑ⱼ xⱼ tⱼ + x₀ (−t)`, is the multiple power series

`∑_β x₀^{β₀} x₁^{β₁} ⋯ xₙ^{βₙ} (|β|!/β!) t₁^{β₁} ⋯ tₙ^{βₙ} ψ_u(c_{|β|}) (−t)^{β₀}`

in the real variables `x₀, …, xₙ` (`planeWaveMonomial`, `planeWaveMultiCoeff`), the source's (15.3).
It converges absolutely in the region (B), `|x₀| |t| + |x₁| |t₁| + ⋯ + |xₙ| |tₙ| < ρ`, to
`ψ_u(f(⟨x, t⟩ + i x₀ |t|))` (`hasSum_planeWaveMonomial_smul_planeWaveMultiCoeff`): the summands live
in the image of `ℂ` under `ψ_u`, where the multinomial expansion of `∑ cₖ (∑ⱼ zⱼ)ᵏ` converges
absolutely once `∑ |cₖ| (∑ⱼ |zⱼ|)ᵏ` does (`hasSum_multinomial_of_summable`), by grading the
multi-indices by their sum (`piAntidiagSigmaEquiv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set Finset
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Multinomial expansion of a power series -/

/-- The multi-indices of `Fin m → ℕ`, graded by their sum. -/
def piAntidiagSigmaEquiv (m : ℕ) :
    (Σ k : ℕ, ((univ : Finset (Fin m)).piAntidiag k)) ≃ (Fin m → ℕ) where
  toFun β := β.2
  invFun β := ⟨∑ i, β i, β, by simp [mem_piAntidiag]⟩
  left_inv := fun ⟨k, β, hβ⟩ => by
    have h : ∑ i, β i = k := by simpa [mem_piAntidiag] using hβ
    subst h; rfl
  right_inv β := rfl

/-- **A power series in `∑ⱼ zⱼ`, expanded multinomially, converges absolutely** when
`∑ₖ |cₖ| (∑ⱼ |zⱼ|)ᵏ` does: the family `c_{|β|} (|β|!/β!) z^β` over the multi-indices `β` is
norm-summable, with sum `∑ₖ cₖ (∑ⱼ zⱼ)ᵏ`. -/
theorem hasSum_multinomial_of_summable {m : ℕ} {c : ℕ → ℂ} {z : Fin m → ℂ}
    (hc : Summable fun k => ‖c k‖ * (∑ j, ‖z j‖) ^ k) :
    Summable (fun β : Fin m → ℕ =>
        ‖c (∑ j, β j) * (Nat.multinomial univ β : ℂ) * ∏ j, z j ^ β j‖) ∧
      HasSum (fun β : Fin m → ℕ => c (∑ j, β j) * (Nat.multinomial univ β : ℂ) * ∏ j, z j ^ β j)
        (∑' k, c k * (∑ j, z j) ^ k) := by
  set F : (Fin m → ℕ) → ℂ := fun β =>
    c (∑ j, β j) * (Nat.multinomial univ β : ℂ) * ∏ j, z j ^ β j
  set e := piAntidiagSigmaEquiv m
  have hinner : ∀ k, ∑ β ∈ (univ : Finset (Fin m)).piAntidiag k, ‖F β‖ =
      ‖c k‖ * (∑ j, ‖z j‖) ^ k := fun k => by
    rw [Finset.sum_pow_eq_sum_piAntidiag, mul_sum]
    refine sum_congr rfl fun β hβ => ?_
    have h : ∑ j, β j = k := by simpa [mem_piAntidiag] using hβ
    simp only [F, norm_mul, norm_prod, norm_pow, Complex.norm_natCast, h]
    ring
  have hinner' : ∀ k, ∑ β ∈ (univ : Finset (Fin m)).piAntidiag k, F β =
      c k * (∑ j, z j) ^ k := fun k => by
    rw [Finset.sum_pow_eq_sum_piAntidiag, mul_sum]
    refine sum_congr rfl fun β hβ => ?_
    have h : ∑ j, β j = k := by simpa [mem_piAntidiag] using hβ
    simp only [F, h]
    ring
  have hsF : Summable fun β => ‖F β‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun k => Summable.of_finite, ?_⟩
    refine hc.congr fun k => ?_
    rw [← hinner k, ← Finset.tsum_subtype]
    rfl
  refine ⟨hsF, ?_⟩
  have hS := hsF.of_norm.hasSum
  have hsig := (e.hasSum_iff.2 hS).sigma fun k => hasSum_fintype _
  have hg : HasSum (fun k => c k * (∑ j, z j) ^ k) (∑' β, F β) := by
    refine hsig.congr_fun fun k => ?_
    rw [← hinner' k, ← Finset.sum_coe_sort]
    rfl
  rw [hg.tsum_eq]
  exact hS

/-! ## The multiple power series in `x₀, x₁, …, xₙ` -/

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The monomial `x^β = x₀^{β₀} x₁^{β₁} ⋯ xₙ^{βₙ}`. -/
def planeWaveMonomial (p : ℝ × EuclideanPoint n) (β : Fin (n + 1) → ℕ) : ℝ :=
  p.1 ^ β 0 * ∏ j : Fin n, p.2 j ^ β j.succ

/-- The coefficient of `x^β` in `∑ₖ ψ_u(cₖ) p(x, t)ᵏ` [BDS82, (15.3)]:
`(|β|!/β!) t₁^{β₁} ⋯ tₙ^{βₙ} ψ_u(c_{|β|}) (−t)^{β₀}`. -/
def planeWaveMultiCoeff {t : 𝔼} (ht : t ≠ 0) (c : ℕ → ℂ) (β : Fin (n + 1) → ℕ) :
    EuclideanCliffordAlgebra n :=
  ((Nat.multinomial univ β : ℝ) * ∏ j : Fin n, euclideanSpaceEquiv n t j ^ β j.succ) •
    (planeWaveHom (unitSphereNormalize ht) (c (∑ j, β j)) *
      (-CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t)) ^ β 0)

/-- `ψ_u(i |t|) = −t`. -/
theorem planeWaveHom_norm_mul_I {t : 𝔼} (ht : t ≠ 0) :
    planeWaveHom (unitSphereNormalize ht) (((‖t‖ : ℝ) : ℂ) * I) =
      -CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t) := by
  have h0 : (‖t‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ht
  rw [← Complex.real_smul, map_smul, planeWaveHom_I]
  simp only [unitSphereNormalize, map_smul, smul_neg, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- The terms of `p(x, t) = ⟨x, t⟩ − x₀ t` read in `ℂ` through `ψ_u`: `i x₀ |t|`, then `xⱼ tⱼ`. -/
def planeWaveMultiVar (t : 𝔼) (p : ℝ × EuclideanPoint n) : Fin (n + 1) → ℂ :=
  Fin.cons (((p.1 * ‖t‖ : ℝ) : ℂ) * I) fun j => ((p.2 j * euclideanSpaceEquiv n t j : ℝ) : ℂ)

/-- `∑ⱼ zⱼ = ⟨x, t⟩ + i x₀ |t|`. -/
theorem sum_planeWaveMultiVar {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    ∑ j, planeWaveMultiVar t p j = ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p := by
  rw [Fin.sum_univ_succ, norm_mul_planeWaveCoord_unitSphereNormalize ht p]
  simp only [planeWaveMultiVar, Fin.cons_zero, Fin.cons_succ, ofReal_sum]
  ring

/-- `∑ⱼ |zⱼ| = |x₀| |t| + ∑ⱼ |xⱼ tⱼ|`. -/
theorem sum_norm_planeWaveMultiVar (t : 𝔼) (p : ℝ × EuclideanPoint n) :
    ∑ j, ‖planeWaveMultiVar t p j‖ = |p.1| * ‖t‖ + ∑ j, |p.2 j * euclideanSpaceEquiv n t j| := by
  rw [Fin.sum_univ_succ]
  simp only [planeWaveMultiVar, Fin.cons_zero, Fin.cons_succ, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_norm]

/-- The term `x^β a_β` of the multiple power series is `ψ_u(c_{|β|} (|β|!/β!) z^β)`. -/
theorem planeWaveMonomial_smul_planeWaveMultiCoeff {t : 𝔼} (ht : t ≠ 0) (c : ℕ → ℂ)
    (p : ℝ × EuclideanPoint n) (β : Fin (n + 1) → ℕ) :
    planeWaveMonomial p β • planeWaveMultiCoeff ht c β = planeWaveHom (unitSphereNormalize ht)
      (c (∑ j, β j) * (Nat.multinomial univ β : ℂ) * ∏ j, planeWaveMultiVar t p j ^ β j) := by
  set τ : Fin n → ℝ := fun j => euclideanSpaceEquiv n t j
  set r : ℝ := p.1 ^ β 0 * ∏ j : Fin n, (p.2 j * τ j) ^ β j.succ
  have hprod : ∏ j, planeWaveMultiVar t p j ^ β j = (r : ℂ) * (((‖t‖ : ℝ) : ℂ) * I) ^ β 0 := by
    rw [Fin.prod_univ_succ]
    simp only [planeWaveMultiVar, Fin.cons_zero, Fin.cons_succ, r, τ, ofReal_mul, ofReal_pow,
      ofReal_prod]
    rw [mul_pow, mul_pow, mul_pow]
    ring
  have hr : planeWaveMonomial p β * ∏ j : Fin n, τ j ^ β j.succ = r := by
    simp only [planeWaveMonomial, r, mul_pow, Finset.prod_mul_distrib]
    ring
  have hC : c (∑ j, β j) * (Nat.multinomial univ β : ℂ) *
      ((r : ℂ) * (((‖t‖ : ℝ) : ℂ) * I) ^ β 0) =
      (((Nat.multinomial univ β : ℝ) * r : ℝ) : ℂ) *
        (c (∑ j, β j) * (((‖t‖ : ℝ) : ℂ) * I) ^ β 0) := by
    push_cast; ring
  rw [hprod, hC, ← Complex.real_smul, map_smul, map_mul, map_pow, planeWaveHom_norm_mul_I ht,
    planeWaveMultiCoeff, smul_smul, ← hr]
  congr 1
  ring

/-- **The multiple power series** [BDS82, 15.7.4, Proposition (ii), pp. 129–130]: for
`f = ∑ cₖ ζᵏ` holomorphic in `|ζ| < ρ` and `x` in the region (B),
`|x₀| |t| + |x₁| |t₁| + ⋯ + |xₙ| |tₙ| < ρ`, the series `∑ₖ ψ_u(cₖ) p(x, t)ᵏ`, written as the
multiple power series `∑_β x^β a_β` in the real variables `x₀, …, xₙ`, converges absolutely, to
`ψ_u(f(⟨x, t⟩ + i x₀ |t|))`, in coordinates. -/
theorem hasSum_planeWaveMonomial_smul_planeWaveMultiCoeff {t : 𝔼} (ht : t ≠ 0) {f : ℂ → ℂ}
    {ρ : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) {p : ℝ × EuclideanPoint n}
    (hp : |p.1| * ‖t‖ + ∑ j, |p.2 j * euclideanSpaceEquiv n t j| < ρ) :
    Summable (fun β : Fin (n + 1) → ℕ => ‖𝔈 (planeWaveMonomial p β •
        planeWaveMultiCoeff ht (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k f 0) β)‖) ∧
      HasSum (fun β : Fin (n + 1) → ℕ => 𝔈 (planeWaveMonomial p β •
          planeWaveMultiCoeff ht (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k f 0) β))
        (𝔈 (planeWaveHom (unitSphereNormalize ht)
          (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p)))) := by
  set ψ := planeWaveHom (unitSphereNormalize ht)
  set c : ℕ → ℂ := fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k f 0
  set z : Fin (n + 1) → ℂ := planeWaveMultiVar t p
  set ζ := ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p
  have hz : ∑ j, z j = ζ := sum_planeWaveMultiVar ht p
  have hzn := sum_norm_planeWaveMultiVar t p
  have hρ : 0 ≤ ∑ j, ‖z j‖ := by positivity
  have hc : Summable fun k => ‖c k‖ * (∑ j, ‖z j‖) ^ k :=
    summable_norm_taylorCoeff_mul_pow hf hρ (hzn ▸ hp)
  obtain ⟨hs, hS⟩ := hasSum_multinomial_of_summable hc
  set L : ℂ →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ψ.toLinearMap)
  have hterm : ∀ β : Fin (n + 1) → ℕ, 𝔈 (planeWaveMonomial p β • planeWaveMultiCoeff ht c β) =
      L (c (∑ j, β j) * (Nat.multinomial univ β : ℂ) * ∏ j, z j ^ β j) := fun β =>
    congrArg 𝔈 (planeWaveMonomial_smul_planeWaveMultiCoeff ht c p β)
  have hsum : ∑' k, c k * (∑ j, z j) ^ k = f ζ := by
    have hζ : ζ ∈ Metric.ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (by
      rw [← hz]; exact (norm_sum_le _ _).trans_lt (hzn ▸ hp))
    have h := Complex.hasSum_taylorSeries_on_ball hf hζ
    rw [hz, ← h.tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [c, sub_zero, smul_eq_mul]
    ring
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun β => ?_) (hs.mul_left ‖L‖), ?_⟩
  · rw [hterm]; exact L.le_opNorm _
  · rw [← hsum]
    have h := L.hasSum hS
    convert h using 1
    · funext β
      exact hterm β
    · rfl

end CliffordAnalysis
