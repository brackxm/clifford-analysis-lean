/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.PlaneWavePolyMultiple
public import CliffordAnalysis.Polynomial.CliffordHStar

/-!
# The kernel of the generalized Radon transform

[BDS82, 33.7, p. 287], for a real parameter `t ∈ ℝⁿ`. With `p(x, t) = ⟨x, t⟩ − x₀ t` the inner
spherical monogenic of order one of 15.7 (`planeWavePoly`), the kernel of the generalized Radon
transform is

`P(x, t) = 1/(1 − p(x, t)) = (1 − ⟨x, t⟩ − x₀ t)/((1 − ⟨x, t⟩)² + x₀² |t|²)`   (`radonKernel`),

a two-sided inverse of `1 − p(x, t)` off the singular set `{x₀ = 0, ⟨x, t⟩ = 1}`
(`one_sub_planeWavePoly_mul_radonKernel`), the source's generalization of `1/(1 − uζ)`. It is the
plane wave `ψ_u(1/(1 − ζ))`, `u = t/|t|`, `ζ = ⟨x, t⟩ + i x₀ |t|` (`radonKernel_eq_planeWaveHom`),
hence monogenic off the singular set (`smoothCKMonogenicOnNhd_radonKernel`); it is the geometric
series `∑ₖ p(x, t)ᵏ` where `|ζ| < 1` (`hasSum_planeWavePoly_pow_radonKernel`), and that series,
expanded as a multiple power series in `x₀, …, xₙ`, converges absolutely in
`|x₀| |t| + ∑ⱼ |xⱼ tⱼ| < 1` (`hasSum_planeWaveMonomial_radonKernel`, from 15.7.4 (ii)). The source's
complex parameter `z ∈ ℂⁿ`, the complexified algebra and the transform itself (33.10) are not
formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `⟨x, t⟩`. -/
abbrev radonInner (t : 𝔼) (p : ℝ × EuclideanPoint n) : ℝ := ∑ j, p.2 j * euclideanSpaceEquiv n t j

/-- The denominator `(1 − ⟨x, t⟩)² + x₀² |t|²`. -/
def radonDen (t : 𝔼) (p : ℝ × EuclideanPoint n) : ℝ := (1 - radonInner t p) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2

/-- **The kernel of the generalized Radon transform** [BDS82, 33.7, p. 287], for real `t`:
`P(x, t) = (1 − ⟨x, t⟩ − x₀ t)/((1 − ⟨x, t⟩)² + x₀² |t|²)`. -/
def radonKernel (t : 𝔼) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (radonDen t p)⁻¹ • ((1 - radonInner t p) • (1 : EuclideanCliffordAlgebra n) -
    p.1 • ιₙ (euclideanSpaceEquiv n t))

theorem sum_sq_euclideanSpaceEquiv_eq_norm_sq (t : 𝔼) :
    ∑ j, euclideanSpaceEquiv n t j ^ 2 = ‖t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclideanSpaceEquiv, Real.norm_eq_abs, sq_abs]

/-- `(1 − p(x, t)) (1 − ⟨x, t⟩ − x₀ t) = (1 − ⟨x, t⟩)² + x₀² |t|²`, `p = ⟨x, t⟩ − x₀ t`. -/
theorem one_sub_planeWavePoly_mul (t : 𝔼) (p : ℝ × EuclideanPoint n) :
    (1 - planeWavePoly t p) * ((1 - radonInner t p) • (1 : EuclideanCliffordAlgebra n) -
      p.1 • ιₙ (euclideanSpaceEquiv n t)) = radonDen t p • (1 : EuclideanCliffordAlgebra n) := by
  have hι := ι_mul_ι_self_eq (n := n) (euclideanSpaceEquiv n t)
  rw [sum_sq_euclideanSpaceEquiv_eq_norm_sq, Algebra.algebraMap_eq_smul_one] at hι
  have h1 : (1 : EuclideanCliffordAlgebra n) - planeWavePoly t p =
      (1 - radonInner t p) • (1 : EuclideanCliffordAlgebra n) +
        p.1 • ιₙ (euclideanSpaceEquiv n t) := by
    simp only [planeWavePoly, radonInner]; module
  rw [h1, radonDen]
  simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hι]
  module

theorem mul_one_sub_planeWavePoly (t : 𝔼) (p : ℝ × EuclideanPoint n) :
    ((1 - radonInner t p) • (1 : EuclideanCliffordAlgebra n) - p.1 • ιₙ (euclideanSpaceEquiv n t)) *
      (1 - planeWavePoly t p) = radonDen t p • (1 : EuclideanCliffordAlgebra n) := by
  have hι := ι_mul_ι_self_eq (n := n) (euclideanSpaceEquiv n t)
  rw [sum_sq_euclideanSpaceEquiv_eq_norm_sq, Algebra.algebraMap_eq_smul_one] at hι
  have h1 : (1 : EuclideanCliffordAlgebra n) - planeWavePoly t p =
      (1 - radonInner t p) • (1 : EuclideanCliffordAlgebra n) +
        p.1 • ιₙ (euclideanSpaceEquiv n t) := by
    simp only [planeWavePoly, radonInner]; module
  rw [h1, radonDen]
  simp only [mul_add, sub_mul, smul_mul_smul_comm, one_mul, mul_one, hι]
  module

/-- **`P = (1 − p)⁻¹`** off the singular set: `(1 − p) P = P (1 − p) = 1`. -/
theorem one_sub_planeWavePoly_mul_radonKernel {t : 𝔼} {p : ℝ × EuclideanPoint n}
    (hp : radonDen t p ≠ 0) :
    (1 - planeWavePoly t p) * radonKernel t p = 1 ∧
      radonKernel t p * (1 - planeWavePoly t p) = 1 := by
  constructor
  · rw [radonKernel, mul_smul_comm, one_sub_planeWavePoly_mul, smul_smul, inv_mul_cancel₀ hp,
      one_smul]
  · rw [radonKernel, smul_mul_assoc, mul_one_sub_planeWavePoly, smul_smul, inv_mul_cancel₀ hp,
      one_smul]

/-- `|1 − ζ|² = (1 − ⟨x, t⟩)² + x₀² |t|²` for `ζ = ⟨x, t⟩ + i x₀ |t|`. -/
theorem normSq_one_sub_planeWaveVar {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    Complex.normSq (1 - ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p) =
      radonDen t p := by
  rw [norm_mul_planeWaveCoord_unitSphereNormalize, Complex.normSq_apply, radonDen]
  simp only [sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, one_im, add_im, mul_im, zero_add, zero_sub]
  ring

/-- **`P(x, t) = ψ_u((1 − ζ)⁻¹)`**, `u = t/|t|`, `ζ = ⟨x, t⟩ + i x₀ |t|`: the plane wave of
`1/(1 − ζ)`, everywhere (both sides vanish on the singular set). -/
theorem radonKernel_eq_planeWaveHom {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    radonKernel t p = planeWaveHom (unitSphereNormalize ht)
      ((1 - ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p)⁻¹) := by
  set ζ := ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p
  by_cases hp : radonDen t p = 0
  · have hζ : 1 - ζ = 0 := by
      rw [← Complex.normSq_eq_zero, normSq_one_sub_planeWaveVar ht p, hp]
    rw [hζ, inv_zero, map_zero, radonKernel, hp, inv_zero, zero_smul]
  · have hζ : 1 - ζ ≠ 0 := by
      rw [Ne, ← Complex.normSq_eq_zero, normSq_one_sub_planeWaveVar ht p]; exact hp
    have hψ : planeWaveHom (unitSphereNormalize ht) (1 - ζ) = 1 - planeWavePoly t p := by
      rw [map_sub, map_one, planeWaveHom_norm_mul_planeWaveCoord]
    have hinv : planeWaveHom (unitSphereNormalize ht) (1 - ζ)⁻¹ * (1 - planeWavePoly t p) = 1 := by
      rw [← hψ, ← map_mul, inv_mul_cancel₀ hζ, map_one]
    obtain ⟨h1, -⟩ := one_sub_planeWavePoly_mul_radonKernel hp
    calc radonKernel t p
        = (planeWaveHom (unitSphereNormalize ht) (1 - ζ)⁻¹ * (1 - planeWavePoly t p)) *
            radonKernel t p := by rw [hinv, one_mul]
      _ = planeWaveHom (unitSphereNormalize ht) (1 - ζ)⁻¹ := by rw [mul_assoc, h1, mul_one]

theorem contDiff_radonDen (t : 𝔼) : ContDiff ℝ ∞ (radonDen (n := n) t) := by
  unfold radonDen radonInner
  fun_prop

/-- **The Radon kernel is monogenic off its singular set** [BDS82, 33.7, p. 287]: for `t ≠ 0`,
`P(·, t)` is monogenic where `(1 − ⟨x, t⟩)² + x₀² |t|² ≠ 0`, that is off
`{x₀ = 0, ⟨x, t⟩ = 1}`: there it is the plane wave of the holomorphic `1/(1 − ζ)`. -/
theorem smoothCKMonogenicOnNhd_radonKernel {t : 𝔼} (ht : t ≠ 0) :
    SmoothCKMonogenicOnNhd (radonKernel t) {p | radonDen t p ≠ 0} := by
  intro p hp
  refine ⟨?_, ?_⟩
  · have hc : ckCoordinates (radonKernel t) = fun q => (radonDen t q)⁻¹ •
        ((1 - radonInner t q) • 𝔈 1 - q.1 • 𝔈 (ιₙ (euclideanSpaceEquiv n t))) := by
      funext q; simp [ckCoordinates, radonKernel, map_sub, map_smul]
    rw [hc]
    refine ((contDiff_radonDen t).contDiffAt.inv hp).smul ?_
    unfold radonInner
    fun_prop
  · have hfun : radonKernel t = fun q => planeWaveHom (unitSphereNormalize ht)
        ((fun z : ℂ => (1 - z)⁻¹) (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q)) :=
      funext fun q => radonKernel_eq_planeWaveHom ht q
    have hζ : 1 - ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p ≠ 0 := by
      rw [Ne, ← Complex.normSq_eq_zero, normSq_one_sub_planeWaveVar ht p]; exact hp
    have hd : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹)
        (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p) :=
      ((differentiableAt_const _).sub differentiableAt_id).inv hζ
    have h := smoothCKDirac_monogenicPlaneWave_of_ne_zero ht (f := fun z : ℂ => (1 - z)⁻¹) hd
    rw [hfun]
    exact h

/-- **`P = ∑ₖ p(x, t)ᵏ`** [BDS82, 33.7, p. 287] where `⟨x, t⟩² + x₀² |t|² < 1`, the geometric series
of `1/(1 − ζ)` through `ψ_u`, in coordinates. -/
theorem hasSum_planeWavePoly_pow_radonKernel {t : 𝔼} (ht : t ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : radonInner t p ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2 < 1) :
    HasSum (fun k => 𝔈 (planeWavePoly t p ^ k)) (𝔈 (radonKernel t p)) := by
  set u := unitSphereNormalize ht
  set ζ := ((‖t‖ : ℝ) : ℂ) * planeWaveCoord u p
  have hζ : ‖ζ‖ < 1 := by
    have h := norm_norm_mul_planeWaveCoord_lt ht zero_le_one (p := p)
      (show _ < (1 : ℝ) ^ 2 by rw [one_pow]; exact hp)
    exact h
  set E : ℂ →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ (planeWaveHom u).toLinearMap)
  have h := (hasSum_geometric_of_norm_lt_one hζ).mapL E
  have hk : ∀ k, E (ζ ^ k) = 𝔈 (planeWavePoly t p ^ k) := fun k => by
    simp only [E, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, map_pow, LinearEquiv.coe_coe]
    rw [planeWaveHom_norm_mul_planeWaveCoord]
  simp only [hk] at h
  rw [radonKernel_eq_planeWaveHom ht]
  exact h

/-- **The multiple power series of `P` converges absolutely in `|x₀| |t| + ∑ⱼ |xⱼ tⱼ| < 1`**
[BDS82, 33.7, p. 287, from 33.4]: `∑ₖ p(x, t)ᵏ` expanded multinomially in `x₀, …, xₙ`, with the
Taylor coefficients of `1/(1 − ζ)`, by `CKSmooth/PlaneWavePolyMultiple.lean`. -/
theorem hasSum_planeWaveMonomial_radonKernel {t : 𝔼} (ht : t ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : |p.1| * ‖t‖ + ∑ j, |p.2 j * euclideanSpaceEquiv n t j| < 1) :
    Summable (fun β : Fin (n + 1) → ℕ => ‖𝔈 (planeWaveMonomial p β • planeWaveMultiCoeff ht
        (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0) β)‖) ∧
      HasSum (fun β : Fin (n + 1) → ℕ => 𝔈 (planeWaveMonomial p β • planeWaveMultiCoeff ht
          (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0) β))
        (𝔈 (radonKernel t p)) := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (Metric.ball 0 1) := fun z hz => by
    have hz1 : 1 - z ≠ 0 := fun h => by
      have : z = 1 := by linear_combination -h
      rw [this, Metric.mem_ball, dist_zero_right, norm_one] at hz
      exact lt_irrefl _ hz
    exact (((differentiableAt_const _).sub differentiableAt_id).inv hz1).differentiableWithinAt
  rw [radonKernel_eq_planeWaveHom ht]
  exact hasSum_planeWaveMonomial_smul_planeWaveMultiCoeff ht hf hp

end CliffordAnalysis
