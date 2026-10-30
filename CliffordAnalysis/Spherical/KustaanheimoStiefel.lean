/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.QuaternionRotation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The Kustaanheimo–Stiefel transformation

[DSS92, 0.4.4, pp. 33–35]: identifying `ℝ⁴` with `ℍ ≅ Cl⁺_{0,3}` and `ℝ³` with the pure
quaternions, `T(q) = q k q̄` (`ksMap`) is a quadratic map `ℝ⁴ → ℝ³` (`ksMap_re`) with
`|T(q)| = |q|²` (`norm_ksMap`), onto (`exists_ksMap_eq`), whose fibres are the circles
`q (cos t + k sin t)` (`ksMap_eq_ksMap_iff`): on the unit sphere it is the Hopf fibration
`S³ → S²` with fibre `S¹ ≅ Spin(2)` (`exists_ksMap_eq_of_norm_eq_one`).

`T(p) = T(q)`, `q ≠ 0`, gives `|p| = |q|` and `u = q⁻¹ p` a unit quaternion with `u k ū = k`, so
`u` commutes with `k` and lies in `span{1, k}`. For the surjectivity, `T(r − x k) = 2(r + x₃) x`
for `x` pure of norm `r` (`ksMap_sub_mul_k`), and `T(√r i) = −r k` covers `x = −r k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Quaternion

namespace CliffordAnalysis

/-- The unit quaternion `k`. -/
def quatK : ℍ := ⟨0, 0, 0, 1⟩

/-- **The Kustaanheimo–Stiefel map** `T(q) = q k q̄`. -/
def ksMap (q : ℍ) : ℍ := q * quatK * star q

theorem ksMap_re (q : ℍ) : (ksMap q).re = 0 := by
  simp [ksMap, quatK]
  ring

theorem norm_quatK : ‖quatK‖ = 1 := by
  have h : ‖quatK‖ * ‖quatK‖ = 1 := by
    rw [← normSq_eq_norm_mul_self]
    simp [normSq_def', quatK]
  nlinarith [norm_nonneg quatK]

/-- **`|T(q)| = |q|²`.** -/
theorem norm_ksMap (q : ℍ) : ‖ksMap q‖ = ‖q‖ ^ 2 := by
  rw [ksMap, norm_mul, norm_mul, norm_star, norm_quatK, mul_one, sq]

/-- `T(r − x k) = 2(r + x₃) x` for `x` pure of norm `r`. -/
theorem ksMap_sub_mul_k {x : ℍ} (hx : x.re = 0) {r : ℝ}
    (hr : r ^ 2 = x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) :
    ksMap ((r : ℍ) - x * quatK) = (2 * (r + x.imK)) • x := by
  ext <;> simp [ksMap, quatK, hx] <;> first | ring1 | linear_combination hr

theorem ksMap_smul (c : ℝ) (q : ℍ) : ksMap (c • q) = c ^ 2 • ksMap q := by
  rw [ksMap, ksMap, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, sq]

theorem sq_norm_quaternion_of_re_eq_zero {x : ℍ} (hx : x.re = 0) :
    ‖x‖ ^ 2 = x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
  rw [sq, ← normSq_eq_norm_mul_self, normSq_def', hx]
  ring

/-- **`T` is onto `ℝ³`**: every pure quaternion is `q k q̄`. -/
theorem exists_ksMap_eq {x : ℍ} (hx : x.re = 0) : ∃ q, ksMap q = x := by
  set r := ‖x‖ with hrdef
  have hr := sq_norm_quaternion_of_re_eq_zero hx
  rw [← hrdef] at hr
  have hr0 : 0 ≤ r := norm_nonneg x
  by_cases h : r + x.imK = 0
  · have hK : x.imK = -r := by linarith
    have hIJ : x.imI = 0 ∧ x.imJ = 0 := by
      constructor <;> nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ]
    refine ⟨Real.sqrt r • (⟨0, 1, 0, 0⟩ : ℍ), ?_⟩
    rw [ksMap_smul, Real.sq_sqrt hr0]
    ext <;> simp [ksMap, quatK, hx, hIJ.1, hIJ.2, hK]
  · have hpos : 0 < r + x.imK := by
      have hsq : x.imK ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ]
      have := (abs_le_of_sq_le_sq' hsq hr0).1
      exact lt_of_le_of_ne (by linarith) (Ne.symm h)
    refine ⟨(Real.sqrt (2 * (r + x.imK)))⁻¹ • ((r : ℍ) - x * quatK), ?_⟩
    rw [ksMap_smul, ksMap_sub_mul_k hx hr, smul_smul, inv_pow, Real.sq_sqrt (by positivity),
      inv_mul_cancel₀ (by positivity), one_smul]

/-- The circle `cos t + k sin t`, the stabilizer `Spin(2)` of `k`. -/
def quatCircle (t : ℝ) : ℍ := ⟨Real.cos t, 0, 0, Real.sin t⟩

theorem quatCircle_mul_k_mul_star (t : ℝ) : quatCircle t * quatK * star (quatCircle t) = quatK := by
  ext <;> simp [quatCircle, quatK] <;> nlinarith [Real.sin_sq_add_cos_sq t]

/-- **The fibres of `T` are circles** [DSS92, 0.4.4, p. 34]: for `q ≠ 0`, `T(p) = T(q)` exactly when
`p = q (cos t + k sin t)`. -/
theorem ksMap_eq_ksMap_iff {p q : ℍ} (hq : q ≠ 0) :
    ksMap p = ksMap q ↔ ∃ t : ℝ, p = q * quatCircle t := by
  constructor
  · intro h
    set u := q⁻¹ * p with hu
    have hp : p = q * u := by rw [hu, mul_inv_cancel_left₀ hq]
    have hnorm : ‖p‖ = ‖q‖ := by
      have := congrArg norm h
      rw [norm_ksMap, norm_ksMap] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_mul, norm_inv, hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
    have hk : u * quatK * star u = quatK := by
      have h' : q * (u * quatK * star u) * star q = q * quatK * star q := by
        have h2 := h
        rw [hp, ksMap, ksMap, star_mul] at h2
        simpa only [mul_assoc] using h2
      have := mul_right_cancel₀ (star_ne_zero.mpr hq) h'
      exact mul_left_cancel₀ hq (by simpa only [mul_assoc] using this)
    have hcomm : u * quatK = quatK * u := by
      have := congrArg (· * u) hk
      simp only [mul_assoc, star_mul_of_norm_eq_one hu1, mul_one] at this
      exact this
    have hIJ : u.imI = 0 ∧ u.imJ = 0 := by
      have h1 := congrArg (fun a : ℍ => a.imI) hcomm
      have h2 := congrArg (fun a : ℍ => a.imJ) hcomm
      simp [quatK] at h1 h2
      constructor <;> linarith
    have hre : u.re ^ 2 + u.imK ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu1
      simp only [one_pow] at this
      rw [sq, ← normSq_eq_norm_mul_self, normSq_def', hIJ.1, hIJ.2] at this
      linarith
    set z : ℂ := ⟨u.re, u.imK⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [z, hre]
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz
      exact zero_ne_one hz
    refine ⟨Complex.arg z, ?_⟩
    rw [hp]
    congr 1
    ext
    · simp [quatCircle, Complex.cos_arg hz0, hz, z]
    · simp [quatCircle, hIJ.1]
    · simp [quatCircle, hIJ.2]
    · simp [quatCircle, Complex.sin_arg, hz, z]
  · rintro ⟨t, rfl⟩
    rw [ksMap, ksMap, star_mul]
    rw [show q * quatCircle t * quatK * (star (quatCircle t) * star q) =
      q * (quatCircle t * quatK * star (quatCircle t)) * star q by simp only [mul_assoc],
      quatCircle_mul_k_mul_star]

/-- **The Hopf fibration** `S³ → S²` [DSS92, 0.4.4, p. 34]: every unit pure quaternion is `q k q̄`
with `|q| = 1`. -/
theorem exists_ksMap_eq_of_norm_eq_one {x : ℍ} (hx : x.re = 0) (h1 : ‖x‖ = 1) :
    ∃ q, ‖q‖ = 1 ∧ ksMap q = x := by
  obtain ⟨q, hq⟩ := exists_ksMap_eq hx
  refine ⟨q, ?_, hq⟩
  have := norm_ksMap q
  rw [hq, h1] at this
  nlinarith [norm_nonneg q]

end CliffordAnalysis
