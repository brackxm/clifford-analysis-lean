/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.QuadraticReflection
public import Mathlib.Analysis.Quaternion

/-!
# Rotations of `ℝ⁴` and `ℝ³` by unit quaternions

[DSS92, 0.5.4, Theorems 5.4.3–5.4.4, pp. 41–42]: identifying `ℝ⁴` with `ℍ` (mathlib's inner
product `⟨a, b⟩ = Re(a b̄)`), the rotations of `ℝ⁴` are exactly the maps `x ↦ q x r` with
`|q| = |r| = 1` (`det_eq_one_iff_exists_quaternionRotation`); `(q, r)` is determined up to a
common sign (`mul_mul_eq_self_iff`). A rotation fixing `1`, that is a rotation of the pure
quaternions `ℝ³` extended to `ℍ`, is `x ↦ q x q̄` [DSS92, 0.4.2.2, p. 18]
(`exists_mul_mul_star_eq_of_det`).
Every rotation of `ℝ³`, identified with the pure quaternions `v₁ i + v₂ j + v₃ k`
(`pureQuaternion`, linear), is `v ↦ q v q̄`
[DSS92, 0.4.2.2, p. 18] (`exists_pureQuaternion_eq_mul_mul_star`), through its extension
`x ↦ Re x + T(Im x)` to `ℍ` (`quaternionSplit`, `quaternionExtend`, `det_quaternionExtend`).
For `q = cos φ + u sin φ`, `u` a pure unit quaternion, `x ↦ q x q̄` is the rotation about `u` through
`2φ` in Euler's form [DSS92, 0.4.2.2, p. 18] (`mul_mul_star_eq_euler`).
Every unit quaternion is a commutator `a b a⁻¹ b⁻¹` [DSS92, 0.5.4, Lemmas 5.4.1–5.4.2, pp. 41–42]
(`exists_pure_mul_pure`, `exists_eq_commutator_of_norm_eq_one`), through a product of two reflections
fixing `1`.

## The argument

* Converse (Theorem 5.4.3): in the basis `1, i, j, k`, left and right multiplication by `q` have
  determinant `|q|⁴` (`det_mulLeft_quaternion`, `det_mulRight_quaternion`), computed from their
  `4 × 4` matrices. The source argues through `q = a b a⁻¹ b⁻¹` instead.
* Forward (Theorem 5.4.4 (ii)): as for `Spin(n) → SO(n)`
  (`CliffordAnalysis/Spherical/Spin/SpinSurjective.lean`), the Cartan–Dieudonné theorem writes a
  rotation as an even product of reflections in nonzero vectors (`det_prod_reflections`,
  `Algebra/QuadraticReflection.lean`). In `ℍ`, `v x̄ v = 2⟨v, x⟩ v − |v|² x` (`quaternion_mul_star_mul`), so the reflection in
  `v^⊥` is `x ↦ −v x̄ v/|v|²` (`reflection_quaternion`) and two of them compose to
  `x ↦ (v w̄) x (w̄ v)/(|v||w|)²` (`reflection_reflection_quaternion`). The source instead reduces
  to `ℝ³` by `x ↦ \overline{T(1)} T(x)` and uses [DSS92, 0.4.2].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Quaternion

namespace ClassicalAnalysis

/-- The pure quaternion `v₁ i + v₂ j + v₃ k`, linear in `v`. -/
def pureQuaternion : (Fin 3 → ℝ) →ₗ[ℝ] Quaternion ℝ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

theorem pureQuaternion_apply (v : Fin 3 → ℝ) : pureQuaternion v = ⟨0, v 0, v 1, v 2⟩ := rfl

@[simp] theorem re_pureQuaternion (v : Fin 3 → ℝ) : (pureQuaternion v).re = 0 := rfl
@[simp] theorem imI_pureQuaternion (v : Fin 3 → ℝ) : (pureQuaternion v).imI = v 0 := rfl
@[simp] theorem imJ_pureQuaternion (v : Fin 3 → ℝ) : (pureQuaternion v).imJ = v 1 := rfl
@[simp] theorem imK_pureQuaternion (v : Fin 3 → ℝ) : (pureQuaternion v).imK = v 2 := rfl

theorem star_pureQuaternion (v : Fin 3 → ℝ) : star (pureQuaternion v) = -pureQuaternion v := by
  ext <;> simp

theorem pureQuaternion_add (v w : Fin 3 → ℝ) :
    pureQuaternion (v + w) = pureQuaternion v + pureQuaternion w :=
  map_add _ v w

theorem pureQuaternion_smul (c : ℝ) (v : Fin 3 → ℝ) :
    pureQuaternion (c • v) = c • pureQuaternion v :=
  map_smul _ c v

theorem pureQuaternion_neg (v : Fin 3 → ℝ) : pureQuaternion (-v) = -pureQuaternion v :=
  map_neg _ v


/-- `v x̄ v = 2⟨v, x⟩ v − |v|² x` in `ℍ`. -/
theorem quaternion_mul_star_mul (v x : ℍ) :
    v * star x * v = (2 * inner ℝ v x) • v - ‖v‖ ^ 2 • x := by
  rw [sq, ← normSq_eq_norm_mul_self, inner_def]
  ext <;> simp [normSq_def'] <;> ring

/-- The reflection of `ℍ` in `v^⊥` is `x ↦ −v x̄ v/|v|²`. -/
theorem reflection_quaternion {v : ℍ} (hv : v ≠ 0) (x : ℍ) :
    Submodule.reflection (ℝ ∙ v)ᗮ x = -(‖v‖ ^ 2)⁻¹ • (v * star x * v) := by
  have hv' : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  refine (reflection_orthogonal_singleton_apply v x).trans ?_
  rw [quaternion_mul_star_mul, smul_sub, smul_smul, smul_smul]
  match_scalars <;> field_simp

/-- The matrix of left multiplication by `q` in the basis `1, i, j, k`. -/
theorem toMatrix_mulLeft_quaternion (q : ℍ) :
    LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) (LinearMap.mulLeft ℝ q) =
      !![q.re, -q.imI, -q.imJ, -q.imK; q.imI, q.re, -q.imK, q.imJ;
        q.imJ, q.imK, q.re, -q.imI; q.imK, -q.imJ, q.imI, q.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, QuaternionAlgebra.basisOneIJK]

/-- The determinant of left multiplication by `q` on `ℍ` is `|q|⁴`. -/
theorem det_mulLeft_quaternion (q : ℍ) :
    LinearMap.det (LinearMap.mulLeft ℝ q) = ‖q‖ ^ 4 := by
  rw [← LinearMap.det_toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)),
    toMatrix_mulLeft_quaternion,
    show ‖q‖ ^ 4 = normSq q ^ 2 by rw [normSq_eq_norm_mul_self]; ring, normSq_def']
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- The matrix of right multiplication by `r` in the basis `1, i, j, k`. -/
theorem toMatrix_mulRight_quaternion (r : ℍ) :
    LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) (LinearMap.mulRight ℝ r) =
      !![r.re, -r.imI, -r.imJ, -r.imK; r.imI, r.re, r.imK, -r.imJ;
        r.imJ, -r.imK, r.re, r.imI; r.imK, r.imJ, -r.imI, r.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, QuaternionAlgebra.basisOneIJK]

/-- The determinant of right multiplication by `r` on `ℍ` is `|r|⁴`. -/
theorem det_mulRight_quaternion (r : ℍ) :
    LinearMap.det (LinearMap.mulRight ℝ r) = ‖r‖ ^ 4 := by
  rw [← LinearMap.det_toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)),
    toMatrix_mulRight_quaternion,
    show ‖r‖ ^ 4 = normSq r ^ 2 by rw [normSq_eq_norm_mul_self]; ring, normSq_def']
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- **`x ↦ q x r` is a rotation** for unit quaternions `q, r`: its determinant is `|q|⁴|r|⁴`. -/
theorem det_mulLeft_comp_mulRight_quaternion (q r : ℍ) :
    LinearMap.det (LinearMap.mulLeft ℝ q ∘ₗ LinearMap.mulRight ℝ r) = ‖q‖ ^ 4 * ‖r‖ ^ 4 := by
  rw [LinearMap.det_comp, det_mulLeft_quaternion, det_mulRight_quaternion]

/-- Two reflections: `ρ_v ρ_w x = q x r` with `q = v w̄/(|v||w|)`, `r = w̄ v/(|v||w|)`. -/
theorem reflection_reflection_quaternion {v w : ℍ} (hv : v ≠ 0) (hw : w ≠ 0) (x : ℍ) :
    Submodule.reflection (ℝ ∙ v)ᗮ (Submodule.reflection (ℝ ∙ w)ᗮ x) =
      ((‖v‖ * ‖w‖)⁻¹ • (v * star w)) * x * ((‖v‖ * ‖w‖)⁻¹ • (star w * v)) := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [reflection_quaternion hv, reflection_quaternion hw, Quaternion.star_smul, star_mul, star_mul, star_star]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  congr 1
  field_simp

/-- `v/|v| · w̄/|w|` is a unit quaternion. -/
theorem norm_smul_mul_star {v w : ℍ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ‖(‖v‖ * ‖w‖)⁻¹ • (v * star w)‖ = 1 ∧ ‖(‖v‖ * ‖w‖)⁻¹ • (star w * v)‖ = 1 := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [norm_smul, norm_mul, norm_star, norm_inv, Real.norm_eq_abs, abs_norm]
  constructor <;> field_simp

/-- Products of an even number of reflections of `ℍ` are `x ↦ q x r` with unit `q, r`. -/
theorem exists_mul_mul_reflections (k : ℕ) (l : List ℍ) (hl : l.length = 2 * k)
    (h0 : ∀ v ∈ l, v ≠ 0) :
    ∃ q r : ℍ, ‖q‖ = 1 ∧ ‖r‖ = 1 ∧
      ∀ x, (l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod x = q * x * r := by
  induction k generalizing l with
  | zero =>
    rw [mul_zero, List.length_eq_zero_iff] at hl
    subst hl
    exact ⟨1, 1, norm_one, norm_one, fun x => by simp⟩
  | succ k ih =>
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, l = a :: b :: rest := by
      rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hl
      · simp at hl; omega
      · exact ⟨a, b, rest, rfl⟩
    have ha := h0 a (by simp)
    have hb := h0 b (by simp)
    obtain ⟨q, r, hq, hr, hqr⟩ := ih rest (by simp at hl; omega) fun v hv => h0 v (by simp [hv])
    obtain ⟨hq', hr'⟩ := norm_smul_mul_star ha hb
    refine ⟨_ * q, r * _, by rw [norm_mul, hq', hq, one_mul], by rw [norm_mul, hr', hr, one_mul],
      fun x => ?_⟩
    simp only [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [reflection_reflection_quaternion ha hb, hqr]
    simp only [mul_assoc]

/-- **Every rotation of `ℍ ≅ ℝ⁴` is `x ↦ q x r`** with unit quaternions `q, r`
[DSS92, 0.5.4, Theorem 5.4.4, p. 42]. -/
theorem exists_mul_mul_eq_of_det (T : ℍ ≃ₗᵢ[ℝ] ℍ)
    (hT : LinearMap.det (T.toLinearEquiv : ℍ →ₗ[ℝ] ℍ) = 1) :
    ∃ q r : ℍ, ‖q‖ = 1 ∧ ‖r‖ = 1 ∧ ∀ x, T x = q * x * r := by
  classical
  obtain ⟨l, -, hl⟩ := T.reflections_generate_dim
  rw [prod_reflections_filter] at hl
  set l' := l.filter fun v => v ≠ 0 with hl'def
  have h0 : ∀ v ∈ l', v ≠ 0 := fun v hv => by simpa [hl'def] using (List.mem_filter.1 hv).2
  have hdet := det_prod_reflections l' h0
  rw [← hl, hT] at hdet
  obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1 hdet.symm
  obtain ⟨q, r, hq, hr, hqr⟩ := exists_mul_mul_reflections k l' (by omega) h0
  exact ⟨q, r, hq, hr, fun x => by rw [hl, hqr]⟩

/-- For a unit quaternion, `q q̄ = 1`. -/
theorem mul_star_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [self_mul_star, normSq_eq_norm_mul_self, hq, mul_one, coe_one]

/-- For a unit quaternion, `q̄ q = 1`. -/
theorem star_mul_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [star_mul_self, normSq_eq_norm_mul_self, hq, mul_one, coe_one]

/-- **The rotation `x ↦ q x r`** of `ℍ`, for unit quaternions `q, r`; its inverse is
`x ↦ q̄ x r̄`. -/
def quaternionRotation {q r : ℍ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := q * x * r
  invFun x := star q * x * star r
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
  left_inv x := by
    simp only [mul_assoc]
    rw [mul_star_of_norm_eq_one hr, mul_one, ← mul_assoc, star_mul_of_norm_eq_one hq, one_mul]
  right_inv x := by
    simp only [mul_assoc]
    rw [star_mul_of_norm_eq_one hr, mul_one, ← mul_assoc, mul_star_of_norm_eq_one hq, one_mul]
  norm_map' x := by
    change ‖q * x * r‖ = ‖x‖
    rw [norm_mul, norm_mul, hq, hr, one_mul, mul_one]

@[simp]
theorem quaternionRotation_apply {q r : ℍ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (x : ℍ) :
    quaternionRotation hq hr x = q * x * r := rfl

/-- `x ↦ q x r` has determinant `1`. -/
theorem det_quaternionRotation {q r : ℍ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    LinearMap.det ((quaternionRotation hq hr).toLinearEquiv : ℍ →ₗ[ℝ] ℍ) = 1 := by
  have h : ((quaternionRotation hq hr).toLinearEquiv : ℍ →ₗ[ℝ] ℍ) =
      LinearMap.mulLeft ℝ q ∘ₗ LinearMap.mulRight ℝ r :=
    LinearMap.ext fun x => mul_assoc q x r
  rw [h, det_mulLeft_comp_mulRight_quaternion, hq, hr]
  norm_num

/-- **`SO(4)` from pairs of unit quaternions** [DSS92, 0.5.4, Theorems 5.4.3–5.4.4,
pp. 41–42]: the rotations of `ℍ ≅ ℝ⁴` are exactly the maps `x ↦ q x r`, `|q| = |r| = 1`. -/
theorem det_eq_one_iff_exists_quaternionRotation (T : ℍ ≃ₗᵢ[ℝ] ℍ) :
    LinearMap.det (T.toLinearEquiv : ℍ →ₗ[ℝ] ℍ) = 1 ↔
      ∃ (q r : ℍ) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1), T = quaternionRotation hq hr := by
  refine ⟨fun hT => ?_, ?_⟩
  · obtain ⟨q, r, hq, hr, h⟩ := exists_mul_mul_eq_of_det T hT
    exact ⟨q, r, hq, hr, LinearIsometryEquiv.ext h⟩
  · rintro ⟨q, r, hq, hr, rfl⟩
    exact det_quaternionRotation hq hr

/-- **The kernel is `±(1, 1)`**: `x ↦ q x r` is the identity, `|q| = 1`, only for
`q = r = ±1`. -/
theorem mul_mul_eq_self_iff {q r : ℍ} (hq : ‖q‖ = 1) :
    (∀ x, q * x * r = x) ↔ (q = 1 ∧ r = 1) ∨ (q = -1 ∧ r = -1) := by
  constructor
  · intro h
    have hqr : q * r = 1 := by simpa using h 1
    have hr : r = star q := by
      rw [← one_mul r, ← star_mul_of_norm_eq_one hq, mul_assoc, hqr, mul_one]
    have hcomm : ∀ x, q * x = x * q := fun x => by
      have := congrArg (· * q) (h x)
      simp only [mul_assoc, hr, star_mul_of_norm_eq_one hq, mul_one] at this
      exact this
    have hi := hcomm ⟨0, 1, 0, 0⟩
    have hj := hcomm ⟨0, 0, 1, 0⟩
    rw [Quaternion.ext_iff] at hi hj
    simp at hi hj
    obtain ⟨hi1, hi2⟩ := hi
    obtain ⟨hj1, hj2⟩ := hj
    have hre : q = (q.re : ℍ) := by
      ext <;> simp <;> linarith
    have hn : q.re ^ 2 = 1 := by
      have := normSq_eq_norm_mul_self q
      rw [hq, hre, normSq_coe] at this
      simpa [sq] using this
    rcases sq_eq_one_iff.1 hn with h1 | h1
    · left
      have hq1 : q = 1 := by rw [hre, h1, coe_one]
      exact ⟨hq1, by rw [hr, hq1, star_one]⟩
    · right
      have hq1 : q = -1 := by rw [hre, h1, coe_neg, coe_one]
      exact ⟨hq1, by rw [hr, hq1, star_neg, star_one]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp

/-- **`SO(3)` from unit quaternions** [DSS92, 0.4.2.1]: a rotation of `ℍ` fixing `1` (that is,
a rotation of the pure quaternions `ℝ³`) is `x ↦ q x q̄` with `|q| = 1`. -/
theorem exists_mul_mul_star_eq_of_det (T : ℍ ≃ₗᵢ[ℝ] ℍ)
    (hT : LinearMap.det (T.toLinearEquiv : ℍ →ₗ[ℝ] ℍ) = 1) (h1 : T 1 = 1) :
    ∃ q : ℍ, ‖q‖ = 1 ∧ ∀ x, T x = q * x * star q := by
  obtain ⟨q, r, hq, -, h⟩ := exists_mul_mul_eq_of_det T hT
  have hqr : q * r = 1 := by simpa [h] using h1
  have hr : r = star q := by
    rw [← one_mul r, ← star_mul_of_norm_eq_one hq, mul_assoc, hqr, mul_one]
  exact ⟨q, hq, fun x => by rw [h, hr]⟩

/-- **Euler's formula in quaternions** [DSS92, 0.4.2.2, p. 18]: for a pure unit quaternion `u`
and `q = cos φ + u sin φ`, `x ↦ q x q̄` is the rotation of the pure quaternions `ℝ³` about `u` through
`2φ`: `q x q̄ = x cos 2φ + ⟨x, u⟩(1 − cos 2φ) u + (u × x) sin 2φ`, with `u × x = Im(u x)`. -/
theorem mul_mul_star_eq_euler {u x : ℍ} (hu : u.re = 0) (hu1 : ‖u‖ = 1) (hx : x.re = 0) (φ : ℝ) :
    ((Real.cos φ : ℍ) + Real.sin φ • u) * x * star ((Real.cos φ : ℍ) + Real.sin φ • u) =
      Real.cos (2 * φ) • x + ((1 - Real.cos (2 * φ)) * inner ℝ x u) • u +
        Real.sin (2 * φ) • (u * x).im := by
  have hn : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    have h := normSq_eq_norm_mul_self u
    rw [hu1, mul_one, normSq_def'] at h
    rw [hu] at h
    linarith
  have hsc := Real.sin_sq_add_cos_sq φ
  rw [Real.cos_two_mul', Real.sin_two_mul, inner_def]
  ext
  · simp [hu, hx]
    ring
  · simp [hu, hx]
    linear_combination (-(Real.sin φ) ^ 2 * x.imI) * hn +
      (u.imI * x.imI + u.imJ * x.imJ + u.imK * x.imK) * u.imI * hsc
  · simp [hu, hx]
    linear_combination (-(Real.sin φ) ^ 2 * x.imJ) * hn +
      (u.imI * x.imI + u.imJ * x.imJ + u.imK * x.imK) * u.imJ * hsc
  · simp [hu, hx]
    linear_combination (-(Real.sin φ) ^ 2 * x.imK) * hn +
      (u.imI * x.imI + u.imJ * x.imJ + u.imK * x.imK) * u.imK * hsc

/-- A nonzero pure quaternion orthogonal to the imaginary part of `u`. -/
theorem exists_pure_orthogonal (u : ℍ) :
    ∃ v : ℍ, v ≠ 0 ∧ v.re = 0 ∧ inner ℝ v u = v.imI * u.imI + v.imJ * u.imJ + v.imK * u.imK ∧
      v.imI * u.imI + v.imJ * u.imJ + v.imK * u.imK = 0 := by
  by_cases h : u.imI = 0 ∧ u.imJ = 0
  · refine ⟨⟨0, 1, 0, 0⟩, fun h0 => by simpa using congrArg QuaternionAlgebra.imI h0, rfl, ?_, ?_⟩
    · rw [inner_def]; simp
    · simp [h.1]
  · refine ⟨⟨0, -u.imJ, u.imI, 0⟩, fun h0 => h ⟨?_, ?_⟩, rfl, ?_, by ring⟩
    · simpa using congrArg QuaternionAlgebra.imJ h0
    · simpa using congrArg QuaternionAlgebra.imI h0
    · rw [inner_def]; simp

/-- **[DSS92, 0.5.4, Lemma 5.4.1, p. 41]**: for every `q ∈ ℍ` there is a nonzero pure `b` with `q b`
pure: any `b ⊥ Im q`. -/
theorem exists_pure_mul_pure (q : ℍ) : ∃ b : ℍ, b ≠ 0 ∧ b.re = 0 ∧ (q * b).re = 0 := by
  obtain ⟨b, hb0, hbre, -, hb⟩ := exists_pure_orthogonal q
  refine ⟨b, hb0, hbre, ?_⟩
  rw [Quaternion.re_mul, hbre]
  linear_combination (-1 : ℝ) * hb

/-- `⟨v, 1⟩ = Re v`. -/
theorem inner_one_quaternion (v : ℍ) : inner ℝ v (1 : ℍ) = v.re := by
  rw [inner_def]; simp

/-- **[DSS92, 0.5.4, Lemma 5.4.2, p. 42]: every unit quaternion is a commutator**,
`q = a b a⁻¹ b⁻¹` with `a, b ≠ 0`: take `b` with `q b` pure (Lemma 5.4.1) and a rotation of the pure
quaternions sending `b` to `q b`, a product of two reflections, which is `x ↦ a x ā`
(`exists_mul_mul_star_eq_of_det`). -/
theorem exists_eq_commutator_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) :
    ∃ a b : ℍ, a ≠ 0 ∧ b ≠ 0 ∧ q = a * b * a⁻¹ * b⁻¹ := by
  obtain ⟨b, hb0, hbre, hqbre⟩ := exists_pure_mul_pure q
  set c := q * b with hcdef
  have hbc : ‖c‖ = ‖b‖ := by rw [hcdef, norm_mul, hq, one_mul]
  by_cases heq : b = c
  · refine ⟨1, b, one_ne_zero, hb0, ?_⟩
    have : q * b = 1 * b := by rw [one_mul]; exact heq.symm
    rw [mul_right_cancel₀ hb0 this]
    simp [hb0]
  obtain ⟨v, hv0, hvre, hvc, hvc0⟩ := exists_pure_orthogonal c
  have hbc0 : b - c ≠ 0 := sub_ne_zero.mpr heq
  set T : ℍ ≃ₗᵢ[ℝ] ℍ := Submodule.reflection (ℝ ∙ v)ᗮ * Submodule.reflection (ℝ ∙ (b - c))ᗮ with hT
  -- the reflection in `(b − c)^⊥` swaps `b` and `c`
  have hb_to_c : Submodule.reflection (ℝ ∙ (b - c))ᗮ b = c := by
    rw [reflection_orthogonal_singleton_apply]
    have hn : ‖b - c‖ ^ 2 = 2 * (‖b‖ ^ 2 - inner ℝ b c) := by
      rw [@norm_sub_sq_real, hbc]; ring
    have hi : inner ℝ (b - c) b = ‖b‖ ^ 2 - inner ℝ b c := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
    have hpos : ‖b - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hbc0)
    rw [hi, show 2 * (‖b‖ ^ 2 - inner ℝ b c) / ‖b - c‖ ^ 2 = 1 by
      rw [div_eq_one_iff_eq hpos, hn], one_smul, sub_sub_cancel]
  have hTb : T b = c := by
    rw [hT, LinearIsometryEquiv.coe_mul, Function.comp_apply, hb_to_c,
      reflection_orthogonal_singleton_apply, hvc, hvc0, mul_zero, zero_div, zero_smul, sub_zero]
  have hr1 : Submodule.reflection (ℝ ∙ (b - c))ᗮ 1 = 1 := by
    rw [reflection_orthogonal_singleton_apply, inner_one_quaternion,
      show (b - c).re = 0 by rw [QuaternionAlgebra.re_sub, hbre, hqbre, sub_zero], mul_zero, zero_div,
      zero_smul, sub_zero]
  have hT1 : T 1 = 1 := by
    rw [hT, LinearIsometryEquiv.coe_mul, Function.comp_apply, hr1,
      reflection_orthogonal_singleton_apply, inner_one_quaternion, hvre, mul_zero, zero_div,
      zero_smul, sub_zero]
  have hdet : LinearMap.det (T.toLinearEquiv : ℍ →ₗ[ℝ] ℍ) = 1 := by
    have h := det_prod_reflections [v, b - c] (by simp [hv0, hbc0])
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil] at h
    rw [hT, h]
    norm_num
  obtain ⟨a, ha, hTa⟩ := exists_mul_mul_star_eq_of_det T hdet hT1
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, norm_zero] at ha; exact zero_ne_one ha
  have hainv : star a = a⁻¹ := by
    rw [eq_comm, inv_eq_of_mul_eq_one_right (mul_star_of_norm_eq_one ha)]
  refine ⟨a, b, ha0, hb0, ?_⟩
  have h1 : a * b * a⁻¹ = q * b := by rw [← hainv, ← hTa, hTb]
  rw [h1, mul_assoc, mul_inv_cancel₀ hb0, mul_one]

/-! ### Rotations of `ℝ³` -/

/-- **`ℍ = ℝ ⊕ ℝ³`**: `x ↦ (Re x, (x_i, x_j, x_k))`. -/
def quaternionSplit : ℍ ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x.re, WithLp.toLp 2 ![x.imI, x.imJ, x.imK])
  invFun p := ⟨p.1, p.2 0, p.2 1, p.2 2⟩
  map_add' x y := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp
  left_inv x := by ext <;> simp
  right_inv p := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp

@[simp]
theorem quaternionSplit_apply (x : ℍ) :
    quaternionSplit x = (x.re, WithLp.toLp 2 ![x.imI, x.imJ, x.imK]) :=
  rfl

@[simp]
theorem quaternionSplit_symm_apply (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    quaternionSplit.symm p = ⟨p.1, p.2 0, p.2 1, p.2 2⟩ :=
  rfl

@[simp]
theorem toLp_ofLp_three (w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, w.ofLp 2] = w := by
  ext i
  fin_cases i <;> rfl

theorem sq_norm_quaternion_eq (x : ℍ) : ‖x‖ ^ 2 = x.re ^ 2 + ‖(quaternionSplit x).2‖ ^ 2 := by
  rw [sq, ← normSq_eq_norm_mul_self, normSq_def', EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [add_assoc]

/-- The extension `x ↦ Re x + T(Im x)` of a linear isometry of `ℝ³` to `ℍ`. -/
def quaternionExtend (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ℍ ≃ₗᵢ[ℝ] ℍ where
  toLinearEquiv := (quaternionSplit.trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr T.toLinearEquiv)).trans quaternionSplit.symm
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_quaternion_eq,
      sq_norm_quaternion_eq]
    simp

theorem quaternionExtend_pureQuaternion
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    quaternionExtend T (pureQuaternion v.ofLp) = pureQuaternion (T v).ofLp := by
  have hv : WithLp.toLp 2 ![(pureQuaternion v.ofLp).imI, (pureQuaternion v.ofLp).imJ,
      (pureQuaternion v.ofLp).imK] = v := by
    ext i
    fin_cases i <;> simp [pureQuaternion]
  simp only [quaternionExtend, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
    quaternionSplit_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, hv,
    quaternionSplit_symm_apply]
  ext <;> simp [pureQuaternion]

theorem quaternionExtend_one (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    quaternionExtend T 1 = 1 := by
  have h : quaternionSplit 1 = (1, 0) := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp
  have h' : quaternionSplit.symm (1, 0) = 1 := by rw [← h, LinearEquiv.symm_apply_apply]
  simp [quaternionExtend, h, h']

theorem det_quaternionExtend (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((quaternionExtend T).toLinearEquiv : ℍ →ₗ[ℝ] ℍ) =
      LinearMap.det (T.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
  have h : ((quaternionExtend T).toLinearEquiv : ℍ →ₗ[ℝ] ℍ) =
      (quaternionSplit.symm : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℍ) ∘ₗ
        LinearMap.prodMap LinearMap.id (T.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) ∘ₗ
          (quaternionSplit.symm.symm : ℍ →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) := by
    ext x <;> simp [quaternionExtend]
  rw [h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- **The rotations of `ℝ³` by unit quaternions** [DSS92, 0.4.2.2, p. 18]: every rotation `T` of
`ℝ³`, identified with the pure quaternions, is `v ↦ q v q̄` with `|q| = 1`; through its extension
`x ↦ Re x + T(Im x)`, a rotation of `ℍ` fixing `1`. -/
theorem exists_pureQuaternion_eq_mul_mul_star
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : LinearMap.det (T.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1) :
    ∃ q : ℍ, ‖q‖ = 1 ∧
      ∀ v, pureQuaternion (T v).ofLp = q * pureQuaternion v.ofLp * star q := by
  obtain ⟨q, hq, h⟩ := exists_mul_mul_star_eq_of_det (quaternionExtend T)
    (by rw [det_quaternionExtend, hT]) (quaternionExtend_one T)
  exact ⟨q, hq, fun v => by rw [← quaternionExtend_pureQuaternion, h]⟩

/-- The four real coordinates of `ℍ`. -/
def quaternionTuple : ℍ ≃L[ℝ] (Fin 4 → ℝ) :=
  (QuaternionAlgebra.linearEquivTuple (R := ℝ) (-1) 0 (-1)).toContinuousLinearEquiv

end ClassicalAnalysis
