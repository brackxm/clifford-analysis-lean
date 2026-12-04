/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordLaguerreCK
public import ClassicalAnalysis.SpecialFunctions.AxialJacobi

/-!
# The general Clifford–Jacobi polynomials

[BDeSS06d, §3]: with the Clifford–Heaviside functions `P^±` of `Transform/CliffordHeavisideAxial.lean` the factors
of the Clifford–Jacobi weight are the axial functions

`(1 + x)^α := (1 − ir)^α P⁺ + (1 + ir)^α P⁻`,   `(1 − x)^β := (1 + ir)^β P⁺ + (1 − ir)^β P⁻`

(`jacobiOnePlusPow`, `jacobiOneMinusPow`), `r = |x|`, and their product is
`F(x) = (1 − ir)^α (1 + ir)^β P⁺ + (1 + ir)^α (1 − ir)^β P⁻` (`jacobiWeightC`, `jacobiOnePlusPow_mul`), the second term
the complex conjugate of the first, so that `F = Re w + (−Im w/r) x` is `ℝ_{0,m}`-valued (`jacobiWeightReal`,
`jacobiWeightC_eq`); for `α = β + 1` it is `(1 + x)(1 + |x|²)^β` (`jacobiWeightC_succ_self`).

Its derivatives are, off the origin, with the polynomials `J^±_{ℓ,α,β}` of
`ClassicalAnalysis/SpecialFunctions/AxialJacobi.lean`,

`∂^ℓ F = (−1)^ℓ r^{−ℓ}((1 − ir)^{α−ℓ}(1 + ir)^{β−ℓ}(J⁺_ℓ P⁺ + J⁻_ℓ P⁻) + (1 + ir)^{α−ℓ}(1 − ir)^{β−ℓ}(J̄⁻_ℓ P⁺ + J̄⁺_ℓ P⁻))`

(`iterate_diracC_jacobiWeightC`, the Rodrigues formula of [BDeSS06d, p. 191]); the CK extension of `F` on an
`x₀`-normal neighbourhood of `ℝᵐ ∖ {0}` is the series `∑_ℓ x₀^ℓ/ℓ! (−∂)^ℓ F` (`exists_jacobi_axial_ckExtension`), and
`J^±_{ℓ+1}` satisfy the recurrence relation of [BDeSS06d, p. 191] (`jacobiCombC_succ`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Polynomial Complex Filter Topology
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The weight -/

variable (m) in
/-- **`(1 + x)^α := (1 − ir)^α P⁺ + (1 + ir)^α P⁻`** [BDeSS06d, §3]. -/
def jacobiOnePlusPow (α : ℝ) (x : E) : V :=
  axialC m (jacobiAxialWeight 1 α 0 ‖x‖) (jacobiAxialWeight (-1) α 0 ‖x‖) x

variable (m) in
/-- **`(1 − x)^β := (1 + ir)^β P⁺ + (1 − ir)^β P⁻`** [BDeSS06d, §3]. -/
def jacobiOneMinusPow (β : ℝ) (x : E) : V :=
  axialC m (jacobiAxialWeight 1 0 β ‖x‖) (jacobiAxialWeight (-1) 0 β ‖x‖) x

variable (m) in
/-- **The Clifford–Jacobi weight** `F(x) = (1 − ir)^α (1 + ir)^β P⁺ + (1 + ir)^α (1 − ir)^β P⁻` [BDeSS06d, §3]. -/
def jacobiWeightC (α β : ℝ) (x : E) : V :=
  axialC m (jacobiAxialWeight 1 α β ‖x‖) (jacobiAxialWeight (-1) α β ‖x‖) x

/-- **`F(x) = (1 + x)^α (1 − x)^β`** [BDeSS06d, §3], `x ≠ 0`. -/
theorem jacobiOnePlusPow_mul {x : E} (hx : x ≠ 0) (α β : ℝ) :
    cliffordCoordMul (jacobiOnePlusPow m α x) (jacobiOneMinusPow m β x) = jacobiWeightC m α β x := by
  rw [jacobiOnePlusPow, jacobiOneMinusPow, axialC_mul hx, jacobiAxialWeight_mul_zero, jacobiAxialWeight_mul_zero]
  rfl

variable (m) in
/-- **The real form of the weight**: `F(x) = Re w(r) + (−Im w(r)/r) x`, `w(r) = (1 − ir)^α (1 + ir)^β`, an
`ℝ_{0,m}`-valued function. -/
def jacobiWeightReal (α β : ℝ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (jacobiAxialWeight 1 α β (euclideanNorm x)).re • 1 +
    (-(jacobiAxialWeight 1 α β (euclideanNorm x)).im / euclideanNorm x) • ιₘ x

/-- **`F` takes its values in `ℝ_{0,m}`** [BDeSS06d, §3]: the two terms are complex conjugates and
`F(x) = Re w + (−Im w/r) x`. -/
theorem jacobiWeightC_eq (α β : ℝ) (x : E) :
    jacobiWeightC m α β x = cliffordC m (jacobiWeightReal m α β (WithLp.ofLp x)) := by
  have hn : euclideanNorm (WithLp.ofLp x) = ‖x‖ := euclideanNorm_euclideanSpaceEquiv x
  have hc : jacobiAxialWeight (-1) α β ‖x‖ = starRingEnd ℂ (jacobiAxialWeight 1 α β ‖x‖) := by
    rw [conj_jacobiAxialWeight]
  rw [jacobiWeightC, axialC_eq, hc, jacobiWeightReal, hn, map_add, map_smul, map_smul,
    show cliffordC m (ιₘ (WithLp.ofLp x)) = cliffordVecCL m x from rfl, ← Complex.coe_smul, ← Complex.coe_smul,
    add_conj, sub_conj]
  congr 2
  · push_cast; ring
  · rcases eq_or_ne ‖x‖ 0 with h | h
    · simp [h]
    · have hC : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast h
      push_cast
      field_simp
      linear_combination (((jacobiAxialWeight 1 α β ‖x‖).im : ℂ)) * I_sq

/-- **`(1 + x)^{β+1}(1 − x)^β = (1 + x)(1 + |x|²)^β`** [BDeSS06d, §4.1], `x ≠ 0`. -/
theorem jacobiWeightC_succ_self {x : E} (hx : x ≠ 0) (β : ℝ) :
    jacobiWeightC m (β + 1) β x = (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) • (cliffordC m 1 + cliffordVecCL m x) := by
  rw [jacobiWeightC, jacobiAxialWeight_succ_self (by norm_num), jacobiAxialWeight_succ_self (by norm_num),
    ← axialC_one, cliffordVecCL_eq_axialC hx, axialC_add, axialC_smul]
  congr 1 <;> push_cast <;> ring

/-! ## The radial functions of the derivatives -/

theorem hasDerivAt_jacobiAxialU (m : ℕ) {σ : ℝ} (hσ : σ * σ = 1) (α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) (ℓ : ℕ) {r : ℝ}
    (hr : 0 < r) : DifferentiableAt ℝ (jacobiAxialU m σ α β p₀ ℓ) r :=
  (hasDerivAt_rpow_mul_jacobiAxialWeight_mul_eval hσ ℓ _ _ _ hr).differentiableAt

theorem hasDerivAt_jacobiAxialV (m : ℕ) {σ : ℝ} (hσ : σ * σ = 1) (α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) (ℓ : ℕ) {r : ℝ}
    (hr : 0 < r) : DifferentiableAt ℝ (jacobiAxialV m σ α β p₀ ℓ) r :=
  (hasDerivAt_rpow_mul_jacobiAxialWeight_mul_eval hσ ℓ _ _ _ hr).differentiableAt

variable (m) in
/-- The axial function `(U⁺_ℓ + U⁻_ℓ) P⁺ + (V⁺_ℓ + V⁻_ℓ) P⁻` of the two radial pairs, the `ℓ`-th power of `−∂` on `F`. -/
def jacobiAxialFunC (α β : ℝ) (ℓ : ℕ) : E → V :=
  axialFunC m (fun r => jacobiAxialU m 1 α β (1, 0) ℓ r + jacobiAxialU m (-1) α β (0, 1) ℓ r)
    (fun r => jacobiAxialV m 1 α β (1, 0) ℓ r + jacobiAxialV m (-1) α β (0, 1) ℓ r)

theorem jacobiWeightC_eq_jacobiAxialFunC (α β : ℝ) : jacobiWeightC m α β = jacobiAxialFunC m α β 0 := by
  funext x
  simp [jacobiWeightC, jacobiAxialFunC, axialFunC, jacobiAxialU, jacobiAxialV, jacobiAxialPair_zero]

/-- **One step**: `−∂` moves the axial function of the pairs one step, off the origin. -/
theorem neg_diracC_jacobiAxialFunC (α β : ℝ) (ℓ : ℕ) {x : E} (hx : x ≠ 0) :
    -diracC m (jacobiAxialFunC m α β ℓ) x = jacobiAxialFunC m α β (ℓ + 1) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : (1 : ℝ) * 1 = 1 := by norm_num
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  have dU₁ := hasDerivAt_jacobiAxialU m h1 α β (1, 0) ℓ hr
  have dU₂ := hasDerivAt_jacobiAxialU m h2 α β (0, 1) ℓ hr
  have dV₁ := hasDerivAt_jacobiAxialV m h1 α β (1, 0) ℓ hr
  have dV₂ := hasDerivAt_jacobiAxialV m h2 α β (0, 1) ℓ hr
  have dU : DifferentiableAt ℝ (fun r => jacobiAxialU m 1 α β (1, 0) ℓ r + jacobiAxialU m (-1) α β (0, 1) ℓ r)
    ‖x‖ := dU₁.add dU₂
  have dV : DifferentiableAt ℝ (fun r => jacobiAxialV m 1 α β (1, 0) ℓ r + jacobiAxialV m (-1) α β (0, 1) ℓ r)
    ‖x‖ := dV₁.add dV₂
  unfold jacobiAxialFunC
  rw [diracC_axialFunC hx dU dV, axialFunC,
    deriv_fun_add dU₁ dU₂, deriv_fun_add dV₁ dV₂, ← neg_one_smul ℂ, axialC_smul]
  have sU₁ := jacobiAxialU_step m h1 α β (1, 0) ℓ hr
  have sU₂ := jacobiAxialU_step m h2 α β (0, 1) ℓ hr
  have sV₁ := jacobiAxialV_step m h1 α β (1, 0) ℓ hr
  have sV₂ := jacobiAxialV_step m h2 α β (0, 1) ℓ hr
  congr 1
  · linear_combination sU₁ + sU₂
  · linear_combination sV₁ + sV₂

/-- **`(−∂)^ℓ F` off the origin** is the axial function of the pairs. -/
theorem iterate_neg_diracC_jacobiWeightC (α β : ℝ) (ℓ : ℕ) {x : E} (hx : x ≠ 0) :
    (fun f => -diracC m f)^[ℓ] (jacobiWeightC m α β) x = jacobiAxialFunC m α β ℓ x := by
  induction ℓ generalizing x with
  | zero => rw [Function.iterate_zero_apply, jacobiWeightC_eq_jacobiAxialFunC]
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply']
    have hev : (fun f => -diracC m f)^[ℓ] (jacobiWeightC m α β) =ᶠ[𝓝 x] jacobiAxialFunC m α β ℓ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using ih hy
    show -diracC m _ x = _
    rw [diracC_congr hev, neg_diracC_jacobiAxialFunC α β ℓ hx]

/-! ## The general Clifford–Jacobi polynomials in the vector variable -/

variable (m) in
/-- **The combination** `J⁺_{ℓ,α,β}(x) P⁺ + J⁻_{ℓ,α,β}(x) P⁻` of [BDeSS06d, §3]. -/
def jacobiCombC (α β : ℝ) (ℓ : ℕ) (x : E) : V :=
  cliffordCoordMul (clPolyEval m (jacobiCliffordPlus m α β ℓ) x) (heavisidePos m x) +
    cliffordCoordMul (clPolyEval m (jacobiCliffordMinus m α β ℓ) x) (heavisideNeg m x)

variable (m) in
/-- **The conjugate combination** `(J⁻_{ℓ,α,β})^c(x) P⁺ + (J⁺_{ℓ,α,β})^c(x) P⁻` of [BDeSS06d, §3], the complex
conjugate of `J⁺_ℓ P⁺ + J⁻_ℓ P⁻`. -/
def jacobiCombConjC (α β : ℝ) (ℓ : ℕ) (x : E) : V :=
  cliffordCoordMul (clPolyEval m ((jacobiCliffordMinus m α β ℓ).map (starRingEnd ℂ)) x) (heavisidePos m x) +
    cliffordCoordMul (clPolyEval m ((jacobiCliffordPlus m α β ℓ).map (starRingEnd ℂ)) x) (heavisideNeg m x)

theorem I_mul_neg_I_mul (r : ℝ) : I * (-I * (r : ℂ)) = r := by ring_nf; rw [I_sq]; ring

theorem neg_I_mul_I_mul (r : ℝ) : -I * (I * (r : ℂ)) = r := by ring_nf; rw [I_sq]; ring

/-- `J⁺_ℓ P⁺ + J⁻_ℓ P⁻ = A_ℓ(r) P⁺ + B_ℓ(r) P⁻`, `x ≠ 0`. -/
theorem jacobiCombC_eq_axialC (α β : ℝ) (ℓ : ℕ) {x : E} (hx : x ≠ 0) :
    jacobiCombC m α β ℓ x = axialC m ((jacobiAxialPair m 1 α β (1, 0) ℓ).1.eval (‖x‖ : ℂ))
      ((jacobiAxialPair m 1 α β (1, 0) ℓ).2.eval (‖x‖ : ℂ)) x := by
  rw [jacobiCombC, clPolyEval_eq_axialC _ hx, clPolyEval_eq_axialC _ hx, heavisidePos_eq_axialC,
    heavisideNeg_eq_axialC, axialC_mul hx, axialC_mul hx, axialC_add]
  simp only [eval_jacobiCliffordPlus, eval_jacobiCliffordMinus, I_mul_neg_I_mul, neg_I_mul_I_mul, mul_zero,
    mul_one, zero_add, add_zero]

/-- The conjugate combination is the axial value of the pair of the conjugate term: `B̄_ℓ(r) P⁺ + Ā_ℓ(r) P⁻`. -/
theorem jacobiCombConjC_eq_axialC (α β : ℝ) (ℓ : ℕ) {x : E} (hx : x ≠ 0) :
    jacobiCombConjC m α β ℓ x = axialC m ((jacobiAxialPair m (-1) α β (0, 1) ℓ).1.eval (‖x‖ : ℂ))
      ((jacobiAxialPair m (-1) α β (0, 1) ℓ).2.eval (‖x‖ : ℂ)) x := by
  rw [jacobiCombConjC, clPolyEval_eq_axialC _ hx, clPolyEval_eq_axialC _ hx, heavisidePos_eq_axialC,
    heavisideNeg_eq_axialC, axialC_mul hx, axialC_mul hx, axialC_add, jacobiAxialPair_swap]
  simp only [eval_map_conj, eval_jacobiCliffordPlus, eval_jacobiCliffordMinus, mul_zero, mul_one, zero_add, add_zero,
    map_mul, map_neg, conj_I, conj_ofReal, neg_neg]
  congr 2 <;> congr 1 <;> ring_nf <;> rw [I_sq] <;> ring

/-- **The derivatives of the weight** [BDeSS06d, p. 191]: for `x ≠ 0`,
`(−∂)^ℓ F = r^{−ℓ}((1 − ir)^{α−ℓ}(1 + ir)^{β−ℓ}(J⁺_ℓ P⁺ + J⁻_ℓ P⁻) + (1 + ir)^{α−ℓ}(1 − ir)^{β−ℓ}(J̄⁻_ℓ P⁺ + J̄⁺_ℓ P⁻))`. -/
theorem iterate_neg_diracC_jacobiWeightC_eq (α β : ℝ) (ℓ : ℕ) {x : E} (hx : x ≠ 0) :
    (fun f => -diracC m f)^[ℓ] (jacobiWeightC m α β) x =
      ((‖x‖ ^ (-(ℓ : ℝ)) : ℝ) : ℂ) • (jacobiAxialWeight 1 (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombC m α β ℓ x +
        jacobiAxialWeight (-1) (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombConjC m α β ℓ x) := by
  rw [iterate_neg_diracC_jacobiWeightC α β ℓ hx, jacobiAxialFunC, axialFunC, jacobiCombC_eq_axialC α β ℓ hx,
    jacobiCombConjC_eq_axialC α β ℓ hx, axialC_smul, axialC_smul, axialC_add, axialC_smul]
  simp only [jacobiAxialU, jacobiAxialV]
  congr 1 <;> ring

/-- **The Rodrigues formula** [BDeSS06d, p. 191]: for `x ≠ 0`,
`∂^ℓ((1 + x)^α(1 − x)^β) = (−1)^ℓ r^{−ℓ}((1 − ir)^{α−ℓ}(1 + ir)^{β−ℓ}(J⁺_ℓ P⁺ + J⁻_ℓ P⁻)
  + (1 + ir)^{α−ℓ}(1 − ir)^{β−ℓ}(J⁺_ℓ P⁺ + J⁻_ℓ P⁻)^c)`. -/
theorem iterate_diracC_jacobiWeightC (α β : ℝ) (ℓ : ℕ) {x : E} (hx : x ≠ 0) :
    (diracC m)^[ℓ] (jacobiWeightC m α β) x =
      ((-1 : ℂ) ^ ℓ * ((‖x‖ ^ (-(ℓ : ℝ)) : ℝ) : ℂ)) • (jacobiAxialWeight 1 (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombC m α β ℓ x +
        jacobiAxialWeight (-1) (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombConjC m α β ℓ x) := by
  rw [iterate_diracC_eq, Pi.smul_apply, iterate_neg_diracC_jacobiWeightC_eq α β ℓ hx, smul_smul]

/-! ## The recurrence relation -/

/-- **The recurrence relation** [BDeSS06d, p. 191]: for `x ≠ 0`, with `J_ℓ = J⁺_ℓ P⁺ + J⁻_ℓ P⁻`,
`J_{ℓ+1} = i((α − ℓ)(1 + ir) − (β − ℓ)(1 − ir)) x J_ℓ + iℓ(1 + |x|²)(−J⁺_ℓ P⁺ + J⁻_ℓ P⁻) − (1 + |x|²) r ∂J_ℓ`. -/
theorem jacobiCombC_succ (α β : ℝ) (ℓ : ℕ) {x : E} (hx : x ≠ 0) :
    jacobiCombC m α β (ℓ + 1) x =
      (I * ((α - ℓ) * (1 + I * ‖x‖) - (β - ℓ) * (1 - I * ‖x‖))) •
          cliffordCoordMul (cliffordVecCL m x) (jacobiCombC m α β ℓ x) +
        (I * ℓ * (1 + ‖x‖ ^ 2)) • (-cliffordCoordMul (clPolyEval m (jacobiCliffordPlus m α β ℓ) x) (heavisidePos m x) +
          cliffordCoordMul (clPolyEval m (jacobiCliffordMinus m α β ℓ) x) (heavisideNeg m x)) -
        ((1 + ‖x‖ ^ 2) * ‖x‖ : ℂ) • diracC m (jacobiCombC m α β ℓ) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set A := (jacobiAxialPair m 1 α β (1, 0) ℓ).1
  set B := (jacobiAxialPair m 1 α β (1, 0) ℓ).2
  have hev : jacobiCombC m α β ℓ =ᶠ[𝓝 x]
      axialFunC m (fun t : ℝ => A.eval (t : ℂ)) (fun t : ℝ => B.eval (t : ℂ)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using jacobiCombC_eq_axialC α β ℓ hy
  have hJ : -cliffordCoordMul (clPolyEval m (jacobiCliffordPlus m α β ℓ) x) (heavisidePos m x) +
      cliffordCoordMul (clPolyEval m (jacobiCliffordMinus m α β ℓ) x) (heavisideNeg m x) =
        axialC m (-A.eval (‖x‖ : ℂ)) (B.eval (‖x‖ : ℂ)) x := by
    rw [clPolyEval_eq_axialC _ hx, clPolyEval_eq_axialC _ hx, heavisidePos_eq_axialC, heavisideNeg_eq_axialC,
      axialC_mul hx, axialC_mul hx, ← neg_one_smul ℂ, axialC_smul, axialC_add]
    simp only [eval_jacobiCliffordPlus, eval_jacobiCliffordMinus, I_mul_neg_I_mul, neg_I_mul_I_mul, mul_zero,
      mul_one, zero_add, add_zero, A, B]
    congr 1; ring
  rw [hJ, diracC_congr hev, diracC_axialFunC hx (hasDerivAt_eval_ofReal A _).differentiableAt
    (hasDerivAt_eval_ofReal B _).differentiableAt, (hasDerivAt_eval_ofReal A _).deriv,
    (hasDerivAt_eval_ofReal B _).deriv, jacobiCombC_eq_axialC α β ℓ hx, jacobiCombC_eq_axialC α β _ hx,
    cliffordVecCL_eq_axialC hx, axialC_mul hx, axialC_smul, axialC_smul, axialC_smul, axialC_add, axialC_sub,
    jacobiAxialPair_succ]
  have hrC : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [jacobiAxialStep, eval_mul, eval_add, eval_sub, eval_neg, eval_pow, eval_X, eval_C, eval_one]
  congr 1
  · simp only [A, B]
    push_cast
    field_simp
    ring_nf
    simp only [I_pow_reduce]
    ring_nf
  · simp only [A, B]
    push_cast
    field_simp
    ring_nf
    simp only [I_pow_reduce]
    ring_nf

/-! ## The CK extension -/

/-- `F = Re w + (−Im w/r) x` is real-analytic off the origin, in coordinates. -/
theorem analyticAt_jacobiWeightReal (α β : ℝ) {y : EuclideanPoint m} (hy : y ≠ 0) :
    AnalyticAt ℝ (fun x => 𝔈 (jacobiWeightReal m α β x)) y := by
  have hr : 0 < euclideanNorm y := by
    rw [euclideanNorm]; exact Real.sqrt_pos.2 ((euclideanNormSq_nonneg y).lt_of_ne (euclideanNormSq_ne_zero hy).symm)
  have hc : ∀ s e : ℝ, AnalyticAt ℝ (fun t : ℝ => (1 + (s : ℂ) * I * t) ^ (e : ℂ)) (euclideanNorm y) := by
    intro s e
    have hA : AnalyticAt ℂ (fun z : ℂ => (1 + (s : ℂ) * I * z) ^ (e : ℂ)) (euclideanNorm y : ℂ) :=
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const
        (one_add_mul_I_mem_slitPlane s _)
    exact AnalyticAt.comp_of_eq hA.restrictScalars (ofRealCLM.analyticAt _) (by simp)
  have hw : AnalyticAt ℝ (fun t : ℝ => jacobiAxialWeight 1 α β t) (euclideanNorm y) := by
    refine ((hc (-1) α).mul (hc 1 β)).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply, jacobiAxialWeight]
    push_cast
    ring_nf
  have hN := analyticAt_euclideanNorm hy
  have hwN : AnalyticAt ℝ (fun x : EuclideanPoint m => jacobiAxialWeight 1 α β (euclideanNorm x)) y :=
    hw.comp hN
  have hre : AnalyticAt ℝ (fun x : EuclideanPoint m => (jacobiAxialWeight 1 α β (euclideanNorm x)).re) y :=
    reCLM.analyticAt _ |>.comp hwN
  have him : AnalyticAt ℝ (fun x : EuclideanPoint m => (jacobiAxialWeight 1 α β (euclideanNorm x)).im) y :=
    imCLM.analyticAt _ |>.comp hwN
  have hι : AnalyticAt ℝ (fun x : EuclideanPoint m => 𝔈 (ιₘ x)) y :=
    (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ιₘ)).analyticAt y
  simp only [jacobiWeightReal, map_add, map_smul]
  exact (hre.smul analyticAt_const).add ((him.neg.div hN hr.ne').smul hι)

theorem cliffordSmoothOn_jacobiWeightReal (α β : ℝ) :
    CliffordSmoothOn (jacobiWeightReal m α β) {x | x ≠ 0} :=
  fun _ hy => (analyticAt_jacobiWeightReal α β hy).contDiffAt.contDiffWithinAt

/-- **`(−∂)^ℓ F` in `ℝ_{0,m}` and in `ℂ_m`**: for `x ≠ 0` the derivatives of the `ℝ_{0,m}`-valued weight are
`r^{−ℓ}(w⁺_ℓ (J⁺_ℓ P⁺ + J⁻_ℓ P⁻) + w⁻_ℓ (J̄⁻_ℓ P⁺ + J̄⁺_ℓ P⁻))`. -/
theorem iterate_neg_smoothDirac_jacobiWeightReal (α β : ℝ) (ℓ : ℕ) {x : E} (hx : x ≠ 0) :
    cliffordC m ((fun g => -smoothDirac g)^[ℓ] (jacobiWeightReal m α β) (WithLp.ofLp x)) =
      ((‖x‖ ^ (-(ℓ : ℝ)) : ℝ) : ℂ) • (jacobiAxialWeight 1 (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombC m α β ℓ x +
        jacobiAxialWeight (-1) (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombConjC m α β ℓ x) := by
  have hx' : x ∈ (WithLp.ofLp ⁻¹' {z : EuclideanPoint m | z ≠ 0} : Set E) := by simpa using hx
  have h := eqOn_iterate_neg_diracC_cliffordC isOpen_ne (cliffordSmoothOn_jacobiWeightReal α β)
    (cliffordSmoothOn_jacobiWeightReal α β) 0 ℓ hx'
  simp only [zero_smul, add_zero] at h
  rw [← h, show (fun y : E => cliffordC m (jacobiWeightReal m α β (WithLp.ofLp y))) = jacobiWeightC m α β from
    funext fun y => (jacobiWeightC_eq α β y).symm, iterate_neg_diracC_jacobiWeightC_eq α β ℓ hx]

/-- **The CK extension of the weight and its series** [BDeSS06d, §3, p. 191], `m ≥ 1`: on an `x₀`-normal
neighbourhood of `ℝᵐ ∖ {0}` there is a monogenic `F*` extending `F = (1 + x)^α(1 − x)^β`, and near each `(0, x)`,
`x ≠ 0`, `F*(x₀, x) = ∑_ℓ x₀^ℓ/ℓ! r^{−ℓ}((1 − ir)^{α−ℓ}(1 + ir)^{β−ℓ}(J⁺_ℓ P⁺ + J⁻_ℓ P⁻)
  + (1 + ir)^{α−ℓ}(1 − ir)^{β−ℓ}(J̄⁻_ℓ P⁺ + J̄⁺_ℓ P⁻))`, in `ℂ_m`. -/
theorem exists_jacobi_axial_ckExtension (hm : m ≠ 0) (α β : ℝ) :
    ∃ U, IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x : EuclideanPoint m, x ≠ 0 → F (0, x) = jacobiWeightReal m α β x) ∧
        ∀ x : E, x ≠ 0 → ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) • (((‖x‖ ^ (-(ℓ : ℝ)) : ℝ) : ℂ) •
              (jacobiAxialWeight 1 (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombC m α β ℓ x +
                jacobiAxialWeight (-1) (α - ℓ) (β - ℓ) ‖x‖ • jacobiCombConjC m α β ℓ x)))
            (cliffordC m (F (t, WithLp.ofLp x))) := by
  obtain ⟨U, hU₀, h₀, F, hF, hFf⟩ := exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hm
    (f := jacobiWeightReal m α β) (Ω := {x | x ≠ 0})
    fun y hy => hasMultiPowerSeriesAt_of_analyticAt (analyticAt_jacobiWeightReal α β hy)
  obtain ⟨U', hUU, hU⟩ := exists_isX0NormalNhd_subset isOpen_ne hU₀ h₀
  refine ⟨U', hU, F, fun p hp => hF p (hUU hp), hFf, fun x hx => ?_⟩
  have hx' : WithLp.ofLp x ≠ 0 := by simpa using hx
  obtain ⟨r, hr, h⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU.1
    (fun p hp => hF p (hUU hp)) isOpen_ne hFf hx' (hU.2.1 _ hx')
  refine ⟨r, hr, fun t ht => ?_⟩
  have h' := (h t ht).mapL (cliffordCoordsC m)
  simp only [map_smul, cliffordCoordsC_coords] at h'
  convert h' using 1
  funext ℓ
  rw [← iterate_neg_smoothDirac_jacobiWeightReal α β ℓ hx]

/-- **`(1 + x)^{c−1}(1 − x)^c = (1 + |x|²)^{c−1}(1 − x)`** [BDeSS06d, (7)] (preprint, p. 18), `x ≠ 0`: the factor
`(1 − x)^{ℓ−β}(1 + x)^{ℓ−β−1}` of the second Rodrigues formula is `(1 + |x|²)^{ℓ−β}(1 + x)^{−1}`. -/
theorem jacobiWeightC_pred_self {x : E} (hx : x ≠ 0) (c : ℝ) :
    jacobiWeightC m (c - 1) c x = (((1 + ‖x‖ ^ 2) ^ (c - 1) : ℝ) : ℂ) • (cliffordC m 1 - cliffordVecCL m x) := by
  obtain ⟨β, rfl⟩ : ∃ β, c = β + 1 := ⟨c - 1, by ring⟩
  rw [add_sub_cancel_right, jacobiWeightC, jacobiAxialWeight_swap 1 β (β + 1),
    jacobiAxialWeight_swap (-1) β (β + 1), neg_neg, jacobiAxialWeight_succ_self (by norm_num),
    jacobiAxialWeight_succ_self (by norm_num), ← axialC_one, cliffordVecCL_eq_axialC hx, axialC_sub,
    axialC_smul]
  congr 1 <;> push_cast <;> ring

end CliffordAnalysis
