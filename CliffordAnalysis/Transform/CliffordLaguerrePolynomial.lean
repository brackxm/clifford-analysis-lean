/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHeavisideAxial
public import ClassicalAnalysis.SpecialFunctions.AxialLaguerre

/-!
# The Clifford–Laguerre polynomials

[BDeSS04, §3]: the derivatives of `F(x) = e^{−|x|}|x|^α P⁺` and `G(x) = e^{−|x|}|x|^α P⁻`, real-analytic
on `ℝᵐ ∖ {0}`, are

`(−1)ᵏ ∂ᵏ F = e^{−r} r^{α−2k}(L^{+,+}_{k,m,α}(x) P⁺ + L^{+,−}_{k,m,α}(x) P⁻)`,

with the **Clifford–Laguerre polynomials** `L^{±,±}_{k,m,α}`, complex polynomials in the vector
variable `x` (`laguerreCliffordPP`, …, of `ClassicalAnalysis/SpecialFunctions/AxialLaguerre.lean`,
evaluated at `x` by `clPolyEval`): the **Rodrigues formula** (3) (`laguerreCombC_eq_rodrigues`).  They
satisfy the **recurrence relation**
`L_{k+1} = |x| x L_k − (α − 2k) x L_k + x² ∂L_k`, `L_k = L^{+,+}_k P⁺ + L^{+,−}_k P⁻`
(`laguerreCombC_succ`), which is what the monogenicity of the CK extension
`∑ₖ x₀ᵏ/k! (−∂)ᵏ F` asks.

## Main results

* `laguerreCombC_eq_axialC` — `L_k(x) = A_k(r) P⁺ + B_k(r) P⁻` with the radial pairs;
* `iterate_diracC_laguerreSeedC` — `∂ᵏ(e^{−r} r^α P⁺) = (−1)ᵏ e^{−r} r^{α−2k}(A_k P⁺ + B_k P⁻)` off the
  origin, and the same for `P⁻`;
* `laguerreCombC_eq_rodrigues` — (3); `laguerreCombC_succ` — the recurrence relation.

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

variable (m) in
/-- **The combination** `L^{+,+}_{k,m,α}(x) P⁺ + L^{+,−}_{k,m,α}(x) P⁻` of [BDeSS04, §3]. -/
def laguerreCombC (α : ℝ) (k : ℕ) (x : E) : V :=
  cliffordCoordMul (clPolyEval m (laguerreCliffordPP m α k) x) (heavisidePos m x) +
    cliffordCoordMul (clPolyEval m (laguerreCliffordPM m α k) x) (heavisideNeg m x)

variable (m) in
/-- **The combination** `L^{−,+}_{k,m,α}(x) P⁺ + L^{−,−}_{k,m,α}(x) P⁻` of [BDeSS04, §3]. -/
def laguerreCombNegC (α : ℝ) (k : ℕ) (x : E) : V :=
  cliffordCoordMul (clPolyEval m (laguerreCliffordMP m α k) x) (heavisidePos m x) +
    cliffordCoordMul (clPolyEval m (laguerreCliffordMM m α k) x) (heavisideNeg m x)

/-- `L_k(x) = A_k(r) P⁺ + B_k(r) P⁻`, `x ≠ 0`. -/
theorem laguerreCombC_eq_axialC (α : ℝ) (k : ℕ) {x : E} (hx : x ≠ 0) :
    laguerreCombC m α k x = axialC m ((laguerreAxialPair m α (1, 0) k).1.eval (‖x‖ : ℂ))
      ((laguerreAxialPair m α (1, 0) k).2.eval (‖x‖ : ℂ)) x := by
  rw [laguerreCombC, clPolyEval_eq_axialC _ hx, clPolyEval_eq_axialC _ hx, heavisidePos_eq_axialC,
    heavisideNeg_eq_axialC, axialC_mul hx, axialC_mul hx, axialC_add]
  have e1 : I * (-I * (‖x‖ : ℂ)) = ‖x‖ := by ring_nf; rw [I_sq]; ring
  have e2 : -I * (I * (‖x‖ : ℂ)) = ‖x‖ := by ring_nf; rw [I_sq]; ring
  simp only [eval_laguerreCliffordPP, eval_laguerreCliffordPM, e1, e2, mul_zero, mul_one, zero_add,
    add_zero]

/-- `L⁻_k(x) = A⁻_k(r) P⁺ + B⁻_k(r) P⁻`, `x ≠ 0`, for the pairs of `P⁻`. -/
theorem laguerreCombNegC_eq_axialC (α : ℝ) (k : ℕ) {x : E} (hx : x ≠ 0) :
    laguerreCombNegC m α k x = axialC m ((laguerreAxialPair m α (0, 1) k).1.eval (‖x‖ : ℂ))
      ((laguerreAxialPair m α (0, 1) k).2.eval (‖x‖ : ℂ)) x := by
  rw [laguerreCombNegC, clPolyEval_eq_axialC _ hx, clPolyEval_eq_axialC _ hx, heavisidePos_eq_axialC,
    heavisideNeg_eq_axialC, axialC_mul hx, axialC_mul hx, axialC_add]
  have e1 : I * (-I * (‖x‖ : ℂ)) = ‖x‖ := by ring_nf; rw [I_sq]; ring
  have e2 : -I * (I * (‖x‖ : ℂ)) = ‖x‖ := by ring_nf; rw [I_sq]; ring
  simp only [eval_laguerreCliffordMP, eval_laguerreCliffordMM, e1, e2, mul_zero, mul_one, zero_add,
    add_zero]

variable (m) in
/-- **The seed** `e^{−|x|} |x|^α (u₀ P⁺ + v₀ P⁻)` of an initial pair `(u₀, v₀)`: `F` for `(1, 0)`,
`G` for `(0, 1)`. -/
def laguerreSeedC (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) : E → V :=
  axialFunC m (laguerreAxialU m α p₀ 0) (laguerreAxialV m α p₀ 0)

theorem laguerreSeedC_pos (α : ℝ) (x : E) :
    laguerreSeedC m α (1, 0) x = ((Real.exp (-‖x‖) * ‖x‖ ^ α : ℝ) : ℂ) • heavisidePos m x := by
  simp [laguerreSeedC, axialFunC, laguerreAxialU, laguerreAxialV, laguerreAxialPair_zero, axialC]

theorem laguerreSeedC_neg (α : ℝ) (x : E) :
    laguerreSeedC m α (0, 1) x = ((Real.exp (-‖x‖) * ‖x‖ ^ α : ℝ) : ℂ) • heavisideNeg m x := by
  simp [laguerreSeedC, axialFunC, laguerreAxialU, laguerreAxialV, laguerreAxialPair_zero, axialC]

theorem differentiableAt_laguerreAxialU (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (laguerreAxialU m α p₀ k) r :=
  (hasDerivAt_expRpowPoly _ _ hr).differentiableAt

theorem differentiableAt_laguerreAxialV (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (laguerreAxialV m α p₀ k) r :=
  (hasDerivAt_expRpowPoly _ _ hr).differentiableAt

/-- The negated Dirac operator moves the axial function of the pairs one step:
`−∂(U_k P⁺ + V_k P⁻) = U_{k+1} P⁺ + V_{k+1} P⁻` off the origin. -/
theorem neg_diracC_axialFunC_laguerre (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) {x : E} (hx : x ≠ 0) :
    -diracC m (axialFunC m (laguerreAxialU m α p₀ k) (laguerreAxialV m α p₀ k)) x =
      axialFunC m (laguerreAxialU m α p₀ (k + 1)) (laguerreAxialV m α p₀ (k + 1)) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [diracC_axialFunC hx (differentiableAt_laguerreAxialU α p₀ k hr)
    (differentiableAt_laguerreAxialV α p₀ k hr), axialFunC, ← laguerreAxialU_step m α p₀ k hr,
    ← laguerreAxialV_step m α p₀ k hr, ← neg_one_smul ℂ, axialC_smul]
  congr 1 <;> ring

/-- **The derivatives of the seed**: off the origin
`(−∂)ᵏ(e^{−r} r^α (u₀P⁺ + v₀P⁻)) = e^{−r} r^{α−2k}(A_k P⁺ + B_k P⁻)`. -/
theorem iterate_neg_diracC_laguerreSeedC (α : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ) {x : E} (hx : x ≠ 0) :
    (fun f => -diracC m f)^[k] (laguerreSeedC m α p₀) x =
      axialFunC m (laguerreAxialU m α p₀ k) (laguerreAxialV m α p₀ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hev : (fun f => -diracC m f)^[k] (laguerreSeedC m α p₀) =ᶠ[𝓝 x]
        axialFunC m (laguerreAxialU m α p₀ k) (laguerreAxialV m α p₀ k) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using ih hy
    show -diracC m _ x = _
    rw [diracC_congr hev, neg_diracC_axialFunC_laguerre α p₀ k hx]

/-- `∂ᵏ = (−1)ᵏ(−∂)ᵏ`. -/
theorem iterate_diracC_eq (f : E → V) (k : ℕ) :
    (diracC m)^[k] f = (-1 : ℂ) ^ k • (fun g => -diracC m g)^[k] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    have h : diracC m ((-1 : ℂ) ^ k • (fun g => -diracC m g)^[k] f) x =
        (-1 : ℂ) ^ k • diracC m ((fun g => -diracC m g)^[k] f) x := by
      rcases neg_one_pow_eq_or ℂ k with h | h
      · rw [h, one_smul, one_smul]
      · rw [h, neg_one_smul, neg_one_smul, ← diracC_neg]
    simp only [Pi.smul_apply, h, Pi.neg_apply, smul_neg, neg_neg, pow_succ, mul_neg, mul_one, neg_smul]

/-- **The Rodrigues formula** (3) of [BDeSS04, §3]: for `x ≠ 0`,
`L^{+,+}_{k,m,α}(x) P⁺ + L^{+,−}_{k,m,α}(x) P⁻ = (−1)ᵏ e^{|x|} |x|^{2k−α} ∂ᵏ(e^{−|x|} |x|^α P⁺)`. -/
theorem laguerreCombC_eq_rodrigues (α : ℝ) (k : ℕ) {x : E} (hx : x ≠ 0) :
    laguerreCombC m α k x = ((-1 : ℂ) ^ k * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α) : ℝ) : ℂ)) •
      (diracC m)^[k] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ α : ℝ) : ℂ) • heavisidePos m y) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hseed : (fun y : E => ((Real.exp (-‖y‖) * ‖y‖ ^ α : ℝ) : ℂ) • heavisidePos m y) =
      laguerreSeedC m α (1, 0) := funext fun y => (laguerreSeedC_pos α y).symm
  rw [hseed, iterate_diracC_eq, Pi.smul_apply, iterate_neg_diracC_laguerreSeedC α _ k hx, axialFunC,
    smul_smul, axialC_smul, laguerreCombC_eq_axialC α k hx, laguerreAxialU, laguerreAxialV]
  have e : ((-1 : ℂ) ^ k * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α) : ℝ) : ℂ)) * (-1 : ℂ) ^ k *
      ((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) = 1 := by
    have h2 : Real.exp ‖x‖ * ‖x‖ ^ (2 * (k : ℝ) - α) * (Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k)) = 1 := by
      rw [show Real.exp ‖x‖ * ‖x‖ ^ (2 * (k : ℝ) - α) * (Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k)) =
        (Real.exp ‖x‖ * Real.exp (-‖x‖)) * (‖x‖ ^ (2 * (k : ℝ) - α) * ‖x‖ ^ (α - 2 * k)) by ring,
        ← Real.exp_add, ← Real.rpow_add hr]
      simp
    rw [show ((-1 : ℂ) ^ k * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α) : ℝ) : ℂ)) * (-1 : ℂ) ^ k *
      ((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) = ((-1 : ℂ) * (-1)) ^ k *
        (((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α)) * (Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k)) : ℝ) : ℂ) by
      simp only [Complex.ofReal_mul, mul_pow]; ring, h2]
    norm_num
  rw [← mul_assoc, ← mul_assoc, e, one_mul, one_mul]

/-- **The Rodrigues formula of `G`** [BDeSS04, §3]: for `x ≠ 0`,
`L^{−,+}_{k,m,α}(x) P⁺ + L^{−,−}_{k,m,α}(x) P⁻ = (−1)ᵏ e^{|x|} |x|^{2k−α} ∂ᵏ(e^{−|x|} |x|^α P⁻)`. -/
theorem laguerreCombNegC_eq_rodrigues (α : ℝ) (k : ℕ) {x : E} (hx : x ≠ 0) :
    laguerreCombNegC m α k x = ((-1 : ℂ) ^ k * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α) : ℝ) : ℂ)) •
      (diracC m)^[k] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ α : ℝ) : ℂ) • heavisideNeg m y) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hseed : (fun y : E => ((Real.exp (-‖y‖) * ‖y‖ ^ α : ℝ) : ℂ) • heavisideNeg m y) =
      laguerreSeedC m α (0, 1) := funext fun y => (laguerreSeedC_neg α y).symm
  rw [hseed, iterate_diracC_eq, Pi.smul_apply, iterate_neg_diracC_laguerreSeedC α _ k hx, axialFunC,
    smul_smul, axialC_smul, laguerreCombNegC_eq_axialC α k hx, laguerreAxialU, laguerreAxialV]
  have e : ((-1 : ℂ) ^ k * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α) : ℝ) : ℂ)) * (-1 : ℂ) ^ k *
      ((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) = 1 := by
    have h2 : Real.exp ‖x‖ * ‖x‖ ^ (2 * (k : ℝ) - α) * (Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k)) = 1 := by
      rw [show Real.exp ‖x‖ * ‖x‖ ^ (2 * (k : ℝ) - α) * (Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k)) =
        (Real.exp ‖x‖ * Real.exp (-‖x‖)) * (‖x‖ ^ (2 * (k : ℝ) - α) * ‖x‖ ^ (α - 2 * k)) by ring,
        ← Real.exp_add, ← Real.rpow_add hr]
      simp
    rw [show ((-1 : ℂ) ^ k * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α) : ℝ) : ℂ)) * (-1 : ℂ) ^ k *
      ((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) = ((-1 : ℂ) * (-1)) ^ k *
        (((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α)) * (Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k)) : ℝ) : ℂ) by
      simp only [Complex.ofReal_mul, mul_pow]; ring, h2]
    norm_num
  rw [← mul_assoc, ← mul_assoc, e, one_mul, one_mul]

/-- **The recurrence relation** of [BDeSS04, §3]: for `x ≠ 0`, with `L_k = L^{+,+}_k P⁺ + L^{+,−}_k P⁻`,
`L_{k+1} = |x| x L_k − (α − 2k) x L_k + x² ∂L_k`. -/
theorem laguerreCombC_succ (α : ℝ) (k : ℕ) {x : E} (hx : x ≠ 0) :
    laguerreCombC m α (k + 1) x =
      (‖x‖ : ℂ) • cliffordCoordMul (cliffordVecCL m x) (laguerreCombC m α k x) -
        ((α - 2 * k : ℝ) : ℂ) • cliffordCoordMul (cliffordVecCL m x) (laguerreCombC m α k x) +
        cliffordCoordMul (cliffordCoordMul (cliffordVecCL m x) (cliffordVecCL m x)) (diracC m (laguerreCombC m α k) x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set A := (laguerreAxialPair m α (1, 0) k).1
  set B := (laguerreAxialPair m α (1, 0) k).2
  have hev : laguerreCombC m α k =ᶠ[𝓝 x]
      axialFunC m (fun t : ℝ => A.eval (t : ℂ)) (fun t : ℝ => B.eval (t : ℂ)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using laguerreCombC_eq_axialC α k hy
  rw [diracC_congr hev, diracC_axialFunC hx (hasDerivAt_eval_ofReal A _).differentiableAt
    (hasDerivAt_eval_ofReal B _).differentiableAt, (hasDerivAt_eval_ofReal A _).deriv,
    (hasDerivAt_eval_ofReal B _).deriv, laguerreCombC_eq_axialC α k hx, laguerreCombC_eq_axialC α _ hx,
    cliffordVecCL_eq_axialC hx, axialC_mul hx, axialC_mul hx, axialC_mul hx, axialC_smul, axialC_smul,
    axialC_sub, axialC_add, laguerreAxialPair_succ]
  have hrC : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [laguerreAxialStep, eval_mul, eval_add, eval_sub, eval_neg, eval_pow, eval_X, eval_C]
  congr 1
  · simp only [A, B]
    field_simp
    ring_nf
    simp only [I_pow_reduce]
    ring_nf
  · simp only [A, B]
    field_simp
    ring_nf
    simp only [I_pow_reduce]
    ring_nf

end CliffordAnalysis
