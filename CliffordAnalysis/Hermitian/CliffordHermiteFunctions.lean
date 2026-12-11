/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.CliffordHermite
public import CliffordAnalysis.Hermitian.UnitaryAction
public import ClassicalAnalysis.DiracWeyl.HermitianCliffordHermiteAnnihilation

/-!
# The Hermitean Clifford–Hermite functions

[BDeSDeSS07, §5]: the Hermitean Clifford–Hermite functions `Ψ_ℓ^{(i)}(z) = e^{−|z|²/2} H_ℓ^{(i)}(√2 z)`
of the four types, built on the smooth `ℂ_{2n}`-valued functions of `smoothDiracWeylC (n + n)`:

* `sqrtTwoDil`, `hermiteFunMap` — `g ↦ g(√2 ·)` (`smoothSubstOp 1 (√2 I)`) and
  `Ψ[h] = e^{−|ξ|²/2} h(√2 ξ)`; `(∂ⱼ − ξⱼ)Ψ = √2 Ψ(∂ⱼ − ξⱼ)` and `(∂ⱼ + ξⱼ)Ψ = √2 Ψ∂ⱼ`
  (`gaussShift_D_mul_hermiteFunMap`, `gaussShiftInv_D_mul_hermiteFunMap`), so that
  `(−½z + ∂_z†)Ψ = √2Ψ(−½z + ∂_z†)`, … and `(½z + ∂_z†)Ψ = √2Ψ∂_z†`, …;
* `hCliffordHermiteFunOdd₁`, …, `hCliffordHermiteFunEven₂` — `Ψ_{2p+1}^{(1)}`, `Ψ_{2p+1}^{(2)}`,
  `Ψ_{2p+2}^{(3)}`, `Ψ_{2p+2}^{(4)}`;
* `hCliffordHermiteFun_rodrigues` — `∂_z†Δᵖ e^{−|z|²} = 2^{p+½} e^{−|z|²/2} Ψ_{2p+1}^{(1)}`, …;
* `hCliffordHermiteFun_creation`, `hCliffordHermiteFun_annihilation` — the creation and
  annihilation relations, the latter with `β` acting on the left of the even and on the right of the
  odd functions (`smoothRightBeta`, right multiplication by `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`);
* `hCliffordHermiteFun_matrix_creation`, `hCliffordHermiteFun_matrix_annihilation`,
  `hCliffordHermiteFun_matrix_eigen` — the matrix forms (`opMatApply`) and the two eigenvalue
  relations.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "𝔖" => smoothDiracWeylC m

/-! ## The dilation `g ↦ g(√2 ·)` -/

variable (m) in
/-- The matrix `√2 I`. -/
def sqrtTwoMat : Fin m → Fin m → ℝ := fun i k => if i = k then √2 else 0

private theorem matPt_sqrtTwoMat (ξ : E) : matPt (sqrtTwoMat m) ξ = (√2 : ℝ) • ξ := by
  ext i
  simp [matPt_apply, sqrtTwoMat]

variable (m) in
/-- **The dilation** `g ↦ g(√2 ·)`. -/
def sqrtTwoDil : Module.End ℂ (cliffordSmoothFun m) := smoothSubstOp 1 (sqrtTwoMat m)

private theorem sqrtTwoDil_apply (g : cliffordSmoothFun m) (ξ : E) :
    sqrtTwoDil m g ξ = g ((√2 : ℝ) • ξ) := by
  rw [sqrtTwoDil, smoothSubstOp_apply, matPt_sqrtTwoMat, map_one, one_apply_eq_self]

private theorem D_mul_sqrtTwoDil (k : Fin m) :
    (𝔖).D k * sqrtTwoDil m = (√2 : ℂ) • (sqrtTwoDil m * (𝔖).D k) :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    rw [mul_apply_eq_comp, sqrtTwoDil, D_smoothSubstOp_apply]
    simp [sqrtTwoMat, mul_apply_eq_comp, matPt_sqrtTwoMat]

private theorem sqrtTwoDil_mul_X (k : Fin m) :
    sqrtTwoDil m * (𝔖).X k = (√2 : ℂ) • ((𝔖).X k * sqrtTwoDil m) :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, cliffordSmoothFun.smul_apply,
      sqrtTwoDil_apply, smoothDiracWeylC_X_apply, smul_smul]
    congr 1
    simp [PiLp.smul_apply]

private theorem G_mul_sqrtTwoDil (k : Fin m) : (𝔖).G k * sqrtTwoDil m = sqrtTwoDil m * (𝔖).G k :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, sqrtTwoDil_apply, smoothDiracWeylC_G_apply]

private theorem sqrtTwoDil_smoothOneC : sqrtTwoDil m (smoothOneC m) = smoothOneC m :=
  cliffordSmoothFun.ext fun ξ => by rw [sqrtTwoDil_apply]; rfl

/-- `(e^{−|·|²/2} g)(√2 ξ) = e^{−|ξ|²/2} e^{−|ξ|²/2} g(√2 ξ)`. -/
private theorem sqrtTwoDil_mul_gaussianMulC :
    sqrtTwoDil m * gaussianMulC m = gaussianMulC m * gaussianMulC m * sqrtTwoDil m :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, sqrtTwoDil_apply, gaussianMulC_apply, smul_smul]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt zero_le_two, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring

/-! ## The map `h ↦ e^{−|ξ|²/2} h(√2 ξ)` -/

variable (m) in
/-- **`Ψ[h](ξ) = e^{−|ξ|²/2} h(√2 ξ)`**. -/
def hermiteFunMap : Module.End ℂ (cliffordSmoothFun m) := gaussianMulC m * sqrtTwoDil m

theorem hermiteFunMap_apply (g : cliffordSmoothFun m) (ξ : E) :
    hermiteFunMap m g ξ = ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • g ((√2 : ℝ) • ξ) := by
  rw [hermiteFunMap, mul_apply_eq_comp, gaussianMulC_apply, sqrtTwoDil_apply]

private theorem sqrt_two_mul_sqrt_two : (√2 : ℂ) * (√2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R m) {G d : R} {c : ℂ} (j : Fin m)

private theorem gaussShiftInv_D_mul_of (hDG : S.D j * G = G * S.gaussShift.D j)
    (hXG : S.X j * G = G * S.X j) (hDd : S.D j * d = c • (d * S.D j)) :
    S.gaussShiftInv.D j * (G * d) = c • (G * d * S.D j) := by
  rw [gaussShiftInv_D, ← mul_assoc, add_mul, hDG, hXG, ← mul_add, gaussShift_D, sub_add_cancel,
    mul_assoc, hDd, mul_smul_comm, mul_assoc]

private theorem gaussShift_D_mul_of (hDG : S.D j * G = G * S.gaussShift.D j)
    (hXG : S.X j * G = G * S.X j) (hDd : S.D j * d = c • (d * S.D j))
    (hXd : d * S.X j = c • (S.X j * d)) (hc : c * c = 2) :
    S.gaussShift.D j * (G * d) = c • (G * d * S.gaussShift.D j) := by
  have e : S.gaussShift.D j * (G * d) = G * (S.D j * d - (2 : ℂ) • (S.X j * d)) := by
    rw [← mul_assoc, gaussShift_D, sub_mul, hDG, hXG, ← mul_sub, gaussShift_D, mul_assoc, two_smul]
    noncomm_ring
  rw [e, hDd, ← hc, ← smul_smul, ← hXd, ← smul_sub, ← mul_sub, mul_smul_comm, gaussShift_D,
    mul_assoc]

end Ring

/-- **`(∂ⱼ + ξⱼ)Ψ = √2 Ψ∂ⱼ`**. -/
theorem gaussShiftInv_D_mul_hermiteFunMap (j : Fin m) :
    (𝔖).gaussShiftInv.D j * hermiteFunMap m = (√2 : ℂ) • (hermiteFunMap m * (𝔖).D j) :=
  gaussShiftInv_D_mul_of _ j (smoothDiracWeylC_D_mul_gaussianMulC j)
    (smoothDiracWeylC_X_mul_radialMul _ _ j) (D_mul_sqrtTwoDil j)

/-- **`(∂ⱼ − ξⱼ)Ψ = √2 Ψ(∂ⱼ − ξⱼ)`**. -/
theorem gaussShift_D_mul_hermiteFunMap (j : Fin m) :
    (𝔖).gaussShift.D j * hermiteFunMap m =
      (√2 : ℂ) • (hermiteFunMap m * (𝔖).gaussShift.D j) :=
  gaussShift_D_mul_of _ j (smoothDiracWeylC_D_mul_gaussianMulC j)
    (smoothDiracWeylC_X_mul_radialMul _ _ j) (D_mul_sqrtTwoDil j) (sqrtTwoDil_mul_X j)
    sqrt_two_mul_sqrt_two

private theorem G_mul_hermiteFunMap (j : Fin m) :
    (𝔖).G j * hermiteFunMap m = hermiteFunMap m * (𝔖).G j := by
  rw [hermiteFunMap, ← mul_assoc, smoothDiracWeylC_G_mul_gaussianMulC, mul_assoc,
    G_mul_sqrtTwoDil, mul_assoc]

/-! ## The Hermitean operators and `Ψ` -/

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "Ψ" => hermiteFunMap (n + n)

/-- **`(−½z† + ∂_z)Ψ = √2 Ψ(−½z† + ∂_z)`**. -/
private theorem gaussShift_hDirac_mul_hermiteFunMap :
    (𝒮).gaussShift.hDirac * Ψ = (√2 : ℂ) • (Ψ * (𝒮).gaussShift.hDirac) :=
  hDirac_mul_of_smul gaussShift_D_mul_hermiteFunMap G_mul_hermiteFunMap

/-- **`(−½z + ∂_z†)Ψ = √2 Ψ(−½z + ∂_z†)`**. -/
private theorem gaussShift_hDiracDagger_mul_hermiteFunMap :
    (𝒮).gaussShift.hDiracDagger * Ψ = (√2 : ℂ) • (Ψ * (𝒮).gaussShift.hDiracDagger) :=
  hDiracDagger_mul_of_smul gaussShift_D_mul_hermiteFunMap G_mul_hermiteFunMap

/-- **`(½z† + ∂_z)Ψ = √2 Ψ∂_z`**. -/
private theorem hDirac_add_mul_hermiteFunMap :
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) * Ψ = (√2 : ℂ) • (Ψ * (𝒮).hDirac) := by
  rw [← gaussShiftInv_hDirac]
  exact hDirac_mul_of_smul gaussShiftInv_D_mul_hermiteFunMap G_mul_hermiteFunMap

/-- **`(½z + ∂_z†)Ψ = √2 Ψ∂_z†`**. -/
private theorem hDiracDagger_add_mul_hermiteFunMap :
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) * Ψ = (√2 : ℂ) • (Ψ * (𝒮).hDiracDagger) := by
  rw [← gaussShiftInv_hDiracDagger]
  exact hDiracDagger_mul_of_smul gaussShiftInv_D_mul_hermiteFunMap G_mul_hermiteFunMap

private theorem spinEuler_commute_hermiteFunMap : Commute (𝒮).spinEuler Ψ :=
  (𝒮).spinEuler_commute G_mul_hermiteFunMap

/-! ## Right multiplication by `β` -/

variable (n) in
/-- Right multiplication by `𝔣ⱼ = ½(eⱼ − i e_{n+j})`. -/
def smoothRightWitt (j : Fin n) : Module.End ℂ (cliffordSmoothFun (n + n)) :=
  (1 / 2 : ℂ) • smoothRightMulC (n + n) (euclideanCliffordGenerator (Fin.castAdd n j)) +
    (-(1 / 2) * Complex.I : ℂ) • smoothRightMulC (n + n) (euclideanCliffordGenerator (Fin.natAdd n j))

variable (n) in
/-- Right multiplication by `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`. -/
def smoothRightWittDagger (j : Fin n) : Module.End ℂ (cliffordSmoothFun (n + n)) :=
  (-(1 / 2 : ℂ)) • smoothRightMulC (n + n) (euclideanCliffordGenerator (Fin.castAdd n j)) +
    (-(1 / 2) * Complex.I : ℂ) • smoothRightMulC (n + n) (euclideanCliffordGenerator (Fin.natAdd n j))

variable (n) in
/-- **Right multiplication by `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`**, `g ↦ g β = ∑ⱼ (g 𝔣ⱼ†) 𝔣ⱼ`. -/
def smoothRightBeta : Module.End ℂ (cliffordSmoothFun (n + n)) :=
  ∑ j, smoothRightWitt n j * smoothRightWittDagger n j

private theorem smoothRightWitt_commute {T : Module.End ℂ (cliffordSmoothFun (n + n))}
    (hT : ∀ b, Commute (smoothRightMulC (n + n) b) T) (j : Fin n) :
    Commute (smoothRightWitt n j) T := by
  unfold smoothRightWitt
  exact ((hT _).smul_left _).add_left ((hT _).smul_left _)

private theorem smoothRightWittDagger_commute {T : Module.End ℂ (cliffordSmoothFun (n + n))}
    (hT : ∀ b, Commute (smoothRightMulC (n + n) b) T) (j : Fin n) :
    Commute (smoothRightWittDagger n j) T := by
  unfold smoothRightWittDagger
  exact ((hT _).smul_left _).add_left ((hT _).smul_left _)

/-- Right multiplication by `β` commutes with every operator commuting with the right
multiplications. -/
private theorem smoothRightBeta_commute {T : Module.End ℂ (cliffordSmoothFun (n + n))}
    (hT : ∀ b, Commute (smoothRightMulC (n + n) b) T) : Commute (smoothRightBeta n) T :=
  Commute.sum_left _ _ _ fun j _ =>
    (smoothRightWitt_commute hT j).mul_left (smoothRightWittDagger_commute hT j)

private theorem smoothRightMulC_commute_hermiteFunMap (b : EuclideanCliffordAlgebra (n + n)) :
    Commute (smoothRightMulC (n + n) b) Ψ := by
  change smoothRightMulC (n + n) b * Ψ = Ψ * smoothRightMulC (n + n) b
  refine LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, smoothRightMulC_apply, hermiteFunMap_apply,
    hermiteFunMap_apply, smoothRightMulC_apply, map_smul]

private theorem smoothRightBeta_commute_gaussShift :
    Commute (smoothRightBeta n) (𝒮).gaussShift.hDirac ∧
      Commute (smoothRightBeta n) (𝒮).gaussShift.hDiracDagger ∧
      Commute (smoothRightBeta n) (𝒮).gaussShift.laplacian := by
  have hD : ∀ j, Commute (smoothRightBeta n) ((𝒮).gaussShift.D j) := fun j => by
    have h1 : Commute (smoothRightBeta n) ((𝒮).D j) :=
      smoothRightBeta_commute fun b => smoothRightMulC_mul_D b j
    have h2 : Commute (smoothRightBeta n) ((𝒮).X j) :=
      smoothRightBeta_commute fun b => smoothRightMulC_mul_X b j
    rw [gaussShift_D]
    exact Commute.sub_right (R := Module.End ℂ (cliffordSmoothFun (n + n))) h1 h2
  have hG : ∀ j, Commute (smoothRightBeta n) ((𝒮).gaussShift.G j) := fun j =>
    smoothRightBeta_commute (n := n) fun b => smoothRightMulC_mul_G b j
  exact ⟨commute_hDirac_of hD hG, commute_hDiracDagger_of hD hG, commute_laplacian_of hD⟩

private theorem smoothRightMulC_smoothOneC (a : Fin (n + n)) :
    smoothRightMulC (n + n) (euclideanCliffordGenerator a) (smoothOneC (n + n)) =
      (𝒮).G a (smoothOneC (n + n)) :=
  cliffordSmoothFun.ext fun ξ => by
    rw [smoothRightMulC_apply, smoothDiracWeylC_G_apply]
    change cliffordMulRightC _ (cliffordC (n + n) 1) = cliffordMulC _ (cliffordC (n + n) 1)
    rw [cliffordMulRightC_cliffordC, cliffordMulC_cliffordC, one_mul, mul_one]

private theorem smoothRightWitt_smoothOneC (j : Fin n) :
    smoothRightWitt n j (smoothOneC (n + n)) = (𝒮).witt j (smoothOneC (n + n)) := by
  rw [witt_eq, smoothRightWitt, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, smoothRightMulC_smoothOneC,
    smoothRightMulC_smoothOneC]
  module

private theorem smoothRightWittDagger_smoothOneC (j : Fin n) :
    smoothRightWittDagger n j (smoothOneC (n + n)) = (𝒮).wittDagger j (smoothOneC (n + n)) := by
  rw [wittDagger_eq, smoothRightWittDagger, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smoothRightMulC_smoothOneC, smoothRightMulC_smoothOneC]
  module

/-- **`1 β = β 1`**: on the constant `1` right and left multiplication by `β` agree. -/
theorem smoothRightBeta_smoothOneC :
    smoothRightBeta n (smoothOneC (n + n)) = (𝒮).spinEuler (smoothOneC (n + n)) := by
  have hc : ∀ j, (𝒮).wittDagger j * smoothRightWitt n j = smoothRightWitt n j * (𝒮).wittDagger j :=
    fun j => (𝒮).commG_wittDagger
      (fun i => (smoothRightWitt_commute (fun b => smoothRightMulC_mul_G b i) j).eq.symm) j
  rw [smoothRightBeta, spinEuler, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, smoothRightWittDagger_smoothOneC, ← mul_apply_eq_comp,
    ← hc j, mul_apply_eq_comp, smoothRightWitt_smoothOneC]

theorem smoothRightBeta_commute_hermiteFunMap : Commute (smoothRightBeta n) Ψ :=
  smoothRightBeta_commute smoothRightMulC_commute_hermiteFunMap

/-! ## The Hermitean Clifford–Hermite functions -/

variable (n) in
/-- **`Ψ_{2p+1}^{(1)}(z) = e^{−|z|²/2} H_{2p+1}^{(1)}(√2 z)`**. -/
def hCliffordHermiteFunOdd₁ (p : ℕ) : cliffordSmoothFun (n + n) := Ψ (hCliffordHermiteOdd₁ n p)

variable (n) in
/-- **`Ψ_{2p+1}^{(2)}(z) = e^{−|z|²/2} H_{2p+1}^{(2)}(√2 z)`**. -/
def hCliffordHermiteFunOdd₂ (p : ℕ) : cliffordSmoothFun (n + n) := Ψ (hCliffordHermiteOdd₂ n p)

variable (n) in
/-- **`Ψ_{2p+2}^{(3)}(z) = e^{−|z|²/2} H_{2p+2}^{(3)}(√2 z)`**. -/
def hCliffordHermiteFunEven₁ (p : ℕ) : cliffordSmoothFun (n + n) := Ψ (hCliffordHermiteEven₁ n p)

variable (n) in
/-- **`Ψ_{2p+2}^{(4)}(z) = e^{−|z|²/2} H_{2p+2}^{(4)}(√2 z)`**. -/
def hCliffordHermiteFunEven₂ (p : ℕ) : cliffordSmoothFun (n + n) := Ψ (hCliffordHermiteEven₂ n p)

/-- **The definition** [BDeSDeSS07, §5]: `Ψ_ℓ^{(i)}(ξ) = e^{−|ξ|²/2} H_ℓ^{(i)}(√2 ξ)`. -/
theorem hCliffordHermiteFun_apply (p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    hCliffordHermiteFunOdd₁ n p ξ =
        ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteOdd₁ n p ((√2 : ℝ) • ξ) ∧
    hCliffordHermiteFunOdd₂ n p ξ =
        ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteOdd₂ n p ((√2 : ℝ) • ξ) ∧
    hCliffordHermiteFunEven₁ n p ξ =
        ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteEven₁ n p ((√2 : ℝ) • ξ) ∧
    hCliffordHermiteFunEven₂ n p ξ =
        ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteEven₂ n p ((√2 : ℝ) • ξ) :=
  ⟨hermiteFunMap_apply _ _, hermiteFunMap_apply _ _, hermiteFunMap_apply _ _,
    hermiteFunMap_apply _ _⟩

/-- `a g = c g b` gives `aᵖ g = cᵖ g bᵖ`. -/
private theorem pow_mul_of_mul_eq_smul {R : Type*} [Ring R] [Algebra ℂ R] {a b g : R} {c : ℂ}
    (h : a * g = c • (g * b)) (p : ℕ) : a ^ p * g = c ^ p • (g * b ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_succ']

private theorem hDiracDagger_mul_sqrtTwoDil :
    (𝒮).hDiracDagger * sqrtTwoDil (n + n) = (√2 : ℂ) • (sqrtTwoDil (n + n) * (𝒮).hDiracDagger) :=
  hDiracDagger_mul_of_smul D_mul_sqrtTwoDil G_mul_sqrtTwoDil

private theorem hDirac_mul_sqrtTwoDil :
    (𝒮).hDirac * sqrtTwoDil (n + n) = (√2 : ℂ) • (sqrtTwoDil (n + n) * (𝒮).hDirac) :=
  hDirac_mul_of_smul D_mul_sqrtTwoDil G_mul_sqrtTwoDil

private theorem laplacian_pow_mul_sqrtTwoDil (p : ℕ) :
    (𝒮).laplacian ^ p * sqrtTwoDil (n + n) =
      (2 : ℂ) ^ p • (sqrtTwoDil (n + n) * (𝒮).laplacian ^ p) := by
  have h := laplacian_mul_of_smul (S := 𝒮) (T := 𝒮) D_mul_sqrtTwoDil
  rw [sqrt_two_mul_sqrt_two] at h
  exact pow_mul_of_mul_eq_smul h p

/-- `e^{−|z|²} = (e^{−|·|²/2})(√2 ·)`. -/
private theorem gaussianMulC_gaussianMulC_smoothOneC :
    gaussianMulC (n + n) (gaussianMulC (n + n) (smoothOneC (n + n))) =
      sqrtTwoDil (n + n) (gaussianMulC (n + n) (smoothOneC (n + n))) := by
  rw [← mul_apply_eq_comp (sqrtTwoDil _), sqrtTwoDil_mul_gaussianMulC, mul_apply_eq_comp,
    sqrtTwoDil_smoothOneC]
  rfl

/-- **The Rodrigues formulae** [BDeSDeSS07, §5]: `∂_z†Δᵖ e^{−|z|²} = 2^{p+½} e^{−|z|²/2} Ψ_{2p+1}^{(1)}`,
`∂_zΔᵖ e^{−|z|²} = 2^{p+½} e^{−|z|²/2} Ψ_{2p+1}^{(2)}`, `∂_z∂_z†Δᵖ e^{−|z|²} = 2^{p+1} e^{−|z|²/2}
Ψ_{2p+2}^{(3)}`, `∂_z†∂_zΔᵖ e^{−|z|²} = 2^{p+1} e^{−|z|²/2} Ψ_{2p+2}^{(4)}`. -/
theorem hCliffordHermiteFun_rodrigues (p : ℕ) :
    ((𝒮).hDiracDagger * (𝒮).laplacian ^ p)
        (gaussianMulC _ (gaussianMulC _ (smoothOneC (n + n)))) =
      ((√2 : ℂ) * 2 ^ p) • gaussianMulC _ (hCliffordHermiteFunOdd₁ n p) ∧
    ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (gaussianMulC _ (smoothOneC (n + n)))) =
      ((√2 : ℂ) * 2 ^ p) • gaussianMulC _ (hCliffordHermiteFunOdd₂ n p) ∧
    ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p)
        (gaussianMulC _ (gaussianMulC _ (smoothOneC (n + n)))) =
      (2 : ℂ) ^ (p + 1) • gaussianMulC _ (hCliffordHermiteFunEven₁ n p) ∧
    ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p)
        (gaussianMulC _ (gaussianMulC _ (smoothOneC (n + n)))) =
      (2 : ℂ) ^ (p + 1) • gaussianMulC _ (hCliffordHermiteFunEven₂ n p) := by
  obtain ⟨r1, r2, r3, r4⟩ := hCliffordHermite_rodrigues (n := n) p
  have hd : ∀ h : cliffordSmoothFun (n + n), sqrtTwoDil (n + n) (gaussianMulC _ h) =
      gaussianMulC _ (Ψ h) := fun h => by
    rw [← mul_apply_eq_comp (sqrtTwoDil _), sqrtTwoDil_mul_gaussianMulC]; rfl
  have hL := laplacian_pow_mul_sqrtTwoDil (n := n) p
  have hA := hDiracDagger_mul_sqrtTwoDil (n := n)
  have hB := hDirac_mul_sqrtTwoDil (n := n)
  have hc : (√2 : ℂ) * √2 * 2 ^ p = 2 ^ (p + 1) := by rw [sqrt_two_mul_sqrt_two, pow_succ']
  rw [gaussianMulC_gaussianMulC_smoothOneC]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_apply_eq_comp, mul_assoc, hL, mul_smul_comm, ← mul_assoc, hA, smul_mul_assoc,
      smul_smul, mul_assoc, LinearMap.smul_apply, mul_apply_eq_comp, r1, hd, mul_comm]; rfl
  · rw [← mul_apply_eq_comp, mul_assoc, hL, mul_smul_comm, ← mul_assoc, hB, smul_mul_assoc,
      smul_smul, mul_assoc, LinearMap.smul_apply, mul_apply_eq_comp, r2, hd, mul_comm]; rfl
  · have e : (𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p * sqrtTwoDil (n + n) =
        (2 : ℂ) ^ (p + 1) • (sqrtTwoDil (n + n) * ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p)) := by
      rw [mul_assoc, hL, mul_smul_comm, mul_assoc, ← mul_assoc (𝒮).hDiracDagger, hA, smul_mul_assoc,
        mul_smul_comm]
      simp only [← mul_assoc]
      rw [hB, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, ← hc]
      simp only [mul_assoc]
      congr 1; ring
    rw [← mul_apply_eq_comp, e, LinearMap.smul_apply, mul_apply_eq_comp, r3, hd]; rfl
  · have e : (𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p * sqrtTwoDil (n + n) =
        (2 : ℂ) ^ (p + 1) • (sqrtTwoDil (n + n) * ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p)) := by
      rw [mul_assoc, hL, mul_smul_comm, mul_assoc, ← mul_assoc (𝒮).hDirac, hB, smul_mul_assoc,
        mul_smul_comm]
      simp only [← mul_assoc]
      rw [hA, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, ← hc]
      simp only [mul_assoc]
      congr 1; ring
    rw [← mul_apply_eq_comp, e, LinearMap.smul_apply, mul_apply_eq_comp, r4, hd]; rfl

/-! ## Creation and annihilation -/

private theorem apply_hermiteFunMap_of {T T' : Module.End ℂ (cliffordSmoothFun (n + n))} {c : ℂ}
    (h : T * Ψ = c • (Ψ * T')) (g : cliffordSmoothFun (n + n)) : T (Ψ g) = c • Ψ (T' g) := by
  rw [← mul_apply_eq_comp, h]; rfl

private theorem sqrt_two_div_four : (√2 : ℂ) * (1 / 4) = 1 / (2 * √2) := by
  have h : (√2 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact Real.sqrt_ne_zero'.2 two_pos
  rw [eq_div_iff (mul_ne_zero two_ne_zero h)]
  linear_combination (1 / 2 : ℂ) * sqrt_two_mul_sqrt_two

private theorem sqrt_two_div_two : (√2 : ℂ) * (1 / 2) = 1 / √2 := by
  have h : (√2 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact Real.sqrt_ne_zero'.2 two_pos
  rw [eq_div_iff h]
  linear_combination (1 / 2 : ℂ) * sqrt_two_mul_sqrt_two

/-- **The creation relations** [BDeSDeSS07, §5]: `(−½z† + ∂_z)Ψ_{2p+1}^{(1)} = √2 Ψ_{2p+2}^{(3)}`,
`(−½z + ∂_z†)Ψ_{2p+1}^{(1)} = 0`, `(−½z† + ∂_z)Ψ_{2p+1}^{(2)} = 0`,
`(−½z + ∂_z†)Ψ_{2p+1}^{(2)} = √2 Ψ_{2p+2}^{(4)}`, `(−½z† + ∂_z)Ψ_{2p+2}^{(3)} = 0`,
`(−½z + ∂_z†)Ψ_{2p+2}^{(3)} = (1/(2√2)) Ψ_{2p+3}^{(1)}`, `(−½z† + ∂_z)Ψ_{2p+2}^{(4)} =
(1/(2√2)) Ψ_{2p+3}^{(2)}`, `(−½z + ∂_z†)Ψ_{2p+2}^{(4)} = 0`. -/
theorem hCliffordHermiteFun_creation (p : ℕ) :
    (𝒮).gaussShift.hDirac (hCliffordHermiteFunOdd₁ n p) = (√2 : ℂ) • hCliffordHermiteFunEven₁ n p ∧
    (𝒮).gaussShift.hDiracDagger (hCliffordHermiteFunOdd₁ n p) = 0 ∧
    (𝒮).gaussShift.hDirac (hCliffordHermiteFunOdd₂ n p) = 0 ∧
    (𝒮).gaussShift.hDiracDagger (hCliffordHermiteFunOdd₂ n p) =
      (√2 : ℂ) • hCliffordHermiteFunEven₂ n p ∧
    (𝒮).gaussShift.hDirac (hCliffordHermiteFunEven₁ n p) = 0 ∧
    (𝒮).gaussShift.hDiracDagger (hCliffordHermiteFunEven₁ n p) =
      (1 / (2 * √2) : ℂ) • hCliffordHermiteFunOdd₁ n (p + 1) ∧
    (𝒮).gaussShift.hDirac (hCliffordHermiteFunEven₂ n p) =
      (1 / (2 * √2) : ℂ) • hCliffordHermiteFunOdd₂ n (p + 1) ∧
    (𝒮).gaussShift.hDiracDagger (hCliffordHermiteFunEven₂ n p) = 0 := by
  obtain ⟨r1, r2, r3, r4, -⟩ := hCliffordHermite_recurrence (n := n) p
  have hA := apply_hermiteFunMap_of (gaussShift_hDiracDagger_mul_hermiteFunMap (n := n))
  have hB := apply_hermiteFunMap_of (gaussShift_hDirac_mul_hermiteFunMap (n := n))
  have z1 : (𝒮).gaussShift.hDiracDagger (hCliffordHermiteOdd₁ n p) = 0 := by
    rw [hCliffordHermiteOdd₁, ← mul_apply_eq_comp, ← mul_assoc,
      (𝒮).gaussShift.hDiracDagger_mul_hDiracDagger, zero_mul, LinearMap.zero_apply]
  have z2 : (𝒮).gaussShift.hDirac (hCliffordHermiteOdd₂ n p) = 0 := by
    rw [hCliffordHermiteOdd₂, ← mul_apply_eq_comp, ← mul_assoc,
      (𝒮).gaussShift.hDirac_mul_hDirac, zero_mul, LinearMap.zero_apply]
  have z3 : (𝒮).gaussShift.hDirac (hCliffordHermiteEven₁ n p) = 0 := by
    rw [hCliffordHermiteEven₁, ← mul_apply_eq_comp, ← mul_assoc, ← mul_assoc,
      (𝒮).gaussShift.hDirac_mul_hDirac, zero_mul, zero_mul, LinearMap.zero_apply]
  have z4 : (𝒮).gaussShift.hDiracDagger (hCliffordHermiteEven₂ n p) = 0 := by
    rw [hCliffordHermiteEven₂, ← mul_apply_eq_comp, ← mul_assoc, ← mul_assoc,
      (𝒮).gaussShift.hDiracDagger_mul_hDiracDagger, zero_mul, zero_mul, LinearMap.zero_apply]
  have e3 : (𝒮).gaussShift.hDiracDagger (hCliffordHermiteEven₁ n p) =
      (1 / 4 : ℂ) • hCliffordHermiteOdd₁ n (p + 1) := by rw [r3, smul_smul]; norm_num
  have e4 : (𝒮).gaussShift.hDirac (hCliffordHermiteEven₂ n p) =
      (1 / 4 : ℂ) • hCliffordHermiteOdd₂ n (p + 1) := by rw [r4, smul_smul]; norm_num
  simp only [hCliffordHermiteFunOdd₁, hCliffordHermiteFunOdd₂, hCliffordHermiteFunEven₁,
    hCliffordHermiteFunEven₂, hA, hB, z1, z2, z3, z4, e3, e4, ← r1, ← r2, map_zero, smul_zero,
    map_smul, smul_smul, sqrt_two_div_four, and_self]

section Annihilation

variable (p : ℕ)

private theorem odd₁_one :
    ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n)) =
      hCliffordHermiteOdd₁ n p := rfl

private theorem odd₂_one :
    ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n)) =
      hCliffordHermiteOdd₂ n p := rfl

private theorem even₁_one :
    ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.laplacian ^ p)
      (smoothOneC (n + n)) = hCliffordHermiteEven₁ n p := rfl

private theorem even₂_one :
    ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac * (𝒮).gaussShift.laplacian ^ p)
      (smoothOneC (n + n)) = hCliffordHermiteEven₂ n p := rfl

/-- `H_{2p+2}^{(3)}[β1] = β H_{2p+2}^{(3)}`. -/
private theorem even₁_spinEuler_one :
    ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.laplacian ^ p)
      ((𝒮).spinEuler (smoothOneC (n + n))) = (𝒮).spinEuler (hCliffordHermiteEven₁ n p) :=
  (LinearMap.congr_fun (spinEuler_commute_even 𝒮 p).1 _).symm

private theorem even₂_spinEuler_one :
    ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac * (𝒮).gaussShift.laplacian ^ p)
      ((𝒮).spinEuler (smoothOneC (n + n))) = (𝒮).spinEuler (hCliffordHermiteEven₂ n p) :=
  (LinearMap.congr_fun (spinEuler_commute_even 𝒮 p).2 _).symm

/-- `H_{2p+1}^{(1)}[β1] = H_{2p+1}^{(1)} β`. -/
private theorem odd₁_spinEuler_one :
    ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.laplacian ^ p)
      ((𝒮).spinEuler (smoothOneC (n + n))) = smoothRightBeta n (hCliffordHermiteOdd₁ n p) := by
  obtain ⟨-, h2, h3⟩ := smoothRightBeta_commute_gaussShift (n := n)
  rw [← smoothRightBeta_smoothOneC, ← mul_apply_eq_comp, ← (h2.mul_right (h3.pow_right p)).eq]; rfl

private theorem odd₂_spinEuler_one :
    ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.laplacian ^ p)
      ((𝒮).spinEuler (smoothOneC (n + n))) = smoothRightBeta n (hCliffordHermiteOdd₂ n p) := by
  obtain ⟨h1, -, h3⟩ := smoothRightBeta_commute_gaussShift (n := n)
  rw [← smoothRightBeta_smoothOneC, ← mul_apply_eq_comp, ← (h1.mul_right (h3.pow_right p)).eq]; rfl

omit p in
private theorem hermiteFunMap_spinEuler (g : cliffordSmoothFun (n + n)) :
    Ψ ((𝒮).spinEuler g) = (𝒮).spinEuler (Ψ g) :=
  (LinearMap.congr_fun spinEuler_commute_hermiteFunMap.eq g).symm

omit p in
private theorem hermiteFunMap_smoothRightBeta (g : cliffordSmoothFun (n + n)) :
    Ψ (smoothRightBeta n g) = smoothRightBeta n (Ψ g) :=
  (LinearMap.congr_fun (smoothRightBeta_commute_hermiteFunMap (n := n)).eq g).symm

end Annihilation

/-- **The annihilation relations** [BDeSDeSS07, §5], with `β` multiplying the even functions on the
left (`spinEuler`) and the odd ones on the right (`smoothRightBeta`):
`(½z† + ∂_z)Ψ_{2p+3}^{(1)} = −2√2(p + 1 + β)Ψ_{2p+2}^{(3)} − 2√2 βΨ_{2p+2}^{(4)}`,
`(½z + ∂_z†)Ψ_{2p+1}^{(1)} = 0`, `(½z† + ∂_z)Ψ_{2p+1}^{(2)} = 0`,
`(½z + ∂_z†)Ψ_{2p+3}^{(2)} = 2√2(β − n)Ψ_{2p+2}^{(3)} + 2√2(β − p − 1 − n)Ψ_{2p+2}^{(4)}`,
`(½z† + ∂_z)Ψ_{2p+2}^{(3)} = (1/√2)Ψ_{2p+1}^{(2)}β`,
`(½z + ∂_z†)Ψ_{2p+2}^{(3)} = −(1/√2)Ψ_{2p+1}^{(1)}(n + p − β + 1)`,
`(½z† + ∂_z)Ψ_{2p+2}^{(4)} = −(1/√2)Ψ_{2p+1}^{(2)}(β + p + 1)`,
`(½z + ∂_z†)Ψ_{2p+2}^{(4)} = (1/√2)Ψ_{2p+1}^{(1)}(n − β)`. -/
theorem hCliffordHermiteFun_annihilation (p : ℕ) :
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) (hCliffordHermiteFunOdd₁ n (p + 1)) =
        (-2 * √2 : ℂ) • (((p : ℂ) + 1) • hCliffordHermiteFunEven₁ n p +
          (𝒮).spinEuler (hCliffordHermiteFunEven₁ n p)) +
        (-2 * √2 : ℂ) • (𝒮).spinEuler (hCliffordHermiteFunEven₂ n p) ∧
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) (hCliffordHermiteFunOdd₁ n p) = 0 ∧
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) (hCliffordHermiteFunOdd₂ n p) = 0 ∧
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) (hCliffordHermiteFunOdd₂ n (p + 1)) =
        (2 * √2 : ℂ) • ((𝒮).spinEuler (hCliffordHermiteFunEven₁ n p) -
          (n : ℂ) • hCliffordHermiteFunEven₁ n p) +
        (2 * √2 : ℂ) • ((𝒮).spinEuler (hCliffordHermiteFunEven₂ n p) -
          ((p : ℂ) + 1 + n) • hCliffordHermiteFunEven₂ n p) ∧
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) (hCliffordHermiteFunEven₁ n p) =
        (1 / √2 : ℂ) • smoothRightBeta n (hCliffordHermiteFunOdd₂ n p) ∧
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) (hCliffordHermiteFunEven₁ n p) =
        (-(1 / √2) : ℂ) • (((n : ℂ) + p + 1) • hCliffordHermiteFunOdd₁ n p -
          smoothRightBeta n (hCliffordHermiteFunOdd₁ n p)) ∧
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) (hCliffordHermiteFunEven₂ n p) =
        (-(1 / √2) : ℂ) • (smoothRightBeta n (hCliffordHermiteFunOdd₂ n p) +
          ((p : ℂ) + 1) • hCliffordHermiteFunOdd₂ n p) ∧
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) (hCliffordHermiteFunEven₂ n p) =
        (1 / √2 : ℂ) • ((n : ℂ) • hCliffordHermiteFunOdd₁ n p -
          smoothRightBeta n (hCliffordHermiteFunOdd₁ n p)) := by
  have hv : ∀ a, (𝒮).D a (smoothOneC (n + n)) = 0 := D_smoothOneC
  have C1 := apply_hermiteFunMap_of (hDirac_add_mul_hermiteFunMap (n := n))
  have C2 := apply_hermiteFunMap_of (hDiracDagger_add_mul_hermiteFunMap (n := n))
  have s2 := sqrt_two_div_two
  have h1 : (𝒮).hDirac (hCliffordHermiteOdd₁ n (p + 1)) = _ := hDirac_odd₁_succ hv p
  have h2 : (𝒮).hDiracDagger (hCliffordHermiteOdd₁ n p) = 0 := by
    rw [← odd₁_one, odd₁_radOp hv, hDiracDagger_hz_radOp hv]
  have h3 : (𝒮).hDirac (hCliffordHermiteOdd₂ n p) = 0 := by
    rw [← odd₂_one, odd₂_radOp hv, hDirac_hzDagger_radOp hv]
  have h4 : (𝒮).hDiracDagger (hCliffordHermiteOdd₂ n (p + 1)) = _ := hDiracDagger_odd₂_succ hv p
  have h5 : (𝒮).hDirac (hCliffordHermiteEven₁ n p) = _ := hDirac_even₁ hv p
  have h6 : (𝒮).hDiracDagger (hCliffordHermiteEven₁ n p) = _ := hDiracDagger_even₁ hv p
  have h7 : (𝒮).hDirac (hCliffordHermiteEven₂ n p) = _ := hDirac_even₂ hv p
  have h8 : (𝒮).hDiracDagger (hCliffordHermiteEven₂ n p) = _ := hDiracDagger_even₂ hv p
  simp only [← s2]
  simp only [hCliffordHermiteFunOdd₁, hCliffordHermiteFunOdd₂, hCliffordHermiteFunEven₁,
    hCliffordHermiteFunEven₂, C1, C2, h1, h2, h3, h4, h5, h6, h7, h8, map_add, map_smul, map_sub,
    map_zero, smul_zero, even₁_spinEuler_one, even₂_spinEuler_one, odd₁_spinEuler_one,
    odd₂_spinEuler_one, odd₁_one, odd₂_one, even₁_one, even₂_one, hermiteFunMap_spinEuler,
    hermiteFunMap_smoothRightBeta, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> module

/-! ## The matrix forms -/

section Matrix

set_option quotPrecheck false in
local notation "𝔸" => (smoothDiracWeylC (n + n)).gaussShift.hDiracDagger
set_option quotPrecheck false in
local notation "𝔹" => (smoothDiracWeylC (n + n)).gaussShift.hDirac
set_option quotPrecheck false in
local notation "ℂ𝔸" => ((smoothDiracWeylC (n + n)).hDiracDagger +
  (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hz)
set_option quotPrecheck false in
local notation "ℂ𝔹" => ((smoothDiracWeylC (n + n)).hDirac +
  (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hzDagger)

/-- **The matrix creation operators** [BDeSDeSS07, §5]:
`[[−½z + ∂_z†, −½z† + ∂_z], [−½z† + ∂_z, −½z + ∂_z†]] [[−½z† + ∂_z, −½z + ∂_z†], [−½z + ∂_z†, −½z† + ∂_z]]`
sends `[[Ψ_{2p+1}^{(1)}, Ψ_{2p+1}^{(2)}], [Ψ_{2p+1}^{(2)}, Ψ_{2p+1}^{(1)}]]` to `½` the same matrix at `2p + 3`,
and the matrix with the factors interchanged sends `[[Ψ_{2p+2}^{(4)}, Ψ_{2p+2}^{(3)}], [Ψ_{2p+2}^{(3)}, Ψ_{2p+2}^{(4)}]]`
to `½` the same at `2p + 4`. -/
theorem hCliffordHermiteFun_matrix_creation (p : ℕ) :
    opMatApply (!![𝔸, 𝔹; 𝔹, 𝔸] * !![𝔹, 𝔸; 𝔸, 𝔹])
        !![hCliffordHermiteFunOdd₁ n p, hCliffordHermiteFunOdd₂ n p;
          hCliffordHermiteFunOdd₂ n p, hCliffordHermiteFunOdd₁ n p] =
      (1 / 2 : ℂ) • !![hCliffordHermiteFunOdd₁ n (p + 1), hCliffordHermiteFunOdd₂ n (p + 1);
        hCliffordHermiteFunOdd₂ n (p + 1), hCliffordHermiteFunOdd₁ n (p + 1)] ∧
    opMatApply (!![𝔹, 𝔸; 𝔸, 𝔹] * !![𝔸, 𝔹; 𝔹, 𝔸])
        !![hCliffordHermiteFunEven₂ n p, hCliffordHermiteFunEven₁ n p;
          hCliffordHermiteFunEven₁ n p, hCliffordHermiteFunEven₂ n p] =
      (1 / 2 : ℂ) • !![hCliffordHermiteFunEven₂ n (p + 1), hCliffordHermiteFunEven₁ n (p + 1);
        hCliffordHermiteFunEven₁ n (p + 1), hCliffordHermiteFunEven₂ n (p + 1)] := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hCliffordHermiteFun_creation (n := n) p
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hCliffordHermiteFun_creation (n := n) (p + 1)
  have hs : (√2 : ℂ) * (1 / (2 * √2)) = 1 / 2 := by
    rw [← sqrt_two_div_four, ← mul_assoc, sqrt_two_mul_sqrt_two]; norm_num
  have hs' : (1 / (2 * √2) : ℂ) * √2 = 1 / 2 := by rw [mul_comm, hs]
  refine ⟨?_, ?_⟩ <;>
  · rw [opMatApply_mul, opMatApply_two, opMatApply_two]
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, d1, d2, d3, d4, map_add, map_smul, map_zero,
      add_zero, zero_add, smul_zero, smul_smul, hs, hs', Matrix.smul_of, Matrix.smul_cons,
      Matrix.smul_empty]

/-- The entries of the matrix annihilation and eigenvalue relations. -/
private theorem hCliffordHermiteFun_matrix_entries (p : ℕ) :
    ℂ𝔹 (hCliffordHermiteFunOdd₁ n (p + 1)) + ℂ𝔸 (hCliffordHermiteFunOdd₂ n (p + 1)) =
        (-2 * √2 * ((p : ℂ) + 1 + n)) •
          (hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p) ∧
    ℂ𝔹 (hCliffordHermiteFunOdd₂ n p) + ℂ𝔸 (hCliffordHermiteFunOdd₁ n p) = 0 ∧
    ℂ𝔸 (hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p) =
        (-(1 / √2) * ((p : ℂ) + 1)) • hCliffordHermiteFunOdd₁ n p ∧
    ℂ𝔹 (hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p) =
        (-(1 / √2) * ((p : ℂ) + 1)) • hCliffordHermiteFunOdd₂ n p := by
  obtain ⟨a1, -, -, a4, -, -, -, -⟩ := hCliffordHermiteFun_annihilation (n := n) p
  obtain ⟨-, a2, a3, -, a5, a6, a7, a8⟩ := hCliffordHermiteFun_annihilation (n := n) p
  refine ⟨?_, by rw [a2, a3, add_zero], ?_, ?_⟩
  · rw [a1, a4]; module
  · rw [map_add, a6, a8]; module
  · rw [map_add, a5, a7]; module

/-- **The matrix annihilation operators** [BDeSDeSS07, §5]:
`[[½z + ∂_z†, ½z† + ∂_z], [½z† + ∂_z, ½z + ∂_z†]] [[½z† + ∂_z, ½z + ∂_z†], [½z + ∂_z†, ½z† + ∂_z]]`
sends `[[Ψ_{2p+3}^{(1)}, Ψ_{2p+3}^{(2)}], [Ψ_{2p+3}^{(2)}, Ψ_{2p+3}^{(1)}]]` to `2(p + 1)(p + n + 1)` times the same
matrix at `2p + 1`, and the matrix with the factors interchanged sends the diagonal matrix of
`Ψ_{2p+4}^{(3)} + Ψ_{2p+4}^{(4)}` to `2(p + 2)(p + 1 + n)` times that of `Ψ_{2p+2}^{(3)} + Ψ_{2p+2}^{(4)}`
(the paper's `2(p + 1)(p + n)` for `Ψ_{2p+2} → Ψ_{2p}`). -/
theorem hCliffordHermiteFun_matrix_annihilation (p : ℕ) :
    opMatApply (!![ℂ𝔸, ℂ𝔹; ℂ𝔹, ℂ𝔸] * !![ℂ𝔹, ℂ𝔸; ℂ𝔸, ℂ𝔹])
        !![hCliffordHermiteFunOdd₁ n (p + 1), hCliffordHermiteFunOdd₂ n (p + 1);
          hCliffordHermiteFunOdd₂ n (p + 1), hCliffordHermiteFunOdd₁ n (p + 1)] =
      (2 * ((p : ℂ) + 1) * ((p : ℂ) + n + 1)) •
        !![hCliffordHermiteFunOdd₁ n p, hCliffordHermiteFunOdd₂ n p;
          hCliffordHermiteFunOdd₂ n p, hCliffordHermiteFunOdd₁ n p] ∧
    opMatApply (!![ℂ𝔹, ℂ𝔸; ℂ𝔸, ℂ𝔹] * !![ℂ𝔸, ℂ𝔹; ℂ𝔹, ℂ𝔸])
        !![hCliffordHermiteFunEven₁ n (p + 1) + hCliffordHermiteFunEven₂ n (p + 1), 0;
          0, hCliffordHermiteFunEven₁ n (p + 1) + hCliffordHermiteFunEven₂ n (p + 1)] =
      (2 * ((p : ℂ) + 2) * ((p : ℂ) + 1 + n)) •
        !![hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p, 0;
          0, hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p] := by
  have hr := sqrt_two_mul_sqrt_two
  have s2 := sqrt_two_div_two
  obtain ⟨e1, e2, e3, e4⟩ := hCliffordHermiteFun_matrix_entries (n := n) p
  obtain ⟨f1, f2, f3, f4⟩ := hCliffordHermiteFun_matrix_entries (n := n) (p + 1)
  obtain ⟨-, g2, -, -⟩ := hCliffordHermiteFun_matrix_entries (n := n) (p + 1)
  have e1' : ℂ𝔸 (hCliffordHermiteFunOdd₂ n (p + 1)) + ℂ𝔹 (hCliffordHermiteFunOdd₁ n (p + 1)) = _ :=
    (add_comm _ _).trans e1
  have f2' : ℂ𝔸 (hCliffordHermiteFunOdd₁ n (p + 1)) + ℂ𝔹 (hCliffordHermiteFunOdd₂ n (p + 1)) = 0 :=
    (add_comm _ _).trans f2
  refine ⟨?_, ?_⟩
  · rw [opMatApply_mul, opMatApply_two, opMatApply_two]
    have k1 : (-2 * √2 * ((p : ℂ) + 1 + n)) * (-(√2 * (1 / 2)) * ((p : ℂ) + 1)) =
        2 * ((p : ℂ) + 1) * ((p : ℂ) + n + 1) := by
      linear_combination (((p : ℂ) + 1 + n) * ((p : ℂ) + 1)) * hr
    simp only [e1, e1', f2, f2', map_smul, map_zero, add_zero, zero_add, e3, e4,
      smul_smul, ← s2, k1, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty]
  · rw [opMatApply_mul, opMatApply_two, opMatApply_two]
    have k2 : (-(√2 * (1 / 2)) * ((p : ℂ) + 1 + 1)) * (-2 * √2 * ((p : ℂ) + 1 + n)) =
        2 * ((p : ℂ) + 2) * ((p : ℂ) + 1 + n) := by
      linear_combination (((p : ℂ) + 1 + 1) * ((p : ℂ) + 1 + n)) * hr
    simp only [map_zero, add_zero, zero_add, f3, f4, map_smul, ← smul_add, e1, e1', f2, f2',
      smul_zero, smul_smul, ← s2, Nat.cast_add, Nat.cast_one, k2, Matrix.smul_of,
      Matrix.smul_cons, Matrix.smul_empty]

/-- **The eigenvalue relations** [BDeSDeSS07, §5]: `[[Ψ_{2p+1}^{(1)}, Ψ_{2p+1}^{(2)}], [Ψ_{2p+1}^{(2)}, Ψ_{2p+1}^{(1)}]]`
is an "eigenfunction" with eigenvalue `−(p + 1)` of
`[[½z + ∂_z†, ½z† + ∂_z], [½z† + ∂_z, ½z + ∂_z†]] [[−½z† + ∂_z, −½z + ∂_z†], [−½z + ∂_z†, −½z† + ∂_z]]`, and the
diagonal matrix of `Ψ_{2p+2}^{(3)} + Ψ_{2p+2}^{(4)}` one with eigenvalue `−(p + 1 + n)` of
`[[½z† + ∂_z, ½z + ∂_z†], [½z + ∂_z†, ½z† + ∂_z]] [[−½z + ∂_z†, −½z† + ∂_z], [−½z† + ∂_z, −½z + ∂_z†]]`
(the paper's `−(p + n)` for `Ψ_{2p}`). -/
theorem hCliffordHermiteFun_matrix_eigen (p : ℕ) :
    opMatApply (!![ℂ𝔸, ℂ𝔹; ℂ𝔹, ℂ𝔸] * !![𝔹, 𝔸; 𝔸, 𝔹])
        !![hCliffordHermiteFunOdd₁ n p, hCliffordHermiteFunOdd₂ n p;
          hCliffordHermiteFunOdd₂ n p, hCliffordHermiteFunOdd₁ n p] =
      (-((p : ℂ) + 1)) • !![hCliffordHermiteFunOdd₁ n p, hCliffordHermiteFunOdd₂ n p;
          hCliffordHermiteFunOdd₂ n p, hCliffordHermiteFunOdd₁ n p] ∧
    opMatApply (!![ℂ𝔹, ℂ𝔸; ℂ𝔸, ℂ𝔹] * !![𝔸, 𝔹; 𝔹, 𝔸])
        !![hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p, 0;
          0, hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p] =
      (-((p : ℂ) + 1 + n)) • !![hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p, 0;
          0, hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p] := by
  have hr := sqrt_two_mul_sqrt_two
  have s2 := sqrt_two_div_two
  have s4 := sqrt_two_div_four
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hCliffordHermiteFun_creation (n := n) p
  obtain ⟨e1, -, e3, e4⟩ := hCliffordHermiteFun_matrix_entries (n := n) p
  obtain ⟨-, f2, -, -⟩ := hCliffordHermiteFun_matrix_entries (n := n) (p + 1)
  have f2' : ℂ𝔸 (hCliffordHermiteFunOdd₁ n (p + 1)) + ℂ𝔹 (hCliffordHermiteFunOdd₂ n (p + 1)) = 0 :=
    (add_comm _ _).trans f2
  have e1' : ℂ𝔸 (hCliffordHermiteFunOdd₂ n (p + 1)) + ℂ𝔹 (hCliffordHermiteFunOdd₁ n (p + 1)) = _ :=
    (add_comm _ _).trans e1
  have k3 : (√2 : ℂ) * (-(√2 * (1 / 2)) * ((p : ℂ) + 1)) = -((p : ℂ) + 1) := by
    linear_combination (-(1 / 2) * ((p : ℂ) + 1)) * hr
  have k4 : (√2 * (1 / 4) : ℂ) * (-2 * √2 * ((p : ℂ) + 1 + n)) = -((p : ℂ) + 1 + n) := by
    linear_combination (-(1 / 2) * ((p : ℂ) + 1 + n)) * hr
  refine ⟨?_, ?_⟩
  · rw [opMatApply_mul, opMatApply_two, opMatApply_two]
    simp only [c1, c2, c3, c4, add_zero, zero_add, ← smul_add, add_comm (hCliffordHermiteFunEven₂ n p),
      map_smul, map_zero, e3, e4, smul_smul, ← s2, k3, Matrix.smul_of, Matrix.smul_cons,
      Matrix.smul_empty]
  · rw [opMatApply_mul, opMatApply_two, opMatApply_two]
    simp only [map_add, c5, c6, c7, c8, map_zero, add_zero, zero_add, map_smul, ← smul_add, e1, e1', f2,
      f2', smul_zero, smul_smul, ← s4, k4, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty]

end Matrix

end CliffordAnalysis
