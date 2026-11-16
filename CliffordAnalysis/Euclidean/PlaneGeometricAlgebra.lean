/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureTransfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The geometric algebra `ℝ_{2,0}` of the plane

The library's Clifford algebras are the Euclidean `Cl_{0,n}`, `eⱼ² = −1`.  [BDKD06c] works in the
geometric algebra `ℝ_{2,0}` of the plane, `eⱼ² = 1` (`SigCliffordAlgebra 2 0`).  Here:

* `planeGen`, `planeVec`, `planeBivector` — `e₁`, `e₂`, the vector `x = x₁e₁ + x₂e₂` and
  `e₁₂ = e₁e₂`; `planeGen_mul_self`, `planeGen_one_mul_zero`, `planeBivector_mul_planeBivector` —
  `eⱼ² = 1`, `e₂e₁ = −e₁e₂`, `e₁₂² = −1`; `planeVec_mul_planeVec` — **`xu = x·u + x∧u`**,
  `planeVec_mul_self` — `x² = |x|²`; `planeConj` — the conjugation, `x̄ = −x`.
* `planeSpinor` — the spinors `a + be₁₂ ≅ ℂ`, `exp(αe₁₂) = cos α + sin α e₁₂`
  (`planeSpinor_exp`); `planeVec_eq_gen_mul_spinor` — `x = e₁(x + ye₁₂) = (x − ye₁₂)e₁`, so
  `ω = e₁exp(αe₁₂) = exp(−αe₁₂)e₁`.
* `planeTransfer` — the linear isomorphism `ψ : Cl_{0,2} → ℝ_{2,0}` that is the identity on the
  coordinates of scalars and vectors and changes the sign of the bivector coordinate, the transfer
  `sigTransfer 2` of `Euclidean/SignatureTransfer.lean`;
  `planeTransfer_gen_mul`, `planeTransfer_mul_gen` — **`ψ(eⱼa) = eⱼψ(â)`, `ψ(aeⱼ) = ψ(â)eⱼ`**,
  `â` the grade involution: the dictionary through which the library's theorems on `Cl_{0,2}` are
  read in `ℝ_{2,0}`.

The Dirac operator and the Laplacian of `ℝ_{2,0}`-valued functions are in `Smooth/PlaneDirac.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

/-! ### `ℝ_{2,0}` -/

/-- **The geometric algebra `ℝ_{2,0}` of the plane**, `e₁² = e₂² = 1`. -/
abbrev PlaneAlgebra := SigCliffordAlgebra 2 0

/-- The generator `e_{j+1}` of `ℝ_{2,0}`. -/
def planeGen (j : Fin 2) : PlaneAlgebra := ι (sigQuadraticForm 2 0) (sigVec 2 0 j)

/-- The vector `x = x₁e₁ + x₂e₂` of `ℝ_{2,0}`. -/
def planeVec (x : Fin 2 → ℝ) : PlaneAlgebra := ι (sigQuadraticForm 2 0) (x, 0)

/-- The bivector `e₁₂ = e₁e₂`. -/
def planeBivector : PlaneAlgebra := planeGen 0 * planeGen 1

theorem planeVec_eq_sum (x : Fin 2 → ℝ) : planeVec x = x 0 • planeGen 0 + x 1 • planeGen 1 := by
  have : ((x, 0) : (Fin 2 → ℝ) × (Fin 0 → ℝ)) = x 0 • sigVec 2 0 0 + x 1 • sigVec 2 0 1 := by
    rw [sigVec_zero, sigVec_zero]
    refine Prod.ext (funext fun k => ?_) (Subsingleton.elim _ _)
    fin_cases k <;> simp
  rw [planeVec, this, map_add, map_smul, map_smul, planeGen, planeGen]

/-- **`eⱼ² = 1`.** -/
@[simp]
theorem planeGen_mul_self (j : Fin 2) : planeGen j * planeGen j = 1 := by
  rw [planeGen, ι_sq_scalar, sigQuadraticForm_sigVec_zero, map_one]

/-- **`e₂e₁ = −e₁e₂`.** -/
theorem planeGen_one_mul_zero : planeGen 1 * planeGen 0 = -(planeGen 0 * planeGen 1) :=
  ι_mul_ι_comm_of_isOrtho (sigVec_isOrtho (p := 2) (q := 0) (by decide))

theorem planeGen_mul_self_mul (j : Fin 2) (a : PlaneAlgebra) : planeGen j * (planeGen j * a) = a := by
  rw [← mul_assoc, planeGen_mul_self, one_mul]

theorem planeGen_one_mul_zero_mul (a : PlaneAlgebra) :
    planeGen 1 * (planeGen 0 * a) = -(planeGen 0 * (planeGen 1 * a)) := by
  rw [← mul_assoc, planeGen_one_mul_zero, neg_mul, mul_assoc]

/-- **`e₁₂² = −1`.** -/
@[simp]
theorem planeBivector_mul_planeBivector : planeBivector * planeBivector = -1 := by
  simp only [planeBivector, mul_assoc, planeGen_one_mul_zero_mul, mul_one, mul_neg,
    planeGen_mul_self]

/-- **`xu = x·u + x∧u`**, `x·u = x₁u₁ + x₂u₂`, `x∧u = (x₁u₂ − x₂u₁)e₁₂`. -/
theorem planeVec_mul_planeVec (x u : Fin 2 → ℝ) :
    planeVec x * planeVec u =
      (x 0 * u 0 + x 1 * u 1) • (1 : PlaneAlgebra) + (x 0 * u 1 - x 1 * u 0) • planeBivector := by
  simp only [planeVec_eq_sum, add_mul, mul_add, smul_mul_smul_comm, planeGen_mul_self,
    planeGen_one_mul_zero, planeBivector]
  module

/-- **`x·u = ½(xu + ux)`.** -/
theorem planeVec_dot (x u : Fin 2 → ℝ) :
    (x 0 * u 0 + x 1 * u 1) • (1 : PlaneAlgebra) =
      (1 / 2 : ℝ) • (planeVec x * planeVec u + planeVec u * planeVec x) := by
  rw [planeVec_mul_planeVec, planeVec_mul_planeVec]
  module

/-- **`x∧u = ½(xu − ux)`.** -/
theorem planeVec_wedge (x u : Fin 2 → ℝ) :
    (x 0 * u 1 - x 1 * u 0) • planeBivector =
      (1 / 2 : ℝ) • (planeVec x * planeVec u - planeVec u * planeVec x) := by
  rw [planeVec_mul_planeVec, planeVec_mul_planeVec]
  module

/-- **`x² = |x|²`.** -/
theorem planeVec_mul_self (x : Fin 2 → ℝ) :
    planeVec x * planeVec x = (x 0 ^ 2 + x 1 ^ 2) • (1 : PlaneAlgebra) := by
  rw [planeVec_mul_planeVec, mul_comm (x 1) (x 0), sub_self, zero_smul, add_zero]
  congr 1
  ring

/-- **The conjugation of `ℝ_{2,0}`**, the anti-involution with `ēⱼ = −eⱼ`. -/
def planeConj : PlaneAlgebra →ₗ[ℝ] PlaneAlgebra :=
  (reverse (Q := sigQuadraticForm 2 0)).comp (involute (Q := sigQuadraticForm 2 0)).toLinearMap

theorem planeConj_mul (a b : PlaneAlgebra) : planeConj (a * b) = planeConj b * planeConj a := by
  change reverse (involute (a * b)) = reverse (involute b) * reverse (involute a)
  rw [map_mul, reverse.map_mul]

/-- **`x̄ = −x`.** -/
theorem planeConj_planeVec (x : Fin 2 → ℝ) : planeConj (planeVec x) = -planeVec x := by
  change reverse (involute (planeVec x)) = _
  rw [planeVec, involute_ι, map_neg, reverse_ι]

theorem planeConj_planeGen (j : Fin 2) : planeConj (planeGen j) = -planeGen j := by
  change reverse (involute (planeGen j)) = _
  rw [planeGen, involute_ι, map_neg, reverse_ι]

theorem planeConj_one : planeConj 1 = 1 := by
  change reverse (involute (1 : PlaneAlgebra)) = 1
  rw [map_one, reverse.map_one]

/-! ### The spinors `a + be₁₂` -/

/-- **The spinors** `a + be₁₂ ≅ ℂ`, `a + bi ↦ a + be₁₂`, an algebra map since `e₁₂² = −1`. -/
def planeSpinor : ℂ →ₐ[ℝ] PlaneAlgebra :=
  Complex.lift ⟨planeBivector, planeBivector_mul_planeBivector⟩

theorem planeSpinor_apply (z : ℂ) : planeSpinor z = z.re • (1 : PlaneAlgebra) + z.im • planeBivector := by
  rw [planeSpinor, Complex.lift_apply, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

/-- **`exp(αe₁₂) = cos α + sin α e₁₂`.** -/
theorem planeSpinor_exp (α : ℝ) :
    planeSpinor (Complex.exp (α * Complex.I)) = Real.cos α • (1 : PlaneAlgebra) + Real.sin α • planeBivector := by
  rw [planeSpinor_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem planeGen_zero_mul_planeSpinor (z : ℂ) :
    planeGen 0 * planeSpinor z = planeSpinor ((starRingEnd ℂ) z) * planeGen 0 := by
  simp only [planeSpinor_apply, Complex.conj_re, Complex.conj_im, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul, planeBivector, mul_assoc, planeGen_one_mul_zero, mul_neg,
    planeGen_mul_self_mul]
  module

/-- **`x = e₁(x₁ + x₂e₁₂)`**. -/
theorem planeVec_eq_gen_mul_spinor (x : Fin 2 → ℝ) :
    planeVec x = planeGen 0 * planeSpinor ⟨x 0, x 1⟩ := by
  rw [planeSpinor_apply, planeVec_eq_sum, planeBivector, mul_add, mul_smul_comm, mul_smul_comm,
    mul_one, ← mul_assoc, planeGen_mul_self, one_mul]

/-- **`x = (x₁ − x₂e₁₂)e₁`**. -/
theorem planeVec_eq_spinor_mul_gen (x : Fin 2 → ℝ) :
    planeVec x = planeSpinor ⟨x 0, -x 1⟩ * planeGen 0 := by
  rw [planeVec_eq_gen_mul_spinor, planeGen_zero_mul_planeSpinor]
  rfl

/-- **`x = re₁exp(αe₁₂) = r exp(−αe₁₂)e₁`** at `x = r(cos α, sin α)`. -/
theorem planeVec_polar (r α : ℝ) :
    planeVec ![r * Real.cos α, r * Real.sin α] =
        r • (planeGen 0 * planeSpinor (Complex.exp (α * Complex.I))) ∧
      planeVec ![r * Real.cos α, r * Real.sin α] =
        r • (planeSpinor (Complex.exp (-α * Complex.I)) * planeGen 0) := by
  have h1 : planeVec ![r * Real.cos α, r * Real.sin α] =
      r • (planeGen 0 * planeSpinor (Complex.exp (α * Complex.I))) := by
    rw [planeVec_eq_gen_mul_spinor, planeSpinor_exp, planeSpinor_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, mul_smul_comm, mul_one]
    module
  refine ⟨h1, ?_⟩
  rw [h1, planeGen_zero_mul_planeSpinor, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_mul]

/-! ### The transfer `ψ : Cl_{0,2} → ℝ_{2,0}` -/

local notation "𝐠" => euclideanCliffordGenerator

/-- **The transfer `ψ : Cl_{0,2} → ℝ_{2,0}`**, `e_A ↦ e_A` for `|A| ≤ 1` and `e₁₂ ↦ −e₁₂`: the
transfer `sigTransfer` of `Euclidean/SignatureTransfer.lean` at `n = 2`, through which the
library's `Cl_{0,2}` is read in `ℝ_{2,0}`. -/
abbrev planeTransfer : EuclideanCliffordAlgebra 2 ≃ₗ[ℝ] PlaneAlgebra := sigTransfer 2

@[simp]
theorem planeTransfer_gen (j : Fin 2) : planeTransfer (𝐠 j) = planeGen j := sigTransfer_gen j

theorem involute_gen (j : Fin 2) : involute (𝐠 j) = -𝐠 j := involute_ι _

/-- **`ψ(eⱼa) = eⱼψ(â)`** (`sigTransfer_gen_mul`). -/
theorem planeTransfer_gen_mul (j : Fin 2) (a : EuclideanCliffordAlgebra 2) :
    planeTransfer (𝐠 j * a) = planeGen j * planeTransfer (involute a) :=
  sigTransfer_gen_mul j a

/-- **`ψ(aeⱼ) = ψ(â)eⱼ`** (`sigTransfer_mul_gen`). -/
theorem planeTransfer_mul_gen (j : Fin 2) (a : EuclideanCliffordAlgebra 2) :
    planeTransfer (a * 𝐠 j) = planeTransfer (involute a) * planeGen j :=
  sigTransfer_mul_gen j a

@[simp]
theorem planeTransfer_gen_zero_mul_one :
    planeTransfer (𝐠 0 * 𝐠 1) = -(planeGen 0 * planeGen 1) := by
  rw [planeTransfer_gen_mul, involute_gen, map_neg, planeTransfer_gen, mul_neg]

theorem gen_one_mul_zero : 𝐠 1 * 𝐠 0 = -(𝐠 0 * 𝐠 1 : EuclideanCliffordAlgebra 2) :=
  eq_neg_of_add_eq_zero_left ((standardCliffordFrame 2).gen_anticommute (i := 1) (j := 0)
    (by decide))

/-! ### The powers `(x + ye₁₂)ⁿ` -/

/-- `(x + ye₁₂)ⁿ = rⁿ exp(nαe₁₂)` at `x + iy = r e^{iα}`. -/
theorem planeSpinor_pow_polar (n : ℕ) (r α : ℝ) :
    planeSpinor (⟨r * Real.cos α, r * Real.sin α⟩ ^ n) =
      r ^ n • (Real.cos (n * α) • (1 : PlaneAlgebra) + Real.sin (n * α) • planeBivector) := by
  have h : (⟨r * Real.cos α, r * Real.sin α⟩ : ℂ) = (r : ℝ) • Complex.exp (α * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [h, smul_pow, ← Complex.exp_nat_mul, map_smul, ← mul_assoc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, planeSpinor_exp]

/-- `(a + be₁₂)e₁ = ae₁ − be₂`. -/
theorem planeSpinor_mul_gen_zero (z : ℂ) : planeSpinor z * planeGen 0 = planeVec ![z.re, -z.im] := by
  rw [planeVec_eq_sum, planeSpinor_apply, planeBivector]
  simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc, planeGen_one_mul_zero, mul_neg,
    planeGen_mul_self_mul, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, smul_neg]

/-- `x(a + be₁₂)e₁ = (z̄w̄)`, `z = x + iy`, `w = a + bi`: a vector times a vector is a spinor. -/
theorem planeVec_mul_spinor_mul_gen (x : Fin 2 → ℝ) (w : ℂ) :
    planeVec x * (planeSpinor w * planeGen 0) =
      planeSpinor ((starRingEnd ℂ) (⟨x 0, x 1⟩ * w)) := by
  rw [planeVec_eq_gen_mul_spinor, mul_assoc, ← mul_assoc (planeSpinor _), ← map_mul,
    ← mul_assoc, planeGen_zero_mul_planeSpinor, mul_assoc, planeGen_mul_self, mul_one]

/-- `a + be₁₂ = (ae₁ − be₂)e₁`: a spinor is a vector times `e₁`. -/
theorem planeSpinor_eq_vec_mul_gen_zero (w : ℂ) :
    planeSpinor w = planeVec ![w.re, -w.im] * planeGen 0 := by
  rw [← planeSpinor_mul_gen_zero, mul_assoc, planeGen_mul_self, mul_one]

/-- `ψ⁻¹(e₁₂) = −e₁e₂` has no scalar coordinate, so `1` and `e₁₂` are independent. -/
theorem planeTransfer_symm_planeBivector :
    planeTransfer.symm planeBivector = -(𝐠 0 * 𝐠 1) := by
  rw [LinearEquiv.symm_apply_eq, map_neg, planeTransfer_gen_zero_mul_one, neg_neg, planeBivector]

theorem planeAlgebra_one_ne_zero : (1 : PlaneAlgebra) ≠ 0 := by
  intro h
  have h1 := congrArg (fun a => (euclideanCliffordBasis 2).repr (planeTransfer.symm a) ∅) h
  simp only [map_zero, Finsupp.zero_apply] at h1
  rw [show planeTransfer.symm 1 = 1 by rw [LinearEquiv.symm_apply_eq, sigTransfer_one],
    euclideanCliffordBasis_repr_one_eq_single] at h1
  simp at h1

/-- `1` and `e₁₂` are independent: `(c e₁₂)² = −c² ≠ 1`. -/
theorem planeAlgebra_one_ne_smul_planeBivector (c : ℝ) : (1 : PlaneAlgebra) ≠ c • planeBivector := by
  intro h
  have h2 : (1 : PlaneAlgebra) = -(c ^ 2) • 1 := by
    calc (1 : PlaneAlgebra) = (c • planeBivector) * (c • planeBivector) := by rw [← h, mul_one]
      _ = -(c ^ 2) • 1 := by
        rw [smul_mul_smul_comm, planeBivector_mul_planeBivector, smul_neg, ← neg_smul, sq]
  have h3 : (1 + c ^ 2) • (1 : PlaneAlgebra) = 0 := by
    rw [show (1 + c ^ 2) • (1 : PlaneAlgebra) = 1 - (-(c ^ 2)) • 1 by module, ← h2, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · nlinarith [sq_nonneg c]
  · exact planeAlgebra_one_ne_zero h4

theorem planeBivector_ne_zero : planeBivector ≠ 0 := by
  intro h
  exact planeAlgebra_one_ne_smul_planeBivector 0 (by rw [zero_smul]; exact
    (by simpa [h] using planeBivector_mul_planeBivector.symm))

/-- **`e₁e₂ + e₁e₂ ≠ 0`**: the printed relation `e₁e₂ + e₁e₂ = 0` fails (`e₁e₂ + e₂e₁ = 0`). -/
theorem planeGen_mul_add_self_ne_zero : planeGen 0 * planeGen 1 + planeGen 0 * planeGen 1 ≠ 0 := by
  rw [← two_smul ℝ, ← planeBivector]
  exact smul_ne_zero two_ne_zero planeBivector_ne_zero

/-- **`(x + ye₁₂)² ≠ r² exp(αe₁₂)`**: at `x + iy = i` (`r = 1`, `α = π/2`), `(e₁₂)² = −1` while
`exp(π/2 e₁₂) = e₁₂`. -/
theorem not_planeSpinor_sq_polar_printed :
    ¬ ∀ r α : ℝ, planeSpinor (⟨r * Real.cos α, r * Real.sin α⟩ ^ 2) =
      r ^ 2 • (Real.cos α • (1 : PlaneAlgebra) + Real.sin α • planeBivector) := by
  intro h
  have h1 := h 1 (Real.pi / 2)
  rw [planeSpinor_pow_polar] at h1
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, one_pow, one_smul, zero_smul, zero_add,
    Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.cos_pi, Real.sin_pi] at h1
  exact planeAlgebra_one_ne_smul_planeBivector (-1) (by rw [neg_smul, ← h1]; simp)

/-! ### The numerators `S_{p+1}` and `ωS_{p+1}` -/

/-- **`xP + Px = 2(x·P)`** in `ℝ_{2,0}`: with `x·P_p = (p + 1)S_{p+1}` (Euler, `P_p = ∂S_{p+1}`),
`S_{p+1} = (xP_p + P_px)/(2(p + 1))`. -/
theorem planeVec_mul_add_mul_planeVec (x u : Fin 2 → ℝ) :
    planeVec x * planeVec u + planeVec u * planeVec x =
      (2 * (x 0 * u 0 + x 1 * u 1)) • (1 : PlaneAlgebra) := by
  rw [planeVec_mul_planeVec, planeVec_mul_planeVec]
  module

/-- **`xPx + |x|²P = 2(x·P)x`** in `ℝ_{2,0}`: `xS_{p+1} = (xP_px + |x|²P_p)/(2(p + 1))`. -/
theorem planeVec_mul_mul_add (x u : Fin 2 → ℝ) :
    planeVec x * planeVec u * planeVec x + (x 0 ^ 2 + x 1 ^ 2) • planeVec u =
      (2 * (x 0 * u 0 + x 1 * u 1)) • planeVec x := by
  rw [planeVec_mul_planeVec, planeVec_eq_sum x, planeVec_eq_sum u]
  simp only [add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, planeBivector, mul_assoc,
    planeGen_mul_self_mul, planeGen_one_mul_zero, mul_neg,
    planeGen_mul_self, mul_one, smul_add]
  module

/-- **The printed `S_{p+1} = −(xP_p + P_px)/(2(p + 1))` fails** in `ℝ_{2,0}` (it is the sign of
`Cl_{0,m}`): for `S₂ = x₁x₂`, `P₁ = x₂e₁ + x₁e₂` at `x = (1, 1)`, `S = 1` while the right-hand
side is `−1`. -/
theorem not_planeScalar_numerator_printed :
    ¬ ((1 * 1 : ℝ) • (1 : PlaneAlgebra) =
      (-(1 / (2 * (1 + 1)) : ℝ)) • (planeVec ![1, 1] * planeVec ![1, 1] +
        planeVec ![1, 1] * planeVec ![1, 1])) := by
  rw [planeVec_mul_add_mul_planeVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
  intro h
  norm_num at h
  have h2 : (2 : ℝ) • (1 : PlaneAlgebra) = 0 := by
    rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel 1
  exact planeAlgebra_one_ne_smul_planeBivector 0 (by
    rw [zero_smul]; exact (smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- **The printed `xS_{p+1} = −(xP_px − |x|²P_p)/(2(p + 1))` fails** in `ℝ_{2,0}`: for `S₂ = x₁x₂`,
`P₁ = x₂e₁ + x₁e₂` at `x = (1, 1)` the right-hand side vanishes, the left-hand side is `x ≠ 0`. -/
theorem not_planeVector_numerator_printed :
    ¬ ((1 * 1 : ℝ) • planeVec ![1, 1] =
      (-(1 / (2 * (1 + 1)) : ℝ)) • (planeVec ![1, 1] * planeVec ![1, 1] * planeVec ![1, 1] -
        ((1 : ℝ) ^ 2 + 1 ^ 2) • planeVec ![1, 1])) := by
  have h := planeVec_mul_mul_add ![1, 1] ![1, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [show planeVec ![1, 1] * planeVec ![1, 1] * planeVec ![1, 1] =
    (2 * (1 * 1 + 1 * 1) : ℝ) • planeVec ![1, 1] - ((1 : ℝ) ^ 2 + 1 ^ 2) • planeVec ![1, 1] by
    rw [← h]; abel]
  intro h'
  have hv : planeVec ![1, 1] = 0 := by
    have : (1 : ℝ) • planeVec ![1, 1] = 0 := by
      rw [← sub_eq_zero.2 h']; module
    simpa using this
  have := congrArg (fun a => a * a) hv
  simp only [planeVec_mul_self, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  exact planeAlgebra_one_ne_smul_planeBivector 0 (by
    rw [zero_smul]; exact (smul_eq_zero.1 this).resolve_left (by norm_num))

/-! ### The kernels `xP_p(x)/|x|^{2p+2}` -/

/-- **`xP_p(x)/|x|^{2p+2}` is homogeneous of degree `−p − 1`, `Fp xP_p(x)/r^{2p+3}` of degree
`−p − 2`**: for `a > 0`, `|ax|^{−q}(ax)P_p(ax) = a^{p+1−q}|x|^{−q}xP_p(x)`. -/
theorem planeVec_mul_homogeneous {p : ℕ} {P : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hP : ∀ k (t : ℝ) x, P k (t • x) = t ^ p * P k x) (q : ℝ) {a : ℝ} (ha : 0 < a) (x : Fin 2 → ℝ) :
    ((a • x) 0 ^ 2 + (a • x) 1 ^ 2) ^ (-q / 2) • (planeVec (a • x) * ∑ k, P k (a • x) • planeGen k) =
      a ^ ((p : ℝ) + 1 - q) •
        ((x 0 ^ 2 + x 1 ^ 2) ^ (-q / 2) • (planeVec x * ∑ k, P k x • planeGen k)) := by
  have hv : planeVec (a • x) = a • planeVec x := by
    rw [planeVec, planeVec, show ((a • x, 0) : (Fin 2 → ℝ) × (Fin 0 → ℝ)) = a • (x, 0) by simp,
      map_smul]
  have hn : (a • x) 0 ^ 2 + (a • x) 1 ^ 2 = a ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hpow : (a ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) ^ (-q / 2) = a ^ (-q) * (x 0 ^ 2 + x 1 ^ 2) ^ (-q / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 2; push_cast; ring
  have hs : ∑ k, P k (a • x) • planeGen k = a ^ p • ∑ k, P k x • planeGen k := by
    rw [Finset.smul_sum]; simp [hP, smul_smul]
  rw [hn, hpow, hv, hs, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [show (p : ℝ) + 1 - q = -q + 1 + p by ring, Real.rpow_add ha, Real.rpow_add ha, Real.rpow_one,
    Real.rpow_natCast]
  ring

end CliffordAnalysis
