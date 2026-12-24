/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HarmonicPotentialChain
public import CliffordAnalysis.Euclidean.ComplexClifford

/-!
# The Clifford–Heaviside functions `ψ± = ½(1 ± ē₀iω)` and the rotator `ē₀α`

In `ℝ_{0,m+1}`, with `ē₀ = −e₀` (`conjGenZero`) and a unit vector `ω = ξ/|ξ|` of `ℝᵐ = span(e₁, …, eₘ)`
(`spatialVec`), the bivector `J = ē₀ω` (`ezeroSignum`) squares to `−1` (`ezeroSignum_mul_self`).
In `ℂ ⊗ ℝ_{0,m+1}`, `K = iJ` squares to `1`, and the **Clifford–Heaviside functions** of
[BDKD10, (30)] are `ψ± = ½(1 ± ē₀iω)` (`heavisideEzeroPos`, `heavisideEzeroNeg`):

* `heavisideEzero_relations` — `ψ±² = ψ±`, `ψ+ψ− = ψ−ψ+ = 0`, `ψ+ + ψ− = 1`, `ψ+ − ψ− = ē₀iω`, and
  `(iē₀ω)ψ± = ±ψ±`; `i e₀ ω ψ± = ∓ψ±` with the unbarred `e₀` (`unbarred_mul_heavisideEzeroPos`);
* `cosh_sub_sinh_mul_heavisideEzero` — [BDKD10, (45)]: `exp(−ix₀ē₀y) = ch(x₀|y|) − sh(x₀|y|)K` acts on
  `ψ±` as `e^{∓x₀|y|}`;
* `inv_pow_tmul_mul_heavisideEzero` — [BDKD10, (64), (65)]: `ψ+/(x₀ − it)ᵏ = ψ+/(x₀ + tē₀ω)ᵏ` and
  `ψ−/(x₀ + it)ᵏ = ψ−/(x₀ + tē₀ω)ᵏ`, from `iψ± = ∓ē₀ωψ±`.

The rotator of [BDKD10, §2.5]: `ℂ →ₐ[ℝ] ℝ_{0,m+1}`, `i ↦ ē₀α` (`ezeroSignumLift`, mathlib's
`Complex.lift`), reads `exp(−(ē₀α)θ)` as the image of `e^{−iθ}`; then (`planeWave_signals`)
`cos θ − (ē₀α) sin θ = exp(−(ē₀α)θ)`, `sin θ + (ē₀α) cos θ = (ē₀α) exp(−(ē₀α)θ)` and
`(1 + i ē₀α) e^{iθ} = (1 + i ē₀α) exp(−(ē₀α)θ)` in `ℂ ⊗ ℝ_{0,m+1}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (m + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

variable (m) in
/-- **`ē₀ω`**, `ω = ξ/|ξ|` the vector `∑ⱼ ωⱼ e_{j+1}`. -/
def ezeroSignum (ξ : 𝔼) : Cl := conjGenZero m * ι (spatialVec (‖ξ‖⁻¹ • ξ))

/-- **`(ē₀ω)² = −1`**, `ξ ≠ 0`. -/
theorem ezeroSignum_mul_self {ξ : 𝔼} (hξ : ξ ≠ 0) : ezeroSignum m ξ * ezeroSignum m ξ = -1 := by
  have h1 : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  rw [ezeroSignum, mul_assoc, spatialVec_mul_conjGenZero_mul_spatialVec, h1, one_pow,
    one_smul, conjGenZero_mul_self]

variable (m) in
/-- **The Clifford–Heaviside function `ψ+ = ½(1 + ē₀iω)`**. -/
def heavisideEzeroPos (ξ : 𝔼) : ℂ ⊗[ℝ] Cl := (2⁻¹ : ℂ) • (1 + Complex.I ⊗ₜ ezeroSignum m ξ)

variable (m) in
/-- **The Clifford–Heaviside function `ψ− = ½(1 − ē₀iω)`**. -/
def heavisideEzeroNeg (ξ : 𝔼) : ℂ ⊗[ℝ] Cl := (2⁻¹ : ℂ) • (1 - Complex.I ⊗ₜ ezeroSignum m ξ)

/-- `(iē₀ω)² = 1`. -/
private theorem iSignum_mul_self {ξ : 𝔼} (hξ : ξ ≠ 0) :
    (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) * (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ezeroSignum_mul_self hξ, Complex.I_mul_I, tmul_neg, neg_tmul,
    neg_neg, Algebra.TensorProduct.one_def]

/-- **The relations of `ψ±`**: `ψ±² = ψ±`, `ψ+ψ− = ψ−ψ+ = 0`, `ψ+ + ψ− = 1`, `ψ+ − ψ− = ē₀iω`,
`(iē₀ω)ψ± = ±ψ±`, `ξ ≠ 0`. -/
theorem heavisideEzero_relations {ξ : 𝔼} (hξ : ξ ≠ 0) :
    heavisideEzeroPos m ξ * heavisideEzeroPos m ξ = heavisideEzeroPos m ξ ∧
      heavisideEzeroNeg m ξ * heavisideEzeroNeg m ξ = heavisideEzeroNeg m ξ ∧
      heavisideEzeroPos m ξ * heavisideEzeroNeg m ξ = 0 ∧
      heavisideEzeroNeg m ξ * heavisideEzeroPos m ξ = 0 ∧
      heavisideEzeroPos m ξ + heavisideEzeroNeg m ξ = 1 ∧
      heavisideEzeroPos m ξ - heavisideEzeroNeg m ξ = Complex.I ⊗ₜ ezeroSignum m ξ ∧
      (Complex.I ⊗ₜ ezeroSignum m ξ) * heavisideEzeroPos m ξ = heavisideEzeroPos m ξ ∧
      (Complex.I ⊗ₜ ezeroSignum m ξ) * heavisideEzeroNeg m ξ = -heavisideEzeroNeg m ξ := by
  have hK := iSignum_mul_self hξ
  unfold heavisideEzeroPos heavisideEzeroNeg
  set K := Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hK]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> module

/-- **With the unbarred `e₀`**: `(i e₀ ω) ψ+ = −ψ+`, as `e₀ω = −ē₀ω`. -/
theorem unbarred_mul_heavisideEzeroPos {ξ : 𝔼} (hξ : ξ ≠ 0) :
    (Complex.I ⊗ₜ[ℝ] (ι (standardBasisVector 0) * ι (spatialVec (‖ξ‖⁻¹ • ξ)))) * heavisideEzeroPos m ξ =
      -heavisideEzeroPos m ξ := by
  have h : ι (standardBasisVector 0) * ι (spatialVec (‖ξ‖⁻¹ • ξ)) = -ezeroSignum m ξ := by
    rw [ezeroSignum, conjGenZero, cliffordConj_ι, neg_mul, neg_neg]
  have h' : (Complex.I ⊗ₜ[ℝ] (-ezeroSignum m ξ) : ℂ ⊗[ℝ] Cl) = -(Complex.I ⊗ₜ ezeroSignum m ξ) :=
    eq_neg_of_add_eq_zero_left (by rw [← tmul_add, neg_add_cancel, tmul_zero])
  rw [h, h']
  exact (neg_mul _ _).trans (congrArg _ (heavisideEzero_relations hξ).2.2.2.2.2.2.1)

/-- `ψ+ ≠ 0`. -/
private theorem heavisideEzeroPos_ne_zero (ξ : 𝔼) : heavisideEzeroPos m ξ ≠ 0 := by
  intro h
  rw [heavisideEzeroPos, smul_eq_zero, inv_eq_zero] at h
  refine h.elim (fun h2 => two_ne_zero h2) fun h1 => ?_
  have := congrArg complexTensorRe h1
  rw [Algebra.TensorProduct.one_def, complexTensorRe_apply, map_zero] at this
  exact one_ne_zero this

/-- **The relation `i e₀ ω ψ± = ±ψ±` with the unbarred `e₀` fails**: at `m = 1`, `ξ = e₁`,
`(i e₀ ω) ψ+ = −ψ+ ≠ ψ+`. -/
theorem unbarred_mul_heavisideEzeroPos_ne :
    ¬ ∀ (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)), ξ ≠ 0 →
      (Complex.I ⊗ₜ[ℝ] (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0) *
        CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (spatialVec (‖ξ‖⁻¹ • ξ)))) *
          heavisideEzeroPos m ξ = heavisideEzeroPos m ξ := by
  intro h
  have hξ : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by simp
  have h1 := h 1 _ hξ
  rw [unbarred_mul_heavisideEzeroPos hξ] at h1
  refine heavisideEzeroPos_ne_zero (m := 1) (EuclideanSpace.single 0 1) ?_
  have h2 : (2 : ℂ) • heavisideEzeroPos 1 (EuclideanSpace.single 0 1) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable (m) in
/-- **`ℂ →ₐ[ℝ] ℝ_{0,m+1}`, `i ↦ ē₀α`**, `α = ξ/|ξ|`: `exp(−(ē₀α)θ)` is the image of `e^{−iθ}`. -/
def ezeroSignumLift {ξ : 𝔼} (hξ : ξ ≠ 0) : ℂ →ₐ[ℝ] Cl :=
  Complex.lift ⟨ezeroSignum m ξ, ezeroSignum_mul_self hξ⟩

/-- **The analytic signals of a plane wave** [BDKD10, §2.5]: with `J = ē₀α`, `exp(−Jθ)` the image of
`e^{−iθ}` under `i ↦ J`, `cos θ − J sin θ = exp(−Jθ)`, `sin θ + J cos θ = J exp(−Jθ)`, and
`(1 + iJ) e^{iθ} = (1 + iJ) exp(−Jθ)` in `ℂ ⊗ ℝ_{0,m+1}`. -/
theorem planeWave_signals {ξ : 𝔼} (hξ : ξ ≠ 0) (θ : ℝ) :
    Real.cos θ • (1 : Cl) - Real.sin θ • ezeroSignum m ξ =
        ezeroSignumLift m hξ (Complex.exp (-(θ * Complex.I))) ∧
      Real.sin θ • (1 : Cl) + Real.cos θ • ezeroSignum m ξ =
        ezeroSignum m ξ * ezeroSignumLift m hξ (Complex.exp (-(θ * Complex.I))) ∧
      (1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) * (Complex.exp (θ * Complex.I) ⊗ₜ[ℝ] (1 : Cl)) =
        (1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) *
          ((1 : ℂ) ⊗ₜ[ℝ] ezeroSignumLift m hξ (Complex.exp (-(θ * Complex.I)))) := by
  have hJ := ezeroSignum_mul_self hξ
  have he : ezeroSignumLift m hξ (Complex.exp (-(θ * Complex.I))) =
      Real.cos θ • (1 : Cl) - Real.sin θ • ezeroSignum m ξ := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    simp [ezeroSignumLift, Complex.lift_apply, Algebra.smul_def, sub_eq_add_neg, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]
  refine ⟨he.symm, ?_, ?_⟩
  · rw [he, mul_sub, mul_smul_comm, mul_smul_comm, hJ, mul_one]
    module
  · have key : (1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) * ((1 : ℂ) ⊗ₜ[ℝ] ezeroSignum m ξ) =
        (1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) * ((-Complex.I) ⊗ₜ[ℝ] (1 : Cl)) := by
      rw [add_mul, add_mul, one_mul, one_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, hJ, mul_one, mul_neg, Complex.I_mul_I, neg_neg, tmul_neg,
        neg_tmul]
      abel
    have hc : Complex.exp (θ * Complex.I) ⊗ₜ[ℝ] (1 : Cl) =
        Real.cos θ • ((1 : ℂ) ⊗ₜ[ℝ] (1 : Cl)) + Real.sin θ • (Complex.I ⊗ₜ[ℝ] (1 : Cl)) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_tmul, ← Complex.real_smul,
        ← smul_tmul', show ((Real.cos θ : ℂ)) = Real.cos θ • (1 : ℂ) by simp, ← smul_tmul']
    rw [he, tmul_sub, tmul_smul, tmul_smul, mul_sub, mul_smul_comm, mul_smul_comm, key, hc, mul_add,
      mul_smul_comm, mul_smul_comm]
    have h' : ((-Complex.I) ⊗ₜ[ℝ] (1 : Cl) : ℂ ⊗[ℝ] Cl) = -(Complex.I ⊗ₜ 1) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_tmul, neg_add_cancel, zero_tmul])
    have h'' : (1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) * ((-Complex.I) ⊗ₜ[ℝ] (1 : Cl)) =
        -((1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) * (Complex.I ⊗ₜ[ℝ] (1 : Cl))) := by
      rw [h']; exact mul_neg (1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ : ℂ ⊗[ℝ] Cl) (Complex.I ⊗ₜ[ℝ] (1 : Cl))
    rw [h'', smul_neg, sub_neg_eq_add]

/-- **[BDKD10, (45)]**: `exp(−ix₀ē₀y) = ch(x₀|y|) − sh(x₀|y|) iē₀ω` (`K = iē₀ω`, `K² = 1`, `y = |y|ω`)
acts on `ψ±` as `e^{∓x₀|y|}`: `(ch s − sh s K)ψ+ = e^{−s}ψ+`, `(ch s − sh s K)ψ− = e^{s}ψ−`. -/
theorem cosh_sub_sinh_mul_heavisideEzero {ξ : 𝔼} (hξ : ξ ≠ 0) (s : ℝ) :
    (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) * (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) = 1 ∧
      (Real.cosh s • (1 : ℂ ⊗[ℝ] Cl) - Real.sinh s • (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ)) *
          heavisideEzeroPos m ξ = Real.exp (-s) • heavisideEzeroPos m ξ ∧
      (Real.cosh s • (1 : ℂ ⊗[ℝ] Cl) - Real.sinh s • (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ)) *
          heavisideEzeroNeg m ξ = Real.exp s • heavisideEzeroNeg m ξ := by
  have h := heavisideEzero_relations (m := m) hξ
  refine ⟨iSignum_mul_self hξ, ?_, ?_⟩
  · rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h.2.2.2.2.2.2.1, ← sub_smul,
      Real.cosh_sub_sinh]
  · rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h.2.2.2.2.2.2.2, smul_neg, sub_neg_eq_add,
      ← add_smul, Real.cosh_add_sinh]

/-- `(x₀ + tē₀ω)(x₀ − tē₀ω) = x₀² + t²`. -/
private theorem add_smul_ezeroSignum_mul {ξ : 𝔼} (hξ : ξ ≠ 0) (x₀ t : ℝ) :
    (x₀ • (1 : Cl) + t • ezeroSignum m ξ) * (x₀ • (1 : Cl) - t • ezeroSignum m ξ) =
      (x₀ ^ 2 + t ^ 2) • (1 : Cl) := by
  have hJ := ezeroSignum_mul_self hξ
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
  module

/-- `1 ⊗ (x₀ + tē₀ω)` acts on `ψ±` as the scalar `x₀ ∓ ti`. -/
private theorem tmul_add_smul_mul_heavisideEzero {ξ : 𝔼} (hξ : ξ ≠ 0) (x₀ t : ℝ) :
    ((1 : ℂ) ⊗ₜ[ℝ] (x₀ • (1 : Cl) + t • ezeroSignum m ξ)) * heavisideEzeroPos m ξ =
        (((x₀ : ℂ) - t * Complex.I) ⊗ₜ[ℝ] (1 : Cl)) * heavisideEzeroPos m ξ ∧
      ((1 : ℂ) ⊗ₜ[ℝ] (x₀ • (1 : Cl) + t • ezeroSignum m ξ)) * heavisideEzeroNeg m ξ =
        (((x₀ : ℂ) + t * Complex.I) ⊗ₜ[ℝ] (1 : Cl)) * heavisideEzeroNeg m ξ := by
  have h := heavisideEzero_relations (m := m) hξ
  set K : ℂ ⊗[ℝ] Cl := Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ
  have hz : ∀ (a b : ℝ) (c : ℂ), ((a : ℂ) + b * c) ⊗ₜ[ℝ] (1 : Cl) =
      a • (1 : ℂ ⊗[ℝ] Cl) + b • (c ⊗ₜ[ℝ] (1 : Cl)) := by
    intro a b c
    rw [add_tmul, show (a : ℂ) = a • (1 : ℂ) by simp, show (b : ℂ) * c = b • c by simp,
      ← smul_tmul', ← smul_tmul', Algebra.TensorProduct.one_def]
  have hadd : (1 : ℂ) ⊗ₜ[ℝ] (x₀ • (1 : Cl) + t • ezeroSignum m ξ) =
      x₀ • (1 : ℂ ⊗[ℝ] Cl) + t • ((1 : ℂ) ⊗ₜ[ℝ] ezeroSignum m ξ) := by
    rw [tmul_add, tmul_smul, tmul_smul, Algebra.TensorProduct.one_def]
  have hJP : ((1 : ℂ) ⊗ₜ[ℝ] ezeroSignum m ξ) * heavisideEzeroPos m ξ =
      ((-Complex.I) ⊗ₜ[ℝ] (1 : Cl)) * heavisideEzeroPos m ξ := by
    have e : (1 : ℂ) ⊗ₜ[ℝ] ezeroSignum m ξ = ((-Complex.I) ⊗ₜ[ℝ] (1 : Cl)) * K := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, neg_mul, Complex.I_mul_I, neg_neg]
    rw [e, mul_assoc, h.2.2.2.2.2.2.1]
  have hJN : ((1 : ℂ) ⊗ₜ[ℝ] ezeroSignum m ξ) * heavisideEzeroNeg m ξ =
      (Complex.I ⊗ₜ[ℝ] (1 : Cl)) * heavisideEzeroNeg m ξ := by
    have e : (1 : ℂ) ⊗ₜ[ℝ] ezeroSignum m ξ =
        (Complex.I ⊗ₜ[ℝ] (1 : Cl)) * ((-Complex.I) ⊗ₜ[ℝ] ezeroSignum m ξ) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_neg, Complex.I_mul_I, neg_neg]
    have h0 : ((-Complex.I) ⊗ₜ[ℝ] ezeroSignum m ξ) * heavisideEzeroNeg m ξ +
        K * heavisideEzeroNeg m ξ = 0 := by
      rw [← add_mul, ← add_tmul, neg_add_cancel, zero_tmul, zero_mul]
    rw [e, mul_assoc, eq_neg_of_add_eq_zero_left h0, h.2.2.2.2.2.2.2, neg_neg]
  constructor
  · rw [show (x₀ : ℂ) - t * Complex.I = x₀ + t * (-Complex.I) by ring, hz, hadd]
    simp only [add_mul, smul_mul_assoc, hJP]
  · rw [hz, hadd]
    simp only [add_mul, smul_mul_assoc, hJN]

/-- **[BDKD10, (64), (65)]**: `ψ+/(x₀ − it)ᵏ = ψ+/(x₀ + tē₀ω)ᵏ` and `ψ−/(x₀ + it)ᵏ = ψ−/(x₀ + tē₀ω)ᵏ`,
from `iψ+ = −ē₀ωψ+`, `iψ− = ē₀ωψ−`: the scalar `(x₀ ∓ it)^{−k}` against the inverse of
`(x₀ + tē₀ω)ᵏ` in `ℝ_{0,m+1}` (`Ring.inverse`, `0` at `x₀ = t = 0`), `ξ ≠ 0`. -/
theorem inv_pow_tmul_mul_heavisideEzero {ξ : 𝔼} (hξ : ξ ≠ 0) (x₀ t : ℝ) (k : ℕ) :
    ((((x₀ : ℂ) - t * Complex.I) ^ k)⁻¹ ⊗ₜ[ℝ] (1 : Cl)) * heavisideEzeroPos m ξ =
        ((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse ((x₀ • (1 : Cl) + t • ezeroSignum m ξ) ^ k)) *
          heavisideEzeroPos m ξ ∧
      ((((x₀ : ℂ) + t * Complex.I) ^ k)⁻¹ ⊗ₜ[ℝ] (1 : Cl)) * heavisideEzeroNeg m ξ =
        ((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse ((x₀ • (1 : Cl) + t • ezeroSignum m ξ) ^ k)) *
          heavisideEzeroNeg m ξ := by
  set u : Cl := x₀ • 1 + t • ezeroSignum m ξ
  have hc : ∀ (c : ℂ) (a : ℂ ⊗[ℝ] Cl), (c ⊗ₜ[ℝ] (1 : Cl)) * a = a * (c ⊗ₜ[ℝ] (1 : Cl)) := by
    intro c a
    induction a using TensorProduct.inductionOn with
    | tmul z y => rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm c z, one_mul, mul_one]
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  have hpow : ∀ (c : ℂ) (ψ : ℂ ⊗[ℝ] Cl), ((1 : ℂ) ⊗ₜ[ℝ] u) * ψ = (c ⊗ₜ[ℝ] (1 : Cl)) * ψ →
      ((1 : ℂ) ⊗ₜ[ℝ] u) * ψ = ψ * ((1 : ℂ) ⊗ₜ[ℝ] u) →
      ((1 : ℂ) ⊗ₜ[ℝ] (u ^ k)) * ψ = ((c ^ k) ⊗ₜ[ℝ] (1 : Cl)) * ψ := by
    intro c ψ h1 h2
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (1 : ℂ) ⊗ₜ[ℝ] (u ^ k * u) = ((1 : ℂ) ⊗ₜ[ℝ] (u ^ k)) * ((1 : ℂ) ⊗ₜ[ℝ] u) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [pow_succ, e, mul_assoc, h1, ← mul_assoc, ← hc c, mul_assoc, ih, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ']
  have key : ∀ (c : ℂ) (ψ : ℂ ⊗[ℝ] Cl), ((1 : ℂ) ⊗ₜ[ℝ] u) * ψ = (c ⊗ₜ[ℝ] (1 : Cl)) * ψ →
      ((1 : ℂ) ⊗ₜ[ℝ] u) * ψ = ψ * ((1 : ℂ) ⊗ₜ[ℝ] u) →
      (c = 0 ↔ x₀ = 0 ∧ t = 0) →
      (((c ^ k)⁻¹) ⊗ₜ[ℝ] (1 : Cl)) * ψ = ((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse (u ^ k)) * ψ := by
    intro c ψ h1 h2 hc0
    by_cases h00 : x₀ = 0 ∧ t = 0
    · have hu : u = 0 := by simp [u, h00.1, h00.2]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [hu, hc0.2 h00, zero_pow hk.ne']
    · have hc1 : c ≠ 0 := fun h => h00 (hc0.1 h)
      have hpos : x₀ ^ 2 + t ^ 2 ≠ 0 := by
        rcases not_and_or.1 h00 with h | h
        · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
        · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
      have hJ := ezeroSignum_mul_self hξ
      have hu : IsUnit u := by
        refine ⟨⟨u, (x₀ ^ 2 + t ^ 2)⁻¹ • (x₀ • 1 - t • ezeroSignum m ξ), ?_, ?_⟩, rfl⟩
        · rw [mul_smul_comm, add_smul_ezeroSignum_mul hξ, smul_smul, inv_mul_cancel₀ hpos, one_smul]
        · rw [smul_mul_assoc]
          simp only [u, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
          rw [show x₀ • (x₀ • (1 : Cl) - t • ezeroSignum m ξ) + t • (x₀ • ezeroSignum m ξ - t • -1) =
              (x₀ ^ 2 + t ^ 2) • (1 : Cl) by module, smul_smul, inv_mul_cancel₀ hpos, one_smul]
      have hv : Ring.inverse (u ^ k) * u ^ k = 1 := Ring.inverse_mul_cancel _ (hu.pow k)
      have e := hpow c ψ h1 h2
      calc (((c ^ k)⁻¹) ⊗ₜ[ℝ] (1 : Cl)) * ψ
          = (((c ^ k)⁻¹) ⊗ₜ[ℝ] (1 : Cl)) * (((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse (u ^ k)) *
              (((1 : ℂ) ⊗ₜ[ℝ] (u ^ k)) * ψ)) := by
            rw [← mul_assoc ((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse (u ^ k)), Algebra.TensorProduct.tmul_mul_tmul,
              one_mul, hv, ← Algebra.TensorProduct.one_def, one_mul]
        _ = (((c ^ k)⁻¹) ⊗ₜ[ℝ] (1 : Cl)) * (((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse (u ^ k)) *
              (((c ^ k) ⊗ₜ[ℝ] (1 : Cl)) * ψ)) := by rw [e]
        _ = ((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse (u ^ k)) * ((((c ^ k)⁻¹) ⊗ₜ[ℝ] (1 : Cl)) *
              (((c ^ k) ⊗ₜ[ℝ] (1 : Cl)) * ψ)) := by rw [← mul_assoc, hc, mul_assoc]
        _ = ((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse (u ^ k)) * ψ := by
            rw [← mul_assoc (((c ^ k)⁻¹) ⊗ₜ[ℝ] (1 : Cl)), Algebra.TensorProduct.tmul_mul_tmul,
              inv_mul_cancel₀ (pow_ne_zero _ hc1), mul_one, ← Algebra.TensorProduct.one_def, one_mul]
  have hcommP : ((1 : ℂ) ⊗ₜ[ℝ] u) * heavisideEzeroPos m ξ = heavisideEzeroPos m ξ * ((1 : ℂ) ⊗ₜ[ℝ] u) := by
    simp only [heavisideEzeroPos, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, u, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, ezeroSignum_mul_self hξ]
  have hcommN : ((1 : ℂ) ⊗ₜ[ℝ] u) * heavisideEzeroNeg m ξ = heavisideEzeroNeg m ξ * ((1 : ℂ) ⊗ₜ[ℝ] u) := by
    simp only [heavisideEzeroNeg, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, u, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, ezeroSignum_mul_self hξ]
  have hz : ∀ s : ℝ, ((x₀ : ℂ) + s * Complex.I = 0) ↔ x₀ = 0 ∧ s = 0 := fun s => by
    constructor
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl⟩; simp
  refine ⟨key _ _ (tmul_add_smul_mul_heavisideEzero hξ x₀ t).1 hcommP ?_,
    key _ _ (tmul_add_smul_mul_heavisideEzero hξ x₀ t).2 hcommN (hz t)⟩
  rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, hz, neg_eq_zero]

end CliffordAnalysis
