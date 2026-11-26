/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.HarmonicPolynomial
public import Mathlib.Analysis.Complex.Basic
public import ClassicalAnalysis.Algebra.Complexification

/-!
# Complex polynomials as complexified real polynomials

`ℂ[x₁, …, xₙ] = ℝ[x₁, …, xₙ] ⊕ i ℝ[x₁, …, xₙ]` coefficientwise: the real-linear maps
`polyRe`, `polyIm` take real and imaginary parts of the coefficients, `polyOfReal` is
`MvPolynomial.map (algebraMap ℝ ℂ)`, and `p = polyOfReal (polyRe p) + i polyOfReal (polyIm p)`
(`polyOfReal_polyRe_add_I_smul`).  The parts commute with the derivations, hence with the
Laplacian, and preserve degrees, so the complex harmonics are the complexified real ones:
`p ∈ H_k(ℂ) ↔ Re p, Im p ∈ H_k(ℝ)` (`mem_harmonicSubmodule_iff_polyRe_polyIm`).

This is the coefficientwise form of the complexification of `ClassicalAnalysis/Algebra/
Complexification.lean`: under mathlib's `MvPolynomial.algebraTensorAlgebra`,
`ℂ ⊗_ℝ ℝ[x] ≃ ℂ[x]`, `polyRe`, `polyIm` are `complexifyRe`, `complexifyIm`. The scalar harmonic
theory (`HarmonicDirectSum.lean`, `HermitianFischer.lean`) works in `ℂ[x]` itself, with its
complex derivations and Hermitian Fischer product, so it keeps this form; the Clifford-valued
spinor theory, whose spaces are not polynomial rings over `ℂ`, uses the tensor form.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

variable {σ : Type*}

/-- The real parts of the coefficients. -/
def polyRe : MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap Complex.reLm ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- The imaginary parts of the coefficients. -/
def polyIm : MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap Complex.imLm ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- A real polynomial as a complex one, `MvPolynomial.map (algebraMap ℝ ℂ)`, as a real-linear
map. -/
def polyOfReal : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℂ where
  toFun := map (algebraMap ℝ ℂ)
  map_add' := map_add _
  map_smul' c a := by
    ext α
    simp [coeff_map, Complex.real_smul]

/-- The coefficients of `polyRe p` are the real parts; true by `rfl`. -/
@[simp] theorem coeff_polyRe (p : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    (polyRe p).coeff α = (p.coeff α).re :=
  rfl

/-- The coefficients of `polyIm p` are the imaginary parts; true by `rfl`. -/
@[simp] theorem coeff_polyIm (p : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    (polyIm p).coeff α = (p.coeff α).im :=
  rfl

/-- `polyOfReal` is `MvPolynomial.map (algebraMap ℝ ℂ)`; true by `rfl`. -/
theorem polyOfReal_apply (a : MvPolynomial σ ℝ) : polyOfReal a = map (algebraMap ℝ ℂ) a :=
  rfl

/-- The coefficients of `polyOfReal a` are those of `a`, read in `ℂ`. -/
@[simp] theorem coeff_polyOfReal (a : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    (polyOfReal a).coeff α = (a.coeff α : ℂ) :=
  coeff_map _ _ _

/-- The real part of a real polynomial is itself. -/
@[simp] theorem polyRe_polyOfReal (a : MvPolynomial σ ℝ) : polyRe (polyOfReal a) = a := by
  ext α
  simp

/-- A real polynomial has imaginary part `0`. -/
@[simp] theorem polyIm_polyOfReal (a : MvPolynomial σ ℝ) : polyIm (polyOfReal a) = 0 := by
  ext α
  simp

/-- `Re (i p) = −Im p`. -/
@[simp] theorem polyRe_I_smul (p : MvPolynomial σ ℂ) : polyRe (Complex.I • p) = -polyIm p := by
  ext α
  simp

/-- `Im (i p) = Re p`. -/
@[simp] theorem polyIm_I_smul (p : MvPolynomial σ ℂ) : polyIm (Complex.I • p) = polyRe p := by
  ext α
  simp

/-- **`p = Re p + i Im p`.** -/
theorem polyOfReal_polyRe_add_I_smul (p : MvPolynomial σ ℂ) :
    polyOfReal (polyRe p) + Complex.I • polyOfReal (polyIm p) = p := by
  ext α
  simp [Complex.ext_iff]

/-- `Re (a + i b) = a` for real `a`, `b`. -/
@[simp] theorem polyRe_polyOfReal_add_I_smul (a b : MvPolynomial σ ℝ) :
    polyRe (polyOfReal a + Complex.I • polyOfReal b) = a := by
  simp

/-- `Im (a + i b) = b` for real `a`, `b`. -/
@[simp] theorem polyIm_polyOfReal_add_I_smul (a b : MvPolynomial σ ℝ) :
    polyIm (polyOfReal a + Complex.I • polyOfReal b) = b := by
  simp

/-- Two complex polynomials with the same real and imaginary parts are equal. -/
theorem eq_of_polyRe_eq_of_polyIm_eq {p q : MvPolynomial σ ℂ} (hre : polyRe p = polyRe q)
    (him : polyIm p = polyIm q) : p = q := by
  rw [← polyOfReal_polyRe_add_I_smul p, ← polyOfReal_polyRe_add_I_smul q, hre, him]

/-- Conjugating the coefficients keeps the real part. -/
@[simp] theorem polyRe_map_conj (p : MvPolynomial σ ℂ) :
    polyRe (map (starRingEnd ℂ) p) = polyRe p := by
  ext α
  simp [coeff_map]

/-- Conjugating the coefficients negates the imaginary part. -/
@[simp] theorem polyIm_map_conj (p : MvPolynomial σ ℂ) :
    polyIm (map (starRingEnd ℂ) p) = -polyIm p := by
  ext α
  simp [coeff_map]

/-- `∂ᵢ` commutes with the real part. -/
theorem pderiv_polyRe (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i (polyRe p) = polyRe (pderiv i p) := by
  classical
  ext α
  simp [coeff_pderiv]

/-- `∂ᵢ` commutes with the imaginary part. -/
theorem pderiv_polyIm (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i (polyIm p) = polyIm (pderiv i p) := by
  classical
  ext α
  simp [coeff_pderiv]

/-- `∂ᵢ` commutes with complexification. -/
theorem pderiv_polyOfReal (i : σ) (a : MvPolynomial σ ℝ) :
    pderiv i (polyOfReal a) = polyOfReal (pderiv i a) :=
  pderiv_map

/-- The real part of a homogeneous polynomial is homogeneous of the same degree. -/
theorem isHomogeneous_polyRe {k : ℕ} {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous k) :
    (polyRe p).IsHomogeneous k := fun α hα =>
  hp fun h => hα (by rw [coeff_polyRe, h, Complex.zero_re])

/-- The imaginary part of a homogeneous polynomial is homogeneous of the same
degree. -/
theorem isHomogeneous_polyIm {k : ℕ} {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous k) :
    (polyIm p).IsHomogeneous k := fun α hα =>
  hp fun h => hα (by rw [coeff_polyIm, h, Complex.zero_im])

/-! ### Harmonic polynomials -/

variable {n : ℕ}

/-- `Δ` commutes with the real part. -/
theorem polyLaplacian_polyRe (p : MvPolynomial (Fin n) ℂ) :
    polyLaplacian ℝ n (polyRe p) = polyRe (polyLaplacian ℂ n p) := by
  simp [polyLaplacian_apply, pderiv_polyRe, map_sum]

/-- `Δ` commutes with the imaginary part. -/
theorem polyLaplacian_polyIm (p : MvPolynomial (Fin n) ℂ) :
    polyLaplacian ℝ n (polyIm p) = polyIm (polyLaplacian ℂ n p) := by
  simp [polyLaplacian_apply, pderiv_polyIm, map_sum]

/-- `Δ` commutes with complexification. -/
theorem polyLaplacian_polyOfReal (a : MvPolynomial (Fin n) ℝ) :
    polyLaplacian ℂ n (polyOfReal a) = polyOfReal (polyLaplacian ℝ n a) := by
  simp [polyLaplacian_apply, pderiv_polyOfReal, map_sum]

/-- The real part of a complex harmonic is a real harmonic. -/
theorem polyRe_mem_harmonicSubmodule {k : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : p ∈ harmonicSubmodule ℂ n k) : polyRe p ∈ harmonicSubmodule ℝ n k := by
  rw [mem_harmonicSubmodule] at hp ⊢
  exact ⟨isHomogeneous_polyRe hp.1, by rw [polyLaplacian_polyRe, hp.2, map_zero]⟩

/-- The imaginary part of a complex harmonic is a real harmonic. -/
theorem polyIm_mem_harmonicSubmodule {k : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : p ∈ harmonicSubmodule ℂ n k) : polyIm p ∈ harmonicSubmodule ℝ n k := by
  rw [mem_harmonicSubmodule] at hp ⊢
  exact ⟨isHomogeneous_polyIm hp.1, by rw [polyLaplacian_polyIm, hp.2, map_zero]⟩

/-- A real polynomial is a complex harmonic iff it is a real one. -/
theorem polyOfReal_mem_harmonicSubmodule_iff {k : ℕ} {a : MvPolynomial (Fin n) ℝ} :
    polyOfReal a ∈ harmonicSubmodule ℂ n k ↔ a ∈ harmonicSubmodule ℝ n k := by
  refine ⟨fun h => by simpa using polyRe_mem_harmonicSubmodule h, fun h => ?_⟩
  rw [mem_harmonicSubmodule] at h ⊢
  exact ⟨h.1.map _, by rw [polyLaplacian_polyOfReal, h.2, map_zero]⟩

/-- **The complex harmonics are the complexified real ones**: `p ∈ H_k(ℂ)` iff its real and
imaginary parts are in `H_k(ℝ)`. -/
theorem mem_harmonicSubmodule_iff_polyRe_polyIm {k : ℕ} {p : MvPolynomial (Fin n) ℂ} :
    p ∈ harmonicSubmodule ℂ n k ↔
      polyRe p ∈ harmonicSubmodule ℝ n k ∧ polyIm p ∈ harmonicSubmodule ℝ n k := by
  refine ⟨fun h => ⟨polyRe_mem_harmonicSubmodule h, polyIm_mem_harmonicSubmodule h⟩,
    fun ⟨h1, h2⟩ => ?_⟩
  rw [← polyOfReal_polyRe_add_I_smul p]
  exact add_mem (polyOfReal_mem_harmonicSubmodule_iff.mpr h1)
    (Submodule.smul_mem _ _ (polyOfReal_mem_harmonicSubmodule_iff.mpr h2))

/-- `dim H_k ≤ 1` for `k = 0` or `n ≤ 1`, over any field. -/
theorem finrank_harmonicSubmodule_le_one {K : Type*} [Field K] {k : ℕ} (h : k = 0 ∨ n ≤ 1) :
    Module.finrank K (harmonicSubmodule K n k) ≤ 1 := by
  refine (Submodule.finrank_mono (inf_le_left : harmonicSubmodule K n k ≤ _)).trans ?_
  rw [finrank_homogeneousSubmodule]
  rcases h with rfl | h
  · simp
  · interval_cases n
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        omega
    · simp

end ClassicalAnalysis
