/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselTransform
public import ClassicalAnalysis.SpecialFunctions.BesselRatioProfile

/-!
# The kernels of the class of Clifford–Fourier transforms

[DBDS11, (4.6), (5.3)].  On `ℝᵐ` (`E = EuclideanSpace ℝ (Fin m)`), with `s = ⟨x, y⟩`,
`q = |x ∧ y|²` (`wedgeNormSq`) and the profiles `H^n_ν(s, q)` of
`ClassicalAnalysis/SpecialFunctions/BesselRatioProfile.lean`, the kernels of [DBDS11] are, for
`ν = (m − 3)/2` and `i = 0, …, m − 2`,

`K(x, y) = a f̃ + b f̂ + (x ∧ y) a g`,  `f̃ = −i H^{i−1}_ν`, `f̂ = H^i_ν`, `g = H^i_{ν+1}`

(`cfClassKernelOf a b i ν`), with `a = √(π/2)`, `b = (−1)^{m/2+i} √(π/2)` for even `m`
(`cfClassKernelEven`, the paper's `K^i_{+,m}` of (4.6)) and `a = e_i`, `b = (−1)^{(m+1)/2+i} I ē_i`
for odd `m` (`cfClassKernelOdd`, (5.3)).  The kernel `K^i_{−,m}(x, y) = K^i_{+,m}(x, −y)ᶜ` uses
the pointwise complex conjugation `cliffordCoordConj` of `ℂ_m`, and the integral transform
`(2π)^{−m/2} ∫ K(x, y) f(x) dV(x)` is `cfClassTransform`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The pointwise complex conjugation** `λᶜ` of `ℂ_m = ℂ ⊗ ℝ_{0,m}`, `(λ_A)_A ↦ (λ̄_A)_A`. -/
def cliffordCoordConj (v : CliffordCoordVec m) : CliffordCoordVec m :=
  WithLp.toLp 2 fun A => conj (v A)

theorem cliffordCoordConj_apply (v : CliffordCoordVec m) (A : Finset (Fin m)) :
    cliffordCoordConj v A = conj (v A) := rfl

/-- **The kernel** `a f̃ + b f̂ + (x ∧ y) a g` with `f̃ = −i H^{i−1}_ν`, `f̂ = H^i_ν`,
`g = H^i_{ν+1}` at `(s, q) = (⟨x, y⟩, |x ∧ y|²)`. -/
def cfClassKernelOf (a b : ℂ) (i : ℕ) (ν : ℝ) (p : E × E) : CliffordCoordVec m :=
  (a * ((-(i : ℝ) * besselRatioProfile (i - 1) ν ⟪p.1, p.2⟫ (wedgeNormSq p.1 p.2) : ℝ) : ℂ) +
      b * ((besselRatioProfile i ν ⟪p.1, p.2⟫ (wedgeNormSq p.1 p.2) : ℝ) : ℂ)) • cliffordC m 1 +
    (a * ((besselRatioProfile i (ν + 1) ⟪p.1, p.2⟫ (wedgeNormSq p.1 p.2) : ℝ) : ℂ)) •
      cliffordC m (euclideanWedge p.1 p.2)

variable (m) in
/-- **[DBDS11, (4.6)]**: the kernel `K^i_{+,m} = f̃^i_m + f̂^i_m + (x ∧ y) g^i_m` of even dimension,
`a = √(π/2)`, `b = (−1)^{m/2+i} √(π/2)`, `ν = (m − 3)/2`. -/
def cfClassKernelEven (i : ℕ) : E × E → CliffordCoordVec m :=
  cfClassKernelOf ((√(π / 2) : ℝ) : ℂ) (((-1) ^ (m / 2 + i) * √(π / 2) : ℝ) : ℂ) i
    (((m : ℝ) - 3) / 2)

variable (m) in
/-- **[DBDS11, (5.3)]**: the kernel `K^i_{+,m} = e_i f̃^i_m + I ē_i f̂^i_m + (x ∧ y) e_i g^i_m` of
odd
dimension, `f̂^i_m` carrying the sign `(−1)^{(m+1)/2+i}`, `ν = (m − 3)/2`. -/
def cfClassKernelOdd (i : ℕ) (e : ℂ) : E × E → CliffordCoordVec m :=
  cfClassKernelOf e (((-1) ^ ((m + 1) / 2 + i) : ℝ) * (Complex.I * conj e)) i (((m : ℝ) - 3) / 2)

/-- **`K_−(x, y) = K_+(x, −y)ᶜ`** [DBDS11, (2.9), §6]. -/
def cfClassKernelMinus (K : E × E → CliffordCoordVec m) (p : E × E) : CliffordCoordVec m :=
  cliffordCoordConj (K (p.1, -p.2))

variable (m) in
/-- **The integral transform** `(2π)^{−m/2} ∫ K(x, y) f(x) dV(x)` with the kernel `K`. -/
def cfClassTransform (K : E × E → CliffordCoordVec m) (f : E → CliffordCoordVec m) (y : E) :
    CliffordCoordVec m :=
  fourierBesselConst m • ∫ x, cliffordCoordMul (K (x, y)) (f x)

end CliffordAnalysis
