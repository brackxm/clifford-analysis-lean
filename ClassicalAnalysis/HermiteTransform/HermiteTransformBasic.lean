/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The classical Hermite transform: definitions

The objects of Martens' one-dimensional Hermite transform as [BDeSS03, §2] recalls them, for a
scale `σ > 0` and a sampling period `T > 0`:

* `physHermite n x` — the physicists' Hermite polynomial `Hₙ(x) = (−1)ⁿ e^{x²} dⁿ/dxⁿ e^{−x²}`,
  written `2^{n/2} Heₙ(√2 x)` through mathlib's probabilists' `Heₙ = Polynomial.hermite n`, as in
  `hermiteFunction` of `ClassicalAnalysis/Gaussian/HermiteFunctions.lean`;
* `hermiteWindow σ x` — the Gaussian window `Ṽ^σ(x) = (√π σ)^{−1/2} e^{−x²/(2σ²)}`;
* `hermiteTransformPoly σ n x` — the polynomials `G_n^σ(x) = (2ⁿ n!)^{−1/2} Hₙ(x/σ)`, orthonormal
  for `(Ṽ^σ)²`;
* `hermiteTransformFunction σ n x` — the orthonormal functions `K_n^σ = Ṽ^σ G_n^σ`;
* `hermiteFilter σ n x` — the filter functions `D_n^σ(x) = G_n^σ(−x) (Ṽ^σ(−x))²`;
* `hermiteCoefficient σ L n t` — the Hermite coefficients
  `L_n^σ(t) = ∫ L(x) G_n^σ(x − t) (Ṽ^σ(x − t))² dx`;
* `hermiteWeight σ T x` — the weight function `W̃^σ(x) = ∑_{k ∈ ℤ} Ṽ^σ(x − kT)`;
* `hermitePattern σ T n x` — the pattern functions `Q_n^σ = K_n^σ / W̃^σ`.

The theorems are in `ClassicalAnalysis/HermiteTransform/HermiteTransform.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Polynomial MeasureTheory

namespace ClassicalAnalysis

/-- The physicists' Hermite polynomial `Hₙ(x) = 2^{n/2} Heₙ(√2 x)`, `Heₙ` mathlib's probabilists'
`Polynomial.hermite n`. -/
def physHermite (n : ℕ) (x : ℝ) : ℝ :=
  √2 ^ n * aeval (√2 * x) (hermite n)

/-- The Gaussian window `Ṽ^σ(x) = (√π σ)^{−1/2} e^{−x²/(2σ²)}` of the Hermite transform
[BDeSS03, §2]. -/
def hermiteWindow (σ x : ℝ) : ℝ :=
  (√(√π * σ))⁻¹ * rexp (-(x ^ 2) / (2 * σ ^ 2))

/-- The polynomials `G_n^σ(x) = (2ⁿ n!)^{−1/2} Hₙ(x/σ)`, orthonormal for `(Ṽ^σ)²` [BDeSS03, §2]. -/
def hermiteTransformPoly (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (√(2 ^ n * (n.factorial : ℝ)))⁻¹ * physHermite n (x / σ)

/-- The orthonormal functions `K_n^σ(x) = Ṽ^σ(x) G_n^σ(x)` [BDeSS03, §2]. -/
def hermiteTransformFunction (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  hermiteWindow σ x * hermiteTransformPoly σ n x

/-- The filter functions `D_n^σ(x) = G_n^σ(−x) (Ṽ^σ(−x))²` [BDeSS03, §2]. -/
def hermiteFilter (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  hermiteTransformPoly σ n (-x) * hermiteWindow σ (-x) ^ 2

/-- The Hermite coefficients `L_n^σ(t) = ∫ L(x) G_n^σ(x − t) (Ṽ^σ(x − t))² dx` of a signal `L`
[BDeSS03, (3)], at the window position `t` (`t = kT` in the source). -/
def hermiteCoefficient (σ : ℝ) (L : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x, L x * hermiteTransformPoly σ n (x - t) * hermiteWindow σ (x - t) ^ 2

/-- The weight function `W̃^σ(x) = ∑_{k ∈ ℤ} Ṽ^σ(x − kT)` [BDeSS03, §2]. -/
def hermiteWeight (σ T x : ℝ) : ℝ :=
  ∑' k : ℤ, hermiteWindow σ (x - k * T)

/-- The pattern functions `Q_n^σ(x) = K_n^σ(x) / W̃^σ(x)` [BDeSS03, §2]. -/
def hermitePattern (σ T : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  hermiteTransformFunction σ n x / hermiteWeight σ T x

end ClassicalAnalysis
