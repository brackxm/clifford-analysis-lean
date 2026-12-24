/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselFunction
public import ClassicalAnalysis.Gegenbauer.Basic

/-!
# The Bessel ratio `J̃_μ` and the profiles `H^n_ν`

Clifford-free.  [DBDS11, §§4–5].  The Bessel ratio `J̃_μ(t) = t^{−μ} J_μ(t)` is, as a function of
`q = t²`, the entire function `2^{−μ} Λ_μ(q)` (`besselRatio`, `Λ_μ` the normalized Bessel function
of `ClassicalAnalysis/SpecialFunctions/NormalizedBessel.lean`).  The profiles

`H^n_ν(s, q) = ∑_{ℓ ≤ n/2} n!/(2^ℓ ℓ! (n − 2ℓ)!) s^{n−2ℓ} J̃_{ν−ℓ}(√q)`   (`besselRatioProfile`)

carry every kernel of the class of Clifford–Fourier transforms of [DBDS11]: with `ν = (m − 3)/2`,
`f̃^i_m = −i H^{i−1}_ν`, `f̂^i_m = ± H^i_ν`, `g^i_m = H^i_{ν+1}` (up to `√(π/2)` for even `m`).
Their Gegenbauer–Bessel expansions are those of
`ClassicalAnalysis/SpecialFunctions/BesselGegenbauerExpansion.lean`, with the coefficients
`besselGegenbauerCoeff` and the terms `besselGegenbauerTerm`
`z^{−λ} J_{k+λ}(z) C_k^λ(w)` defined here.

## Main results

* `besselRatio_sq_eq` — `J̃_μ(t) = t^{−μ} J_μ(t)` for `t > 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- **The Bessel ratio** `J̃_μ(√q) = 2^{−μ} Λ_μ(q)`, entire in `q`; for `q = t²`, `t > 0`, it is
`t^{−μ} J_μ(t)` (`besselRatio_sq_eq`). -/
def besselRatio (μ q : ℝ) : ℝ := 2 ^ (-μ) * normalizedBessel μ q

/-- **The profile** `H^n_ν(s, q) = ∑_{ℓ ≤ n/2} n!/(2^ℓ ℓ! (n − 2ℓ)!) s^{n−2ℓ} J̃_{ν−ℓ}(√q)`. -/
def besselRatioProfile (n : ℕ) (ν s q : ℝ) : ℝ :=
  ∑ l ∈ range (n / 2 + 1), (n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)) *
    s ^ (n - 2 * l) * besselRatio (ν - l) q

/-- **The coefficients** `√(2/π) Γ(λ) 2ⁿ (k + λ) Γ((k + n + 1)/2)/Γ((k − n + 1)/2 + λ)` of the
Gegenbauer–Bessel expansion of `H^n_{λ−1/2}`. -/
def besselGegenbauerCoeff (lam : ℝ) (n k : ℕ) : ℝ :=
  √(2 / π) * Gamma lam * 2 ^ n * ((k : ℝ) + lam) * Gamma (((k : ℝ) + n + 1) / 2) /
    Gamma (((k : ℝ) - n + 1) / 2 + lam)

/-- **The Gegenbauer–Bessel term** `z^{−λ} J_{k+λ}(z) C_k^λ(w)`. -/
def besselGegenbauerTerm (lam : ℝ) (k : ℕ) (w z : ℝ) : ℝ :=
  z ^ (-lam) * besselJ ((k : ℝ) + lam) z * (gegenbauerPolynomial lam k).eval w

/-- **`J̃_μ(t) = t^{−μ} J_μ(t)`** for `t > 0`. -/
theorem besselRatio_sq_eq (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    besselRatio μ (t ^ 2) = t ^ (-μ) * besselJ μ t := by
  rw [besselJ_eq_rpow_mul_normalizedBessel μ ht, besselRatio, div_rpow ht.le (by norm_num),
    rpow_neg ht.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : t ^ μ ≠ 0 := (rpow_pos_of_pos ht μ).ne'
  have h2 : (2 : ℝ) ^ μ ≠ 0 := (rpow_pos_of_pos (by norm_num) μ).ne'
  field_simp

end ClassicalAnalysis
