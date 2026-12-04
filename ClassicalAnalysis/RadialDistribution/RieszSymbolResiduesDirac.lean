/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RieszSymbolResidues
public import ClassicalAnalysis.RadialDistribution.HessianTraceCoordMul

/-!
# The residues of `(−iy)^α` at `−m − 2j − 1` are derivatives of `Δ^jδ`

[DSS92, III.5.2, (5.12), p. 351]: `(−iy) Δ^{j+1}δ = (−2(j + 1))(−i∂)^{2j+1}δ`, so that "for `m`
even, the residues at `α = −m − l`, `l ∈ ℕ`, may be expressed as Dirac-derivatives of `δ`". On
the coefficients `y_k φ` of the vector part of `(−iy)^α`, the residue (5.10) at
`−m − 2(j + 1) + 1 = −m − 2j − 1` is `c_{j+1} Δ^{j+1}(y_k φ)(0)`, and
`Δ^{j+1}(y_k φ)(0) = 2(j + 1) ∂_k Δ^jφ(0)` (`hessianTrace_iterate_coord_mul_zero`).

* `tendsto_mul_rieszG_mul_radialPowerCont_sub_one_coord_mul_succ` — **the residue as a
  derivative of `Δ^jδ`**: for `m` even and `2j + 2 < N`,
  `(α + m + 2j + 1) G(α) ⟨ρ^{α−1}, y_k φ⟩ → A_m Γ(m/2)/(2 · 4^j j! Γ(m/2 + j + 1)) ∂_k Δ^jφ(0)`
  as `α → −m − 2j − 1`.

## Deviations from the source

The source writes the residue as `(−2j)(−i∂)^{2j−1}δ`, a distribution; here its coefficients are
paired with one test function at a time, `∂_k Δ^jφ(0)` standing for the `k`-th component of the
Dirac derivative, the sign and the power of `−i` of `(−i∂)^{2j+1} = (−i∂)(−Δ)^j` being left to
that reading.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-- **The residue of the vector part at `−m − 2j − 1` as a derivative of `Δ^jδ`**
([DSS92, III.5.2, (5.10), (5.12), p. 351]): for `m` even and `2j + 2 < N`,
`(α + m + 2j + 1) G(α) ⟨ρ^{α−1}, y_k φ⟩ → A_m Γ(m/2)/(2 · 4^j j! Γ(m/2 + j + 1)) ∂_k Δ^jφ(0)` as
`α → −m − 2j − 1`. -/
theorem tendsto_mul_rieszG_mul_radialPowerCont_sub_one_coord_mul_succ (a b : ℤ) (hm : 0 < m)
    (hme : Even m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : Fin m) {N j : ℕ}
    (hN : 2 * (j + 1) < N) :
    Tendsto (fun α : ℂ => (α + m + 2 * (j + 1 : ℕ) - 1) *
        (rieszG a b α * radialPowerCont m (fun y => y k * φ y) N (α - 1)))
      (𝓝[≠] (1 - ((m : ℂ) + 2 * (j + 1 : ℕ))))
      (𝓝 (((sphereMeasure m).real univ * Real.Gamma (m / 2) /
        (2 * 4 ^ j * j.factorial * Real.Gamma (m / 2 + (j + 1 : ℕ))) *
          coordDeriv k (hessianTrace^[j] φ) 0 : ℝ) : ℂ)) := by
  have hψ : ContDiff ℝ ∞ fun y : EuclideanPoint m => y k * φ y :=
    (contDiff_apply ℝ (fun _ => ℝ) k).mul hφ
  have h := tendsto_mul_rieszG_mul_radialPowerCont_sub_one_odd hψ hcs.mul_left a b hm hme hN
  rw [hessianTrace_iterate_coord_mul_zero hφ k j] at h
  convert h using 3
  have hΓ : Real.Gamma ((m : ℝ) / 2 + (j + 1 : ℕ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

end ClassicalAnalysis
