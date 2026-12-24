/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularSecondCauchy

/-!
# The comparator challenge: [BPbm]

Generated from `CliffordAnalysis/Literature/BrackxPincket1984BochnerMartinelli.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Set

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BPbm

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[BPbm, Proposition 2.1], pp. 6–7**: in `ℝ^{m+k+2} ∖ {0}`,
`ω_{m+k+2} D_y K₁ = (k+1)/|(x, y)|^{m+k+2} − (m+k+2)|y|²/|(x, y)|^{m+k+4}`. -/
theorem proposition_2_1_one {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : ckBMRadiusSq p ≠ 0) :
    ckPointDirac (fun y => ckBMKernelOne (p.1, y)) p.2 =
      algebraMap ℝ _ ((ckBMArea n)⁻¹ * (2 * (-((n : ℝ) + 1)) *
        ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) * euclideanNormSq p.2 +
          ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1)))) := sorry

/-- **[BPbm, Proposition 2.1], p. 7**: in `ℝ^{m+k+2} ∖ {0}`,
`ω_{m+k+2} K₂ D_x = (m+1)/|(x, y)|^{m+k+2} − (m+k+2)|x|²/|(x, y)|^{m+k+4}`. -/
theorem proposition_2_1_two {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : ckBMRadiusSq p ≠ 0) :
    ckPointRightDirac (fun x => ckBMKernelTwo (x, p.2)) p.1 =
      algebraMap ℝ _ ((ckBMArea n)⁻¹ * (2 * (-((n : ℝ) + 1)) *
        ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) * euclideanNormSq p.1 +
          ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1)))) := sorry

/-- **[BPbm, Proposition 2.1], p. 6**: in `ℝ^{m+k+2} ∖ {0}`, `dk = dk₁ + dk₂ = 0`:
`D_y K₁ + K₂ D_x = 0`. -/
theorem proposition_2_1 {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : ckBMRadiusSq p ≠ 0) :
    ckPointDirac (fun y => ckBMKernelOne (p.1, y)) p.2 +
      ckPointRightDirac (fun x => ckBMKernelTwo (x, p.2)) p.1 = 0 := sorry

/-- **[BPbm, Lemma 2.2], p. 7** (Stokes), on a ball: for `f, g, h, k ∈ C¹(Ω; A)`,
`∫_{∂M} (f ν̃_y g + h ν̃_x k) dS = ∫_M ((f D_y) g + f (D_y g) + (h D_x) k + h (D_x k)) dx dy`. -/
theorem lemma_2_2 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f g h k : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) (hg : ContDiffOn ℝ 1 (fun q => 𝔈 n (g q)) Ω)
    (hh : ContDiffOn ℝ 1 (fun q => 𝔈 n (h q)) Ω) (hk : ContDiffOn ℝ 1 (fun q => 𝔈 n (k q)) Ω) :
    ∫ w, R ^ (n + 1 + n) • 𝔈 n
        (f (c + R • ckBMSplit w) * ckParavectorPoint (ckBMSplit w).2 * g (c + R • ckBMSplit w) +
          h (c + R • ckBMSplit w) * ckParavectorPoint (ckBMSplit w).1 * k (c + R • ckBMSplit w))
        ∂sphereMeasure (n + 1 + (n + 1)) =
      ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n
        (ckPointRightDirac (fun v => f (q.1, v)) q.2 * g q +
          f q * ckPointDirac (fun v => g (q.1, v)) q.2 +
          ckPointRightDirac (fun u => h (u, q.2)) q.1 * k q +
          h q * ckPointDirac (fun u => k (u, q.2)) q.1) := sorry

/-- **[BPbm, Theorem 2.3], pp. 7–8** (Bochner–Martinelli), on a ball: for `f ∈ C¹(Ω; A)`,
`∫_{∂M} (f ν̃_v K₁(u − x, v − y) + K₂(u − x, v − y) ν̃_u f) dS
 − ∫_M ((f D_v) K₁(u − x, v − y) + K₂(u − x, v − y)(D_u f)) du dv` is `f(x, y)` in `M̊` and `0` in
`Ω ∖ M`. -/
theorem theorem_2_3 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (hzS : ckBMRadiusSq (z - c) ≠ R ^ 2) :
    ckBMFlux c R f z - ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n
        (ckPointRightDirac (fun v => f (q.1, v)) q.2 * ckBMKernelOne (q - z) +
          ckBMKernelTwo (q - z) * ckPointDirac (fun u => f (u, q.2)) q.1) =
      if ckBMRadiusSq (z - c) < R ^ 2 then 𝔈 n (f z) else 0 := sorry

/-- **[BPbm, Theorem 3.1], p. 9** (the second Cauchy integral formula): if `f` is biregular in
`Ω`, then `∫_{∂M} (f ν̃_v K₁(u − x, v − y) + K₂(u − x, v − y) ν̃_u f) dS` is `f(x, y)` in `M̊` and
`0` in `Ω ∖ M`. -/
theorem theorem_3_1 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (hzS : ckBMRadiusSq (z - c) ≠ R ^ 2) :
    ckBMFlux c R f z = if ckBMRadiusSq (z - c) < R ^ 2 then 𝔈 n (f z) else 0 := sorry

/-- **[BPbm, Proposition 3.2], pp. 9–10** (mean value theorem): if `f` is biregular in `Ω` and
`B̄((a, b), R) ⊆ Ω`, then
`f(a, b) = ((m+k+2)/(ω_{m+k+2} R^{m+k+2})) ∫_{B((a, b), R)} f(u, v) du dv`. -/
theorem proposition_3_2 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω) :
    𝔈 n (f c) = ((n + 1 + (n + 1) : ℕ) / (ckBMArea n * R ^ (n + 1 + (n + 1)))) •
      ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n (f q) := sorry

/-- **[BPbm, Proposition 3.3], p. 11**: in distributional sense `dk = δ dx ∧ dy`:
`−∫ ((φ D_y) K₁ + K₂ (D_x φ)) dx dy = φ(0, 0)` for every test function `φ`. -/
theorem proposition_3_3
    {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ ∞ (fun q => 𝔈 n (φ q))) (hφc : HasCompactSupport φ) :
    -∫ q, 𝔈 n (ckPointRightDirac (fun v => φ (q.1, v)) q.2 * ckBMKernelOne q +
        ckBMKernelTwo q * ckPointDirac (fun u => φ (u, q.2)) q.1) = 𝔈 n (φ 0) := sorry

end CliffordAnalysis.Comparator.BPbm
