/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularSecondCauchy

/-!
# [BPbm]: A Bochner–Martinelli formula for the biregular functions of Clifford analysis

F. Brackx and W. Pincket, "A Bochner–Martinelli formula for the biregular functions of Clifford
analysis," *Complex Variables: Theory and Application* 4(1), 39–48, 1984 (Zbl 0535.30043,
doi:10.1080/17476938408814090); read from the typescript, 15 pp., Rijksuniversiteit Gent, which
cites [BP86] as to appear.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting is [BP84]'s (`Literature/BrackxPincket1985HartogsTheorems.lean`): `A = Cl_{0,n}`,
`D_x`, `D_y` the CK operators on the left (`ckPointDirac`) and on the right (`ckPointRightDirac`);
the kernels `K₁ = ȳ/(ω_{m+k+2}|(x, y)|^{m+k+2})` (`ckBMKernelOne`) and
`K₂ = x̄/(ω_{m+k+2}|(x, y)|^{m+k+2})` (`ckBMKernelTwo`).

Where the formal statement departs from the paper:

* `m = k = n`, as in `Literature/BrackxPincket1985HartogsTheorems.lean`;
* Proposition 2.1's `dk₁ = (D_y K₁) dx ∧ dy`, `dk₂ = (K₂ D_x) dx ∧ dy` and `dk = 0` are stated
  through the coefficients: the explicit real values of `D_y K₁` and `K₂ D_x` of its proof, and
  `D_y K₁ + K₂ D_x = 0`, in `ℝ^{m+k+2} ∖ {0}`;
* Lemma 2.2 and Theorem 2.3 are stated on balls `M`, `|(u, v) − c| ≤ R`, with the forms
  `(−1)^{m+1} dx ∧ dσ_y` and `dσ_x ∧ dy` on the sphere read as `ν̃_y dS` and `ν̃_x dS`
  (`ckBMFlux`), and `C¹(Ω; A)` as `C¹` jointly; in Theorem 2.3 the point is any point off `∂M`,
  `(x, y) ∈ Ω` not being needed; the distribution `dk` of Proposition 3.3 acts on test functions of
  class `C^∞` with compact support;
* Proposition 3.2 is stated for `n ≥ 1`.  The paper's biregular functions are `C¹` in each
  variable separately; the proof of Theorem 3.1 applies Theorem 2.3, which asks `C¹` jointly,
  through the Hartogs theorem [BP84, Theorem 2.4] (a biregular function is real-analytic), as here.
  In Theorem 3.1 the point is any point off `∂M`, `(x, y) ∈ Ω` not being needed.  Proposition 3.2
  is proved from the harmonicity of `f` in all `2n + 2` variables and the mean value over balls, not
  from Theorem 3.1.  Not stated: Theorem 1.1, recalled from [BP86, Remark (ii) of §4]
  (`Literature/BrackxPincket1986BiregularSeries.lean`), and §4, whose expansions (4.1)–(4.2) need the coefficients of the
  harmonic expansion of `|(u, v) − (x, y)|^{−(m+k)}`.

Each declaration's docstring gives the page. This file is [BPbm]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BPbm

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[BPbm, Proposition 2.1], pp. 6–7**: in `ℝ^{m+k+2} ∖ {0}`,
`ω_{m+k+2} D_y K₁ = (k+1)/|(x, y)|^{m+k+2} − (m+k+2)|y|²/|(x, y)|^{m+k+4}`. -/
theorem proposition_2_1_one {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : ckBMRadiusSq p ≠ 0) :
    ckPointDirac (fun y => ckBMKernelOne (p.1, y)) p.2 =
      algebraMap ℝ _ ((ckBMArea n)⁻¹ * (2 * (-((n : ℝ) + 1)) *
        ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) * euclideanNormSq p.2 +
          ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1)))) :=
  ckPointDirac_ckBMKernelOne hp

/-- **[BPbm, Proposition 2.1], p. 7**: in `ℝ^{m+k+2} ∖ {0}`,
`ω_{m+k+2} K₂ D_x = (m+1)/|(x, y)|^{m+k+2} − (m+k+2)|x|²/|(x, y)|^{m+k+4}`. -/
theorem proposition_2_1_two {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : ckBMRadiusSq p ≠ 0) :
    ckPointRightDirac (fun x => ckBMKernelTwo (x, p.2)) p.1 =
      algebraMap ℝ _ ((ckBMArea n)⁻¹ * (2 * (-((n : ℝ) + 1)) *
        ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) * euclideanNormSq p.1 +
          ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1)))) :=
  ckPointRightDirac_ckBMKernelTwo hp

/-- **[BPbm, Proposition 2.1], p. 6**: in `ℝ^{m+k+2} ∖ {0}`, `dk = dk₁ + dk₂ = 0`:
`D_y K₁ + K₂ D_x = 0`. -/
theorem proposition_2_1 {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : ckBMRadiusSq p ≠ 0) :
    ckPointDirac (fun y => ckBMKernelOne (p.1, y)) p.2 +
      ckPointRightDirac (fun x => ckBMKernelTwo (x, p.2)) p.1 = 0 :=
  ckPointDirac_ckBMKernelOne_add_ckPointRightDirac_ckBMKernelTwo hp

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
          h q * ckPointDirac (fun u => k (u, q.2)) q.1) :=
  ckBMStokes hΩ hR hsub hf hg hh hk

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
      if ckBMRadiusSq (z - c) < R ^ 2 then 𝔈 n (f z) else 0 :=
  ckBMFlux_sub_integral hΩ hR hsub hf z hzS

/-- **[BPbm, Theorem 3.1], p. 9** (the second Cauchy integral formula): if `f` is biregular in
`Ω`, then `∫_{∂M} (f ν̃_v K₁(u − x, v − y) + K₂(u − x, v − y) ν̃_u f) dS` is `f(x, y)` in `M̊` and
`0` in `Ω ∖ M`. -/
theorem theorem_3_1 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (hzS : ckBMRadiusSq (z - c) ≠ R ^ 2) :
    ckBMFlux c R f z = if ckBMRadiusSq (z - c) < R ^ 2 then 𝔈 n (f z) else 0 :=
  ckBMFlux_eq_of_isCKBiregular hΩ hR hsub hf z hzS

/-- **[BPbm, Proposition 3.2], pp. 9–10** (mean value theorem): if `f` is biregular in `Ω` and
`B̄((a, b), R) ⊆ Ω`, then
`f(a, b) = ((m+k+2)/(ω_{m+k+2} R^{m+k+2})) ∫_{B((a, b), R)} f(u, v) du dv`. -/
theorem proposition_3_2 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω) :
    𝔈 n (f c) = ((n + 1 + (n + 1) : ℕ) / (ckBMArea n * R ^ (n + 1 + (n + 1)))) •
      ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n (f q) :=
  eq_setIntegral_ckBMBall_of_isCKBiregular hn hΩ hf hR hsub

/-- **[BPbm, Proposition 3.3], p. 11**: in distributional sense `dk = δ dx ∧ dy`:
`−∫ ((φ D_y) K₁ + K₂ (D_x φ)) dx dy = φ(0, 0)` for every test function `φ`. -/
theorem proposition_3_3
    {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ ∞ (fun q => 𝔈 n (φ q))) (hφc : HasCompactSupport φ) :
    -∫ q, 𝔈 n (ckPointRightDirac (fun v => φ (q.1, v)) q.2 * ckBMKernelOne q +
        ckBMKernelTwo q * ckPointDirac (fun u => φ (u, q.2)) q.1) = 𝔈 n (φ 0) :=
  neg_integral_ckBMKernel_eq (hφ.of_le (by simp)) hφc

end CliffordAnalysis.BPbm
