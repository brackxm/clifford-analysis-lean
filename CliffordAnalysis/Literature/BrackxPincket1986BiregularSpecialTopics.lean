/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKLogarithmExample
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularSecondCauchy

/-!
# [BPst]: The biregular functions of Clifford analysis: some special topics

F. Brackx and W. Pincket, "The biregular functions of Clifford analysis: some special topics,"
in J. S. R. Chisholm and A. K. Common (eds.), *Clifford Algebras and their Applications in
Mathematical Physics* (Canterbury, 1985), NATO ASI Series C 183, Reidel, 1986 (Zbl 0594.32009);
read from the typescript, 8 pp., State University of Gent, which cites [BP84] in *Complex
Variables* 5 (1985) — the volume is 4 — and [BPbm], [BP86], [BPdom] as to appear.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library: the Theorem and Corollary of §4 and the monogenic function of §5
(`ckLogFunction`).

Where the formal statement departs from the paper:

* §5's example lives in `ℝ³`, `n = 2`; it is stated for every `n`, with `n` planes
  `wᵢ = x₀ + xᵢ₊₁ i` and the logarithm term `∑ᵢ ln √(x₀² + xᵢ₊₁²)` for
  `ln √(∏ᵢ (x₀² + xᵢ₊₁²))`; `arg zᵢ` is the argument of `wᵢ` (`Complex.arg`), the polar angle of
  `(x₀, xᵢ₊₁)` with respect to the positive `x₀`-axis, in `]−π, π]`;
* the Theorem of §4, the Bochner–Martinelli formula `f = T_{∂M}f − T_M ∂̄f`, is stated on balls
  `M`, with the kernel of [BPbm] (`ckBMFlux`), `T_M ∂̄f` its volume integral with
  `∂̄f = (f D_y) dy − dx (D_x f)`;
* the paper's biregular functions are `C¹` in each variable separately, and the Theorem of §4
  asks `C¹` jointly, which the Hartogs theorem [BP84, Theorem 2.4] gives, so the Corollary
  follows.  Not stated: the
  Proposition of §2 (the forms `ω(u, v)`, `ω'(u, v)` with their Clifford exterior products), the
  multi-valued continuation of §5 and the existence domain of §6, which needs the series of
  [BDS82, 15.7.4].

Each declaration's docstring gives the page. This file is [BPst]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis.BPst

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[BPst, §4, Theorem], p. 4**: for `f` of class `C¹` in `Ω`, `f = T_{∂M} f − T_M ∂̄f` in `M`. -/
theorem section_4_theorem {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω)
    {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hz : ckBMRadiusSq (z - c) < R ^ 2) :
    𝔈 n (f z) = ckBMFlux c R f z - ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n
        (ckPointRightDirac (fun v => f (q.1, v)) q.2 * ckBMKernelOne (q - z) +
          ckBMKernelTwo (q - z) * ckPointDirac (fun u => f (u, q.2)) q.1) :=
  ckCoords_eq_ckBMFlux_sub_integral hΩ hR hsub hf hz

/-- **[BPst, §4, Corollary], p. 4**: for `f` biregular in `Ω`, `f = T_{∂M} f` in `M`. -/
theorem section_4_corollary {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hz : ckBMRadiusSq (z - c) < R ^ 2) : 𝔈 n (f z) = ckBMFlux c R f z :=
  ckCoords_eq_ckBMFlux_of_isCKBiregular hΩ hR hsub hf hz

/-- **[BPst, §5], p. 5**: the function
`f(x₀, x₁, x₂) = e₀ ln √((x₀² + x₁²)(x₀² + x₂²)) + e₁ arg z₁ + e₂ arg z₂`. -/
theorem section_5 (x : EuclideanPoint (n + 1)) :
    ckLogFunction x = algebraMap ℝ _ (∑ i : Fin n, Real.log √(x 0 ^ 2 + x i.succ ^ 2)) +
      ∑ i : Fin n, arg (ckPlanePoint i x) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) :=
  ckLogFunction_eq x

/-- **[BPst, §5], p. 5**: `f` is monogenic in `Ω = ℝ³ ∖ S`, `S` the union of the half-planes
`{x₂ = 0, x₀ ≤ 0}` and `{x₁ = 0, x₀ ≤ 0}`. -/
theorem section_5_monogenic {x : EuclideanPoint (n + 1)}
    (hx : ∀ i, ckPlanePoint i x ∈ slitPlane) : ckPointDirac ckLogFunction x = 0 :=
  ckPointDirac_ckLogFunction hx

end CliffordAnalysis.BPst
