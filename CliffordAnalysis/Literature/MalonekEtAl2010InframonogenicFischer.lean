/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.InframonogenicGrade
public import CliffordAnalysis.Harmonic.InframonogenicMultivector
public import CliffordAnalysis.Harmonic.InframonogenicPlane
public import CliffordAnalysis.Spherical.InframonogenicFischer

/-!
# [MPS10]: Fischer decomposition by inframonogenic functions

H. R. Malonek, D. Peña Peña and F. Sommen, "Fischer decomposition by inframonogenic functions,"
*Cubo* 12(2), 189–197, 2010, doi:10.4067/s0719-06462010000200012 (read in the arXiv version,
arXiv:0911.0070v1; the page numbers are the arXiv ones, pp. 1–10).

The paper's numbered results and claim-making displays, stated as the paper states them, each
proved by one declaration of the library. The setting is the library's: `Cl_{0,m}`-valued functions
on an open `Ω ⊆ ℝᵐ` (`EuclideanPoint m`), `∂ₓ f = smoothDirac f`, `f ∂ₓ = smoothRightDirac f`,
`Δₓ = smoothLaplacian`, `Eₓ = smoothEuler`, `x = CliffordAlgebra.ι _ x`, `xf = smoothPosition f`;
"inframonogenic in `Ω`" is `InframonogenicOn f Ω` (`C²` with `∂ₓ(f∂ₓ) = 0`), "harmonic" is `C²` with
`Δₓ f = 0`, "left (right) `l`-monogenic" is `Cˡ` with `∂ₓˡ f = 0` (`f∂ₓˡ = 0`), "biharmonic" is
`C⁴` with `Δₓ² f = 0`, "left monogenic" is `SmoothMonogenicOnNhd`, "right monogenic"
`SmoothRightMonogenicOnNhd`, "two-sided monogenic" `SmoothTwoSidedMonogenicOnNhd`; `∑ⱼ eⱼ a eⱼ` is
`generatorSandwichSum m a`. In §3, `P(k)` is `(homogeneousCliffordSubmodule m k).restrictScalars ℝ`,
`I(k)` is `inframonogenicHomogeneous m k`, `⟨P, Q⟩_k = [\overline{P(∂ₓ)}Q(x)]₀` is the real Fischer
form `realFischerForm m` (the scalar part of `cliffordFischerInner`), `P ↦ xPx` is
`positionSandwich m` and `P ↦ ∂ₓP∂ₓ` is `diracSandwich m`.

Where the formal statement departs from the paper:

* Definition 1 is `InframonogenicOn`; its `resp.` case, `∂̄ₓ f ∂̄ₓ = 0` on `Ω ⊆ ℝᵐ⁺¹` for the
  generalized Cauchy–Riemann operator, is not restated: the paper claims nothing about it. The
  order in `∂ₓ f ∂ₓ` is read as `∂ₓ(f∂ₓ)`; on `C²` functions it is `(∂ₓf)∂ₓ`
  (`smoothDirac_smoothRightDirac_comm`, on smooth ones, and inframonogenic functions are smooth,
  `InframonogenicOn.cliffordSmoothOn`);
* item 3 of p. 3 includes the regularity `C³` of a `3`-monogenic function, which holds since
  inframonogenic functions are smooth; item 4 is stated without the paper's hypothesis
  `f ∈ C⁴(Ω)`, for the same reason; item 1 reads "takes values in `ℝ`" as `f = u` for `u : ℝᵐ → ℝ`;
* Proposition 1 is stated on a connected `Ω`; on an open set that is not connected, as the paper's
  Definition 1 allows, the printed statement fails (*Errata* below). Its `resp.` case is read as
  `f = xc + M` with `M` left monogenic, the paper writing one formula `cx + M` for both cases: with
  `cx` the `resp.` case would need `∂ₓ(cx) = ∑ⱼ eⱼceⱼ` to reach every constant `∂ₓf`, and
  `∑ⱼ eⱼceⱼ` has no component of grade `m/2`;
* the claims of p. 3 and p. 5 that products with constants and harmonic functions times `eⱼ` are
  "in general" not inframonogenic are stated by the witness `x₁x₂` of `ℝ^{n+2}`; the inference "if
  `h eⱼ` is inframonogenic, `∂ₓh` does not depend on `xⱼ`" is stated as `∂_{xⱼ}(∂ₓ h) = 0`;
* on p. 4, the equivalence for `k`-vector valued `Fₖ` takes `Fₖ` a `k`-vector at every point of
  `ℝᵐ`, as the library's multivector lemmas do; the necessity of the system for `α`, `β` is stated
  for `n ≠ 0` (for `n = 0`, `f₂ = 0` and `β` is unconstrained); "solving this system" is the
  statement that its `C²` solutions are exactly (2), (3);
* the Almansi decomposition `h = f₁ + xf₂` of a harmonic `h` in a star-like domain is [MR02]'s
  (`MR02.equation_6`) and not restated; the remark is stated for any `f₁`, `f₂` left monogenic with
  `h = f₁ + xf₂`, and its polynomial case for `m ≥ 1` and for `f₁`, `f₂` left monogenic in `ℝᵐ`;
* Proposition 3 takes "`k`-vector valued in `Ω`" pointwise on `Ω` and states the four equivalences
  of each case as three `↔` with the hypothesis' case; its displays are stated with `∑ⱼ eⱼ(ΔₓFₖ)eⱼ`
  for `(−1)ᵏ(2k − m)ΔₓFₖ`, the identity `∑ⱼ eⱼFₖeⱼ = (−1)ᵏ(2k − m)Fₖ` being stated separately; the
  closing remark (`m` odd) is stated for `Cl_{0,m}`-valued `F`, `∑ⱼ eⱼaeⱼ` being injective;
* in §3, `⊕` is the sum with `Disjoint`; Theorem 1's `(xP(k − 2)x)^⊥` is taken in `P(k)`;
  Corollary 1 is stated for every `k` and needs `m ≥ 1` (`P ↦ xPx` injective);
* not restated: the recollections of §1 (Clifford algebra, conjugation, norm, `Δₓ = −∂ₓ²`,
  `Δ = ∂̄∂ = ∂∂̄` in `ℝᵐ⁺¹`, in the library as `smoothDirac_sq` and the CK files), and the
  definitions of the inner and outer products and their commutation rules on p. 4 (in
  `Smooth/MultivectorDirac.lean`, `rightVectorInner_eq`, `rightVectorOuter_eq`).

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration.

This file is [MPS10]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set

namespace CliffordAnalysis.MPS10

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ### §1 -/

/-- **[MPS10, Definition 1 and p. 3]**: inframonogenic functions are smooth. -/
theorem definition_1_smooth {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : InframonogenicOn f Ω) :
    CliffordSmoothOn f Ω :=
  hf.cliffordSmoothOn hΩ

/-- **[MPS10, p. 3, item 1]**: a real-valued inframonogenic function is harmonic. -/
theorem item_1 {u : EuclideanPoint m → ℝ} {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    (hf : InframonogenicOn (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) Ω) :
    ∀ y ∈ Ω, smoothLaplacian (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) y = 0 :=
  hf.harmonic_of_real hΩ

/-- **[MPS10, p. 3, item 2]**: left monogenic functions are inframonogenic. -/
theorem item_2_left {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) :
    InframonogenicOn f Ω :=
  hf.inframonogenicOn hΩ

/-- **[MPS10, p. 3, item 2]**: right monogenic functions are inframonogenic. -/
theorem item_2_right {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : SmoothRightMonogenicOnNhd f Ω) :
    InframonogenicOn f Ω :=
  hf.inframonogenicOn hΩ

/-- **[MPS10, p. 3, item 3]**: an inframonogenic function satisfies `∂ₓ³f = 0 = f∂ₓ³`, a
two-sided `3`-monogenic function. -/
theorem item_3 {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) (hf : InframonogenicOn f Ω) :
    CliffordContDiffOn 3 f Ω ∧ ∀ y ∈ Ω, (smoothDirac^[3] f) y = 0 ∧
      (smoothRightDirac^[3] f) y = 0 :=
  hf.twoSided_three_monogenic hΩ

/-- **[MPS10, p. 3, item 4]**: an inframonogenic function is biharmonic, `Δₓ²f = 0`. -/
theorem item_4 {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) (hf : InframonogenicOn f Ω) : ∀ y ∈ Ω, (smoothLaplacian^[2] f) y = 0 :=
  hf.biharmonic hΩ

/-! ### §2 -/

/-- **[MPS10, p. 3]**: the product of two inframonogenic functions is in general not
inframonogenic, even if one factor is a constant: `x₁x₂` is, `e₁x₁x₂` is not. -/
theorem page_3_product {n : ℕ} :
    InframonogenicOn (coordProduct n) univ ∧
      ¬ InframonogenicOn (fun y => euclideanCliffordGenerator (0 : Fin (n + 2)) * coordProduct n y)
        univ :=
  ⟨inframonogenicOn_coordProduct, not_inframonogenicOn_generator_mul_coordProduct⟩

/-- **[MPS10, (1)], p. 3**: `∂ₓ(eⱼf)∂ₓ = −2∂_{xⱼ}(f∂ₓ) − eⱼ(∂ₓf∂ₓ)`, `f` smooth in `Ω`. -/
theorem equation_1_left {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) (j : Fin m) :
    EqOn (smoothDirac (smoothRightDirac fun y => ιₘ (standardBasisVector j) * f y)) (fun y =>
      -2 * smoothPartial j (smoothRightDirac f) y -
        ιₘ (standardBasisVector j) * smoothDirac (smoothRightDirac f) y) Ω :=
  smoothDirac_smoothRightDirac_generator_mul hf hΩ j

/-- **[MPS10, (1)], p. 3**: `∂ₓ(feⱼ)∂ₓ = −2∂_{xⱼ}∂ₓf − (∂ₓf∂ₓ)eⱼ`, `f` smooth in `Ω`. -/
theorem equation_1_right {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) (j : Fin m) :
    EqOn (smoothDirac (smoothRightDirac fun y => f y * ιₘ (standardBasisVector j))) (fun y =>
      -2 * smoothPartial j (smoothDirac f) y -
        smoothDirac (smoothRightDirac f) y * ιₘ (standardBasisVector j)) Ω :=
  smoothDirac_smoothRightDirac_mul_generator hf hΩ j

/-- **[MPS10, Proposition 1], p. 3**, on a connected `Ω`: if `f` and every `eⱼf` are
inframonogenic, then `f = cx + M` with `c` constant and `M` right monogenic. -/
theorem proposition_1 {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hf : InframonogenicOn f Ω)
    (hj : ∀ j, InframonogenicOn (fun y => ιₘ (standardBasisVector j) * f y) Ω) :
    ∃ (c : EuclideanCliffordAlgebra m) (M : EuclideanPoint m → EuclideanCliffordAlgebra m),
      SmoothRightMonogenicOnNhd M Ω ∧ ∀ y ∈ Ω, f y = c * ιₘ y + M y :=
  hf.exists_eq_mul_position_add hΩ hΩc hj

/-- **[MPS10, Proposition 1], p. 3**, the `resp.` case, on a connected `Ω`: if `f` and every
`feⱼ` are inframonogenic, then `f = xc + M` with `c` constant and `M` left monogenic. -/
theorem proposition_1_resp {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hf : InframonogenicOn f Ω)
    (hj : ∀ j, InframonogenicOn (fun y => f y * ιₘ (standardBasisVector j)) Ω) :
    ∃ (c : EuclideanCliffordAlgebra m) (M : EuclideanPoint m → EuclideanCliffordAlgebra m),
      SmoothMonogenicOnNhd M Ω ∧ ∀ y ∈ Ω, f y = ιₘ y * c + M y :=
  hf.exists_eq_position_mul_add hΩ hΩc hj

/-- **[MPS10, p. 4]**: a `k`-vector valued `F` is inframonogenic in `Ω` iff
`∂ₓ•(∂ₓ•F) = 0`, `∂ₓ∧(∂ₓ•F) − ∂ₓ•(∂ₓ∧F) = 0`, `∂ₓ∧(∂ₓ∧F) = 0` in `Ω`. -/
theorem page_4_system {k : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hF : ∀ y, F y ∈ euclideanGrade m k)
    (hC : CliffordContDiffOn 2 F Ω) :
    InframonogenicOn F Ω ↔ ∀ y ∈ Ω, smoothDiracInner (smoothDiracInner F) y = 0 ∧
      smoothDiracOuter (smoothDiracInner F) y - smoothDiracInner (smoothDiracOuter F) y = 0 ∧
      smoothDiracOuter (smoothDiracOuter F) y = 0 :=
  inframonogenicOn_iff_of_mem_euclideanGrade hΩ hF hC

/-- **[MPS10, p. 4]**: for `m = 2`, `k = 1`, `f = f₁e₁ + f₂e₂` is inframonogenic iff
`∂₁₁f₁ − ∂₂₂f₁ + 2∂₁₂f₂ = 0` and `∂₁₁f₂ − ∂₂₂f₂ − 2∂₁₂f₁ = 0`. -/
theorem page_4_plane {f₁ f₂ : EuclideanPoint 2 → ℝ} {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω)
    (hf₁ : ContDiffOn ℝ 2 f₁ Ω) (hf₂ : ContDiffOn ℝ 2 f₂ Ω) :
    InframonogenicOn (planeVectorField f₁ f₂) Ω ↔ ∀ x ∈ Ω,
      smoothScalarPartial 0 (smoothScalarPartial 0 f₁) x -
          smoothScalarPartial 1 (smoothScalarPartial 1 f₁) x +
          2 * smoothScalarPartial 0 (smoothScalarPartial 1 f₂) x = 0 ∧
        smoothScalarPartial 0 (smoothScalarPartial 0 f₂) x -
          smoothScalarPartial 1 (smoothScalarPartial 1 f₂) x -
          2 * smoothScalarPartial 0 (smoothScalarPartial 1 f₁) x = 0 :=
  inframonogenicOn_planeVectorField_iff hΩ hf₁ hf₂

/-- **[MPS10, p. 4]**: `f₁ = α(x₁)cos(nx₂)`, `f₂ = β(x₁)sin(nx₂)` give an inframonogenic `f` when
`α″ + n²α + 2nβ′ = 0`, `β″ + n²β + 2nα′ = 0`. -/
theorem page_4_separated {α β : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) {n : ℝ}
    (h : ConstantCoefficientPair n α β) :
    InframonogenicOn (planeVectorField (fun x => α (x 0) * Real.cos (n * x 1))
      (fun x => β (x 0) * Real.sin (n * x 1))) univ :=
  inframonogenicOn_univ_separated_of_constantCoefficientPair hα hβ h

/-- **[MPS10, p. 4]**: "`α` and `β` must fulfill the system", `n ≠ 0`. -/
theorem page_4_separated_iff {α β : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) {n : ℝ}
    (hn : n ≠ 0) :
    InframonogenicOn (planeVectorField (fun x => α (x 0) * Real.cos (n * x 1))
      (fun x => β (x 0) * Real.sin (n * x 1))) univ ↔ ConstantCoefficientPair n α β :=
  inframonogenicOn_univ_separated_iff hα hβ hn

/-- **[MPS10, (2)–(3)], p. 4**: the `C²` solutions of the system are
`α = (c₁ + c₂t)e^{nt} + (c₃ + c₄t)e^{−nt}`, `β = (c₃ + c₄t)e^{−nt} − (c₁ + c₂t)e^{nt}`. -/
theorem equation_2_3 {α β : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (n : ℝ) :
    ConstantCoefficientPair n α β ↔ ∃ c₁ c₂ c₃ c₄ : ℝ,
      α = constantCoefficientPairFirst c₁ c₂ c₃ c₄ n ∧
        β = constantCoefficientPairSecond c₁ c₂ c₃ c₄ n :=
  constantCoefficientPair_iff hα hβ n

/-- **[MPS10, p. 5]**: the field with components (2), (3) is inframonogenic in `ℝ²`. -/
theorem page_5_inframonogenic (c₁ c₂ c₃ c₄ n : ℝ) :
    InframonogenicOn (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) univ :=
  inframonogenicOn_inframonogenicPlaneWave c₁ c₂ c₃ c₄ n

/-- **[MPS10, p. 5]**: for `c₁ = c₃`, `c₂ = c₄`, `f₁ = 2(c₁ + c₂x₁)cosh(nx₁)cos(nx₂)` and
`f₂ = −2(c₁ + c₂x₁)sinh(nx₁)sin(nx₂)`. -/
theorem page_5_cosh_sinh {c₁ c₂ c₃ c₄ : ℝ} (h₁₃ : c₁ = c₃) (h₂₄ : c₂ = c₄) (n : ℝ)
    (x : EuclideanPoint 2) :
    inframonogenicPlaneWaveFirst c₁ c₂ c₃ c₄ n x =
        2 * (c₁ + c₂ * x 0) * Real.cosh (n * x 0) * Real.cos (n * x 1) ∧
      inframonogenicPlaneWaveSecond c₁ c₂ c₃ c₄ n x =
        -2 * (c₁ + c₂ * x 0) * Real.sinh (n * x 0) * Real.sin (n * x 1) :=
  ⟨inframonogenicPlaneWaveFirst_of_eq h₁₃ h₂₄ n x, inframonogenicPlaneWaveSecond_of_eq h₁₃ h₂₄ n x⟩

/-- **[MPS10, p. 5]**: (2), (3) are harmonic in `ℝ²` iff `c₂ = c₄ = 0`, for `n ≠ 0`. -/
theorem page_5_harmonic {n : ℝ} (hn : n ≠ 0) (c₁ c₂ c₃ c₄ : ℝ) :
    (∀ x, smoothLaplacian (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) x = 0) ↔ c₂ = 0 ∧ c₄ = 0 :=
  smoothLaplacian_inframonogenicPlaneWave_eq_zero_iff hn c₁ c₂ c₃ c₄

/-- **[MPS10, p. 5]**: not every inframonogenic function is harmonic. -/
theorem page_5_not_harmonic :
    ∃ f : EuclideanPoint 2 → EuclideanCliffordAlgebra 2,
      InframonogenicOn f univ ∧ ¬ ∀ x, smoothLaplacian f x = 0 :=
  exists_inframonogenicOn_not_harmonic

/-- **[MPS10, Proposition 2], p. 5**: for `f` two-sided monogenic, `xf` and `fx` are
inframonogenic. -/
theorem proposition_2 {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : SmoothTwoSidedMonogenicOnNhd f Ω) :
    InframonogenicOn (smoothPosition f) Ω ∧ InframonogenicOn (fun y => f y * ιₘ y) Ω :=
  ⟨hf.inframonogenicOn_smoothPosition hΩ, hf.inframonogenicOn_mul_position hΩ⟩

/-- **[MPS10, proof of Proposition 2], p. 5**: `(xf)∂ₓ = x(f∂ₓ) + ∑ⱼ eⱼfeⱼ`. -/
theorem proposition_2_display {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {y : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) y) :
    smoothRightDirac (smoothPosition f) y =
      ιₘ y * smoothRightDirac f y +
        ∑ j : Fin m, ιₘ (standardBasisVector j) * f y * ιₘ (standardBasisVector j) :=
  smoothRightDirac_smoothPosition_apply hf

/-- **[MPS10, proof of Proposition 2], p. 5**: `∂ₓ(∑ⱼ eⱼgeⱼ) = −∑ⱼ eⱼ(∂ₓg)eⱼ − 2g∂ₓ`. -/
theorem proposition_2_display_2 {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothDirac (fun y => generatorSandwichSum m (g y)) =
      fun y => -generatorSandwichSum m (smoothDirac g y) - 2 * smoothRightDirac g y :=
  smoothDirac_generatorSandwichSum hg

/-- **[MPS10, (4)], p. 5**: `Δₓ(xf) = 2∂ₓf + xΔₓf`. -/
theorem equation_4 {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothLaplacian (smoothPosition f) =
      fun x => (2 : ℝ) • smoothDirac f x + smoothPosition (smoothLaplacian f) x :=
  smoothLaplacian_smoothPosition hf

/-- **[MPS10, (5)], p. 5**: `Δₓ(fx) = 2f∂ₓ + (Δₓf)x`. -/
theorem equation_5 {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothLaplacian (fun y => f y * ιₘ y) =
      fun y => (2 : ℝ) • smoothRightDirac f y + smoothLaplacian f y * ιₘ y :=
  smoothLaplacian_mul_position hf

/-- **[MPS10, p. 5]**: the functions of Proposition 2 are also harmonic. -/
theorem page_5_proposition_2_harmonic {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : SmoothTwoSidedMonogenicOnNhd f Ω) :
    ∀ y ∈ Ω, smoothLaplacian (smoothPosition f) y = 0 ∧
      smoothLaplacian (fun z => f z * ιₘ z) y = 0 :=
  hf.smoothLaplacian_position_eq_zero hΩ

/-- **[MPS10, pp. 5–6]**: a harmonic function is in general not inframonogenic: `x₁x₂e₁` is
harmonic and not inframonogenic, `∂_{x₁}∂ₓ(x₁x₂) ≠ 0`. -/
theorem page_5_harmonic_not_inframonogenic {n : ℕ} :
    smoothLaplacian (fun y => coordProduct n y * euclideanCliffordGenerator (0 : Fin (n + 2))) = 0 ∧
      ¬ InframonogenicOn (fun y => coordProduct n y * euclideanCliffordGenerator (0 : Fin (n + 2)))
        univ ∧ smoothPartial 0 (smoothDirac (coordProduct n)) 0 ≠ 0 :=
  not_inframonogenicOn_coordProduct_mul_generator

/-- **[MPS10, pp. 5–6]**: if `h` is real and harmonic and `heⱼ` inframonogenic in `Ω`, then
`∂ₓh` does not depend on `xⱼ`. -/
theorem page_6_independent {u : EuclideanPoint m → ℝ} {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω)
    (hu : CliffordContDiffOn 2 (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) Ω ∧
      ∀ y ∈ Ω, smoothLaplacian (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) y = 0)
    (j : Fin m)
    (hj : InframonogenicOn
      (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (u y) * ιₘ (standardBasisVector j)) Ω) :
    ∀ y ∈ Ω, smoothPartial j
      (smoothDirac fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) y = 0 :=
  smoothPartial_smoothDirac_eq_zero_of_real hΩ hu j hj

/-- **[MPS10, p. 6]**: for `h = f₁ + xf₂`, `f₁`, `f₂` left monogenic, `∂ₓh = −mf₂ − 2Eₓf₂`. -/
theorem page_6_dirac {h f₁ f₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (h₁ : SmoothMonogenicOnNhd f₁ Ω)
    (h₂ : SmoothMonogenicOnNhd f₂ Ω) (hh : ∀ y ∈ Ω, h y = f₁ y + ιₘ y * f₂ y) :
    ∀ y ∈ Ω, smoothDirac h y = -((m : ℝ) • f₂ y) - (2 : ℝ) • smoothEuler f₂ y :=
  smoothDirac_eq_of_eq_add_smoothPosition hΩ h₁ h₂ hh

/-- **[MPS10, p. 6]**: `h = f₁ + xf₂` is inframonogenic iff `mf₂ + 2Eₓf₂` is right
monogenic. -/
theorem page_6_inframonogenic_iff {h f₁ f₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (h₁ : SmoothMonogenicOnNhd f₁ Ω)
    (h₂ : SmoothMonogenicOnNhd f₂ Ω) (hh : ∀ y ∈ Ω, h y = f₁ y + ιₘ y * f₂ y) :
    InframonogenicOn h Ω ↔
      SmoothRightMonogenicOnNhd (fun y => (m : ℝ) • f₂ y + (2 : ℝ) • smoothEuler f₂ y) Ω :=
  inframonogenicOn_iff_of_eq_add_smoothPosition hΩ h₁ h₂ hh

/-- **[MPS10, p. 6]**: for `h` a harmonic and inframonogenic homogeneous polynomial of degree `k`,
`f₁` is a left monogenic homogeneous polynomial of degree `k` and `f₂` a two-sided monogenic
homogeneous polynomial of degree `k − 1`. -/
theorem page_6_polynomial (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    {f₁ f₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hharm : ∀ y, smoothLaplacian (cliffordPolynomialRealize m P) y = 0)
    (hinf : InframonogenicOn (cliffordPolynomialRealize m P) univ)
    (h₁ : SmoothMonogenicOnNhd f₁ univ) (h₂ : SmoothMonogenicOnNhd f₂ univ)
    (hh : ∀ y, cliffordPolynomialRealize m P y = f₁ y + ιₘ y * f₂ y) :
    ∃ Q₁ ∈ homogeneousMonogenicSubmodule m k, ∃ Q₂ ∈ homogeneousMonogenicSubmodule m (k - 1),
      PolynomialTwoSidedMonogenic Q₂ ∧ f₁ = cliffordPolynomialRealize m Q₁ ∧
        f₂ = cliffordPolynomialRealize m Q₂ :=
  exists_twoSided_of_harmonic_inframonogenic_polynomial hm hP hharm hinf h₁ h₂ hh

/-- **[MPS10, proof of Proposition 3], p. 6**: `eⱼe_Aeⱼ = (−1)^{|A|}e_A` for `j ∈ A`. -/
theorem page_6_monomial_mem {j : Fin m} {A : Finset (Fin m)} (hj : j ∈ A) :
    ιₘ (standardBasisVector j) * euclideanCliffordMonomial m A * ιₘ (standardBasisVector j) =
      ((-1 : ℝ) ^ A.card) • euclideanCliffordMonomial m A :=
  gen_mul_monomial_mul_gen_of_mem hj

/-- **[MPS10, proof of Proposition 3], p. 6**: `eⱼe_Aeⱼ = (−1)^{|A|+1}e_A` for `j ∉ A`. -/
theorem page_6_monomial_notMem {j : Fin m} {A : Finset (Fin m)} (hj : j ∉ A) :
    ιₘ (standardBasisVector j) * euclideanCliffordMonomial m A * ιₘ (standardBasisVector j) =
      ((-1 : ℝ) ^ (A.card + 1)) • euclideanCliffordMonomial m A :=
  gen_mul_monomial_mul_gen_of_notMem hj

/-- **[MPS10, proof of Proposition 3], p. 6**: `∑ⱼ eⱼe_Aeⱼ = (−1)^{|A|}(2|A| − m)e_A`. -/
theorem page_6_monomial_sum (A : Finset (Fin m)) :
    ∑ j, ιₘ (standardBasisVector j) * euclideanCliffordMonomial m A * ιₘ (standardBasisVector j) =
      ((-1 : ℝ) ^ A.card * (2 * A.card - m)) • euclideanCliffordMonomial m A :=
  sum_gen_mul_monomial_mul_gen A

/-- **[MPS10, proof of Proposition 3], p. 6**: `∑ⱼ eⱼFₖeⱼ = (−1)ᵏ(2k − m)Fₖ` for a `k`-vector. -/
theorem page_6_grade_sum {k : ℕ} {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m k) :
    ∑ j, ιₘ (standardBasisVector j) * a * ιₘ (standardBasisVector j) =
      ((-1 : ℝ) ^ k * (2 * k - m)) • a :=
  sum_gen_mul_mul_gen_eq_of_mem_euclideanGrade ha

/-- **[MPS10, proof of Proposition 3], p. 7**, first display:
`∂ₓΔₓ(Fx) = 2∂ₓF∂ₓ + (∂ₓΔₓF)x + ∑ⱼeⱼ(ΔₓF)eⱼ` in `Ω`. -/
theorem page_7_display_1 {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hF : CliffordSmoothOn F Ω) (hΩ : IsOpen Ω) :
    EqOn (smoothDirac (smoothLaplacian fun y => F y * ιₘ y)) (fun y =>
      (2 : ℝ) • smoothDirac (smoothRightDirac F) y + smoothDirac (smoothLaplacian F) y * ιₘ y +
        generatorSandwichSum m (smoothLaplacian F y)) Ω :=
  smoothDirac_smoothLaplacian_mul_position_eqOn hF hΩ

/-- **[MPS10, proof of Proposition 3], p. 7**, second display:
`Δₓ(xF)∂ₓ = 2∂ₓF∂ₓ + x(ΔₓF∂ₓ) + ∑ⱼeⱼ(ΔₓF)eⱼ` in `Ω`. -/
theorem page_7_display_2 {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hF : CliffordSmoothOn F Ω) (hΩ : IsOpen Ω) :
    EqOn (smoothRightDirac (smoothLaplacian (smoothPosition F))) (fun y =>
      (2 : ℝ) • smoothDirac (smoothRightDirac F) y + ιₘ y * smoothRightDirac (smoothLaplacian F) y +
        generatorSandwichSum m (smoothLaplacian F y)) Ω :=
  smoothRightDirac_smoothLaplacian_smoothPosition_eqOn hF hΩ

/-- **[MPS10, proof of Proposition 3], p. 7**, third display:
`Δₓ²(xFx) = 4(2∂ₓF∂ₓ + ∑ⱼeⱼ(ΔₓF)eⱼ + (∂ₓΔₓF)x + x(ΔₓF∂ₓ)) + x(Δₓ²F)x` in `Ω`. -/
theorem page_7_display_3 {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hF : CliffordSmoothOn F Ω) (hΩ : IsOpen Ω) :
    EqOn (smoothLaplacian^[2] (fun y => ιₘ y * F y * ιₘ y)) (fun y =>
      (4 : ℝ) • ((2 : ℝ) • smoothDirac (smoothRightDirac F) y +
        generatorSandwichSum m (smoothLaplacian F y) + smoothDirac (smoothLaplacian F) y * ιₘ y +
          ιₘ y * smoothRightDirac (smoothLaplacian F) y) +
        ιₘ y * (smoothLaplacian^[2] F) y * ιₘ y) Ω :=
  smoothLaplacian_iterate_two_position_sandwich_eqOn hF hΩ

/-- **[MPS10, Proposition 3], p. 6**: for a `k`-vector valued `F` with `2k ≠ m`, harmonic
(resp. inframonogenic) in `Ω`, `F` is inframonogenic (resp. harmonic) iff (i) `Fx` is left
`3`-monogenic, iff (ii) `xF` is right `3`-monogenic, iff (iii) `xFx` is biharmonic. -/
theorem proposition_3 {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {k : ℕ} (hk : 2 * k ≠ m)
    (hF : ∀ y ∈ Ω, F y ∈ euclideanGrade m k) :
    ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) →
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (smoothPosition F) Ω ∧
          ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) ∧
    (InframonogenicOn F Ω →
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (smoothPosition F) Ω ∧
            ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) :=
  inframonogenic_harmonic_iff_of_grade hΩ hk hF

/-- **[MPS10, p. 7]**, first remark: for `m = 2k`, a `k`-vector valued `F` is inframonogenic iff
`F` and `Fx` are left `3`-monogenic. -/
theorem page_7_remark_left {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {k : ℕ} (hk : 2 * k = m)
    (hF : ∀ y ∈ Ω, F y ∈ euclideanGrade m k) :
    InframonogenicOn F Ω ↔
      (CliffordContDiffOn 3 F Ω ∧ ∀ y ∈ Ω, (smoothDirac^[3] F) y = 0) ∧
        (CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) :=
  inframonogenicOn_iff_three_monogenic_of_half hΩ hk hF

/-- **[MPS10, p. 7]**, first remark: for `m = 2k`, a `k`-vector valued `F` is inframonogenic iff
`F` and `xF` are right `3`-monogenic. -/
theorem page_7_remark_right {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {k : ℕ} (hk : 2 * k = m)
    (hF : ∀ y ∈ Ω, F y ∈ euclideanGrade m k) :
    InframonogenicOn F Ω ↔
      (CliffordContDiffOn 3 F Ω ∧ ∀ y ∈ Ω, (smoothRightDirac^[3] F) y = 0) ∧
        (CliffordContDiffOn 3 (smoothPosition F) Ω ∧
          ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) :=
  inframonogenicOn_iff_right_three_monogenic_of_half hΩ hk hF

/-- **[MPS10, p. 7]**, closing remark: for `m` odd, Proposition 3 holds for `Cl_{0,m}`-valued
`F`. -/
theorem page_7_remark_odd {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hm : Odd m) :
    ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) →
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (smoothPosition F) Ω ∧
          ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) ∧
    (InframonogenicOn F Ω →
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (smoothPosition F) Ω ∧
            ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) :=
  inframonogenic_harmonic_iff_of_odd hΩ hm

/-! ### §3 -/

/-- **[MPS10, p. 7]**: `[\overline{eⱼa}b]₀ = −[āeⱼb]₀` and `[\overline{aeⱼ}b]₀ = −[ābeⱼ]₀`. -/
theorem page_7_scalar (j : Fin m) (a b : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (cliffordConj (euclideanCliffordGenerator j * a) * b) =
        -cliffordScalarCoord m (cliffordConj a * euclideanCliffordGenerator j * b) ∧
      cliffordScalarCoord m (cliffordConj (a * euclideanCliffordGenerator j) * b) =
        -cliffordScalarCoord m (cliffordConj a * b * euclideanCliffordGenerator j) :=
  ⟨cliffordScalarCoord_cliffordConj_generator_mul j a b,
    cliffordScalarCoord_cliffordConj_mul_generator j a b⟩

/-- **[MPS10, p. 7]**: `⟨xP, Q⟩ = −⟨P, ∂ₓQ⟩` and `⟨Px, Q⟩ = −⟨P, Q∂ₓ⟩`. -/
theorem page_7_adjoint (P Q : CliffordPolynomial m) :
    realFischerForm m (polynomialPosition P) Q = -realFischerForm m P (polynomialDirac Q) ∧
      realFischerForm m (polynomialRightPosition P) Q =
        -realFischerForm m P (polynomialRightDirac Q) :=
  ⟨realFischerForm_polynomialPosition P Q, realFischerForm_polynomialRightPosition P Q⟩

/-- **[MPS10, (6)], p. 8**: `⟨xPx, Q⟩ = ⟨P, ∂ₓQ∂ₓ⟩`. -/
theorem equation_6 (P Q : CliffordPolynomial m) :
    realFischerForm m (positionSandwich m P) Q = realFischerForm m P (diracSandwich m Q) :=
  realFischerForm_positionSandwich P Q

/-- **[MPS10, Theorem 1], p. 8**: for `k ≥ 2`, `P(k) = I(k) ⊕ xP(k − 2)x`, the two orthogonal for
`⟨ , ⟩_k`. -/
theorem theorem_1 {k : ℕ} (hk : 2 ≤ k) :
    (inframonogenicHomogeneous m k ⊔
        ((homogeneousCliffordSubmodule m (k - 2)).restrictScalars ℝ).map (positionSandwich m) =
      (homogeneousCliffordSubmodule m k).restrictScalars ℝ) ∧
    Disjoint (inframonogenicHomogeneous m k)
      (((homogeneousCliffordSubmodule m (k - 2)).restrictScalars ℝ).map (positionSandwich m)) ∧
    ∀ P ∈ inframonogenicHomogeneous m k, ∀ Q : CliffordPolynomial m,
      realFischerForm m P (positionSandwich m Q) = 0 :=
  ⟨inframonogenicHomogeneous_sup_positionSandwich hk,
    disjoint_inframonogenicHomogeneous_positionSandwich k,
    fun _ hP _ => realFischerForm_inframonogenicHomogeneous_positionSandwich hP⟩

/-- **[MPS10, proof of Theorem 1], p. 8**: `I(k) = (xP(k − 2)x)^⊥` in `P(k)`. -/
theorem theorem_1_orthogonal {k : ℕ} (hk : 2 ≤ k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    P ∈ inframonogenicHomogeneous m k ↔
      ∀ Q ∈ homogeneousCliffordSubmodule m (k - 2),
        realFischerForm m (positionSandwich m Q) P = 0 :=
  mem_inframonogenicHomogeneous_iff_orthogonal hk hP

/-- **[MPS10, Corollary 1], p. 8**: `P(k) = ⨁_{s=0}^{[k/2]} xˢI(k − 2s)xˢ`, `m ≥ 1`. -/
theorem corollary_1 (hm : 0 < m) (k : ℕ) :
    iSupIndep (fun s : Fin (k / 2 + 1) =>
        (inframonogenicHomogeneous m (k - 2 * s)).map (positionSandwich m ^ (s : ℕ))) ∧
      ⨆ s : Fin (k / 2 + 1),
          (inframonogenicHomogeneous m (k - 2 * s)).map (positionSandwich m ^ (s : ℕ)) =
        (homogeneousCliffordSubmodule m k).restrictScalars ℝ :=
  inframonogenicHomogeneous_complete hm k

/-! ### Errata: the printed forms that fail -/

/-- **[MPS10, Proposition 1], p. 3, as printed**, for an open `Ω ⊆ ℝᵐ` (Definition 1) that need
not be connected, `m ≥ 1`, fails: on `Ω = {x₁ ≠ 0}`, `f = x` for `x₁ > 0` and `f = 0` for
`x₁ < 0`. -/
theorem proposition_1_printed {n : ℕ} :
    ¬ ∀ (Ω : Set (EuclideanPoint (n + 1)))
      (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)),
      IsOpen Ω → InframonogenicOn f Ω →
      (∀ j, InframonogenicOn (fun y =>
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector j) * f y) Ω) →
      ∃ (c : EuclideanCliffordAlgebra (n + 1)) (M : EuclideanPoint (n + 1) →
          EuclideanCliffordAlgebra (n + 1)),
        SmoothRightMonogenicOnNhd M Ω ∧
          ∀ y ∈ Ω, f y = c * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) y + M y :=
  not_forall_inframonogenicOn_generator_mul_printed

/-- **[MPS10, p. 5], as printed**: "(2) and (3) are harmonic in `ℝ²` iff `c₂ = c₄ = 0`" fails at
`n = 0`, where they are harmonic for every `c₂`. -/
theorem page_5_harmonic_printed :
    ¬ ∀ c₁ c₂ c₃ c₄ n : ℝ,
      ((∀ x, smoothLaplacian (inframonogenicPlaneWave c₁ c₂ c₃ c₄ n) x = 0) ↔
        c₂ = 0 ∧ c₄ = 0) :=
  smoothLaplacian_inframonogenicPlaneWave_eq_zero_iff_printed

end CliffordAnalysis.MPS10
