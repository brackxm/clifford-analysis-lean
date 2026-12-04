/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionKernelMorera
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionPainleve
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionPolyharmonicFlux
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionVolumePotentialHolder

/-!
# [BraMor]: Integral forms of (k)-monogeneity and extended-(k)-monogeneity

F. Brackx, "Integral forms of (k)-monogeneity and extended-(k)-monogeneity for functions of a
quaternion variable," typescript, Seminar of Mathematical Analysis, State University of Ghent;
undated and, as far as zbMATH and Crossref show, unpublished. Written in 1977 or 1978: it cites
[Bra76a] and [Bra76b] (both 1976) as published and [DB79] (*Simon Stevin* 53, 1979) as to appear.

The paper's numbered results, each stated as the paper states it and proved by one declaration
of the library.  The setting is [Bra76a]'s: `f : ℝ⁴ → ℍ`, `D = ∂₀ + i∂₁ + j∂₂ + k∂₃` acting on the
left (`quaternionDirac`) and on the right (`quaternionRightDirac`); `f` is left-`(k)`-monogenic in
`Ω` when `f ∈ C_k(Ω; ℍ)` and `Dᵏf = 0` there (Definition 1.1, read as these hypotheses). The closed
intervals `I ∈ I(Ω)` are the boxes `[a, b] ⊆ Ω`, and the flux `∫_{∂I} h dσ f`, `dσ = ∑ᵢ (−1)ⁱ eᵢ dx̂ᵢ`,
is `quaternionBoxFluxMul` (`∫_{∂I} dσ f`, `quaternionBoxFlux`): the face `xᵢ = bᵢ` carries `eᵢ`, the
face `xᵢ = aᵢ` carries `−eᵢ`. The library proves §3 in `FunctionTheory/Quaternion/QuaternionMorera.lean`, from
Morera's theorem for `k = 1` (`FunctionTheory/Quaternion/QuaternionBoxFlux.lean`, transported from
`Harmonic/Morera.lean` through `ℍ ↪ Cl_{0,3} ↪ Cl_{0,4}`), and §§2 and 4 in
`FunctionTheory/Quaternion/QuaternionMorera.lean` and `FunctionTheory/Quaternion/QuaternionExtendedMonogenic.lean`.

Where the formal statement departs from the paper:

* the four-dimensional compact oriented manifold-with-boundary `S` of Propositions 1.1, 1.2, 2.2
  and 2.3 is a closed box in Proposition 1.1, the form §§2–3 use, and a closed Euclidean ball in
  Propositions 1.2, 2.2 and 2.3, as in [Bra76a, Theorems 2.1–4.1]; the kernels
  `(1/ω₄)((ū − x̄)/ρ⁴)((u₀ − x₀)ʲ/j!)` are `g_{j+1}(u − x)` (`quaternionKernel`);
* in Definition 2.1 "`f` integrable on `∂I`" is: integrable on each face of `I`, and
  `g ∈ L₁^{loc}(Ω; ℍ)` is `LocallyIntegrableOn g Ω` (`IsQuaternionAreolarDerivative`);
* in Proposition 2.3 the density is continuous on the sphere, the paper's "integrable";
* in Proposition 2.4 (i) `S` is a closed Euclidean ball `B̄(c, R) ⊆ Ω`, and "measurable and
  bounded on each compact subset of `Ω`" is a.e.-strong measurability on `Ω` with a bound on each
  compact `K ⊆ Ω`; `Ω` need not be open, nor `R` positive;
* Proposition 3.1 states `f ∈ C₁(Ω)`, the regularity Definition 1.1 asks, on the left of the
  equivalence;
* Theorem 3.1 is stated with `f ∈ C_k(Ω)`, the hypothesis of the formal statement, and with the
  paper's `f ∈ C_{k−1}(Ω)` (`theorem_3_1_continuously_differentiable_k_sub_one`);
* in Theorem 3.2 the paper writes `∫_{∂I} dσ f = ∫_I g dx⁴` for the left-`(k−1)`-monogenic `h` it
  names; the statement names it `g` throughout;
* in Proposition 4.1 the boxes `J ∈ I(Ω ∖ {x})` are the boxes in `Ω` not containing `x`; the factor
  `1/ω₄` of `g_{j+1}` is immaterial to the vanishing;
* in Definition 4.2 the data are a sequence `g`, `g 0 = f`, and only `g^{(0)}, …, g^{(k−1)}` enter;
  "integrable on `∂I`" is face by face;
* in Theorem 4.1 the extended derivatives `Dᵐ[f] = g^{(m)}` are the data's, `m ≤ k`;
* in Proposition 2.5 the hypothesis `I ∈ I(Ω)` is `[a, b] ⊆ Ω`, `a ≤ b` following from `x ∈ I̊`;
* in Proposition 2.6 the distributional `D`-derivative of `f` is tested against the smooth `φ` with
  compact support in `Ω`: `∫ φ D_a f = −∫ (φD) f`;
* Proposition 2.4 (ii) is stated without `A > 0` and `R > 0`, which the proof does not use;
* in the Corollary of §3, "polyharmonic of order `k`" is `f ∈ C_{2k}(Ω)` with `Δᵏf = 0`, the
  regularity `Δᵏf` asks, and `D̄` is `quaternionConjDirac`;
* Definition 4.1 is stated as the equivalence with Definition 1.1 it asserts.

Each declaration's docstring gives the page of the typescript. This file is [BraMor]'s reference
key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BraMor

local notation "ℍ" => Quaternion ℝ

/-- **[BraMor, Proposition 1.1], p. 3** (Stokes' theorem), on a box `S = I`: for `f ∈ C₁(Ω; ℍ)`,
`∫_{∂S} dσ_x f = ∫_S Df dx⁴`. -/
theorem proposition_1_1 {a b : EuclideanPoint 4} (hab : a ≤ b) {f : EuclideanPoint 4 → ℍ}
    {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) (hsub : Icc a b ⊆ Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    quaternionBoxFlux a b f = ∫ x in Icc a b, quaternionDirac f x :=
  quaternionBoxFlux_eq_integral hab hΩ hsub hf

/-- **[BraMor, Proposition 1.2], p. 4** (Green's identity), on a ball: for `f`, `g ∈ C_k(Ω; ℍ)`,
`∫_{∂S} ∑_{j<k} (−1)ʲ fD^{k−1−j} dσ_x Dʲg = ∫_S (fDᵏ·g + (−1)^{k−1} f·Dᵏg) dx⁴`. -/
theorem proposition_1_2 {k : ℕ} (hk : 0 < k) {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall c R ⊆ Ω) (hf : ContDiffOn ℝ k f Ω) (hg : ContDiffOn ℝ k g Ω) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (quaternionRightDirac^[k - 1 - j] f) (quaternionDirac^[j] g) =
      (∫ y in euclideanBall c R, quaternionRightDirac^[k] f y * g y) +
        (-1 : ℝ) ^ (k - 1) • ∫ y in euclideanBall c R, f y * quaternionDirac^[k] g y :=
  sum_quaternionBallFlux_eq_integral hk hR hΩ hsub hf hg

/-- **[BraMor, Definition 2.1], p. 4**: `f`, integrable on the boundary `∂I` of all `I ∈ I(Ω)`, is
left areolar `D`-differentiable with left areolar `D`-derivative `g ∈ L₁^{loc}(Ω; ℍ)` iff for all
`I ∈ I(Ω)`, `∫_{∂I} dσ_x f = ∫_I g dx⁴`. -/
theorem definition_2_1 (f g : EuclideanPoint 4 → ℍ) (Ω : Set (EuclideanPoint 4)) :
    IsQuaternionAreolarDerivative f g Ω ↔
      (∀ a b, a ≤ b → Icc a b ⊆ Ω → ∀ i : Fin 4,
        IntegrableOn (fun x => f (i.insertNth (b i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
        IntegrableOn (fun x => f (i.insertNth (a i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ∧
      LocallyIntegrableOn g Ω ∧
      ∀ a b, a ≤ b → Icc a b ⊆ Ω → quaternionBoxFlux a b f = ∫ x in Icc a b, g x :=
  Iff.rfl

/-- **[BraMor, Proposition 2.1], p. 5**: if `f ∈ C₁(Ω; ℍ)`, the classical (left) `D`-derivative and
the (left) areolar `D`-derivative of `f` in `Ω` coincide: `Df` is an areolar `D`-derivative, and
`D_a f = Df` a.e. -/
theorem proposition_2_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ 1 f Ω) :
    IsQuaternionAreolarDerivative f (quaternionDirac f) Ω ∧
      ∀ g, IsQuaternionAreolarDerivative f g Ω →
        ∀ᵐ x ∂(volume.restrict Ω), g x = quaternionDirac f x :=
  isQuaternionAreolarDerivative_quaternionDirac hΩ hf

/-- **[BraMor, Proposition 2.2], p. 6**: if `f ∈ C_k(Ω; ℍ)` and `S ⊆ Ω`,
`(1/ω₄) ∫_{∂S} ∑_{j<k} (−1)ʲ ((ū − x̄)/ρ⁴)((u₀ − x₀)ʲ/j!) dσ_u Dʲf(u) +
(1/ω₄) ∫_S (−1)ᵏ ((ū − x̄)/ρ⁴)((u₀ − x₀)^{k−1}/(k−1)!) Dᵏf(u) du⁴` is `f(x)` for `x ∈ S̊` and `0` for
`x ∈ co S`. -/
theorem proposition_2_2 {k : ℕ} (hk : 0 < k) {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall c R ⊆ Ω) (hf : ContDiffOn ℝ k f Ω) :
    (∀ x ∈ euclideanBall c R, ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] f) +
      (-1 : ℝ) ^ k • ∫ u in euclideanBall c R, quaternionKernel k (u - x) * (quaternionDirac^[k] f) u =
      f x) ∧
    ∀ x, x ∉ euclideanClosedBall c R → ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] f) +
      (-1 : ℝ) ^ k • ∫ u in euclideanBall c R, quaternionKernel k (u - x) * (quaternionDirac^[k] f) u =
      0 :=
  ⟨fun _ hx => (eq_sum_quaternionBallFlux_add hk hx hΩ hsub hf).symm,
    fun _ hx => sum_quaternionBallFlux_add_eq_zero hk hR hx hΩ hsub hf⟩

/-- **[BraMor, Proposition 2.3], p. 10**: if the density `ξ₁` is integrable on the boundary `∂S`,
`P₁(x) = (1/ω₄) ∫_{∂S} ((ū − x̄)/ρ⁴) dσ_u ξ₁(u)` is left `(1)`-monogenic in `S̊` and in `co S`. -/
theorem proposition_2_3 {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R) {ξ : EuclideanPoint 4 → ℍ}
    (hξ : Continuous fun u : unitSphere 4 => ξ (c + R • euclideanSpaceEquiv 4 u)) :
    ContDiffOn ℝ ∞ (fun x => quaternionBallFlux c R (fun u => quaternionKernel 1 (u - x)) ξ)
        {x | euclideanNorm (x - c) ≠ R} ∧
      EqOn (quaternionDirac fun x => quaternionBallFlux c R (fun u => quaternionKernel 1 (u - x)) ξ) 0
        {x | euclideanNorm (x - c) ≠ R} :=
  quaternionSingleLayer_spec hR hξ

/-- **[BraMor, Proposition 2.4], p. 10**, first part: if the density `ξ₂` is measurable and bounded
on each compact subset of `Ω`, then `P₂(x) = −∫_S E₁(u − x) ξ₂(u) du` is left `(1)`-monogenic in
`co S`. -/
theorem proposition_2_4_i {c : EuclideanPoint 4} {R : ℝ} {Ω : Set (EuclideanPoint 4)}
    (hsub : euclideanClosedBall c R ⊆ Ω) {ξ : EuclideanPoint 4 → ℍ}
    (hξm : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξb : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ u ∈ K, ‖ξ u‖ ≤ M) :
    ContDiffOn ℝ 1 (fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u)
        (euclideanClosedBall c R)ᶜ ∧
      EqOn (quaternionDirac fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u) 0
        (euclideanClosedBall c R)ᶜ :=
  ⟨(contDiffOn_and_quaternionDirac_eqOn_zero_volumePotential hsub hξm hξb).1.of_le (by simp),
    (contDiffOn_and_quaternionDirac_eqOn_zero_volumePotential hsub hξm hξb).2⟩

/-- **[BraMor, Proposition 2.4], pp. 10–11**, second part: if the density `ξ₂` satisfies the Hölder
condition `|ξ₂(x₁) − ξ₂(x₂)| ≤ A|x₁ − x₂|^α`, `A > 0`, `0 < α ≤ 1`, on `S`, then `P₂` is a
`C₁`-solution of `DP₂ = ξ₂` in `S̊`. -/
theorem proposition_2_4_ii {c : EuclideanPoint 4} {R : ℝ} {ξ : EuclideanPoint 4 → ℍ}
    {A α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hξ : ∀ x₁ ∈ euclideanClosedBall c R, ∀ x₂ ∈ euclideanClosedBall c R,
      ‖ξ x₁ - ξ x₂‖ ≤ A * euclideanNorm (x₁ - x₂) ^ α) :
    ContDiffOn ℝ 1 (fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u)
        (euclideanBall c R) ∧
      EqOn (quaternionDirac fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u) ξ
        (euclideanBall c R) :=
  contDiffOn_and_quaternionDirac_eqOn_volumePotential_of_holder hα hα1 hξ

/-- **[BraMor, Lemma 2.1], p. 11**: if `f ∈ C₀(Ω; ℍ)` is areolar `D`-differentiable in `Ω` with
`g = D_a f ∈ C₀(Ω; ℍ)`, then for all `I ∈ I(Ω)`, `∫_{∂I} h dσ f = ∫_I h D_a f dx⁴` for any function
`h ∈ C₁(Ω; ℍ)` which is right `(1)`-monogenic in `Ω`. -/
theorem lemma_2_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (hfg : IsQuaternionAreolarDerivative f g Ω)
    {h : EuclideanPoint 4 → ℍ} (hh : ContDiffOn ℝ 1 h Ω) (hhD : EqOn (quaternionRightDirac h) 0 Ω)
    {a b : EuclideanPoint 4} (hab : a ≤ b) (hsub : Icc a b ⊆ Ω) :
    quaternionBoxFluxMul a b h f = ∫ x in Icc a b, h x * g x :=
  quaternionBoxFluxMul_eq_integral_of_areolar hΩ hf hg hfg hh hhD hab hsub

/-- **[BraMor, Proposition 2.5], p. 14**: if `f ∈ C₀(Ω; ℍ)` is areolar `D`-differentiable with
`g = D_a f ∈ C₀(Ω; ℍ)`, then for all `I ∈ I(Ω)`,
`f(x) = (1/ω₄) ∫_{∂I} ((ū − x̄)/ρ⁴) dσ_u f(u) − (1/ω₄) ∫_I ((ū − x̄)/ρ⁴) D_a f(u) du⁴` for all
`x ∈ I̊`. -/
theorem proposition_2_5 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (hfg : IsQuaternionAreolarDerivative f g Ω)
    {a b : EuclideanPoint 4} (hsub : Icc a b ⊆ Ω) {x : EuclideanPoint 4}
    (hx : x ∈ interior (Icc a b)) :
    f x = quaternionBoxFluxMul a b (fun u => quaternionKernel 1 (u - x)) f -
      ∫ u in Icc a b, quaternionKernel 1 (u - x) * g u :=
  eq_quaternionBoxFluxMul_kernel_sub_integral_of_areolar hΩ hf hg hfg hsub hx

/-- **[BraMor, Proposition 2.6], p. 17**: if `f ∈ C₀(Ω; ℍ)` is areolar `D`-differentiable with
`D_a f ∈ C₀(Ω; ℍ)`, then the areolar `D`-derivative and the distributional `D`-derivative coincide. -/
theorem proposition_2_6 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (hfg : IsQuaternionAreolarDerivative f g Ω)
    {φ : EuclideanPoint 4 → ℍ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ x, φ x * g x = -∫ x, quaternionRightDirac φ x * f x :=
  integral_mul_eq_neg_of_areolar hΩ hf hg hfg hφ hφc hφΩ

/-- **[BraMor, Proposition 3.1], p. 18**: a function `f` is left `(1)`-monogenic in `Ω` iff `f` is
continuous and areolar `D`-differentiable in `Ω` with `D_a f` vanishing in `Ω`. -/
theorem proposition_3_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ 1 f Ω ∧ EqOn (quaternionDirac f) 0 Ω) ↔
      ContinuousOn f Ω ∧ IsQuaternionAreolarDerivative f 0 Ω :=
  quaternion_morera_areolar hΩ

/-- **[BraMor, Proposition 3.2], p. 19**: a function `f` is left `(k)`-monogenic in `Ω` iff
`f ∈ C_{k−1}(Ω)` and `∫_{∂I} dσ D^{k−1}f = 0` for all `I ∈ I(Ω)`. -/
theorem proposition_3_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f Ω ∧
        ∀ a b, a ≤ b → Icc a b ⊆ Ω → quaternionBoxFlux a b (quaternionDirac^[k - 1] f) = 0 :=
  quaternionDirac_iterate_eqOn_zero_iff_boxFlux hk hΩ

/-- **[BraMor, Corollary of §3], p. 19**: a function `f` is polyharmonic of order `k` in `Ω`,
`Δᵏf = 0` in `Ω`, iff `f ∈ C_{2k−1}(Ω)` and `∫_{∂I} dσ D̄Δ^{k−1}f = 0` for all `I ∈ I(Ω)`. -/
theorem corollary_3 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ (2 * k : ℕ) f Ω ∧ EqOn (quaternionLaplacian^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (2 * k - 1 : ℕ) f Ω ∧ ∀ a b, a ≤ b → Icc a b ⊆ Ω →
        quaternionBoxFlux a b (quaternionConjDirac (quaternionLaplacian^[k - 1] f)) = 0 :=
  quaternionLaplacian_iterate_eqOn_zero_iff_boxFlux hk hΩ

/-- **[BraMor, Theorem 3.1], pp. 19–20**: a function `f` is left `(k)`-monogenic in `Ω` iff
`∫_{∂I} dσ_x ∑_{j<k} ((−1)ʲ/j!) x₀ʲ Dʲf(x) = 0` for all `I ∈ I(Ω)`. -/
theorem theorem_3_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f Ω) :
    EqOn (quaternionDirac^[k] f) 0 Ω ↔
      ∀ a b, a ≤ b → Icc a b ⊆ Ω → quaternionBoxFlux a b (fun x => ∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ j / (j.factorial : ℝ)) • ((x 0) ^ j • (quaternionDirac^[j] f) x)) = 0 :=
  quaternionDirac_iterate_eqOn_zero_iff_boxFlux_layer hk hΩ hf

/-- **[BraMor, Theorem 3.1], pp. 19–20**, with `f ∈ C_{k−1}(Ω)`: a function `f` is left
`(k)`-monogenic in `Ω` iff `f ∈ C_{k−1}(Ω)` and `∫_{∂I} dσ_x ∑_{j<k} ((−1)ʲ/j!) x₀ʲ Dʲf(x) = 0` for
all `I ∈ I(Ω)`. -/
theorem theorem_3_1_continuously_differentiable_k_sub_one {k : ℕ} (hk : 0 < k)
    {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f Ω ∧ ∀ a b, a ≤ b → Icc a b ⊆ Ω →
        quaternionBoxFlux a b (fun x => ∑ j ∈ Finset.range k,
          ((-1 : ℝ) ^ j / (j.factorial : ℝ)) • ((x 0) ^ j • (quaternionDirac^[j] f) x)) = 0 :=
  quaternionDirac_iterate_eqOn_zero_iff_boxFlux_layer_of_sub_one hk hΩ

/-- **[BraMor, Theorem 3.2], p. 20** (Morera's theorem): a function `f` is left `(k)`-monogenic in
`Ω` iff `f` is continuous in `Ω` and there exists a function `g`, left `(k−1)`-monogenic in `Ω`, such
that `∫_{∂I} dσ f = ∫_I g dx⁴` for all `I ∈ I(Ω)`: the areolar `D`-derivative of `f` is left
`(k−1)`-monogenic in `Ω`. -/
theorem theorem_3_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContinuousOn f Ω ∧ ∃ g : EuclideanPoint 4 → ℍ,
        (ContDiffOn ℝ (k - 1 : ℕ) g Ω ∧ EqOn (quaternionDirac^[k - 1] g) 0 Ω) ∧
        ∀ a b, a ≤ b → Icc a b ⊆ Ω → quaternionBoxFlux a b f = ∫ x in Icc a b, g x :=
  quaternion_morera_iterate hk hΩ

/-- **[BraMor, Proposition 4.1], p. 21**: if `f` is left `(k)`-monogenic in `Ω`, then for each
`x ∈ Ω` and each `J ∈ I(Ω ∖ {x})`,
`∫_{∂J} ∑_{j<k} (−1)ʲ ((ū − x̄)/ρ⁴)((u₀ − x₀)ʲ/j!) dσ_u Dʲf(u) = 0`. -/
theorem proposition_4_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f Ω) (hD : EqOn (quaternionDirac^[k] f) 0 Ω)
    {x a b : EuclideanPoint 4} (hab : a ≤ b) (hsub : Icc a b ⊆ Ω) (hx : x ∉ Icc a b) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] f) =
      0 :=
  sum_quaternionBoxFluxMul_kernel_eq_zero hΩ hf hD hab hsub hx

/-- **[BraMor, Proposition 4.2], p. 22**: if `f` belongs to `C_{k−1}(Ω)` and for each `x ∈ Ω` and
each `J ∈ I(Ω ∖ {x})`, `∫_{∂J} ∑_{j<k} (−1)ʲ ((ū − x̄)/ρ⁴)((u₀ − x₀)ʲ/j!) dσ_u Dʲf(u) = 0`, then `f`
is left `(k)`-monogenic in `Ω`. -/
theorem proposition_4_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ (k - 1 : ℕ) f Ω)
    (hJ : ∀ x ∈ Ω, ∀ a b, a ≤ b → Icc a b ⊆ Ω \ {x} →
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x))
          (quaternionDirac^[j] f) = 0) :
    ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω :=
  quaternionDirac_iterate_eqOn_zero_of_kernel_flux hk hΩ hf hJ

/-- **[BraMor, Definition 4.1], p. 22**, the equivalence with Definition 1.1 it asserts: `f` is
left `(k)`-monogenic in `Ω` iff `f ∈ C_{k−1}(Ω)` and for all `x ∈ Ω` and all `J ∈ I(Ω ∖ {x})`,
`∫_{∂J} ∑_{j<k} (−1)ʲ E_{j+1}(u − x) dσ_u Dʲf(u) = 0`. -/
theorem definition_4_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f Ω ∧ ∀ x ∈ Ω, ∀ a b, a ≤ b → Icc a b ⊆ Ω \ {x} →
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
          quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x))
            (quaternionDirac^[j] f) = 0 :=
  quaternionDirac_iterate_eqOn_zero_iff_kernel_flux hk hΩ

/-- **[BraMor, Definition 4.2], pp. 22–23**: `f = g^{(0)}` is extended left `(k)`-monogenic in `Ω`
iff `f` and `g^{(j)}`, `j = 1, …, k − 1`, are integrable on `∂I` for all `I ∈ I(Ω)` and for each
`x ∈ Ω` and each `J ∈ I(Ω ∖ {x})`, `∫_{∂J} ∑_{j<k} (−1)ʲ E_{j+1}(u − x) dσ_u g^{(j)}(u) = 0`. -/
theorem definition_4_2 (k : ℕ) (g : ℕ → EuclideanPoint 4 → ℍ) (Ω : Set (EuclideanPoint 4)) :
    IsQuaternionExtendedMonogenic k g Ω ↔
      (∀ j < k, ∀ a b, a ≤ b → Icc a b ⊆ Ω → ∀ i : Fin 4,
        IntegrableOn (fun x => g j (i.insertNth (b i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
        IntegrableOn (fun x => g j (i.insertNth (a i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ∧
      ∀ x ∈ Ω, ∀ a b, a ≤ b → Icc a b ⊆ Ω \ {x} →
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
          quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x)) (g j) = 0 :=
  Iff.rfl

/-- **[BraMor, §4, Remark 1)], p. 23**: if `f` is left `(k)`-monogenic in `Ω`, then `f` is also
extended left `(k)`-monogenic in `Ω` and `Dʲ[f] = Dʲf` in `Ω`. -/
theorem remark_4_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f Ω) (hD : EqOn (quaternionDirac^[k] f) 0 Ω) :
    IsQuaternionExtendedMonogenic k (fun j => quaternionDirac^[j] f) Ω :=
  isQuaternionExtendedMonogenic_of_monogenic hΩ hf hD

/-- **[BraMor, Theorem 4.1], p. 24**: if `f = g^{(0)}` is extended left `(k)`-monogenic in `Ω`, then
`Dᵐ[f]` is extended left `(k−m)`-monogenic in `Ω` and `D^{m+n}[f]` is its extended
`Dⁿ`-derivative. -/
theorem theorem_4_1 {k m : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {g : ℕ → EuclideanPoint 4 → ℍ} (hg : IsQuaternionExtendedMonogenic k g Ω) (hm : m ≤ k) :
    IsQuaternionExtendedMonogenic (k - m) (fun n => g (n + m)) Ω :=
  hg.shift hΩ hm

end CliffordAnalysis.BraMor
