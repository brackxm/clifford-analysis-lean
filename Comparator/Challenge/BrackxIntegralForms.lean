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
# The comparator challenge: [BraMor]

Generated from `CliffordAnalysis/Literature/BrackxIntegralForms.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Filter Set Topology

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BraMor

local notation "ℍ" => Quaternion ℝ

/-- **[BraMor, Proposition 1.1], p. 3** (Stokes' theorem), on a box `S = I`: for `f ∈ C₁(Ω; ℍ)`,
`∫_{∂S} dσ_x f = ∫_S Df dx⁴`. -/
theorem proposition_1_1 {a b : EuclideanPoint 4} (hab : a ≤ b) {f : EuclideanPoint 4 → ℍ}
    {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) (hsub : Icc a b ⊆ Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    quaternionBoxFlux a b f = ∫ x in Icc a b, quaternionDirac f x := sorry

/-- **[BraMor, Proposition 1.2], p. 4** (Green's identity), on a ball: for `f`, `g ∈ C_k(Ω; ℍ)`,
`∫_{∂S} ∑_{j<k} (−1)ʲ fD^{k−1−j} dσ_x Dʲg = ∫_S (fDᵏ·g + (−1)^{k−1} f·Dᵏg) dx⁴`. -/
theorem proposition_1_2 {k : ℕ} (hk : 0 < k) {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall c R ⊆ Ω) (hf : ContDiffOn ℝ k f Ω) (hg : ContDiffOn ℝ k g Ω) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (quaternionRightDirac^[k - 1 - j] f) (quaternionDirac^[j] g) =
      (∫ y in euclideanBall c R, quaternionRightDirac^[k] f y * g y) +
        (-1 : ℝ) ^ (k - 1) • ∫ y in euclideanBall c R, f y * quaternionDirac^[k] g y := sorry

/-- **[BraMor, Definition 2.1], p. 4**: `f`, integrable on the boundary `∂I` of all `I ∈ I(Ω)`, is
left areolar `D`-differentiable with left areolar `D`-derivative `g ∈ L₁^{loc}(Ω; ℍ)` iff for all
`I ∈ I(Ω)`, `∫_{∂I} dσ_x f = ∫_I g dx⁴`. -/
theorem definition_2_1 (f g : EuclideanPoint 4 → ℍ) (Ω : Set (EuclideanPoint 4)) :
    IsQuaternionAreolarDerivative f g Ω ↔
      (∀ a b, a ≤ b → Icc a b ⊆ Ω → ∀ i : Fin 4,
        IntegrableOn (fun x => f (i.insertNth (b i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
        IntegrableOn (fun x => f (i.insertNth (a i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ∧
      LocallyIntegrableOn g Ω ∧
      ∀ a b, a ≤ b → Icc a b ⊆ Ω → quaternionBoxFlux a b f = ∫ x in Icc a b, g x := sorry

/-- **[BraMor, Proposition 2.1], p. 5**: if `f ∈ C₁(Ω; ℍ)`, the classical (left) `D`-derivative and
the (left) areolar `D`-derivative of `f` in `Ω` coincide: `Df` is an areolar `D`-derivative, and
`D_a f = Df` a.e. -/
theorem proposition_2_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ 1 f Ω) :
    IsQuaternionAreolarDerivative f (quaternionDirac f) Ω ∧
      ∀ g, IsQuaternionAreolarDerivative f g Ω →
        ∀ᵐ x ∂(volume.restrict Ω), g x = quaternionDirac f x := sorry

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
      0 := sorry

/-- **[BraMor, Proposition 2.3], p. 10**: if the density `ξ₁` is integrable on the boundary `∂S`,
`P₁(x) = (1/ω₄) ∫_{∂S} ((ū − x̄)/ρ⁴) dσ_u ξ₁(u)` is left `(1)`-monogenic in `S̊` and in `co S`. -/
theorem proposition_2_3 {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R) {ξ : EuclideanPoint 4 → ℍ}
    (hξ : Continuous fun u : unitSphere 4 => ξ (c + R • euclideanSpaceEquiv 4 u)) :
    ContDiffOn ℝ ∞ (fun x => quaternionBallFlux c R (fun u => quaternionKernel 1 (u - x)) ξ)
        {x | euclideanNorm (x - c) ≠ R} ∧
      EqOn (quaternionDirac fun x => quaternionBallFlux c R (fun u => quaternionKernel 1 (u - x)) ξ) 0
        {x | euclideanNorm (x - c) ≠ R} := sorry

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
        (euclideanClosedBall c R)ᶜ := sorry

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
        (euclideanBall c R) := sorry

/-- **[BraMor, Lemma 2.1], p. 11**: if `f ∈ C₀(Ω; ℍ)` is areolar `D`-differentiable in `Ω` with
`g = D_a f ∈ C₀(Ω; ℍ)`, then for all `I ∈ I(Ω)`, `∫_{∂I} h dσ f = ∫_I h D_a f dx⁴` for any function
`h ∈ C₁(Ω; ℍ)` which is right `(1)`-monogenic in `Ω`. -/
theorem lemma_2_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (hfg : IsQuaternionAreolarDerivative f g Ω)
    {h : EuclideanPoint 4 → ℍ} (hh : ContDiffOn ℝ 1 h Ω) (hhD : EqOn (quaternionRightDirac h) 0 Ω)
    {a b : EuclideanPoint 4} (hab : a ≤ b) (hsub : Icc a b ⊆ Ω) :
    quaternionBoxFluxMul a b h f = ∫ x in Icc a b, h x * g x := sorry

/-- **[BraMor, Proposition 2.5], p. 14**: if `f ∈ C₀(Ω; ℍ)` is areolar `D`-differentiable with
`g = D_a f ∈ C₀(Ω; ℍ)`, then for all `I ∈ I(Ω)`,
`f(x) = (1/ω₄) ∫_{∂I} ((ū − x̄)/ρ⁴) dσ_u f(u) − (1/ω₄) ∫_I ((ū − x̄)/ρ⁴) D_a f(u) du⁴` for all
`x ∈ I̊`. -/
theorem proposition_2_5 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (hfg : IsQuaternionAreolarDerivative f g Ω)
    {a b : EuclideanPoint 4} (hsub : Icc a b ⊆ Ω) {x : EuclideanPoint 4}
    (hx : x ∈ interior (Icc a b)) :
    f x = quaternionBoxFluxMul a b (fun u => quaternionKernel 1 (u - x)) f -
      ∫ u in Icc a b, quaternionKernel 1 (u - x) * g u := sorry

/-- **[BraMor, Proposition 2.6], p. 17**: if `f ∈ C₀(Ω; ℍ)` is areolar `D`-differentiable with
`D_a f ∈ C₀(Ω; ℍ)`, then the areolar `D`-derivative and the distributional `D`-derivative coincide. -/
theorem proposition_2_6 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (hfg : IsQuaternionAreolarDerivative f g Ω)
    {φ : EuclideanPoint 4 → ℍ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ x, φ x * g x = -∫ x, quaternionRightDirac φ x * f x := sorry

/-- **[BraMor, Proposition 3.1], p. 18**: a function `f` is left `(1)`-monogenic in `Ω` iff `f` is
continuous and areolar `D`-differentiable in `Ω` with `D_a f` vanishing in `Ω`. -/
theorem proposition_3_1 {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ 1 f Ω ∧ EqOn (quaternionDirac f) 0 Ω) ↔
      ContinuousOn f Ω ∧ IsQuaternionAreolarDerivative f 0 Ω := sorry

/-- **[BraMor, Proposition 3.2], p. 19**: a function `f` is left `(k)`-monogenic in `Ω` iff
`f ∈ C_{k−1}(Ω)` and `∫_{∂I} dσ D^{k−1}f = 0` for all `I ∈ I(Ω)`. -/
theorem proposition_3_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f Ω ∧
        ∀ a b, a ≤ b → Icc a b ⊆ Ω → quaternionBoxFlux a b (quaternionDirac^[k - 1] f) = 0 := sorry

/-- **[BraMor, Corollary of §3], p. 19**: a function `f` is polyharmonic of order `k` in `Ω`,
`Δᵏf = 0` in `Ω`, iff `f ∈ C_{2k−1}(Ω)` and `∫_{∂I} dσ D̄Δ^{k−1}f = 0` for all `I ∈ I(Ω)`. -/
theorem corollary_3 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ (2 * k : ℕ) f Ω ∧ EqOn (quaternionLaplacian^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (2 * k - 1 : ℕ) f Ω ∧ ∀ a b, a ≤ b → Icc a b ⊆ Ω →
        quaternionBoxFlux a b (quaternionConjDirac (quaternionLaplacian^[k - 1] f)) = 0 := sorry

/-- **[BraMor, Theorem 3.1], pp. 19–20**: a function `f` is left `(k)`-monogenic in `Ω` iff
`∫_{∂I} dσ_x ∑_{j<k} ((−1)ʲ/j!) x₀ʲ Dʲf(x) = 0` for all `I ∈ I(Ω)`. -/
theorem theorem_3_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f Ω) :
    EqOn (quaternionDirac^[k] f) 0 Ω ↔
      ∀ a b, a ≤ b → Icc a b ⊆ Ω → quaternionBoxFlux a b (fun x => ∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ j / (j.factorial : ℝ)) • ((x 0) ^ j • (quaternionDirac^[j] f) x)) = 0 := sorry

/-- **[BraMor, Theorem 3.1], pp. 19–20**, with `f ∈ C_{k−1}(Ω)`: a function `f` is left
`(k)`-monogenic in `Ω` iff `f ∈ C_{k−1}(Ω)` and `∫_{∂I} dσ_x ∑_{j<k} ((−1)ʲ/j!) x₀ʲ Dʲf(x) = 0` for
all `I ∈ I(Ω)`. -/
theorem theorem_3_1_continuously_differentiable_k_sub_one {k : ℕ} (hk : 0 < k)
    {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f Ω ∧ ∀ a b, a ≤ b → Icc a b ⊆ Ω →
        quaternionBoxFlux a b (fun x => ∑ j ∈ Finset.range k,
          ((-1 : ℝ) ^ j / (j.factorial : ℝ)) • ((x 0) ^ j • (quaternionDirac^[j] f) x)) = 0 := sorry

/-- **[BraMor, Theorem 3.2], p. 20** (Morera's theorem): a function `f` is left `(k)`-monogenic in
`Ω` iff `f` is continuous in `Ω` and there exists a function `g`, left `(k−1)`-monogenic in `Ω`, such
that `∫_{∂I} dσ f = ∫_I g dx⁴` for all `I ∈ I(Ω)`: the areolar `D`-derivative of `f` is left
`(k−1)`-monogenic in `Ω`. -/
theorem theorem_3_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContinuousOn f Ω ∧ ∃ g : EuclideanPoint 4 → ℍ,
        (ContDiffOn ℝ (k - 1 : ℕ) g Ω ∧ EqOn (quaternionDirac^[k - 1] g) 0 Ω) ∧
        ∀ a b, a ≤ b → Icc a b ⊆ Ω → quaternionBoxFlux a b f = ∫ x in Icc a b, g x := sorry

/-- **[BraMor, Proposition 4.1], p. 21**: if `f` is left `(k)`-monogenic in `Ω`, then for each
`x ∈ Ω` and each `J ∈ I(Ω ∖ {x})`,
`∫_{∂J} ∑_{j<k} (−1)ʲ ((ū − x̄)/ρ⁴)((u₀ − x₀)ʲ/j!) dσ_u Dʲf(u) = 0`. -/
theorem proposition_4_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f Ω) (hD : EqOn (quaternionDirac^[k] f) 0 Ω)
    {x a b : EuclideanPoint 4} (hab : a ≤ b) (hsub : Icc a b ⊆ Ω) (hx : x ∉ Icc a b) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] f) =
      0 := sorry

/-- **[BraMor, Proposition 4.2], p. 22**: if `f` belongs to `C_{k−1}(Ω)` and for each `x ∈ Ω` and
each `J ∈ I(Ω ∖ {x})`, `∫_{∂J} ∑_{j<k} (−1)ʲ ((ū − x̄)/ρ⁴)((u₀ − x₀)ʲ/j!) dσ_u Dʲf(u) = 0`, then `f`
is left `(k)`-monogenic in `Ω`. -/
theorem proposition_4_2 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ (k - 1 : ℕ) f Ω)
    (hJ : ∀ x ∈ Ω, ∀ a b, a ≤ b → Icc a b ⊆ Ω \ {x} →
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x))
          (quaternionDirac^[j] f) = 0) :
    ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω := sorry

/-- **[BraMor, Definition 4.1], p. 22**, the equivalence with Definition 1.1 it asserts: `f` is
left `(k)`-monogenic in `Ω` iff `f ∈ C_{k−1}(Ω)` and for all `x ∈ Ω` and all `J ∈ I(Ω ∖ {x})`,
`∫_{∂J} ∑_{j<k} (−1)ʲ E_{j+1}(u − x) dσ_u Dʲf(u) = 0`. -/
theorem definition_4_1 {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f Ω ∧ ∀ x ∈ Ω, ∀ a b, a ≤ b → Icc a b ⊆ Ω \ {x} →
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
          quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x))
            (quaternionDirac^[j] f) = 0 := sorry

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
          quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x)) (g j) = 0 := sorry

/-- **[BraMor, §4, Remark 1)], p. 23**: if `f` is left `(k)`-monogenic in `Ω`, then `f` is also
extended left `(k)`-monogenic in `Ω` and `Dʲ[f] = Dʲf` in `Ω`. -/
theorem remark_4_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f Ω) (hD : EqOn (quaternionDirac^[k] f) 0 Ω) :
    IsQuaternionExtendedMonogenic k (fun j => quaternionDirac^[j] f) Ω := sorry

/-- **[BraMor, Theorem 4.1], p. 24**: if `f = g^{(0)}` is extended left `(k)`-monogenic in `Ω`, then
`Dᵐ[f]` is extended left `(k−m)`-monogenic in `Ω` and `D^{m+n}[f]` is its extended
`Dⁿ`-derivative. -/
theorem theorem_4_1 {k m : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {g : ℕ → EuclideanPoint 4 → ℍ} (hg : IsQuaternionExtendedMonogenic k g Ω) (hm : m ≤ k) :
    IsQuaternionExtendedMonogenic (k - m) (fun n => g (n + m)) Ω := sorry

end CliffordAnalysis.Comparator.BraMor
