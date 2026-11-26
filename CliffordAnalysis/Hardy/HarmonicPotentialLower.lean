/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HarmonicPotentialLowDim
public import ClassicalAnalysis.HalfSpace.PotentialReflection

/-!
# The chain of potentials in the lower half space and the jumps across `ℝᵐ`

[BDeBDeS15]. The potentials `C(k, X)` of [BDeBDeS14] (`Hardy/HarmonicPotentialChain.lean`) live in
the upper half space, with symbols `σ_k(ξ)e^{−2π|ξ|x₀}X(ξ)`. In the lower half space `x₀ < 0` the
potentials of the chain are their reflections `C⁻(k, X)(x̲, x₀) = (−1)ᵏ C(k, X̃)(x̲, −x₀)`, where
`X ↦ X̃` is the automorphism `h ↦ −h` of the coefficient algebra (`ChainCoeff.refl`): their symbols
are `−(2π|ξ|)^{−k−1}e^{2π|ξ|x₀}X̃(ξ)`, decaying as `x₀ → −∞`. They obey the rules of the chain of
the upper half space verbatim: `∂_{x₀}C⁻(k, X) = C⁻(k − 1, X)`, `−∂C⁻(k, X) = C⁻(k − 1, hX)`,
`ē₀C⁻(k, X) = C⁻(k, ē₀X)`; so `C⁻_k = C⁻(k, c)` is monogenic in `ℝ₋^{m+1}` and `D̄C⁻_k = C⁻_{k−1}`.
Their boundary values from below are `a⁻_k = (−1)ᵏa_k`, `b⁻_k = (−1)^{k+1}b_k`.

* `ChainCoeff.refl` — `α + βh + γē₀ + δē₀h ↦ α − βh + γē₀ − δē₀h`, an algebra automorphism;
* `chainKernelLower m k X`, `chainDistLower m k t X` — the potential in `ℝ₋^{m+1}` and its slice at
  `x₀ = t ≤ 0` (its boundary value at `t = 0`); `tendsto_integral_chainKernelLower` — the limit
  `x₀ → 0−`;
* `fderiv_chainKernelLower_time`, `spatialDiracHS_chainKernelLower`,
  `cliffordLift_conjGenZeroOp_chainKernelLower`, `cauchyRiemannConjHS_chainKernelLower`,
  `isMonogenicHS_chainKernelLower_c` — the rules of the chain below;
* `chainDistLower_a`, `chainDistLower_b`, `chainDistLower_c` — the boundary values from below;
  `chainDist_c_sub_chainDistLower_c`, `chainDist_c_add_chainDistLower_c` — **the jumps**
  `c⁺_k ∓ c⁻_k`;
* `IsMonogenicJump T F G` — **`T ↔ (F, G)`**: `F`, `G` monogenic in `ℝ₊^{m+1}`, `ℝ₋^{m+1}` with
  `T = lim_{x₀→0+} F − lim_{x₀→0−} G`; `isMonogenicJump_chainKernel` and its right-multiplied form
  `isMonogenicJump_chainKernel_mulRight`;
* `not_isMonogenicHS_conjGenZeroOp_chainKernel` — `ē₀C_k` is not monogenic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Module Set ClassicalAnalysis
open scoped SchwartzMap FourierTransform LineDeriv

namespace CliffordAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "Cl" => EuclideanCliffordAlgebra (m + 1)
set_option hygiene false in
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The reflection of the coefficients -/

namespace ChainCoeff

/-- **The reflection** `h ↦ −h`: `α + βh + γē₀ + δē₀h ↦ α − βh + γē₀ − δē₀h`, the symbol side of
`x₀ ↦ −x₀`. -/
def refl (X : ChainCoeff) : ChainCoeff := ⟨X.one, -X.hil, X.ezero, -X.ezeroHil⟩

theorem refl_mul (X Y : ChainCoeff) : (X * Y).refl = X.refl * Y.refl := by
  ext <;> simp only [refl, mul_def] <;> ring

theorem refl_add (X Y : ChainCoeff) : (X + Y).refl = X.refl + Y.refl := by
  ext <;> simp only [refl, add_def] <;> ring

theorem refl_smul (r : ℂ) (X : ChainCoeff) : (r • X).refl = r • X.refl := by
  ext <;> simp only [refl, smul_def] <;> ring

@[simp] theorem refl_a : a.refl = a := by ext <;> simp [refl, a]

@[simp] theorem refl_b : b.refl = (-1 : ℂ) • b := by ext <;> simp [refl, b]

@[simp] theorem refl_e0 : e0.refl = e0 := by ext <;> simp [refl, e0]

@[simp] theorem refl_e0b : e0b.refl = (-1 : ℂ) • e0b := by ext <;> simp [refl, e0b]

theorem refl_c : c.refl = (2⁻¹ : ℂ) • a + (-2⁻¹ : ℂ) • e0b := by
  ext <;> simp [refl, c, a, e0b, smul_def, add_def]

theorem e0b_mul_e0_mul_c : e0b * (e0 * c) = (-1 : ℂ) • (e0 * c) := by
  ext <;> simp [mul_def, e0, c, e0b]

end ChainCoeff

/-! ## Linearity of the distributions in the coefficients -/

theorem chainDist_smul (k : ℤ) (t : ℝ) (r : ℂ) (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl) :
    chainDist m k t (r • X) ℓ = r • chainDist m k t X ℓ := by
  simp only [chainDist, ChainCoeff.smul_def, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1; ring
  · exact Finset.sum_congr rfl fun j _ => by congr 1; ring

theorem chainDist_add (k : ℤ) (t : ℝ) (X Y : ChainCoeff) (ℓ : Module.Dual ℝ Cl) :
    chainDist m k t (X + Y) ℓ = chainDist m k t X ℓ + chainDist m k t Y ℓ := by
  ext φ
  simp only [chainDist, ChainCoeff.add_def, add_apply,
    smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib]
  ring

/-! ## The potentials in the lower half space -/

variable (m) in
/-- **The potential with coefficients `X` in `ℝ₋^{m+1}`**: `C⁻(k, X)(x̲, x₀) =
(−1)ᵏ C(k, X̃)(x̲, −x₀)`, `x₀ < 0`, with symbol `−(2π|ξ|)^{−k−1}e^{2π|ξ|x₀}X̃(ξ)`. `X = a`: `A⁻_k`;
`X = b`: `B⁻_k`; `X = c`: `C⁻_k = ½A⁻_k + ½ē₀B⁻_k`. -/
def chainKernelLower (k : ℤ) (X : ChainCoeff) (q : 𝔼 × ℝ) : CliffordC m :=
  ((-1 : ℂ) ^ k) • chainKernel m k X.refl (q.1, -q.2)

variable (m) in
/-- **The slice of `C⁻(k, X)` at `x₀ = t ≤ 0`** as a distribution in `x̲`, read through every `ℓ`;
for `t = 0` its boundary value from below. -/
def chainDistLower (k : ℤ) (t : ℝ) (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl) : 𝓢'(𝔼, ℂ) :=
  ((-1 : ℂ) ^ k) • chainDist m k (-t) X.refl ℓ

/-- **The reflection** `(x̲, x₀) ↦ (x̲, −x₀)`. -/
def reflHS : (𝔼 × ℝ) →L[ℝ] 𝔼 × ℝ :=
  (ContinuousLinearMap.fst ℝ 𝔼 ℝ).prod (-ContinuousLinearMap.snd ℝ 𝔼 ℝ)

@[simp] theorem reflHS_apply (q : 𝔼 × ℝ) : reflHS q = (q.1, -q.2) := rfl

theorem chainKernelLower_eq (k : ℤ) (X : ChainCoeff) :
    chainKernelLower m k X = fun q => ((-1 : ℂ) ^ k) • (chainKernel m k X.refl ∘ reflHS) q := rfl

theorem differentiableAt_chainKernel {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) : DifferentiableAt ℝ (chainKernel m k X) q :=
  ((contDiffOn_halfSpaceExt (halfSpaceSymbol_chainKernel hk X)).differentiableOn
    (by norm_num)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hq)

theorem contDiffOn_chainKernelLower {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff) :
    ContDiffOn ℝ 1 (chainKernelLower m k X) {q | q.2 < 0} := by
  rw [chainKernelLower_eq]
  exact ContDiffOn.const_smul _ ((contDiffOn_halfSpaceExt
    (halfSpaceSymbol_chainKernel hk X.refl)).comp reflHS.contDiff.contDiffOn
      fun q (hq : q.2 < 0) => show 0 < (reflHS q).2 by simp; linarith)

/-- The derivative of the reflected potential: `d C⁻(k, X)(q) v = (−1)ᵏ dC(k, X̃)(q̃)(ṽ)`. -/
theorem fderiv_chainKernelLower {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff) {q : 𝔼 × ℝ}
    (hq : q.2 < 0) (v : 𝔼 × ℝ) :
    fderiv ℝ (chainKernelLower m k X) q v =
      ((-1 : ℂ) ^ k) • fderiv ℝ (chainKernel m k X.refl) (q.1, -q.2) (v.1, -v.2) := by
  have hd := differentiableAt_chainKernel hk X.refl (q := (q.1, -q.2)) (by simp; linarith)
  change fderiv ℝ (((-1 : ℂ) ^ k) • (chainKernel m k X.refl ∘ reflHS)) q v = _
  rw [fderiv_const_smul (hd.comp q reflHS.differentiableAt),
    smul_apply, fderiv_comp q hd reflHS.differentiableAt,
    ContinuousLinearMap.fderiv]
  rfl

/-- **`∂_{x₀}C⁻(k, X) = C⁻(k − 1, X)`.** -/
theorem fderiv_chainKernelLower_time (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    fderiv ℝ (chainKernelLower m k X) q (0, 1) = chainKernelLower m (k - 1) X q := by
  rw [fderiv_chainKernelLower hk X hq, show ((0, 1) : 𝔼 × ℝ).1 = 0 from rfl,
    show (-((0, 1) : 𝔼 × ℝ).2 : ℝ) = -1 from rfl,
    show ((0 : 𝔼), (-1 : ℝ)) = -((0 : 𝔼), (1 : ℝ)) by simp, map_neg,
    fderiv_chainKernel_time hm hk _ (by simp; linarith), chainKernelLower,
    ClassicalAnalysis.neg_one_zpow_sub_one, smul_neg, neg_smul]

/-- `∂ = ∑ⱼ eⱼ∂ⱼ` of the reflected potential. -/
theorem spatialDiracHS_chainKernelLower_eq {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    spatialDiracHS (chainKernelLower m k X) q =
      ((-1 : ℂ) ^ k) • spatialDiracHS (chainKernel m k X.refl) (q.1, -q.2) := by
  simp only [spatialDiracHS, fderiv_chainKernelLower hk X hq, neg_zero, map_smul,
    Finset.smul_sum]

/-- **`−∂C⁻(k, X) = C⁻(k − 1, hX)`.** -/
theorem spatialDiracHS_chainKernelLower (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    spatialDiracHS (chainKernelLower m k X) q =
      -chainKernelLower m (k - 1) (ChainCoeff.b * X) q := by
  rw [spatialDiracHS_chainKernelLower_eq hk X hq,
    spatialDiracHS_chainKernel hm hk _ (by simp; linarith), chainKernelLower,
    ChainCoeff.refl_mul, ChainCoeff.refl_b, smul_mul_assoc, chainKernel_smul,
    ClassicalAnalysis.neg_one_zpow_sub_one, smul_smul, smul_neg, ← neg_smul, ← neg_smul]
  congr 1
  ring

/-- **`ē₀C⁻(k, X) = C⁻(k, ē₀X)`.** -/
theorem cliffordLift_conjGenZeroOp_chainKernelLower {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    cliffordLift m (conjGenZeroOp m) (chainKernelLower m k X q) =
      chainKernelLower m k (ChainCoeff.e0 * X) q := by
  rw [chainKernelLower, map_smul, cliffordLift_conjGenZeroOp_chainKernel hk _ (by simp; linarith),
    chainKernelLower, ChainCoeff.refl_mul, ChainCoeff.refl_e0]

theorem chainKernelLower_add {k : ℤ} (hk : k + 1 < m) (X Y : ChainCoeff) {q : 𝔼 × ℝ}
    (hq : q.2 < 0) :
    chainKernelLower m k (X + Y) q = chainKernelLower m k X q + chainKernelLower m k Y q := by
  rw [chainKernelLower, ChainCoeff.refl_add, chainKernel_add hk _ _ (by simp; linarith), smul_add]
  rfl

theorem chainKernelLower_smul (k : ℤ) (r : ℂ) (X : ChainCoeff) (q : 𝔼 × ℝ) :
    chainKernelLower m k (r • X) q = r • chainKernelLower m k X q := by
  rw [chainKernelLower, ChainCoeff.refl_smul, chainKernel_smul, smul_comm]
  rfl

/-- **`D̄C⁻(k, X) = C⁻(k − 1, cX)`.** -/
theorem cauchyRiemannConjHS_chainKernelLower (hm : 0 < m) {k : ℤ} (hk : k + 1 < m)
    (X : ChainCoeff) {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    cauchyRiemannConjHS (chainKernelLower m k X) q =
      chainKernelLower m (k - 1) (ChainCoeff.c * X) q := by
  rw [cauchyRiemannConjHS, fderiv_chainKernelLower_time hm hk X hq,
    spatialDiracHS_chainKernelLower hm hk X hq, map_neg, sub_neg_eq_add,
    cliffordLift_conjGenZeroOp_chainKernelLower (by omega) _ hq, ChainCoeff.e0_mul_b_mul,
    ChainCoeff.c_mul_eq, chainKernelLower_add (by omega) _ _ hq, chainKernelLower_smul,
    chainKernelLower_smul, smul_add]

/-- **`DC⁻(k, X) = ½(C⁻(k − 1, X) − C⁻(k − 1, ē₀hX))`.** -/
theorem cauchyRiemannHS_chainKernelLower (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    cauchyRiemannHS (chainKernelLower m k X) q = (2⁻¹ : ℂ) • (chainKernelLower m (k - 1) X q -
      chainKernelLower m (k - 1) (ChainCoeff.e0b * X) q) := by
  rw [cauchyRiemannHS, fderiv_chainKernelLower_time hm hk X hq,
    spatialDiracHS_chainKernelLower hm hk X hq, map_neg,
    cliffordLift_conjGenZeroOp_chainKernelLower (by omega) _ hq, ChainCoeff.e0_mul_b_mul,
    ← sub_eq_add_neg]

/-- **`C⁻_k` is monogenic in `ℝ₋^{m+1}`**: `DC⁻_k = 0`. -/
theorem isMonogenicHS_chainKernelLower_c (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) :
    IsMonogenicHS (chainKernelLower m k ChainCoeff.c) {q | q.2 < 0} :=
  ⟨contDiffOn_chainKernelLower hk _, fun q hq => by
    rw [diracHS_eq_cauchyRiemannHS, cauchyRiemannHS_chainKernelLower hm hk _ hq,
      ChainCoeff.e0b_mul_c, sub_self, smul_zero, map_zero, smul_zero]⟩

/-! ## The boundary values from below -/

/-- **The distributional boundary value from below**: `C⁻(·, x₀) → D⁻(k, 0, X)` in `𝓢'` as
`x₀ → 0−`, read through `ℓ`. -/
theorem tendsto_integral_chainKernelLower {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    (ℓ : Module.Dual ℝ Cl) (φ : 𝓢(𝔼, ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernelLower m k X (x, t)) * φ x) (𝓝[<] 0)
      (𝓝 (chainDistLower m k 0 X ℓ φ)) := by
  have h := ((tendsto_integral_chainKernel hk X.refl ℓ φ).comp tendsto_neg_nhdsLT_zero).const_mul
    ((-1 : ℂ) ^ k)
  simp only [chainDistLower, neg_zero, smul_apply, smul_eq_mul]
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, chainKernelLower, map_smul, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- `a⁻ = (−1)ᵏa`: `D⁻(k, t, a) = (−1)ᵏD(k, −t, a)`. -/
theorem chainDistLower_a (k : ℤ) (t : ℝ) (ℓ : Module.Dual ℝ Cl) :
    chainDistLower m k t ChainCoeff.a ℓ = ((-1 : ℂ) ^ k) • chainDist m k (-t) ChainCoeff.a ℓ := by
  rw [chainDistLower, ChainCoeff.refl_a]

/-- `b⁻ = (−1)^{k+1}b`: `D⁻(k, t, b) = −(−1)ᵏD(k, −t, b)`. -/
theorem chainDistLower_b (k : ℤ) (t : ℝ) (ℓ : Module.Dual ℝ Cl) :
    chainDistLower m k t ChainCoeff.b ℓ =
      -(((-1 : ℂ) ^ k) • chainDist m k (-t) ChainCoeff.b ℓ) := by
  rw [chainDistLower, ChainCoeff.refl_b, chainDist_smul]
  module

/-- `c⁻_k = (−1)ᵏ(½a_k − ½ē₀b_k)`. -/
theorem chainDistLower_c (k : ℤ) (t : ℝ) (ℓ : Module.Dual ℝ Cl) :
    chainDistLower m k t ChainCoeff.c ℓ = ((-1 : ℂ) ^ k) • ((2⁻¹ : ℂ) •
      chainDist m k (-t) ChainCoeff.a ℓ - (2⁻¹ : ℂ) • chainDist m k (-t) ChainCoeff.e0b ℓ) := by
  rw [chainDistLower, ChainCoeff.refl_c, chainDist_add, chainDist_smul, chainDist_smul]
  module

/-- **The jump** `c⁺_k − c⁻_k = ½(1 − (−1)ᵏ)a_k + ½(1 + (−1)ᵏ)ē₀b_k`. -/
theorem chainDist_c_sub_chainDistLower_c (k : ℤ) (ℓ : Module.Dual ℝ Cl) :
    chainDist m k 0 ChainCoeff.c ℓ - chainDistLower m k 0 ChainCoeff.c ℓ =
      ((1 - (-1 : ℂ) ^ k) / 2) • chainDist m k 0 ChainCoeff.a ℓ +
        ((1 + (-1 : ℂ) ^ k) / 2) • chainDist m k 0 ChainCoeff.e0b ℓ := by
  rw [chainDistLower_c, chainDist_c, neg_zero]
  module

/-- **The sum** `c⁺_k + c⁻_k = ½(1 + (−1)ᵏ)a_k + ½(1 − (−1)ᵏ)ē₀b_k`. -/
theorem chainDist_c_add_chainDistLower_c (k : ℤ) (ℓ : Module.Dual ℝ Cl) :
    chainDist m k 0 ChainCoeff.c ℓ + chainDistLower m k 0 ChainCoeff.c ℓ =
      ((1 + (-1 : ℂ) ^ k) / 2) • chainDist m k 0 ChainCoeff.a ℓ +
        ((1 - (-1 : ℂ) ^ k) / 2) • chainDist m k 0 ChainCoeff.e0b ℓ := by
  rw [chainDistLower_c, chainDist_c, neg_zero]
  module

/-- For even `k`: `c⁺_k − c⁻_k = ē₀b_k`, `c⁺_k + c⁻_k = a_k`. -/
theorem chainDist_c_jump_even {k : ℤ} (hk : Even k) (ℓ : Module.Dual ℝ Cl) :
    chainDist m k 0 ChainCoeff.c ℓ - chainDistLower m k 0 ChainCoeff.c ℓ =
        chainDist m k 0 ChainCoeff.e0b ℓ ∧
      chainDist m k 0 ChainCoeff.c ℓ + chainDistLower m k 0 ChainCoeff.c ℓ =
        chainDist m k 0 ChainCoeff.a ℓ := by
  rw [chainDist_c_sub_chainDistLower_c, chainDist_c_add_chainDistLower_c, hk.neg_one_zpow]
  constructor <;> module

/-- For odd `k`: `c⁺_k − c⁻_k = a_k`, `c⁺_k + c⁻_k = ē₀b_k`. -/
theorem chainDist_c_jump_odd {k : ℤ} (hk : Odd k) (ℓ : Module.Dual ℝ Cl) :
    chainDist m k 0 ChainCoeff.c ℓ - chainDistLower m k 0 ChainCoeff.c ℓ =
        chainDist m k 0 ChainCoeff.a ℓ ∧
      chainDist m k 0 ChainCoeff.c ℓ + chainDistLower m k 0 ChainCoeff.c ℓ =
        chainDist m k 0 ChainCoeff.e0b ℓ := by
  rw [chainDist_c_sub_chainDistLower_c, chainDist_c_add_chainDistLower_c, hk.neg_one_zpow]
  constructor <;> module

/-! ## Right multiplication by `ē₀` -/

theorem chainCoeffEval_comp_mulRight (ℓ : Module.Dual ℝ Cl) (X : ChainCoeff) (ξ : 𝔼) :
    chainCoeffEval (ℓ ∘ₗ LinearMap.mulRight ℝ (conjGenZero m)) X ξ =
      chainCoeffEval ℓ (X * ChainCoeff.e0) ξ := by
  have h1 : conjGenZero m * ι (spatialVec ξ) * conjGenZero m = ι (spatialVec ξ) := by
    rw [mul_assoc, spatialVec_mul_conjGenZero, mul_neg, ← mul_assoc, conjGenZero_mul_self,
      neg_one_mul, neg_neg]
  simp only [chainCoeffEval, LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul,
    conjGenZero_mul_self, spatialVec_mul_conjGenZero, h1, map_neg, ChainCoeff.mul_def,
    ChainCoeff.e0]
  push_cast
  ring

/-- **`D(k, t, X)ē₀ = D(k, t, Xē₀)`.** -/
theorem chainDist_comp_mulRight {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t) (X : ChainCoeff)
    (ℓ : Module.Dual ℝ Cl) :
    chainDist m k t X (ℓ ∘ₗ LinearMap.mulRight ℝ (conjGenZero m)) =
      chainDist m k t (X * ChainCoeff.e0) ℓ := by
  refine eq_of_isFunctionDist_fourier (isFunctionDist_fourier_chainDist hk ht X _) ?_
  refine (isFunctionDist_fourier_chainDist hk ht _ ℓ).congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [chainCoeffEval_comp_mulRight]

/-- **`D⁻(k, t, X)ē₀ = D⁻(k, t, Xē₀)`.** -/
theorem chainDistLower_comp_mulRight {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : t ≤ 0)
    (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl) :
    chainDistLower m k t X (ℓ ∘ₗ LinearMap.mulRight ℝ (conjGenZero m)) =
      chainDistLower m k t (X * ChainCoeff.e0) ℓ := by
  rw [chainDistLower, chainDist_comp_mulRight hk (by linarith), chainDistLower,
    ChainCoeff.refl_mul, ChainCoeff.refl_e0]

/-! ## The jumps of monogenic functions across `ℝᵐ` -/

variable (m) in
/-- **`T ↔ (F, G)`**: `F`, `G` monogenic in `ℝ₊^{m+1}`, `ℝ₋^{m+1}`, and
`T = lim_{x₀→0+} F(·, x₀) − lim_{x₀→0−} G(·, x₀)`, the limits in distributional sense, read through
every `ℓ` against every Schwartz function. -/
def IsMonogenicJump (T : Module.Dual ℝ Cl → 𝓢'(𝔼, ℂ)) (F G : 𝔼 × ℝ → CliffordC m) : Prop :=
  IsMonogenicHS F {q | 0 < q.2} ∧ IsMonogenicHS G {q | q.2 < 0} ∧
    ∃ T₁ T₂ : Module.Dual ℝ Cl → 𝓢'(𝔼, ℂ),
      (∀ ℓ φ, Tendsto (fun t => ∫ x, cliffordEvalC ℓ (F (x, t)) * φ x) (𝓝[>] 0)
        (𝓝 (T₁ ℓ φ))) ∧
      (∀ ℓ φ, Tendsto (fun t => ∫ x, cliffordEvalC ℓ (G (x, t)) * φ x) (𝓝[<] 0)
        (𝓝 (T₂ ℓ φ))) ∧
      T = T₁ - T₂

/-- **`sc⁺_k − s′c⁻_k ↔ (sC⁺_k, s′C⁻_k)`.** -/
theorem isMonogenicJump_chainKernel (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (s s' : ℂ) :
    IsMonogenicJump m (fun ℓ => s • chainDist m k 0 ChainCoeff.c ℓ -
        s' • chainDistLower m k 0 ChainCoeff.c ℓ)
      (fun q => s • chainKernel m k ChainCoeff.c q)
      (fun q => s' • chainKernelLower m k ChainCoeff.c q) := by
  refine ⟨(isMonogenicHS_chainKernel_c hm hk).const_smul isOpen_upperHS s,
    (isMonogenicHS_chainKernelLower_c hm hk).const_smul isOpen_lowerHS s',
    fun ℓ => s • chainDist m k 0 ChainCoeff.c ℓ, fun ℓ => s' • chainDistLower m k 0 ChainCoeff.c ℓ,
    fun ℓ φ => ?_, fun ℓ φ => ?_, rfl⟩
  · simpa only [map_smul, smul_eq_mul, mul_assoc, integral_const_mul, smul_apply] using
      (tendsto_integral_chainKernel hk ChainCoeff.c ℓ φ).const_mul s
  · simpa only [map_smul, smul_eq_mul, mul_assoc, integral_const_mul, smul_apply] using
      (tendsto_integral_chainKernelLower hk ChainCoeff.c ℓ φ).const_mul s'

/-- **`(sc⁺_k − s′c⁻_k)ē₀ ↔ (sC⁺_kē₀, s′C⁻_kē₀)`.** -/
theorem isMonogenicJump_chainKernel_mulRight (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (s s' : ℂ) :
    IsMonogenicJump m (fun ℓ => s • chainDist m k 0 (ChainCoeff.c * ChainCoeff.e0) ℓ -
        s' • chainDistLower m k 0 (ChainCoeff.c * ChainCoeff.e0) ℓ)
      (fun q => s • cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernel m k ChainCoeff.c q))
      (fun q => s' • cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernelLower m k ChainCoeff.c q)) := by
  refine ⟨((isMonogenicHS_chainKernel_c hm hk).mulRight isOpen_upperHS _).const_smul
    isOpen_upperHS s, ((isMonogenicHS_chainKernelLower_c hm hk).mulRight isOpen_lowerHS
    _).const_smul isOpen_lowerHS s', _, _, fun ℓ φ => ?_, fun ℓ φ => ?_, rfl⟩
  · simpa only [map_smul, smul_eq_mul, mul_assoc, integral_const_mul, smul_apply,
      cliffordEvalC_cliffordLift, chainDist_comp_mulRight hk le_rfl] using
      (tendsto_integral_chainKernel hk ChainCoeff.c
        (ℓ ∘ₗ LinearMap.mulRight ℝ (conjGenZero m)) φ).const_mul s
  · simpa only [map_smul, smul_eq_mul, mul_assoc, integral_const_mul, smul_apply,
      cliffordEvalC_cliffordLift, chainDistLower_comp_mulRight hk le_rfl] using
      (tendsto_integral_chainKernelLower hk ChainCoeff.c
        (ℓ ∘ₗ LinearMap.mulRight ℝ (conjGenZero m)) φ).const_mul s'

/-- **`a_k ↔ (C⁺_k, (−1)^{k+1}C⁻_k)`**: `c⁺_k − (−1)^{k+1}c⁻_k = a_k`. -/
theorem isMonogenicJump_chainDist_a (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) :
    IsMonogenicJump m (chainDist m k 0 ChainCoeff.a) (chainKernel m k ChainCoeff.c)
      (fun q => ((-1 : ℂ) ^ (k + 1)) • chainKernelLower m k ChainCoeff.c q) := by
  have h := isMonogenicJump_chainKernel hm hk 1 ((-1 : ℂ) ^ (k + 1))
  simp only [one_smul] at h
  convert h using 1
  funext ℓ
  rw [chainDistLower_c, chainDist_c, neg_zero]
  rcases Int.even_or_odd k with he | ho
  · rw [he.neg_one_zpow, he.add_one.neg_one_zpow]; module
  · rw [ho.neg_one_zpow, ho.add_one.neg_one_zpow]; module

theorem ChainCoeff.c_mul_e0 : ChainCoeff.c * ChainCoeff.e0 = ⟨0, 1 / 2, 1 / 2, 0⟩ := by
  ext <;> simp [ChainCoeff.mul_def, ChainCoeff.c, ChainCoeff.e0]

/-- **`b_k ↔ (C⁺_kē₀, (−1)ᵏC⁻_kē₀)`**: `c⁺_kē₀ − (−1)ᵏc⁻_kē₀ = b_k`. -/
theorem isMonogenicJump_chainDist_b (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) :
    IsMonogenicJump m (chainDist m k 0 ChainCoeff.b)
      (fun q => cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernel m k ChainCoeff.c q))
      (fun q => ((-1 : ℂ) ^ k) • cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernelLower m k ChainCoeff.c q)) := by
  have h := isMonogenicJump_chainKernel_mulRight hm hk 1 ((-1 : ℂ) ^ k)
  simp only [one_smul] at h
  convert h using 1
  funext ℓ
  have hc : ChainCoeff.c * ChainCoeff.e0 = (2⁻¹ : ℂ) • ChainCoeff.b + (2⁻¹ : ℂ) • ChainCoeff.e0 := by
    rw [ChainCoeff.c_mul_e0]; ext <;> simp [ChainCoeff.b, ChainCoeff.e0, ChainCoeff.add_def,
      ChainCoeff.smul_def]
  simp only [hc, chainDistLower, ChainCoeff.refl_add, ChainCoeff.refl_smul, ChainCoeff.refl_b,
    ChainCoeff.refl_e0, chainDist_add, chainDist_smul, neg_zero]
  rcases Int.even_or_odd k with he | ho
  · rw [he.neg_one_zpow]; module
  · rw [ho.neg_one_zpow]; module

/-! ## `ē₀C_k` is not monogenic -/

theorem chainKernel_zero_coeff (k : ℤ) (q : 𝔼 × ℝ) :
    chainKernel m k ((0 : ℂ) • ChainCoeff.c) q = 0 := by
  rw [chainKernel_smul, zero_smul]

/-- **`DC(k, ē₀c) = C(k − 1, ē₀c)`**: `ē₀C_k` is not a null solution of `D`. -/
theorem cauchyRiemannHS_conjGenZeroOp_chainKernel (hm : 0 < m) {k : ℤ} (hk : k + 1 < m)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyRiemannHS (fun q => cliffordLift m (conjGenZeroOp m) (chainKernel m k ChainCoeff.c q))
      q = chainKernel m (k - 1) (ChainCoeff.e0 * ChainCoeff.c) q := by
  have h : (fun q => cliffordLift m (conjGenZeroOp m) (chainKernel m k ChainCoeff.c q)) =ᶠ[𝓝 q]
      chainKernel m k (ChainCoeff.e0 * ChainCoeff.c) := by
    filter_upwards [isOpen_upperHS.mem_nhds hq] with p hp
    exact cliffordLift_conjGenZeroOp_chainKernel hk _ hp
  rw [cauchyRiemannHS, h.fderiv_eq]
  have hs : spatialDiracHS (fun q => cliffordLift m (conjGenZeroOp m)
      (chainKernel m k ChainCoeff.c q)) q =
      spatialDiracHS (chainKernel m k (ChainCoeff.e0 * ChainCoeff.c)) q := by
    simp only [spatialDiracHS, h.fderiv_eq]
  rw [hs, ← cauchyRiemannHS, cauchyRiemannHS_chainKernel hm hk _ hq,
    ChainCoeff.e0b_mul_e0_mul_c, chainKernel_smul]
  module

/-- **`ē₀C_k` is not monogenic in `ℝ₊^{m+1}`** (left multiplication by `ē₀` does not commute with
`D`). -/
theorem not_isMonogenicHS_conjGenZeroOp_chainKernel (hm : 0 < m) {k : ℤ} (hk : k + 1 < m)
    {s : ℂ} (hs : s ≠ 0) :
    ¬ IsMonogenicHS (fun q => s • cliffordLift m (conjGenZeroOp m)
      (chainKernel m k ChainCoeff.c q)) {q | 0 < q.2} := by
  intro h
  have h' := h.const_smul isOpen_upperHS s⁻¹
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul] at h'
  refine chainKernel_ne_of_one_ne hm (k := k - 1) (by omega)
    (X := ChainCoeff.e0 * (ChainCoeff.e0 * ChainCoeff.c)) (Y := (0 : ℂ) • ChainCoeff.c)
    (by simp [ChainCoeff.mul_def, ChainCoeff.e0, ChainCoeff.c])
    fun q hq => ?_
  rw [chainKernel_zero_coeff, ← cliffordLift_conjGenZeroOp_chainKernel (by omega) _ hq,
    ← cauchyRiemannHS_conjGenZeroOp_chainKernel hm hk hq]
  have h0 := h'.2 q hq
  rw [diracHS_eq_cauchyRiemannHS] at h0
  have h1 : cauchyRiemannHS (fun q => cliffordLift m (conjGenZeroOp m)
      (chainKernel m k ChainCoeff.c q)) q = 0 := by
    have := congrArg (cliffordLift m (conjGenZeroOp m)) h0
    rwa [map_smul, ← mul_apply_eq_comp, ← map_mul, show conjGenZeroOp m *
      Algebra.lmul ℝ Cl (ι (standardBasisVector 0)) = 1 from ?_, map_one,
      one_apply_eq_self, map_zero, smul_eq_zero, or_iff_right two_ne_zero] at this
    ext x
    change conjGenZero m * (ι (standardBasisVector 0) * x) = x
    rw [← mul_assoc, conjGenZero, cliffordConj_ι, neg_mul, ι_zero_mul_self, neg_neg, one_mul]
  rw [h1, map_zero]

/-! ## The rules of the chain for the boundary values from below -/

theorem chainDiracDist_smul (c : ℂ) (D : Module.Dual ℝ Cl → 𝓢'(𝔼, ℂ)) (ℓ : Module.Dual ℝ Cl) :
    chainDiracDist (fun ℓ => c • D ℓ) ℓ = c • chainDiracDist D ℓ := by
  simp only [chainDiracDist, LineDeriv.lineDerivOp_smul, Finset.smul_sum]

/-- **`−∂D⁻(k, t, X) = D⁻(k − 1, t, hX)`**, `t ≤ 0`; at `t = 0`: `−∂a⁻_k = b⁻_{k−1}`,
`−∂b⁻_k = a⁻_{k−1}`. -/
theorem neg_chainDiracDist_chainDistLower (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {t : ℝ}
    (ht : t ≤ 0) (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl) :
    -chainDiracDist (chainDistLower m k t X) ℓ =
      chainDistLower m (k - 1) t (ChainCoeff.b * X) ℓ := by
  have h : chainDistLower m k t X = fun ℓ => ((-1 : ℂ) ^ k) • chainDist m k (-t) X.refl ℓ := rfl
  rw [h, chainDiracDist_smul, chainDistLower, ChainCoeff.refl_mul, ChainCoeff.refl_b,
    smul_mul_assoc, chainDist_smul, ← neg_chainDiracDist_chainDist hm hk (by linarith),
    ClassicalAnalysis.neg_one_zpow_sub_one]
  module

/-- **The convolution rule below**: `D⁻(j, s, X) ∗ D⁻(k, t, Y) = −D⁻(j + k + 1, s + t, XY)`,
genuine, `s, t ≤ 0`; so `(−1)^m a⁻_j ∗ A⁻_k = A⁻_{j+k+1}` for odd `m`. -/
theorem isBasisConvolution_chainDistLower (hm : 0 < m) {j k K : ℤ} (hj : j + 1 < m)
    (hk : k + 1 < m) (hK : j + k + 1 = K) (hK' : K + 1 < m) {s t u : ℝ} (hs : s ≤ 0) (ht : t ≤ 0)
    (hu : s + t = u) (X Y : ChainCoeff) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDistLower m j s X)
      (chainDistLower m k t Y) (fun ℓ => -chainDistLower m K u (X * Y) ℓ) := by
  have h := (isBasisConvolution_chainDist_eq hm hj hk hK hK' (neg_nonneg.2 hs) (neg_nonneg.2 ht)
    (show -s + -t = -u by linarith) (rfl : X.refl * Y.refl = _)).smul ((-1 : ℂ) ^ j)
      ((-1 : ℂ) ^ k)
  have hW : (fun ℓ => -chainDistLower m K u (X * Y) ℓ) = fun ℓ =>
      ((-1 : ℂ) ^ j * (-1 : ℂ) ^ k) • chainDist m K (-u) (X.refl * Y.refl) ℓ := by
    funext ℓ
    rw [chainDistLower, ChainCoeff.refl_mul, ← zpow_add₀ (by norm_num), ← hK,
      zpow_add_one₀ (by norm_num)]
    module
  rw [hW]
  exact h

/-- **The recursion of [BDeBDeS15, §3.6] for odd `m`**: `(−1)^m D⁻(j, s, X) ∗ D⁻(k, t, Y) =
D⁻(j + k + 1, s + t, XY)`. -/
theorem isBasisConvolution_chainDistLower_odd (hm : 0 < m) (hodd : Odd m) {j k K : ℤ}
    (hj : j + 1 < m) (hk : k + 1 < m) (hK : j + k + 1 = K) (hK' : K + 1 < m) {s t u : ℝ}
    (hs : s ≤ 0) (ht : t ≤ 0) (hu : s + t = u) (X Y : ChainCoeff) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1))
      (fun ℓ => ((-1 : ℂ) ^ m) • chainDistLower m j s X ℓ) (chainDistLower m k t Y)
      (chainDistLower m K u (X * Y)) := by
  have h := (isBasisConvolution_chainDistLower hm hj hk hK hK' hs ht hu X Y).smul
    ((-1 : ℂ) ^ m) 1
  have h2 : (fun ℓ => ((-1 : ℂ) ^ m * 1) • -chainDistLower m K u (X * Y) ℓ) =
      chainDistLower m K u (X * Y) := by
    funext ℓ; rw [hodd.neg_one_pow]; module
  have h3 : (fun ℓ => (1 : ℂ) • chainDistLower m k t Y ℓ) = chainDistLower m k t Y :=
    funext fun ℓ => one_smul _ _
  rw [h2, h3] at h
  exact h

/-! ## The coordinates of the potentials below -/

/-- `C(k, c̃) = ½A_k − ½ē₀B_k`, `c̃ = ½(1 − ē₀h)`, in `ℝ₊^{m+1}`. -/
theorem chainKernel_refl_c_eq {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    chainKernel m k ChainCoeff.c.refl q =
      halfSpacePairC (chainKernelA k q) fun j => -chainKernelB k j q := by
  rw [ChainCoeff.refl_c, chainKernel_add hk _ _ hq, chainKernel_smul, chainKernel_smul,
    chainKernel_a, chainKernel_vec hk hq (conjGenZero m) ChainCoeff.e0b
      (fun ξ => by simp [chainCoeffC, ChainCoeff.e0b]), halfSpacePairC, Finset.smul_sum,
    smul_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by module

/-- **`C⁻_k = ½A⁻_k + ½ē₀B⁻_k`** in `ℝ₋^{m+1}`. -/
theorem chainKernelLower_c_eq_halfSpacePair {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ}
    (hq : q.2 < 0) :
    chainKernelLower m k ChainCoeff.c q =
      halfSpacePair (chainKernelALower k) (chainKernelBLower k) q := by
  rw [chainKernelLower, chainKernel_refl_c_eq hk (by simp; linarith), halfSpacePair,
    halfSpacePairC, halfSpacePairC]
  simp only [chainKernelALower, chainKernelBLower, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1; ring
  · exact Finset.sum_congr rfl fun j _ => by congr 1; ring

/-- `C⁻(k, c̃)(x̲, x₀) = C_k(x̲, −x₀)`: the reflection of `C_k` without the signs of the chain. -/
theorem chainKernelLower_refl_c {q : 𝔼 × ℝ} :
    chainKernelLower m 0 ChainCoeff.c.refl q = chainKernel m 0 ChainCoeff.c (q.1, -q.2) := by
  rw [chainKernelLower, zpow_zero, one_smul]
  congr 1
  ext <;> simp [ChainCoeff.refl]

/-- `D` vanishes where `∂ₓ = 2e₀D` vanishes. -/
theorem cauchyRiemannHS_eq_zero_of_diracHS {F : 𝔼 × ℝ → CliffordC m} {q : 𝔼 × ℝ}
    (h : diracHS F q = 0) : cauchyRiemannHS F q = 0 := by
  rw [diracHS_eq_cauchyRiemannHS] at h
  have := congrArg (cliffordLift m (conjGenZeroOp m)) h
  rwa [map_smul, ← mul_apply_eq_comp, ← map_mul, show conjGenZeroOp m *
    Algebra.lmul ℝ Cl (ι (standardBasisVector 0)) = 1 from ?_, map_one, one_apply_eq_self,
    map_zero, smul_eq_zero, or_iff_right two_ne_zero] at this
  ext x
  change conjGenZero m * (ι (standardBasisVector 0) * x) = x
  rw [← mul_assoc, conjGenZero, cliffordConj_ι, neg_mul, ι_zero_mul_self, neg_neg, one_mul]

theorem cauchyRiemannHS_congr {F G : 𝔼 × ℝ → CliffordC m} {q : 𝔼 × ℝ} (h : F =ᶠ[𝓝 q] G) :
    cauchyRiemannHS F q = cauchyRiemannHS G q := by
  simp only [cauchyRiemannHS, spatialDiracHS, h.fderiv_eq]

/-- **(3.1) in `ℝ₋^{m+1}` for odd `m`**: `½A₀ + ½ē₀B₀`, with the printed `B₀ =
(2/σ_{m+1})(x̲/|x̲|^m)F_m(|x̲|/x₀)` at `x₀ < 0`, is `C⁻₀`. -/
theorem halfSpacePair_formula_zero_odd (hm : 2 ≤ m) (hodd : Odd m) {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    halfSpacePair (fun q : 𝔼 × ℝ => chainKernelA 0 (q.1, -q.2))
        (fun j q => ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)) q =
      chainKernelLower m 0 ChainCoeff.c q := by
  rw [chainKernelLower, zpow_zero, one_smul, chainKernel_refl_c_eq (k := 0) (by omega)
    (by simp; linarith), halfSpacePair]
  congr 1
  funext j
  by_cases hx : q.1 = 0
  · rw [hx, chainKernelB_zero_point]; simp
  · rw [formula_B_zero_neg hm hq j hx, hodd.neg_one_pow, neg_one_mul]

/-- **(3.1) in `ℝ₋^{m+1}` for even `m`**: `½A₀ + ½ē₀B₀` with the printed `B₀` at `x₀ < 0` is
`C₀(x̲, −x₀) = C⁻(0, c̃)`. -/
theorem halfSpacePair_formula_zero_even (hm : 2 ≤ m) (he : Even m) {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    halfSpacePair (fun q : 𝔼 × ℝ => chainKernelA 0 (q.1, -q.2))
        (fun j q => ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)) q =
      chainKernelLower m 0 ChainCoeff.c.refl q := by
  rw [chainKernelLower_refl_c, chainKernel_c_eq_halfSpacePair (by omega) (by simp; linarith),
    halfSpacePair, halfSpacePair]
  congr 1
  funext j
  by_cases hx : q.1 = 0
  · rw [hx, chainKernelB_zero_point]; simp
  · rw [formula_B_zero_neg hm hq j hx, he.neg_one_pow, one_mul]

/-- **For even `m` the printed (3.1) is not a conjugate harmonic to `A₀` in `ℝ₋^{m+1}`**:
`D(½A₀ + ½ē₀B₀) = C⁻(−1, c̃) ≠ 0`. -/
theorem not_isMonogenicHS_halfSpacePair_formula_zero_even (hm : 2 ≤ m) (he : Even m) :
    ¬ IsMonogenicHS (halfSpacePair (fun q : 𝔼 × ℝ => chainKernelA 0 (q.1, -q.2))
        (fun j q => ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)))
      {q | q.2 < 0} := by
  intro h
  refine chainKernel_ne_of_one_ne (m := m) (by omega) (k := -1) (by omega) (X := ChainCoeff.c)
    (Y := (0 : ℂ) • ChainCoeff.c) (by simp [ChainCoeff.c]) fun p hp => ?_
  rw [chainKernel_zero_coeff]
  set q : 𝔼 × ℝ := (p.1, -p.2)
  have hq : q.2 < 0 := by simp [q]; linarith
  have h0 := cauchyRiemannHS_eq_zero_of_diracHS (h.2 q hq)
  have hev : halfSpacePair (fun q : 𝔼 × ℝ => chainKernelA 0 (q.1, -q.2))
      (fun j q => ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)) =ᶠ[𝓝 q]
      chainKernelLower m 0 ChainCoeff.c.refl := by
    filter_upwards [isOpen_lowerHS.mem_nhds hq] with p' hp'
    exact halfSpacePair_formula_zero_even hm he hp'
  rw [cauchyRiemannHS_congr hev, cauchyRiemannHS_chainKernelLower (by omega) (by omega) _ hq] at h0
  have he' : ChainCoeff.e0b * ChainCoeff.c.refl = (-1 : ℂ) • ChainCoeff.c.refl := by
    ext <;> simp [ChainCoeff.mul_def, ChainCoeff.e0b, ChainCoeff.c, ChainCoeff.refl,
      ]
  rw [he', chainKernelLower_smul] at h0
  have h1 : chainKernelLower m (0 - 1) ChainCoeff.c.refl q = 0 := by
    rw [← h0]; module
  rw [chainKernelLower, smul_eq_zero] at h1
  have hc : ChainCoeff.c.refl.refl = ChainCoeff.c := by ext <;> simp [ChainCoeff.refl]
  have h2 := h1.resolve_left (zpow_ne_zero _ (by norm_num))
  simpa [q, hc] using h2

/-! ## The boundary values from below at `x₀ = 0` -/

/-- `a⁻_k = a_k` for even `k`, `a⁻_k = −a_k` for odd `k`. -/
theorem chainDistLower_zero_a_even {k : ℤ} (hk : Even k) :
    chainDistLower m k 0 ChainCoeff.a = chainDist m k 0 ChainCoeff.a := by
  funext ℓ; rw [chainDistLower_a, neg_zero, hk.neg_one_zpow, one_smul]

theorem chainDistLower_zero_a_odd {k : ℤ} (hk : Odd k) :
    chainDistLower m k 0 ChainCoeff.a = fun ℓ => -chainDist m k 0 ChainCoeff.a ℓ := by
  funext ℓ; rw [chainDistLower_a, neg_zero, hk.neg_one_zpow]; module

/-- `b⁻_k = −b_k` for even `k`, `b⁻_k = b_k` for odd `k`. -/
theorem chainDistLower_zero_b_even {k : ℤ} (hk : Even k) :
    chainDistLower m k 0 ChainCoeff.b = fun ℓ => -chainDist m k 0 ChainCoeff.b ℓ := by
  funext ℓ; rw [chainDistLower_b, neg_zero, hk.neg_one_zpow, one_smul]

theorem chainDistLower_zero_b_odd {k : ℤ} (hk : Odd k) :
    chainDistLower m k 0 ChainCoeff.b = chainDist m k 0 ChainCoeff.b := by
  funext ℓ; rw [chainDistLower_b, neg_zero, hk.neg_one_zpow]; module

/-! ## The closed forms below -/

/-- **`A⁻_{−1} = (2/σ_{m+1})x₀/|x|^{m+1}`, `B⁻_{−1} = −(2/σ_{m+1})x̲/|x|^{m+1}`** at `x₀ < 0`: the
formulas of the upper half space. -/
theorem chainKernelLower_neg_one_eq {t : ℝ} (ht : t < 0) (j : Fin m) (x : 𝔼) :
    chainKernelALower (-1) (x, t) =
        ((2 / sphereAreaHS m * t / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) ∧
      chainKernelBLower (-1) j (x, t) =
        ((-(2 / sphereAreaHS m * x j / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2)) : ℝ) : ℂ) := by
  obtain ⟨hA, hB⟩ := chainKernel_neg_one_eq (neg_pos.2 ht) j x
  refine ⟨?_, ?_⟩
  · rw [chainKernelALower, hA, neg_sq]; push_cast; ring
  · rw [chainKernelBLower, hB, neg_sq]; push_cast; ring

/-- **`A⁻₀ = −(2/(m − 1))(1/σ_{m+1})/|x|^{m−1}`** at `x₀ < 0`: Green's function. -/
theorem chainKernelALower_zero_eq (hm : 2 ≤ m) {t : ℝ} (ht : t < 0) (x : 𝔼) :
    chainKernelALower 0 (x, t) = ((-(2 / ((m : ℝ) - 1) * (1 / sphereAreaHS m)) *
      (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rw [chainKernelALower, zpow_zero, one_mul, chainKernelA_zero_eq hm (neg_pos.2 ht), neg_sq,
    show 2 / ((m : ℝ) - 1) * (1 / sphereAreaHS m) = poissonConst m / ((m : ℝ) - 1) by
      rw [← two_div_sphereAreaHS]; ring]

/-! ## Monogenicity across `ℝᵐ` -/

/-- **The even reflection `C_k(x̲, −x₀)` is not monogenic in `ℝ₋^{m+1}`**: its `D` is
`C⁻(k − 1, c̃) ≠ 0`. -/
theorem not_isMonogenicHS_chainKernel_refl (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) :
    ¬ IsMonogenicHS (fun q : 𝔼 × ℝ => chainKernel m k ChainCoeff.c (q.1, -q.2)) {q | q.2 < 0} := by
  intro h
  refine chainKernel_ne_of_one_ne (m := m) hm (k := k - 1) (by omega) (X := ChainCoeff.c)
    (Y := (0 : ℂ) • ChainCoeff.c) (by simp [ChainCoeff.c]) fun p hp => ?_
  rw [chainKernel_zero_coeff]
  set q : 𝔼 × ℝ := (p.1, -p.2)
  have hq : q.2 < 0 := by simp [q]; linarith
  have h0 := cauchyRiemannHS_eq_zero_of_diracHS (h.2 q hq)
  have hc : ChainCoeff.c.refl.refl = ChainCoeff.c := by ext <;> simp [ChainCoeff.refl]
  have hev : (fun q : 𝔼 × ℝ => chainKernel m k ChainCoeff.c (q.1, -q.2)) =
      fun q => ((-1 : ℂ) ^ k)⁻¹ • chainKernelLower m k ChainCoeff.c.refl q := by
    funext q
    rw [chainKernelLower, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num)), one_smul, hc]
  have he' : ChainCoeff.e0b * ChainCoeff.c.refl = (-1 : ℂ) • ChainCoeff.c.refl := by
    ext <;> simp [ChainCoeff.mul_def, ChainCoeff.e0b, ChainCoeff.c, ChainCoeff.refl,
      ]
  have hD : cauchyRiemannHS (fun q => ((-1 : ℂ) ^ k)⁻¹ • chainKernelLower m k ChainCoeff.c.refl q)
      q = ((-1 : ℂ) ^ k)⁻¹ • cauchyRiemannHS (chainKernelLower m k ChainCoeff.c.refl) q := by
    have hd := ((contDiffOn_chainKernelLower hk ChainCoeff.c.refl).differentiableOn
      (by norm_num)).differentiableAt (isOpen_lowerHS.mem_nhds hq)
    have hD' : fderiv ℝ (fun q => ((-1 : ℂ) ^ k)⁻¹ • chainKernelLower m k ChainCoeff.c.refl q) q =
        ((-1 : ℂ) ^ k)⁻¹ • fderiv ℝ (chainKernelLower m k ChainCoeff.c.refl) q :=
      fderiv_fun_const_smul hd _
    simp only [cauchyRiemannHS, spatialDiracHS, hD', smul_apply, map_smul, ← Finset.smul_sum,
      ← smul_add, smul_comm (2⁻¹ : ℂ)]
  rw [hev, hD, cauchyRiemannHS_chainKernelLower hm hk _ hq, he', chainKernelLower_smul,
    smul_eq_zero, or_iff_right (inv_ne_zero (zpow_ne_zero _ (by norm_num)))] at h0
  have h1 : chainKernelLower m (k - 1) ChainCoeff.c.refl q = 0 := by
    rw [← h0]; module
  rw [chainKernelLower, smul_eq_zero, hc] at h1
  simpa [q] using h1.resolve_left (zpow_ne_zero _ (by norm_num))

/-! ## The Plemelj–Sokhotski representations -/

/-- **`C(k, Y)` with `ē₀hY = Y` is monogenic** in both half spaces. -/
theorem isMonogenicHS_chainKernel_of_e0b_mul (hm : 0 < m) {k : ℤ} (hk : k + 1 < m)
    {Y : ChainCoeff} (hY : ChainCoeff.e0b * Y = Y) :
    IsMonogenicHS (chainKernel m k Y) {q | 0 < q.2} ∧
      IsMonogenicHS (chainKernelLower m k Y) {q | q.2 < 0} :=
  ⟨⟨contDiffOn_halfSpaceExt (halfSpaceSymbol_chainKernel hk Y), fun q hq => by
    rw [diracHS_eq_cauchyRiemannHS, cauchyRiemannHS_chainKernel hm hk _ hq, hY, sub_self,
      smul_zero, map_zero, smul_zero]⟩,
  ⟨contDiffOn_chainKernelLower hk Y, fun q hq => by
    rw [diracHS_eq_cauchyRiemannHS, cauchyRiemannHS_chainKernelLower hm hk _ hq, hY, sub_self,
      smul_zero, map_zero, smul_zero]⟩⟩

/-- **A boundary value below against one above**: `D⁻(j, t, X) ∗ D(k, 0, Y) =
(−1)^{k+1}D⁻(j + k + 1, t, XỸ)`, genuine, `t ≤ 0`. -/
theorem isBasisConvolution_chainDistLower_chainDist (hm : 0 < m) {j k K : ℤ} (hj : j + 1 < m)
    (hk : k + 1 < m) (hK : j + k + 1 = K) (hK' : K + 1 < m) {t : ℝ} (ht : t ≤ 0)
    (X Y : ChainCoeff) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDistLower m j t X)
      (chainDist m k 0 Y) (fun ℓ => ((-1 : ℂ) ^ (k + 1)) • chainDistLower m K t (X * Y.refl) ℓ) := by
  have h := (isBasisConvolution_chainDist_eq hm hj hk hK hK' (neg_nonneg.2 ht) le_rfl
    (add_zero (-t)) (rfl : X.refl * Y = _)).smul ((-1 : ℂ) ^ j) 1
  have hY : Y.refl.refl = Y := by ext <;> simp [ChainCoeff.refl]
  have hW : (fun ℓ => ((-1 : ℂ) ^ j * 1) • chainDist m K (-t) (X.refl * Y) ℓ) =
      fun ℓ => ((-1 : ℂ) ^ (k + 1)) • chainDistLower m K t (X * Y.refl) ℓ := by
    funext ℓ
    rw [chainDistLower, ChainCoeff.refl_mul, hY, smul_smul, ← zpow_add₀ (by norm_num), ← hK,
      show k + 1 + (j + k + 1) = j + 2 * (k + 1) by ring, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  have h1 : (fun ℓ => (1 : ℂ) • chainDist m k 0 Y ℓ) = chainDist m k 0 Y :=
    funext fun ℓ => one_smul _ _
  rw [hW, h1] at h
  exact h

/-- **`c_Y⁺ − c_Y⁻ ↔ (C(k, Y), C⁻(k, Y))`** for `ē₀hY = Y`. -/
theorem isMonogenicJump_chainKernel_of_e0b_mul (hm : 0 < m) {k : ℤ} (hk : k + 1 < m)
    {Y : ChainCoeff} (hY : ChainCoeff.e0b * Y = Y) :
    IsMonogenicJump m (fun ℓ => chainDist m k 0 Y ℓ - chainDistLower m k 0 Y ℓ)
      (chainKernel m k Y) (chainKernelLower m k Y) :=
  ⟨(isMonogenicHS_chainKernel_of_e0b_mul hm hk hY).1,
    (isMonogenicHS_chainKernel_of_e0b_mul hm hk hY).2, _, _,
    fun ℓ φ => tendsto_integral_chainKernel hk Y ℓ φ,
    fun ℓ φ => tendsto_integral_chainKernelLower hk Y ℓ φ, rfl⟩

/-! ## The boundary values with the constants of [BDeBDeS15, (2.4)–(2.8)] -/

theorem neg_one_zpow_neg_sub_one (k : ℤ) : (-1 : ℝ) ^ (-k - 1) = (-1) ^ (k + 1) := by
  rw [show -k - 1 = -(k + 1) by ring, neg_one_zpow_neg]

/-- `(−2π)^{−k−1}/N(−k − 1) = (−1)^{k+1}2^{−k−1}Γ((m − k − 1)/2)/π^{(m+k+1)/2}`. -/
theorem chain_const_A (k : ℤ) :
    (-(2 * π)) ^ (-k - 1) / (π ^ (((-k - 1 : ℤ) + m : ℝ) / 2) /
      Real.Gamma (((-k - 1 : ℤ) + m : ℝ) / 2)) =
      (-1) ^ (k + 1) * (2 : ℝ) ^ (-k - 1) * Real.Gamma (((m : ℝ) - k - 1) / 2) /
        π ^ (((m : ℝ) + k + 1) / 2) := by
  have hπ := Real.pi_pos
  have h1 : (-(2 * π)) ^ (-k - 1) = (-1) ^ (k + 1) * (2 : ℝ) ^ (-k - 1) *
      π ^ ((-k - 1 : ℤ) : ℝ) := by
    rw [show -(2 * π) = (-1) * 2 * π by ring, mul_zpow, mul_zpow, Real.rpow_intCast,
      neg_one_zpow_neg_sub_one]
  have h2 : π ^ ((-k - 1 : ℤ) : ℝ) = π ^ (((-k - 1 : ℤ) + m : ℝ) / 2) /
      π ^ (((m : ℝ) + k + 1) / 2) := by
    rw [← Real.rpow_sub hπ]; congr 1; push_cast; ring
  rw [h1, h2, show ((-k - 1 : ℤ) + m : ℝ) / 2 = ((m : ℝ) - k - 1) / 2 by push_cast; ring]
  have := Real.rpow_pos_of_pos hπ (((m : ℝ) - k - 1) / 2)
  have := Real.rpow_pos_of_pos hπ (((m : ℝ) + k + 1) / 2)
  by_cases hG : Real.Gamma (((m : ℝ) - k - 1) / 2) = 0
  · rw [hG]; simp
  field_simp

/-- `−(−2π)^{−k−1}/N(−k) = (−1)ᵏ2^{−k−1}Γ((m − k)/2)/π^{(m+k+2)/2}`. -/
theorem chain_const_B (k : ℤ) :
    -((-(2 * π)) ^ (-k - 1) / (π ^ (((-k : ℤ) + m : ℝ) / 2) /
      Real.Gamma (((-k : ℤ) + m : ℝ) / 2))) =
      (-1) ^ k * (2 : ℝ) ^ (-k - 1) * Real.Gamma (((m : ℝ) - k) / 2) /
        π ^ (((m : ℝ) + k + 2) / 2) := by
  have hπ := Real.pi_pos
  have h1 : (-(2 * π)) ^ (-k - 1) = -((-1) ^ k * (2 : ℝ) ^ (-k - 1) *
      π ^ ((-k - 1 : ℤ) : ℝ)) := by
    rw [show -(2 * π) = (-1) * 2 * π by ring, mul_zpow, mul_zpow, Real.rpow_intCast,
      neg_one_zpow_neg_sub_one, zpow_add_one₀ (by norm_num)]
    ring
  have h2 : π ^ ((-k - 1 : ℤ) : ℝ) = π ^ (((-k : ℤ) + m : ℝ) / 2) /
      π ^ (((m : ℝ) + k + 2) / 2) := by
    rw [← Real.rpow_sub hπ]; congr 1; push_cast; ring
  rw [h1, h2, show ((-k : ℤ) + m : ℝ) / 2 = ((m : ℝ) - k) / 2 by push_cast; ring]
  have := Real.rpow_pos_of_pos hπ (((m : ℝ) - k) / 2)
  have := Real.rpow_pos_of_pos hπ (((m : ℝ) + k + 2) / 2)
  by_cases hG : Real.Gamma (((m : ℝ) - k) / 2) = 0
  · rw [hG]; simp
  field_simp


private theorem zpow_two_eq_pow {e : ℤ} {n : ℕ} (h : e = n) : (2 : ℝ) ^ e = 2 ^ n := by
  subst h; exact zpow_natCast 2 n

private theorem zpow_two_eq_one_div_pow {e : ℤ} {n : ℕ} (h : e = -n) : (2 : ℝ) ^ e = 1 / 2 ^ n := by
  subst h; rw [zpow_neg, zpow_natCast, one_div]

/-- **[BDeBDeS15, (2.4)]**: `a_{−2n−1} = ∂^{2n}δ = 2^{2n}Γ((m + 2n)/2)/π^{(m−2n)/2} T*_{−m−2n}`. -/
theorem chainDistA_neg_two_mul_sub_one (hm : 0 < m) (n : ℕ) :
    chainDistA (m := m) (-2 * n - 1) 0 = ((2 ^ (2 * n) * Real.Gamma (((m : ℝ) + 2 * n) / 2) /
      π ^ (((m : ℝ) - 2 * n) / 2) : ℝ) : ℂ) • tStar 𝔼 (-(m : ℂ) - 2 * n) := by
  refine chainDistA_zero_eq_tStar_of hm (by omega) ?_ (by push_cast; ring)
  rw [chain_const_A, (show Even (-2 * (n : ℤ) - 1 + 1) from ⟨-n, by ring⟩).neg_one_zpow,
    zpow_two_eq_pow (n := 2 * n) (by push_cast; ring),
    show ((m : ℝ) - ((-2 * (n : ℤ) - 1 : ℤ) : ℝ) - 1) / 2 = ((m : ℝ) + 2 * n) / 2 by push_cast; ring,
    show ((m : ℝ) + ((-2 * (n : ℤ) - 1 : ℤ) : ℝ) + 1) / 2 = ((m : ℝ) - 2 * n) / 2 by push_cast; ring]
  ring

/-- **[BDeBDeS15, (2.7)]**: `a_{−2n−2} = −∂^{2n+1}H = −2^{2n+1}Γ((m + 2n + 1)/2)/π^{(m−2n−1)/2}
T*_{−m−2n−1}`. -/
theorem chainDistA_neg_two_mul_sub_two (hm : 0 < m) (n : ℕ) :
    chainDistA (m := m) (-2 * n - 2) 0 = ((-(2 ^ (2 * n + 1) *
      Real.Gamma (((m : ℝ) + 2 * n + 1) / 2) / π ^ (((m : ℝ) - 2 * n - 1) / 2)) : ℝ) : ℂ) •
        tStar 𝔼 (-(m : ℂ) - 2 * n - 1) := by
  refine chainDistA_zero_eq_tStar_of hm (by omega) ?_ (by push_cast; ring)
  rw [chain_const_A, (show Odd (-2 * (n : ℤ) - 2 + 1) from ⟨-n - 1, by ring⟩).neg_one_zpow,
    zpow_two_eq_pow (n := 2 * n + 1) (by push_cast; ring),
    show ((m : ℝ) - ((-2 * (n : ℤ) - 2 : ℤ) : ℝ) - 1) / 2 = ((m : ℝ) + 2 * n + 1) / 2 by
      push_cast; ring,
    show ((m : ℝ) + ((-2 * (n : ℤ) - 2 : ℤ) : ℝ) + 1) / 2 = ((m : ℝ) - 2 * n - 1) / 2 by
      push_cast; ring]
  ring

/-- **[BDeBDeS15, (2.5)]**: `a_{2n−1} = ∂^{−2n}δ = 2^{−2n}Γ((m − 2n)/2)/π^{(m+2n)/2} T*_{−m+2n}`,
`2n < m`. -/
theorem chainDistA_two_mul_sub_one (n : ℕ) (hn : 2 * n < m) :
    chainDistA (m := m) (2 * n - 1) 0 = ((1 / 2 ^ (2 * n) * Real.Gamma (((m : ℝ) - 2 * n) / 2) /
      π ^ (((m : ℝ) + 2 * n) / 2) : ℝ) : ℂ) • tStar 𝔼 (-(m : ℂ) + 2 * n) := by
  refine chainDistA_zero_eq_tStar_of (by omega) (by omega) ?_ (by push_cast; ring)
  rw [chain_const_A, (show Even (2 * (n : ℤ) - 1 + 1) from ⟨n, by ring⟩).neg_one_zpow,
    zpow_two_eq_one_div_pow (n := 2 * n) (by push_cast; ring),
    show ((m : ℝ) - ((2 * (n : ℤ) - 1 : ℤ) : ℝ) - 1) / 2 = ((m : ℝ) - 2 * n) / 2 by push_cast; ring,
    show ((m : ℝ) + ((2 * (n : ℤ) - 1 : ℤ) : ℝ) + 1) / 2 = ((m : ℝ) + 2 * n) / 2 by push_cast; ring]
  ring

/-- **[BDeBDeS15, (2.8)]**: `a_{2n} = −∂^{−2n−1}H = −2^{−2n−1}Γ((m − 2n − 1)/2)/π^{(m+2n+1)/2}
T*_{−m+2n+1}`, `2n + 1 < m`. -/
theorem chainDistA_two_mul (n : ℕ) (hn : 2 * n + 1 < m) :
    chainDistA (m := m) (2 * n) 0 = ((-(1 / 2 ^ (2 * n + 1) *
      Real.Gamma (((m : ℝ) - 2 * n - 1) / 2) / π ^ (((m : ℝ) + 2 * n + 1) / 2)) : ℝ) : ℂ) •
        tStar 𝔼 (-(m : ℂ) + 2 * n + 1) := by
  refine chainDistA_zero_eq_tStar_of (by omega) (by omega) ?_ (by push_cast; ring)
  rw [chain_const_A, (show Odd (2 * (n : ℤ) + 1) from ⟨n, rfl⟩).neg_one_zpow,
    zpow_two_eq_one_div_pow (n := 2 * n + 1) (by push_cast; ring),
    show ((m : ℝ) - ((2 * (n : ℕ) : ℤ) : ℝ) - 1) / 2 = ((m : ℝ) - 2 * n - 1) / 2 by push_cast; ring,
    show ((m : ℝ) + ((2 * (n : ℕ) : ℤ) : ℝ) + 1) / 2 = ((m : ℝ) + 2 * n + 1) / 2 by push_cast; ring]
  ring

/-- **[BDeBDeS15, (2.7)]**: `b_{−2n−1} = ∂^{2n}H = −2^{2n}Γ((m + 2n + 1)/2)/π^{(m−2n+1)/2}
U*_{−m−2n}`. -/
theorem chainDistB_neg_two_mul_sub_one (hm : 0 < m) (n : ℕ) (j : Fin m) :
    chainDistB (m := m) (-2 * n - 1) 0 j = ((-(2 ^ (2 * n) *
      Real.Gamma (((m : ℝ) + 2 * n + 1) / 2) / π ^ (((m : ℝ) - 2 * n + 1) / 2)) : ℝ) : ℂ) •
        uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * n) := by
  refine chainDistB_zero_eq_uStar_of hm (by omega) j ?_ (by push_cast; ring)
  rw [chain_const_B, (show Odd (-2 * (n : ℤ) - 1) from ⟨-n - 1, by ring⟩).neg_one_zpow,
    zpow_two_eq_pow (n := 2 * n) (by push_cast; ring),
    show ((m : ℝ) - ((-2 * (n : ℤ) - 1 : ℤ) : ℝ)) / 2 = ((m : ℝ) + 2 * n + 1) / 2 by
      push_cast; ring,
    show ((m : ℝ) + ((-2 * (n : ℤ) - 1 : ℤ) : ℝ) + 2) / 2 = ((m : ℝ) - 2 * n + 1) / 2 by
      push_cast; ring]
  ring

/-- **[BDeBDeS15, (2.4)]**: `b_{−2n−2} = −∂^{2n+1}δ = 2^{2n+1}Γ((m + 2n + 2)/2)/π^{(m−2n)/2}
U*_{−m−2n−1}`. -/
theorem chainDistB_neg_two_mul_sub_two (hm : 0 < m) (n : ℕ) (j : Fin m) :
    chainDistB (m := m) (-2 * n - 2) 0 j = ((2 ^ (2 * n + 1) *
      Real.Gamma (((m : ℝ) + 2 * n + 2) / 2) / π ^ (((m : ℝ) - 2 * n) / 2) : ℝ) : ℂ) •
        uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * n - 1) := by
  refine chainDistB_zero_eq_uStar_of hm (by omega) j ?_ (by push_cast; ring)
  rw [chain_const_B, (show Even (-2 * (n : ℤ) - 2) from ⟨-n - 1, by ring⟩).neg_one_zpow,
    zpow_two_eq_pow (n := 2 * n + 1) (by push_cast; ring),
    show ((m : ℝ) - ((-2 * (n : ℤ) - 2 : ℤ) : ℝ)) / 2 = ((m : ℝ) + 2 * n + 2) / 2 by
      push_cast; ring,
    show ((m : ℝ) + ((-2 * (n : ℤ) - 2 : ℤ) : ℝ) + 2) / 2 = ((m : ℝ) - 2 * n) / 2 by
      push_cast; ring]
  ring

/-- **[BDeBDeS15, (2.8)]**: `b_{2n−1} = ∂^{−2n}H = −2^{−2n}Γ((m − 2n + 1)/2)/π^{(m+2n+1)/2}
U*_{−m+2n}`, `2n < m`. -/
theorem chainDistB_two_mul_sub_one (n : ℕ) (hn : 2 * n < m) (j : Fin m) :
    chainDistB (m := m) (2 * n - 1) 0 j = ((-(1 / 2 ^ (2 * n) *
      Real.Gamma (((m : ℝ) - 2 * n + 1) / 2) / π ^ (((m : ℝ) + 2 * n + 1) / 2)) : ℝ) : ℂ) •
        uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * n) := by
  refine chainDistB_zero_eq_uStar_of (by omega) (by omega) j ?_ (by push_cast; ring)
  rw [chain_const_B, (show Odd (2 * (n : ℤ) - 1) from ⟨n - 1, by ring⟩).neg_one_zpow,
    zpow_two_eq_one_div_pow (n := 2 * n) (by push_cast; ring),
    show ((m : ℝ) - ((2 * (n : ℤ) - 1 : ℤ) : ℝ)) / 2 = ((m : ℝ) - 2 * n + 1) / 2 by
      push_cast; ring,
    show ((m : ℝ) + ((2 * (n : ℤ) - 1 : ℤ) : ℝ) + 2) / 2 = ((m : ℝ) + 2 * n + 1) / 2 by
      push_cast; ring]
  ring

/-- **[BDeBDeS15, (2.5)]**: `b_{2n} = −∂^{−2n−1}δ = 2^{−2n−1}Γ((m − 2n)/2)/π^{(m+2n+2)/2}
U*_{−m+2n+1}`, `2n + 1 < m`. -/
theorem chainDistB_two_mul (n : ℕ) (hn : 2 * n + 1 < m) (j : Fin m) :
    chainDistB (m := m) (2 * n) 0 j = ((1 / 2 ^ (2 * n + 1) *
      Real.Gamma (((m : ℝ) - 2 * n) / 2) / π ^ (((m : ℝ) + 2 * n + 2) / 2) : ℝ) : ℂ) •
        uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * n + 1) := by
  refine chainDistB_zero_eq_uStar_of (by omega) (by omega) j ?_ (by push_cast; ring)
  rw [chain_const_B, (show Even (2 * (n : ℤ)) from ⟨n, by ring⟩).neg_one_zpow,
    zpow_two_eq_one_div_pow (n := 2 * n + 1) (by push_cast; ring),
    show ((m : ℝ) - ((2 * (n : ℕ) : ℤ) : ℝ)) / 2 = ((m : ℝ) - 2 * n) / 2 by push_cast; ring,
    show ((m : ℝ) + ((2 * (n : ℕ) : ℤ) : ℝ) + 2) / 2 = ((m : ℝ) + 2 * n + 2) / 2 by
      push_cast; ring]
  ring

/-! ## The integer powers of `∂` on `δ` and `H` -/

/-- **`∂^{2n}δ = a_{−2n−1}`, `∂^{2n}H = b_{−2n−1}`**, `∂^{2n} = (−∂)^{2n}`. -/
theorem iterate_neg_chainDiracDist_two_mul (hm : 0 < m) (n : ℕ) :
    (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * n]
        (chainDist m (-1) 0 ChainCoeff.a) = chainDist m (-2 * n - 1) 0 ChainCoeff.a ∧
      (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * n]
        (chainDist m (-1) 0 ChainCoeff.b) = chainDist m (-2 * n - 1) 0 ChainCoeff.b := by
  have h := iterate_neg_chainDiracDist_chainDist hm (k := -1) (by omega) (2 * n)
  simp only [even_two_mul, ↓reduceIte, show (-1 : ℤ) - ((2 * n : ℕ) : ℤ) = -2 * n - 1 by
    push_cast; ring] at h
  exact h

/-- **`(−∂)^{2n+1}δ = b_{−2n−2}`, `(−∂)^{2n+1}H = a_{−2n−2}`**: `∂^{2n+1}δ = −b_{−2n−2}`,
`∂^{2n+1}H = −a_{−2n−2}`. -/
theorem iterate_neg_chainDiracDist_two_mul_add_one (hm : 0 < m) (n : ℕ) :
    (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * n + 1]
        (chainDist m (-1) 0 ChainCoeff.a) = chainDist m (-2 * n - 2) 0 ChainCoeff.b ∧
      (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * n + 1]
        (chainDist m (-1) 0 ChainCoeff.b) = chainDist m (-2 * n - 2) 0 ChainCoeff.a := by
  have h := iterate_neg_chainDiracDist_chainDist hm (k := -1) (by omega) (2 * n + 1)
  simp only [Nat.not_even_bit1, ↓reduceIte, show (-1 : ℤ) - ((2 * n + 1 : ℕ) : ℤ) = -2 * n - 2 by
    push_cast; ring] at h
  exact h

/-- **The fundamental solutions of `∂^{2n}`, `^{2n}H`**: `(−∂)^{2n}a_{2n−1} = δ`,
`(−∂)^{2n}b_{2n−1} = H`, `2n < m`. -/
theorem iterate_neg_chainDiracDist_two_mul_sub_one (n : ℕ) (hn : 2 * n < m) :
    (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * n]
        (chainDist m (2 * n - 1) 0 ChainCoeff.a) = chainDist m (-1) 0 ChainCoeff.a ∧
      (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * n]
        (chainDist m (2 * n - 1) 0 ChainCoeff.b) = chainDist m (-1) 0 ChainCoeff.b := by
  have h := iterate_neg_chainDiracDist_chainDist (m := m) (by omega) (k := 2 * (n : ℤ) - 1) (by omega) (2 * n)
  simp only [even_two_mul, ↓reduceIte, show (2 * n - 1 : ℤ) - ((2 * n : ℕ) : ℤ) = -1 by
    push_cast; ring] at h
  exact h

/-- **The fundamental solutions of `∂^{2n+1}`, `^{2n+1}H`**: `(−∂)^{2n+1}b_{2n} = δ`,
`(−∂)^{2n+1}a_{2n} = H`, `2n + 1 < m`. -/
theorem iterate_neg_chainDiracDist_two_mul_add_one' (n : ℕ) (hn : 2 * n + 1 < m) :
    (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * n + 1]
        (chainDist m (2 * n) 0 ChainCoeff.b) = chainDist m (-1) 0 ChainCoeff.a ∧
      (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * n + 1]
        (chainDist m (2 * n) 0 ChainCoeff.a) = chainDist m (-1) 0 ChainCoeff.b := by
  have h := iterate_neg_chainDiracDist_chainDist (m := m) (by omega) (k := 2 * (n : ℤ)) (by omega) (2 * n + 1)
  simp only [Nat.not_even_bit1, ↓reduceIte, show (2 * n : ℤ) - ((2 * n + 1 : ℕ) : ℤ) = -1 by
    push_cast; ring] at h
  exact ⟨h.2, h.1⟩

/-! ## The representations of the boundary values by jumps -/

/-- **`D̄C⁻_k = C⁻_{k−1}`**: `C⁻_k` is a monogenic potential of `C⁻_{k−1}`. -/
theorem cauchyRiemannConjHS_chainKernelLower_c (hm : 0 < m) {k : ℤ} (hk : k + 1 < m)
    {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    cauchyRiemannConjHS (chainKernelLower m k ChainCoeff.c) q =
      chainKernelLower m (k - 1) ChainCoeff.c q := by
  rw [cauchyRiemannConjHS_chainKernelLower hm hk _ hq, ChainCoeff.c_mul_c]

/-- **`H[a⁻_k] = −b⁻_k`, `H[b⁻_k] = −a⁻_k`**: for odd `m`, `H[a⁻_k] = (−1)^m b⁻_k`,
`H[b⁻_k] = (−1)^m a⁻_k`. -/
theorem hilbert_chainDistLower (hm : 0 < m) (hodd : Odd m) {k : ℤ} (hk : k + 1 < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDistLower m k 0 ChainCoeff.a)
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDistLower m k 0 ChainCoeff.b ℓ) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDistLower m k 0 ChainCoeff.b)
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDistLower m k 0 ChainCoeff.a ℓ) := by
  obtain ⟨h1, h2, -⟩ := hilbert_chainDist hm hk (by ring) hk le_rfl
  have e1 : chainDistLower m k 0 ChainCoeff.a = fun ℓ => ((-1 : ℂ) ^ k) •
      chainDist m k 0 ChainCoeff.a ℓ := funext fun ℓ => by rw [chainDistLower_a, neg_zero]
  have e2 : chainDistLower m k 0 ChainCoeff.b = fun ℓ => (-((-1 : ℂ) ^ k)) •
      chainDist m k 0 ChainCoeff.b ℓ := funext fun ℓ => by
    rw [chainDistLower_b, neg_zero]; module
  refine ⟨?_, ?_⟩
  · have h := h1.smul 1 ((-1 : ℂ) ^ k)
    rw [e1, e2]
    convert h using 1
    · funext ℓ; exact (one_smul _ _).symm
    · funext ℓ; rw [hodd.neg_one_pow, smul_smul]; congr 1; ring
  · have h := h2.smul 1 (-((-1 : ℂ) ^ k))
    rw [e1, e2]
    convert h using 1
    · funext ℓ; exact (one_smul _ _).symm
    · funext ℓ; rw [hodd.neg_one_pow, smul_smul]; congr 1; ring

/-- **`a_k ↔ (C⁺_k, C⁻_k)`** for odd `k`: `c⁺_k − c⁻_k = a_k`. -/
theorem isMonogenicJump_chainDist_a_odd (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (ho : Odd k) :
    IsMonogenicJump m (chainDist m k 0 ChainCoeff.a) (chainKernel m k ChainCoeff.c)
      (chainKernelLower m k ChainCoeff.c) := by
  have h := isMonogenicJump_chainDist_a hm hk
  rw [ho.add_one.neg_one_zpow] at h
  simpa only [one_smul] using h

/-- **`−a_k ↔ (−C⁺_k, C⁻_k)`** for even `k`: `c⁺_k + c⁻_k = a_k`. -/
theorem isMonogenicJump_chainDist_a_even (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (he : Even k) :
    IsMonogenicJump m (fun ℓ => -chainDist m k 0 ChainCoeff.a ℓ)
      (fun q => -chainKernel m k ChainCoeff.c q) (chainKernelLower m k ChainCoeff.c) := by
  have h := isMonogenicJump_chainKernel hm hk (-1) 1
  convert h using 1
  · funext ℓ
    rw [chainDistLower_c, chainDist_c, neg_zero, he.neg_one_zpow]
    module
  · funext q; rw [neg_one_smul]
  · funext q; rw [one_smul]

/-- **`b_k ↔ (C⁺_kē₀, −C⁻_kē₀)`** for odd `k`: `(c⁺_k + c⁻_k)ē₀ = b_k`. -/
theorem isMonogenicJump_chainDist_b_odd (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (ho : Odd k) :
    IsMonogenicJump m (chainDist m k 0 ChainCoeff.b)
      (fun q => cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernel m k ChainCoeff.c q))
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernelLower m k ChainCoeff.c q)) := by
  have h := isMonogenicJump_chainDist_b hm hk
  rw [ho.neg_one_zpow] at h
  simpa only [neg_one_smul] using h

/-- **`−b_k ↔ (−C⁺_kē₀, −C⁻_kē₀)`** for even `k`: `(c⁺_k − c⁻_k)ē₀ = b_k`. -/
theorem isMonogenicJump_chainDist_b_even (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (he : Even k) :
    IsMonogenicJump m (fun ℓ => -chainDist m k 0 ChainCoeff.b ℓ)
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernel m k ChainCoeff.c q))
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernelLower m k ChainCoeff.c q)) := by
  have h := isMonogenicJump_chainKernel_mulRight hm hk (-1) (-1)
  have hb := isMonogenicJump_chainDist_b hm hk
  rw [he.neg_one_zpow] at hb
  obtain ⟨-, -, T₁, T₂, -, -, hT⟩ := hb
  convert h using 1
  · funext ℓ
    have hc : ChainCoeff.c * ChainCoeff.e0 = (2⁻¹ : ℂ) • ChainCoeff.b +
        (2⁻¹ : ℂ) • ChainCoeff.e0 := by
      rw [ChainCoeff.c_mul_e0]; ext <;> simp [ChainCoeff.b, ChainCoeff.e0, ChainCoeff.add_def,
        ChainCoeff.smul_def]
    simp only [hc, chainDistLower, ChainCoeff.refl_add, ChainCoeff.refl_smul, ChainCoeff.refl_b,
      ChainCoeff.refl_e0, chainDist_add, chainDist_smul, neg_zero, he.neg_one_zpow]
    module
  · funext q; rw [neg_one_smul]
  · funext q; rw [neg_one_smul]

/-- **`ē₀C_k` does not enter a monogenic pair**: `T ↔ (sē₀C⁺_k, G)` fails for `s ≠ 0`. -/
theorem not_isMonogenicJump_conjGenZeroOp (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {s : ℂ}
    (hs : s ≠ 0) (T : Module.Dual ℝ Cl → 𝓢'(𝔼, ℂ)) (G : 𝔼 × ℝ → CliffordC m) :
    ¬ IsMonogenicJump m T (fun q => s • cliffordLift m (conjGenZeroOp m)
      (chainKernel m k ChainCoeff.c q)) G := fun h =>
  not_isMonogenicHS_conjGenZeroOp_chainKernel hm hk hs h.1

/-! ## The statements of [BDeBDeS15] in the indices of the paper -/

/-- `D̄C⁻_k = C⁻_K`, `K = k − 1`. -/
theorem cauchyRiemannConjHS_chainKernelLower_c_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m)
    (hK : k - 1 = K) {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    cauchyRiemannConjHS (chainKernelLower m k ChainCoeff.c) q = chainKernelLower m K ChainCoeff.c q := by
  subst hK; exact cauchyRiemannConjHS_chainKernelLower_c hm hk hq

/-- For odd `m`: `a⁻_k = (−1)^m a⁺_k` for odd `k`. -/
theorem chainDistLower_zero_a_odd_m (hodd : Odd m) {k : ℤ} (hk : Odd k) :
    chainDistLower m k 0 ChainCoeff.a = fun ℓ => ((-1 : ℂ) ^ m) • chainDist m k 0 ChainCoeff.a ℓ := by
  rw [chainDistLower_zero_a_odd hk, hodd.neg_one_pow]; funext ℓ; module

/-- For odd `m`: `b⁻_k = (−1)^m b⁺_k` for even `k`. -/
theorem chainDistLower_zero_b_even_m (hodd : Odd m) {k : ℤ} (hk : Even k) :
    chainDistLower m k 0 ChainCoeff.b = fun ℓ => ((-1 : ℂ) ^ m) • chainDist m k 0 ChainCoeff.b ℓ := by
  rw [chainDistLower_zero_b_even hk, hodd.neg_one_pow]; funext ℓ; module

/-- **For even `m`, `C₀ = ½A₀ + ½ē₀B₀` with the printed (3.1) cannot be continued to a monogenic
function in `ℝ^{m+1} ∖ {0}`**: it is not monogenic in `ℝ₋^{m+1}`. -/
theorem not_exists_monogenic_formula_zero_even (hm : 2 ≤ m) (he : Even m) :
    ¬ ∃ G : 𝔼 × ℝ → CliffordC m, IsMonogenicHS G {q | q ≠ 0} ∧ ∀ q : 𝔼 × ℝ, q.2 < 0 →
      G q = halfSpacePair (fun q : 𝔼 × ℝ => chainKernelA 0 (q.1, -q.2))
        (fun j q => ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)) q :=
  fun ⟨_, hG, hq⟩ => not_isMonogenicHS_halfSpacePair_formula_zero_even hm he
    (hG.congr_of_subset isOpen_lowerHS (fun q (hq' : q.2 < 0) h => by
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h; linarith [h.2]) hq)

/-- **`∂^{−1}δ = −b₀ = E₁`**: in each coordinate `−b₀ = −(1/σ_m)xⱼ/|x̲|^m`, the fundamental solution
`E₁ = −(1/σ_m)x̲/|x̲|^m` of `∂`. -/
theorem isFunctionDist_neg_chainDistB_zero_zero (hm : 2 ≤ m) (j : Fin m) :
    IsFunctionDist (-chainDistB (m := m) 0 0 j) fun x =>
      ((-(1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) * (x j / ‖x‖ ^ m) : ℝ) : ℂ) := by
  have h := (isFunctionDist_chainDistB_zero_zero hm j).smul (-1)
  rw [show (-1 : ℂ) • chainDistB (m := m) 0 0 j = -chainDistB 0 0 j by module] at h
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  push_cast; ring

/-- **The printed `∂^{−1}δ = −E₁` fails**: `−b₀` is not the function `(1/σ_m)xⱼ/|x̲|^m`. -/
theorem not_isFunctionDist_neg_chainDistB_zero_zero_printed (hm : 2 ≤ m) (j : Fin m) :
    ¬ IsFunctionDist (-chainDistB (m := m) 0 0 j) fun x =>
      ((1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (x j / ‖x‖ ^ m) : ℝ) : ℂ) := by
  intro h
  have hae := (isFunctionDist_neg_chainDistB_zero_zero hm j).ae_eq h
  set f : 𝔼 → ℂ := fun x =>
    ((1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (x j / ‖x‖ ^ m) : ℝ) : ℂ)
  have hc : ContinuousOn f {x | x ≠ 0} := by
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero _ (norm_ne_zero_iff.2 hx)))
  have heq := Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae hae) isOpen_ne
    (by simpa [f] using hc.neg) hc
  have hx := single_one_ne_zero (m := m) j
  have h1 := heq hx
  simp only [f, norm_single_one, single_one_apply_self, one_pow, div_one, mul_one] at h1
  have hpos : (0 : ℝ) < 1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) / 2 by
      have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      positivity)
    have := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
    positivity
  have h2 : -(1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) =
      1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) := by exact_mod_cast h1
  linarith

/-- **The Plemelj–Sokhotski representation of `∂^{−1}δ = −b₀`**: `C_{−1}(·, x₀) ∗ ∂^{−1}δ =
C(0, −ch)(·, x₀)` in both half spaces, and `∂^{−1}δ ↔ (C(0, −ch), C⁻(0, −ch))`, `ch = ½(h + ē₀)`,
monogenic, every `m ≥ 2`. -/
theorem plemelj_neg_chainDist_zero_b (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ≤ 0) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.c)
        (fun ℓ => -chainDist m 0 0 ChainCoeff.b ℓ)
        (chainDist m 0 t ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b))) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDistLower m (-1) s ChainCoeff.c)
        (fun ℓ => -chainDist m 0 0 ChainCoeff.b ℓ)
        (chainDistLower m 0 s ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b))) ∧
      IsMonogenicJump m (fun ℓ => -chainDist m 0 0 ChainCoeff.b ℓ)
        (chainKernel m 0 ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b)))
        (chainKernelLower m 0 ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b))) := by
  have hY : ChainCoeff.e0b * ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b)) =
      (-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b) := by
    ext <;> simp [ChainCoeff.mul_def, ChainCoeff.e0b, ChainCoeff.c, ChainCoeff.b,
      ]
  refine ⟨?_, ?_, ?_⟩
  · have h := (isBasisConvolution_chainDist_eq (m := m) (by omega) (j := -1) (k := 0) (K := 0)
      (by omega) (by omega) (by ring) (by omega) ht le_rfl (add_zero t)
      (rfl : ChainCoeff.c * ChainCoeff.b = _)).smul 1 (-1)
    convert h using 1 <;> funext ℓ
    · module
    · module
    · rw [chainDist_smul]; module
  · have h := (isBasisConvolution_chainDistLower_chainDist (m := m) (by omega) (j := -1) (k := 0)
      (K := 0) (by omega) (by omega) (by ring) (by omega) hs ChainCoeff.c ChainCoeff.b).smul 1 (-1)
    rw [ChainCoeff.refl_b, mul_smul_comm] at h
    convert h using 1 <;> funext ℓ
    · module
    · module
    · module
  · have h := isMonogenicJump_chainKernel_of_e0b_mul (m := m) (k := 0) (by omega) (by omega) hY
    convert h using 1
    funext ℓ
    have e1 : ChainCoeff.c * ChainCoeff.b =
        (2⁻¹ : ℂ) • ChainCoeff.b + (2⁻¹ : ℂ) • ChainCoeff.e0 := by
      ext <;> simp [ChainCoeff.mul_def, ChainCoeff.c, ChainCoeff.b, ChainCoeff.e0,
        ChainCoeff.add_def, ChainCoeff.smul_def]
    have e2 : ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b)).refl =
        (2⁻¹ : ℂ) • ChainCoeff.b + (-2⁻¹ : ℂ) • ChainCoeff.e0 := by
      ext <;> simp [ChainCoeff.refl, ChainCoeff.mul_def, ChainCoeff.c, ChainCoeff.b, ChainCoeff.e0,
        ChainCoeff.add_def, ChainCoeff.smul_def]
    simp only [chainDistLower, e2, chainDist_add, chainDist_smul, neg_zero, zpow_zero, one_smul]
    rw [e1, chainDist_add, chainDist_smul, chainDist_smul]
    module

/-- **`−∂a⁻_k = b⁻_{k−1}`, `−∂b⁻_k = a⁻_{k−1}`**. -/
theorem neg_chainDiracDist_chainDistLower_ab (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) :
    (fun ℓ => -chainDiracDist (chainDistLower m k 0 ChainCoeff.a) ℓ) =
        chainDistLower m (k - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDistLower m k 0 ChainCoeff.b) ℓ) =
        chainDistLower m (k - 1) 0 ChainCoeff.a :=
  ⟨funext fun ℓ => by rw [neg_chainDiracDist_chainDistLower hm hk le_rfl, ChainCoeff.mul_a],
    funext fun ℓ => by rw [neg_chainDiracDist_chainDistLower hm hk le_rfl, ChainCoeff.b_mul_b]⟩

/-- **[BDeBDeS15, §3.6], pp. 14–15, odd `m`**: `a⁺_{2k} = a⁻_{2k} = −2^{−2k−1}Γ((m − 2k − 1)/2)/
π^{(m+2k+1)/2} T*_{−m+2k+1}`, `a⁺_{2k−1} = (−1)^m a⁻_{2k−1} = 2^{−2k}Γ((m − 2k)/2)/π^{(m+2k)/2}
T*_{−m+2k}`, `b⁺_{2k} = (−1)^m b⁻_{2k} = 2^{−2k−1}Γ((m − 2k)/2)/π^{(m+2k+2)/2} U*_{−m+2k+1}`,
`b⁺_{2k−1} = b⁻_{2k−1} = −2^{−2k}Γ((m − 2k + 1)/2)/π^{(m+2k+1)/2} U*_{−m+2k}`, `2k + 1 < m`. -/
theorem chainDist_boundary_values_explicit_odd {m : ℕ} (hodd : Odd m) (k : ℕ) (hk : 2 * k + 1 < m)
    (j : Fin m) :
    (chainDistLower m (2 * k) 0 ChainCoeff.a = chainDist m (2 * k) 0 ChainCoeff.a ∧
      chainDistA (m := m) (2 * k) 0 = ((-(1 / 2 ^ (2 * k + 1) *
        Real.Gamma (((m : ℝ) - 2 * k - 1) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 1) / 2)) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k + 1)) ∧
    (chainDistLower m (2 * k - 1) 0 ChainCoeff.a =
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDist m (2 * k - 1) 0 ChainCoeff.a ℓ) ∧
      chainDistA (m := m) (2 * k - 1) 0 = ((1 / 2 ^ (2 * k) * Real.Gamma (((m : ℝ) - 2 * k) / 2) /
        Real.pi ^ (((m : ℝ) + 2 * k) / 2) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k)) ∧
    (chainDistLower m (2 * k) 0 ChainCoeff.b =
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDist m (2 * k) 0 ChainCoeff.b ℓ) ∧
      chainDistB (m := m) (2 * k) 0 j = ((1 / 2 ^ (2 * k + 1) *
        Real.Gamma (((m : ℝ) - 2 * k) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 2) / 2) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k + 1)) ∧
    (chainDistLower m (2 * k - 1) 0 ChainCoeff.b = chainDist m (2 * k - 1) 0 ChainCoeff.b ∧
      chainDistB (m := m) (2 * k - 1) 0 j = ((-(1 / 2 ^ (2 * k) *
        Real.Gamma (((m : ℝ) - 2 * k + 1) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 1) / 2)) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k)) :=
  ⟨⟨chainDistLower_zero_a_even ⟨k, by ring⟩, chainDistA_two_mul k hk⟩, ⟨chainDistLower_zero_a_odd_m
    hodd ⟨k - 1, by ring⟩, chainDistA_two_mul_sub_one k (by omega)⟩, ⟨chainDistLower_zero_b_even_m
    hodd ⟨k, by ring⟩, chainDistB_two_mul k hk j⟩, ⟨chainDistLower_zero_b_odd ⟨k - 1, by ring⟩,
    chainDistB_two_mul_sub_one k (by omega) j⟩⟩

/-- **[BDeBDeS15, Lemma 3.1], p. 15**: for `k = 1, 2, …`, (i) `−∂a⁺_k = b⁺_{k−1}`, `−∂b⁺_k = a⁺_{k−1}`;
(ii) `−∂a⁻_k = b⁻_{k−1}`, `−∂b⁻_k = a⁻_{k−1}`; (iii) `H[a⁺_k] = b⁺_k`, `H[b⁺_k] = a⁺_k`; and, for
odd `m`, (iv) `H[a⁻_k] = (−1)^m b⁻_k`, `H[b⁻_k] = (−1)^m a⁻_k`, `k + 1 < m`. -/
theorem neg_chainDiracDist_hilbert_chainDist_upper_lower {m : ℕ} (hm : 0 < m) (hodd : Odd m) (k : ℕ) (hkm : (k : ℤ) + 1 < m) :
    (((fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.a) ℓ) =
        chainDist m ((k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.b) ℓ) =
        chainDist m ((k : ℤ) - 1) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.a) (chainDist m k 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.b) (chainDist m k 0 ChainCoeff.a)) ∧
    ((fun ℓ => -chainDiracDist (chainDistLower m k 0 ChainCoeff.a) ℓ) =
        chainDistLower m ((k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDistLower m k 0 ChainCoeff.b) ℓ) =
        chainDistLower m ((k : ℤ) - 1) 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDistLower m k 0 ChainCoeff.a)
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDistLower m k 0 ChainCoeff.b ℓ) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDistLower m k 0 ChainCoeff.b)
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDistLower m k 0 ChainCoeff.a ℓ)) :=
  ⟨⟨⟨(neg_chainDiracDist_chainDist_abc hm hkm rfl le_rfl).1,
    (neg_chainDiracDist_chainDist_abc hm hkm rfl le_rfl).2.1⟩, (hilbert_chainDist hm hkm (by ring) hkm
      le_rfl).1, (hilbert_chainDist hm hkm (by ring) hkm le_rfl).2.1⟩,
    neg_chainDiracDist_chainDistLower_ab hm hkm, hilbert_chainDistLower hm hodd hkm⟩

/-- **[BDeBDeS15, Remark 4.1], p. 17**: `∂H = (−Δ)^{1/2}δ` is scalar, `−a_{−2}`, with symbol
`2π|ξ|`; `(−Δ)^{1/2}(−Δ)^{1/2} = −Δ`: `a_{−2} ∗ a_{−2} = a_{−3} = ∂²δ`; and `∂δ = (−Δ)^{1/2}H`:
`a_{−2} ∗ b_{−1} = b_{−2}`. -/
theorem hilbertDirac_chainDist_neg_two {m : ℕ} (hm : 0 < m) :
    IsFunctionDist (𝓕 (chainDistA (m := m) (-2) 0))
        (fun ξ => expC 0 ξ * chainSymbol (-2) ξ) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2) 0 ChainCoeff.a)
        (chainDist m (-2) 0 ChainCoeff.a) (chainDist m (-3) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2) 0 ChainCoeff.a)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m (-2) 0 ChainCoeff.b) :=
  ⟨isFunctionDist_fourier_chainDistA (by omega) le_rfl, (isBasisConvolution_chainDist_ab hm
    (by omega) (by omega) (by ring) (by omega) le_rfl le_rfl (add_zero 0)).1.1,
    (isBasisConvolution_chainDist_ab hm (by omega) (by omega) (by ring) (by omega) le_rfl le_rfl
      (add_zero 0)).2.1⟩

/-- **[BDeBDeS15, §5.3], pp. 20–21**: for `k = 1, 2, …`: `∂^{−2k}δ = a_{2k−1} ↔ (C⁺_{2k−1},
C⁻_{2k−1})`, `∂^{−2k}H = b_{2k−1} ↔ (C⁺_{2k−1}ē₀, −C⁻_{2k−1}ē₀)`, `∂^{−2k−1}δ = −b_{2k} ↔
(−C⁺_{2k}ē₀, −C⁻_{2k}ē₀)`, `∂^{−2k−1}H = −a_{2k} ↔ (−C⁺_{2k}, C⁻_{2k})`, `2k + 1 < m` (the paper
assumes `m` odd; the printed pairs with the constant on the left fail). -/
theorem isMonogenicJump_chainDist_upstream {m : ℕ} (k : ℕ) (hk : 2 * k + 1 < m) :
    IsMonogenicJump m (chainDist m (2 * k - 1) 0 ChainCoeff.a)
        (chainKernel m (2 * k - 1) ChainCoeff.c) (chainKernelLower m (2 * k - 1) ChainCoeff.c) ∧
      IsMonogenicJump m (chainDist m (2 * k - 1) 0 ChainCoeff.b)
        (fun q => cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernel m (2 * k - 1) ChainCoeff.c q))
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernelLower m (2 * k - 1) ChainCoeff.c q)) ∧
      IsMonogenicJump m (fun l => -chainDist m (2 * k) 0 ChainCoeff.b l)
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernel m (2 * k) ChainCoeff.c q))
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernelLower m (2 * k) ChainCoeff.c q)) ∧
      IsMonogenicJump m (fun l => -chainDist m (2 * k) 0 ChainCoeff.a l)
        (fun q => -chainKernel m (2 * k) ChainCoeff.c q) (chainKernelLower m (2 * k) ChainCoeff.c) :=
  ⟨isMonogenicJump_chainDist_a_odd (by omega) (by omega) ⟨k - 1, by ring⟩,
    isMonogenicJump_chainDist_b_odd (by omega) (by omega) ⟨k - 1, by ring⟩,
    isMonogenicJump_chainDist_b_even (by omega) (by omega) ⟨k, by ring⟩,
    isMonogenicJump_chainDist_a_even (by omega) (by omega) ⟨k, by ring⟩⟩

/-- **[BDeBDeS15, Remark 3.1], p. 11**: `C₀ = ½A₀ + ½ē₀B₀` is a monogenic logarithmic function in
the upper and lower half spaces: monogenic, with `D̄C₀ = C_{−1}` in each. -/
theorem monogenic_log_chainKernel_upper_lower {m : ℕ} (hm : 2 ≤ m) :
    (IsMonogenicHS (chainKernel m 0 ChainCoeff.c) {q | 0 < q.2} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.c) q = chainKernel m (-1) ChainCoeff.c q) ∧
    (IsMonogenicHS (chainKernelLower m 0 ChainCoeff.c) {q | q.2 < 0} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.2 < 0 →
        cauchyRiemannConjHS (chainKernelLower m 0 ChainCoeff.c) q =
          chainKernelLower m (-1) ChainCoeff.c q) :=
  ⟨⟨isMonogenicHS_chainKernel_c (by omega) (by omega), fun _ hq =>
    (potential_chainKernel_c (by omega) (by omega) (by norm_num) hq).1⟩,
    ⟨isMonogenicHS_chainKernelLower_c (by omega) (by omega), fun _ hq =>
      cauchyRiemannConjHS_chainKernelLower_c_eq (by omega) (by omega) (by norm_num) hq⟩⟩

end CliffordAnalysis
