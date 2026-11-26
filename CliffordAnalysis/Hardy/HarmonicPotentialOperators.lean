/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HarmonicPotentialValues
public import ClassicalAnalysis.PotentialTheory.DiracPowerFundamental

/-!
# The four convolution operators of the boundary values of the chain

[BDeBDeS13]. The boundary values `a_k`, `b_k` of the harmonic potentials of [BDeBDeS14] are the
fundamental solutions of four families of convolution operators on `ℝᵐ`: the complex powers `∂^μ`
of the Dirac operator, the operators `^μH = ∂^μH ∗`, the complex powers `(−Δ)^β` of the Laplace
operator and the operators `^βL = (−Δ)^βH ∗`. Their kernels are the `ℝ_{0,m+1}`-valued
distributions

`αa_μT*_{−m−μ} − βb_μU*_{−m−μ}`, `a_μ = 2^μΓ((m + μ)/2)/π^{(m−μ)/2}`,
`b_μ = 2^μΓ((m + μ + 1)/2)/π^{(m−μ+1)/2}`

(`powKernel m μ α β`): `∂^μδ` for `(α, β) = (z⁺_μ, z⁻_μ)`, `∂^μH` for `(z⁻_μ, z⁺_μ)`, `(−Δ)^βδ` for
`(μ, α, β) = (2β, 1, 0)`, `(−Δ)^βH` for `(2β, 0, 1)`, `z^±_μ = (1 ± e^{iπμ})/2`. All are read on the
Fourier side, as the boundary values of the chain are (`Hardy/HarmonicPotentialChain.lean`): for
`Re μ > −m` the kernel `powKernel m μ α β` has the symbol `(2π|ξ|)^μ(α + βh)`, `h = (i/|ξ|)ξ̲` the
symbol of the Hilbert transform.

* `powSymbol`, `powerDist` — the `ℝ_{0,m+1}`-valued distribution with symbol `(2π|ξ|)^μX(ξ)`, `X` a
  coefficient of the chain (`ChainCoeff`); `isFunctionDist_fourier_powerDist`;
* `isBasisConvolution_powerDist` — **the convolution rule** `P(μ, X) ∗ P(ν, Y) = P(μ + ν, XY)`,
  genuine for `Re μ, Re ν, Re(μ + ν) > −m`;
* `chainDist_zero_eq_powerDist` — the boundary values of the chain, `c(k, X) =
  P(−k − 1, (−1)^{−k−1}X)`;
* `powKernel`, `powKernel_eq_powerDist` — the kernels in their `T*`, `U*` form and their symbols;
* `isBasisConvolution_diracPow`, `isBasisConvolution_hilbertPow`, `isBasisConvolution_laplacePow`,
  `isBasisConvolution_laplaceHilbertPow` — `∂^μδ ∗ ∂^νδ = ∂^{μ+ν}δ`, `∂^μH ∗ ∂^νH = ∂^{μ+ν}δ`,
  `(−Δ)^αδ ∗ (−Δ)^βδ = (−Δ)^{α+β}δ`, `(−Δ)^αH ∗ (−Δ)^βH = (−Δ)^{α+β}δ`;
* `chainDist_two_mul_sub_one_a`, `chainDist_two_mul_b`, `chainDist_two_mul_a`,
  `chainDist_two_mul_sub_one_b` — the boundary values `a_{2k−1} = E_{2k} = K_k`,
  `b_{2k} = −E_{2k+1} = −L_{k+1/2}`, `a_{2k} = −F_{2k+1} = −K_{k+1/2}`, `b_{2k−1} = F_{2k} = L_k`,
  through `chainDist_ab_eq_powKernel`;
* `one_eq_of_powerDist_eq`, `hil_eq_of_powerDist_eq` — the coefficients of `X` are read off
  `P(μ, X)`, which refutes the printed forms of [BDeBDeS13].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Module Set ClassicalAnalysis
open scoped SchwartzMap FourierTransform InnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "Cl" => EuclideanCliffordAlgebra (m + 1)
set_option hygiene false in
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The symbols `(2π|ξ|)^μ X(ξ)` -/

/-- **The symbol `(2π|ξ|)^μ`.** -/
def powSymbol (μ : ℂ) (ξ : 𝔼) : ℂ := ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ

theorem norm_powSymbol_le (μ : ℂ) (ξ : 𝔼) : ‖powSymbol μ ξ‖ ≤ (2 * π) ^ μ.re * ‖ξ‖ ^ μ.re := by
  rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact norm_ofReal_cpow_le (by positivity) μ

theorem powSymbol_ne_zero (μ : ℂ) {ξ : 𝔼} (hξ : ξ ≠ 0) : powSymbol μ ξ ≠ 0 := fun h => by
  have h0 : (0 : ℝ) < 2 * π * ‖ξ‖ := by have := norm_pos_iff.2 hξ; positivity
  exact h0.ne' (by exact_mod_cast ((Complex.cpow_eq_zero_iff _ _).1 h).1)

theorem powSymbol_mul_powSymbol (μ ν : ℂ) {ξ : 𝔼} (hξ : ξ ≠ 0) :
    powSymbol μ ξ * powSymbol ν ξ = powSymbol (μ + ν) ξ := by
  have h0 : (0 : ℝ) < 2 * π * ‖ξ‖ := by have := norm_pos_iff.2 hξ; positivity
  rw [powSymbol, powSymbol, powSymbol, Complex.cpow_add _ _ (by exact_mod_cast h0.ne')]

theorem measurable_powSymbol (μ : ℂ) : Measurable (powSymbol (m := m) μ) := by
  unfold powSymbol
  exact (Complex.measurable_ofReal.comp (measurable_const.mul measurable_norm)).pow_const μ

theorem isPowerSymbol_powSymbol_mul {μ : ℂ} (hμ : -(m : ℝ) < μ.re) (ℓ : Module.Dual ℝ Cl)
    (X : ChainCoeff) : IsPowerSymbol fun ξ : 𝔼 => powSymbol μ ξ * chainCoeffEval ℓ X ξ := by
  obtain ⟨E, hE0, hE⟩ := exists_norm_chainCoeffEval_le ℓ X
  refine ⟨((measurable_powSymbol μ).mul (measurable_chainCoeffEval ℓ X)).aestronglyMeasurable,
    μ.re, (2 * π) ^ μ.re * E, hμ, fun ξ => ?_⟩
  rw [norm_mul]
  calc ‖powSymbol μ ξ‖ * ‖chainCoeffEval ℓ X ξ‖ ≤ (2 * π) ^ μ.re * ‖ξ‖ ^ μ.re * E := by
        gcongr
        exacts [norm_powSymbol_le μ ξ, hE ξ]
    _ = _ := by ring

variable (m) in
/-- **The `ℝ_{0,m+1}`-valued tempered distribution with symbol `(2π|ξ|)^μ X(ξ)`**, read through
every `ℓ`, `X` a coefficient `α + βh + γē₀ + δē₀h` of the chain; for `Re μ > −m`. -/
def powerDist (μ : ℂ) (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl) : 𝓢'(𝔼, ℂ) :=
  symbolDist fun ξ => powSymbol μ ξ * chainCoeffEval ℓ X ξ

theorem isFunctionDist_fourier_powerDist {μ : ℂ} (hμ : -(m : ℝ) < μ.re) (X : ChainCoeff)
    (ℓ : Module.Dual ℝ Cl) :
    IsFunctionDist (𝓕 (powerDist m μ X ℓ)) fun ξ => powSymbol μ ξ * chainCoeffEval ℓ X ξ :=
  isFunctionDist_fourier_symbolDist (isPowerSymbol_powSymbol_mul hμ ℓ X)

theorem powerDist_smul {μ : ℂ} (hμ : -(m : ℝ) < μ.re) (r : ℂ) (X : ChainCoeff) :
    powerDist m μ (r • X) = fun ℓ => r • powerDist m μ X ℓ := funext fun ℓ => by
  refine eq_of_isFunctionDist_fourier (isFunctionDist_fourier_powerDist hμ _ ℓ) ?_
  rw [FourierTransform.fourier_smul]
  exact ((isFunctionDist_fourier_powerDist hμ X ℓ).smul r).congr_ae
    (ae_of_all _ fun ξ => by simp only [chainCoeffEval_smul]; ring)

/-- **The convolution rule**: `P(μ, X) ∗ P(ν, Y) = P(μ + ν, XY)`, a genuine convolution of
`ℝ_{0,m+1}`-valued tempered distributions for `Re μ, Re ν, Re(μ + ν) > −m`: the symbols multiply. -/
theorem isBasisConvolution_powerDist (hm : 0 < m) {μ ν : ℂ} (hμ : -(m : ℝ) < μ.re)
    (hν : -(m : ℝ) < ν.re) (hμν : -(m : ℝ) < (μ + ν).re) (X Y : ChainCoeff) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powerDist m μ X) (powerDist m ν Y)
      (powerDist m (μ + ν) (X * Y)) := by
  intro ℓ
  set bs := euclideanCliffordBasis (m + 1)
  refine Or.inl ⟨fun I ξ => (ℓ (bs I.1 * bs I.2) : ℂ) *
      (powSymbol μ ξ * chainCoeffEval (bs.coord I.1) X ξ),
    fun I ξ => powSymbol ν ξ * chainCoeffEval (bs.coord I.2) Y ξ,
    fun I => ?_, fun I => isFunctionDist_fourier_powerDist hν Y _, fun I φ => ?_, ?_⟩
  · show IsFunctionDist (𝓕 ((ℓ (bs I.1 * bs I.2) : ℂ) • powerDist m μ X (bs.coord I.1))) _
    rw [FourierTransform.fourier_smul]
    exact (isFunctionDist_fourier_powerDist hμ X _).smul _
  · obtain ⟨E₁, hE₁, h₁⟩ := exists_norm_chainCoeffEval_le (bs.coord I.1) X
    obtain ⟨E₂, hE₂, h₂⟩ := exists_norm_chainCoeffEval_le (bs.coord I.2) Y
    have hm1 := (measurable_chainCoeffEval (bs.coord I.1) X).aestronglyMeasurable (μ := volume)
    have hm2 := (measurable_chainCoeffEval (bs.coord I.2) Y).aestronglyMeasurable (μ := volume)
    have hs1 := (measurable_powSymbol (m := m) μ).aestronglyMeasurable (μ := volume)
    have hs2 := (measurable_powSymbol (m := m) ν).aestronglyMeasurable (μ := volume)
    refine integrable_weight_mul_schwartz (V := 𝔼) (σ := μ.re + ν.re)
      (C := ‖(ℓ (bs I.1 * bs I.2) : ℂ)‖ * ((2 * π) ^ μ.re * E₁) * ((2 * π) ^ ν.re * E₂))
      ((aestronglyMeasurable_const.mul (hs1.mul hm1)).mul (hs2.mul hm2))
      (by simpa using hμν) (fun ξ => ?_) φ
    simp only [Pi.mul_apply]
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖(ℓ (bs I.1 * bs I.2) : ℂ)‖ * (‖powSymbol μ ξ‖ * ‖chainCoeffEval (bs.coord I.1) X ξ‖) *
          (‖powSymbol ν ξ‖ * ‖chainCoeffEval (bs.coord I.2) Y ξ‖)
        ≤ ‖(ℓ (bs I.1 * bs I.2) : ℂ)‖ * ((2 * π) ^ μ.re * ‖ξ‖ ^ μ.re * E₁) *
          ((2 * π) ^ ν.re * ‖ξ‖ ^ ν.re * E₂) := by
          gcongr
          exacts [norm_powSymbol_le μ ξ, h₁ ξ, norm_powSymbol_le ν ξ, h₂ ξ]
      _ = ‖(ℓ (bs I.1 * bs I.2) : ℂ)‖ * ((2 * π) ^ μ.re * E₁) * ((2 * π) ^ ν.re * E₂) *
          (‖ξ‖ ^ μ.re * ‖ξ‖ ^ ν.re) := by ring
      _ ≤ _ := by gcongr; exact Real.le_rpow_add (norm_nonneg _) _ _
  · have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
    refine (isFunctionDist_fourier_powerDist hμν (X * Y) ℓ).congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    rw [← sum_dual_mul_chainCoeffEval ℓ X Y hξ, ← powSymbol_mul_powSymbol μ ν hξ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by ring

/-! ## The boundary values of the chain -/

/-- **The boundary values of the chain** have the symbols `(−2π|ξ|)^{−k−1}X(ξ)`:
`c(k, X) = P(−k − 1, (−1)^{−k−1}X)`, `k + 1 < m`. -/
theorem chainDist_zero_eq_powerDist {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff) :
    chainDist m k 0 X = powerDist m ((-(k + 1) : ℤ) : ℂ) (((-1 : ℂ) ^ (-(k + 1))) • X) := by
  have hμ : -(m : ℝ) < (((-(k + 1) : ℤ) : ℂ)).re := by
    have : ((k : ℝ) + 1) < m := by exact_mod_cast hk
    simp only [Complex.intCast_re]; push_cast; linarith
  funext ℓ
  refine eq_of_isFunctionDist_fourier (isFunctionDist_fourier_chainDist hk le_rfl X ℓ)
    ((isFunctionDist_fourier_powerDist hμ _ ℓ).congr_ae (ae_of_all _ fun ξ => ?_))
  beta_reduce
  rw [chainCoeffEval_smul, powSymbol, Complex.cpow_intCast, expC, chainSymbol,
    show -k - 1 = -(k + 1) by ring, neg_eq_neg_one_mul (2 * π * ‖ξ‖), mul_zpow]
  simp only [mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  push_cast
  ring

/-! ## The kernels `α a_μ T*_{−m−μ} − β b_μ U*_{−m−μ}` -/

variable (m) in
/-- **The kernel `αa_μT*_{−m−μ} − βb_μU*_{−m−μ}`** as an `ℝ_{0,m+1}`-valued distribution read
through every `ℓ`: `ℓ(1)αa_μT*_{−m−μ} − ∑ⱼ ℓ(eⱼ)βb_μU*_{−m−μ,j}`, `a_μ = powConstA`,
`b_μ = powConstB`. With `(α, β) = (z⁺_μ, z⁻_μ)` the kernel `∂^μδ`, `(z⁻_μ, z⁺_μ)` the kernel `∂^μH`,
`(1, 0)` at `μ = 2β` the kernel `(−Δ)^βδ`, `(0, 1)` at `μ = 2β` the kernel `(−Δ)^βH` [BDeBDeS13]. -/
def powKernel (μ α β : ℂ) (ℓ : Module.Dual ℝ Cl) : 𝓢'(𝔼, ℂ) :=
  (ℓ 1 : ℂ) • ((α * powConstA 𝔼 μ) • tStar 𝔼 (-(m : ℂ) - μ)) +
    ∑ j : Fin m, (ℓ (ι (standardBasisVector j.succ)) : ℂ) •
      ((-β * powConstB 𝔼 μ) • uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) - μ))

/-- `ℓ(ξ̲) = ∑ⱼ ξⱼ ℓ(eⱼ)`. -/
theorem dual_ι_spatialVec (ℓ : Module.Dual ℝ Cl) (ξ : 𝔼) :
    ℓ (ι (spatialVec ξ)) = ∑ j : Fin m, ξ j * ℓ (ι (standardBasisVector j.succ)) := by
  simp [spatialVec, map_sum]

/-- **The symbol of the kernel**: `αa_μT*_{−m−μ} − βb_μU*_{−m−μ}` has the symbol
`(2π|ξ|)^μ(α + βh)`, for `Re μ > −m`. -/
theorem powKernel_eq_powerDist (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) (α β : ℂ) :
    powKernel m μ α β = powerDist m μ (α • ChainCoeff.a + β • ChainCoeff.b) := funext fun ℓ => by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hf : finrank ℝ 𝔼 = m := finrank_euclideanSpace_fin
  have h1 := isFunctionDist_fourier_powConstA_tStar (V := 𝔼) α (μ := μ) (by rw [hf]; exact hμ)
  have h2 := fun j : Fin m => isFunctionDist_fourier_powConstB_uStar (V := 𝔼)
    (EuclideanSpace.single j 1) (-β) (μ := μ) (by rw [hf]; exact hμ)
  simp only [hf] at h1 h2
  refine eq_of_isFunctionDist_fourier ?_ (isFunctionDist_fourier_powerDist hμ _ ℓ)
  rw [powKernel, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    FourierTransform.fourier_sum]
  simp only [FourierTransform.fourier_smul]
  refine ((h1.smul _).add (IsFunctionDist.sum _ fun j _ => (h2 j).smul _)).congr_ae
    (ae_of_all _ fun ξ => ?_)
  simp only [chainCoeffEval, dual_ι_spatialVec, ChainCoeff.add_def, ChainCoeff.smul_def,
    ChainCoeff.a, ChainCoeff.b, EuclideanSpace.inner_single_right, powSymbol]
  push_cast
  simp only [conj_trivial, mul_zero, mul_one, zero_mul, add_zero, one_mul, mul_add,
    Finset.mul_sum]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun x _ => by ring)

theorem isFunctionDist_fourier_powKernel (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) (α β : ℂ)
    (ℓ : Module.Dual ℝ Cl) :
    IsFunctionDist (𝓕 (powKernel m μ α β ℓ))
      fun ξ => powSymbol μ ξ * chainCoeffEval ℓ (α • ChainCoeff.a + β • ChainCoeff.b) ξ := by
  rw [powKernel_eq_powerDist hm hμ]
  exact isFunctionDist_fourier_powerDist hμ _ ℓ

/-- **The kernel of `∂^μ`** of [BDKDE04, §6]: `powKernel m μ z⁺_μ z⁻_μ` is
`ℓ(1)z⁺_μa_μT*_{−m−μ} − ∑ⱼ ℓ(eⱼ)z⁻_μb_μU*_{−m−μ,j}` (`diracPowScalar`, `diracPowVector`). -/
theorem powKernel_zPlus_zMinus (μ : ℂ) :
    powKernel m μ (zPlus μ) (zMinus μ) = fun ℓ => (ℓ 1 : ℂ) • diracPowScalar 𝔼 μ +
      ∑ j : Fin m, (ℓ (ι (standardBasisVector j.succ)) : ℂ) •
        diracPowVector 𝔼 (EuclideanSpace.single j 1) μ := by
  funext ℓ
  simp only [powKernel, diracPowScalar, diracPowVector, finrank_euclideanSpace_fin, neg_mul]

/-- `α a_μ T*_{−m−μ}` at `(α, β) = (1, 0)`. -/
theorem powKernel_one_zero (μ : ℂ) :
    powKernel m μ 1 0 = fun ℓ => (ℓ 1 : ℂ) • (powConstA 𝔼 μ • tStar 𝔼 (-(m : ℂ) - μ)) := by
  funext ℓ; ext φ; simp [powKernel]

/-- `−β b_μ U*_{−m−μ}` at `(α, β) = (0, 1)`. -/
theorem powKernel_zero_one (μ : ℂ) :
    powKernel m μ 0 1 = fun ℓ => ∑ j : Fin m, (ℓ (ι (standardBasisVector j.succ)) : ℂ) •
      (-powConstB 𝔼 μ • uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) - μ)) := by
  funext ℓ; ext φ; simp [powKernel]

/-- A multiple of `T*_{−m−μ}` is a kernel: `ℓ(1)cT*_{−m−μ} = (c/a_μ)a_μT*_{−m−μ}`. -/
theorem tKernel_eq_powKernel {μ s : ℂ} (hs : s = -(m : ℂ) - μ) (hA : powConstA 𝔼 μ ≠ 0) (c : ℂ) :
    (fun ℓ : Module.Dual ℝ Cl => (ℓ 1 : ℂ) • (c • tStar 𝔼 s)) =
      powKernel m μ (c / powConstA 𝔼 μ) 0 := by
  funext ℓ; ext φ; simp [powKernel, hs, div_mul_cancel₀ _ hA]

/-- A multiple of `U*_{−m−μ}` is a kernel: `∑ⱼ ℓ(eⱼ)cU*_{−m−μ,j} = −(−c/b_μ)b_μU*_{−m−μ}`. -/
theorem uKernel_eq_powKernel {μ s : ℂ} (hs : s = -(m : ℂ) - μ) (hB : powConstB 𝔼 μ ≠ 0) (c : ℂ) :
    (fun ℓ : Module.Dual ℝ Cl => ∑ j : Fin m, (ℓ (ι (standardBasisVector j.succ)) : ℂ) •
      (c • uStar 𝔼 (EuclideanSpace.single j 1) s)) = powKernel m μ 0 (-c / powConstB 𝔼 μ) := by
  funext ℓ; ext φ; simp [powKernel, hs, div_mul_cancel₀ _ hB]

/-! ## The integer powers -/

/-- `∂^{2k}δ = (−Δ)ᵏδ`: `z⁺_{2k} = 1`, `z⁻_{2k} = 0`. -/
theorem powKernel_zPlus_zMinus_two_mul_int (k : ℤ) :
    powKernel m (2 * k) (zPlus (2 * k)) (zMinus (2 * k)) = powKernel m (2 * k) 1 0 := by
  rw [(zPlus_zMinus_two_mul_int k).1, (zPlus_zMinus_two_mul_int k).2]

/-- `∂^{2k+1}δ = (−Δ)^{k+1/2}H`: `z⁺_{2k+1} = 0`, `z⁻_{2k+1} = 1`. -/
theorem powKernel_zPlus_zMinus_two_mul_int_add_one (k : ℤ) :
    powKernel m (2 * k + 1) (zPlus (2 * k + 1)) (zMinus (2 * k + 1)) =
      powKernel m (2 * k + 1) 0 1 := by
  rw [(zPlus_zMinus_two_mul_int_add_one k).1, (zPlus_zMinus_two_mul_int_add_one k).2]

/-- `∂^{2k}H = (−Δ)ᵏH`. -/
theorem powKernel_zMinus_zPlus_two_mul_int (k : ℤ) :
    powKernel m (2 * k) (zMinus (2 * k)) (zPlus (2 * k)) = powKernel m (2 * k) 0 1 := by
  rw [(zPlus_zMinus_two_mul_int k).1, (zPlus_zMinus_two_mul_int k).2]

/-- `∂^{2k+1}H = (−Δ)^{k+1/2}δ`. -/
theorem powKernel_zMinus_zPlus_two_mul_int_add_one (k : ℤ) :
    powKernel m (2 * k + 1) (zMinus (2 * k + 1)) (zPlus (2 * k + 1)) =
      powKernel m (2 * k + 1) 1 0 := by
  rw [(zPlus_zMinus_two_mul_int_add_one k).1, (zPlus_zMinus_two_mul_int_add_one k).2]

/-- `E_{2k} = ∂^{−2k}δ = K_k = (−Δ)^{−k}δ`. -/
theorem powKernel_zPlus_zMinus_neg_two_mul_int (k : ℤ) :
    powKernel m (-(2 * k)) (zPlus (-(2 * k))) (zMinus (-(2 * k))) = powKernel m (-(2 * k)) 1 0 := by
  have z := zPlus_zMinus_two_mul_int (-k)
  rw [show 2 * ((-k : ℤ) : ℂ) = -(2 * k) by push_cast; ring] at z
  rw [z.1, z.2]

/-- `E_{2k+1} = ∂^{−2k−1}δ = L_{k+1/2} = (−Δ)^{−k−1/2}H`. -/
theorem powKernel_zPlus_zMinus_neg_two_mul_int_sub_one (k : ℤ) :
    powKernel m (-(2 * k + 1)) (zPlus (-(2 * k + 1))) (zMinus (-(2 * k + 1))) =
      powKernel m (-(2 * k + 1)) 0 1 := by
  have z := zPlus_zMinus_two_mul_int_add_one (-k - 1)
  rw [show 2 * ((-k - 1 : ℤ) : ℂ) + 1 = -(2 * k + 1) by push_cast; ring] at z
  rw [z.1, z.2]

/-- `F_{2k} = ∂^{−2k}H = L_k = (−Δ)^{−k}H`. -/
theorem powKernel_zMinus_zPlus_neg_two_mul_int (k : ℤ) :
    powKernel m (-(2 * k)) (zMinus (-(2 * k))) (zPlus (-(2 * k))) = powKernel m (-(2 * k)) 0 1 := by
  have z := zPlus_zMinus_two_mul_int (-k)
  rw [show 2 * ((-k : ℤ) : ℂ) = -(2 * k) by push_cast; ring] at z
  rw [z.1, z.2]

/-- `F_{2k+1} = ∂^{−2k−1}H = K_{k+1/2} = (−Δ)^{−k−1/2}δ`. -/
theorem powKernel_zMinus_zPlus_neg_two_mul_int_sub_one (k : ℤ) :
    powKernel m (-(2 * k + 1)) (zMinus (-(2 * k + 1))) (zPlus (-(2 * k + 1))) =
      powKernel m (-(2 * k + 1)) 1 0 := by
  have z := zPlus_zMinus_two_mul_int_add_one (-k - 1)
  rw [show 2 * ((-k - 1 : ℤ) : ℂ) + 1 = -(2 * k + 1) by push_cast; ring] at z
  rw [z.1, z.2]

/-- **[BDeBDeS13, §8]**: `∂δ = (−Δ)^{1/2}H` and `(−Δ)^{1/2}δ = ∂H`. -/
theorem powKernel_one_eq :
    powKernel m 1 0 1 = powKernel m 1 (zPlus 1) (zMinus 1) ∧
      powKernel m 1 1 0 = powKernel m 1 (zMinus 1) (zPlus 1) := by
  have z := zPlus_zMinus_two_mul_int_add_one 0
  rw [show 2 * ((0 : ℤ) : ℂ) + 1 = 1 by simp] at z
  rw [z.1, z.2]; exact ⟨rfl, rfl⟩

/-! ## The convolution rules -/

theorem ChainCoeff.ab_mul_ab (α β γ δ : ℂ) :
    (α • ChainCoeff.a + β • ChainCoeff.b) * (γ • ChainCoeff.a + δ • ChainCoeff.b) =
      (α * γ + β * δ) • ChainCoeff.a + (α * δ + β * γ) • ChainCoeff.b := by
  ext <;> simp only [ChainCoeff.mul_def, ChainCoeff.add_def, ChainCoeff.smul_def, ChainCoeff.a,
    ChainCoeff.b] <;> ring

/-- **The convolution of the kernels**: `(αa_μT* − βb_μU*) ∗ (γa_νT* − δb_νU*) =
(αγ + βδ)a_{μ+ν}T* − (αδ + βγ)b_{μ+ν}U*`, genuine for `Re μ, Re ν, Re(μ + ν) > −m`. -/
theorem isBasisConvolution_powKernel (hm : 0 < m) {μ ν : ℂ} (hμ : -(m : ℝ) < μ.re)
    (hν : -(m : ℝ) < ν.re) (hμν : -(m : ℝ) < (μ + ν).re) (α β γ δ : ℂ) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ α β) (powKernel m ν γ δ)
      (powKernel m (μ + ν) (α * γ + β * δ) (α * δ + β * γ)) := by
  rw [powKernel_eq_powerDist hm hμ, powKernel_eq_powerDist hm hν, powKernel_eq_powerDist hm hμν,
    ← ChainCoeff.ab_mul_ab]
  exact isBasisConvolution_powerDist hm hμ hν hμν _ _

/-- **[BDeBDeS13, Proposition 4.1]: `∂^μδ ∗ ∂^νδ = ∂^{μ+ν}δ`**, genuine for
`Re μ, Re ν, Re(μ + ν) > −m`. -/
theorem isBasisConvolution_diracPow (hm : 0 < m) {μ ν : ℂ} (hμ : -(m : ℝ) < μ.re)
    (hν : -(m : ℝ) < ν.re) (hμν : -(m : ℝ) < (μ + ν).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zPlus μ) (zMinus μ))
      (powKernel m ν (zPlus ν) (zMinus ν))
      (powKernel m (μ + ν) (zPlus (μ + ν)) (zMinus (μ + ν))) := by
  rw [← zPlus_mul_add_zMinus_mul, ← zPlus_mul_zMinus_add_zMinus_mul_zPlus]
  exact isBasisConvolution_powKernel hm hμ hν hμν _ _ _ _

/-- **[BDeBDeS13, Proposition 5.1], corrected: `∂^μH ∗ ∂^νH = ∂^{μ+ν}δ`**, genuine for
`Re μ, Re ν, Re(μ + ν) > −m`. -/
theorem isBasisConvolution_hilbertPow (hm : 0 < m) {μ ν : ℂ} (hμ : -(m : ℝ) < μ.re)
    (hν : -(m : ℝ) < ν.re) (hμν : -(m : ℝ) < (μ + ν).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zMinus μ) (zPlus μ))
      (powKernel m ν (zMinus ν) (zPlus ν))
      (powKernel m (μ + ν) (zPlus (μ + ν)) (zMinus (μ + ν))) := by
  have h := isBasisConvolution_powKernel hm hμ hν hμν (zMinus μ) (zPlus μ) (zMinus ν) (zPlus ν)
  have e1 : zMinus μ * zMinus ν + zPlus μ * zPlus ν = zPlus (μ + ν) := by
    rw [← zPlus_mul_add_zMinus_mul]; ring
  have e2 : zMinus μ * zPlus ν + zPlus μ * zMinus ν = zMinus (μ + ν) := by
    rw [← zPlus_mul_zMinus_add_zMinus_mul_zPlus]; ring
  rwa [e1, e2] at h

/-- **[BDeBDeS13, Proposition 6.1]: `(−Δ)^αδ ∗ (−Δ)^βδ = (−Δ)^{α+β}δ`**, genuine for
`Re 2α, Re 2β, Re 2(α + β) > −m`. -/
theorem isBasisConvolution_laplacePow (hm : 0 < m) {α β : ℂ} (hα : -(m : ℝ) < (2 * α).re)
    (hβ : -(m : ℝ) < (2 * β).re) (hαβ : -(m : ℝ) < (2 * (α + β)).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * α) 1 0)
      (powKernel m (2 * β) 1 0) (powKernel m (2 * (α + β)) 1 0) := by
  rw [mul_add] at hαβ ⊢
  simpa using isBasisConvolution_powKernel hm hα hβ hαβ 1 0 1 0

/-- **[BDeBDeS13, Proposition 7.1]: `(−Δ)^αH ∗ (−Δ)^βH = (−Δ)^{α+β}δ`**, genuine for
`Re 2α, Re 2β, Re 2(α + β) > −m`. -/
theorem isBasisConvolution_laplaceHilbertPow (hm : 0 < m) {α β : ℂ} (hα : -(m : ℝ) < (2 * α).re)
    (hβ : -(m : ℝ) < (2 * β).re) (hαβ : -(m : ℝ) < (2 * (α + β)).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * α) 0 1)
      (powKernel m (2 * β) 0 1) (powKernel m (2 * (α + β)) 1 0) := by
  rw [mul_add] at hαβ ⊢
  simpa using isBasisConvolution_powKernel hm hα hβ hαβ 0 1 0 1

/-! ## `δ`, `H` and the boundary values of the chain as kernels -/

theorem ChainCoeff.a_eq_ab : ChainCoeff.a = (1 : ℂ) • ChainCoeff.a + (0 : ℂ) • ChainCoeff.b := by
  ext <;> simp [ChainCoeff.a, ChainCoeff.b]

theorem ChainCoeff.b_eq_ab : ChainCoeff.b = (0 : ℂ) • ChainCoeff.a + (1 : ℂ) • ChainCoeff.b := by
  ext <;> simp [ChainCoeff.a, ChainCoeff.b]

/-- **The boundary values `α a_k + β b_k` of the chain as kernels**:
`c(k, αa + βb) = (−1)^{−k−1}(αa_{−k−1}T*_{m+k+1−m} − βb_{−k−1}U*)`, `k + 1 < m`. -/
theorem chainDist_ab_eq_powKernel (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (α β : ℂ) :
    chainDist m k 0 (α • ChainCoeff.a + β • ChainCoeff.b) =
      fun ℓ => ((-1 : ℂ) ^ (-(k + 1))) • powKernel m ((-(k + 1) : ℤ) : ℂ) α β ℓ := by
  have hμ : -(m : ℝ) < (((-(k + 1) : ℤ) : ℂ)).re := by
    have : ((k : ℝ) + 1) < m := by exact_mod_cast hk
    simp only [Complex.intCast_re]; push_cast; linarith
  rw [chainDist_zero_eq_powerDist hk, powKernel_eq_powerDist hm hμ, powerDist_smul hμ]

/-- `δ = a_{−1}` is the kernel `a₀T*_{−m}`: `∂⁰δ = (−Δ)⁰δ`. -/
theorem chainDist_neg_one_a_eq_powKernel (hm : 0 < m) :
    chainDist m (-1) 0 ChainCoeff.a = powKernel m 0 1 0 := by
  rw [ChainCoeff.a_eq_ab, chainDist_ab_eq_powKernel hm (by omega)]
  funext ℓ
  simp

/-- `H = b_{−1}` is the kernel `−b₀U*_{−m}`: `∂⁰H = (−Δ)⁰H`. -/
theorem chainDist_neg_one_b_eq_powKernel (hm : 0 < m) :
    chainDist m (-1) 0 ChainCoeff.b = powKernel m 0 0 1 := by
  rw [ChainCoeff.b_eq_ab, chainDist_ab_eq_powKernel hm (by omega)]
  funext ℓ
  simp

/-! ## The convolutions with `δ` and `H` -/

/-- **[BDeBDeS13, §5]: `∂^μH = ∂^μδ ∗ H`**, genuine for `Re μ > −m`. -/
theorem isBasisConvolution_diracPow_hilbert (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zPlus μ) (zMinus μ))
      (chainDist m (-1) 0 ChainCoeff.b) (powKernel m μ (zMinus μ) (zPlus μ)) := by
  rw [chainDist_neg_one_b_eq_powKernel hm]
  simpa using isBasisConvolution_powKernel hm (ν := 0) hμ (by simpa using hm) (by simpa using hμ)
    (zPlus μ) (zMinus μ) 0 1

/-- **[BDeBDeS13, §7]: `(−Δ)^βH = (−Δ)^βδ ∗ H`**, genuine for `Re 2β > −m`. -/
theorem isBasisConvolution_laplacePow_hilbert (hm : 0 < m) {β : ℂ} (hβ : -(m : ℝ) < (2 * β).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * β) 1 0)
      (chainDist m (-1) 0 ChainCoeff.b) (powKernel m (2 * β) 0 1) := by
  rw [chainDist_neg_one_b_eq_powKernel hm]
  simpa using isBasisConvolution_powKernel hm (ν := 0) hβ (by simpa using hm) (by simpa using hβ)
    1 0 0 1

/-- **[BDeBDeS13, Proposition 5.2]: `H[E_μ] = F_μ`**: `H ∗ ∂^{−μ}δ = ∂^{−μ}H`, genuine for
`Re μ < m`. -/
theorem isBasisConvolution_hilbert_diracPow (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
      (powKernel m μ (zPlus μ) (zMinus μ)) (powKernel m μ (zMinus μ) (zPlus μ)) := by
  rw [chainDist_neg_one_b_eq_powKernel hm]
  simpa using isBasisConvolution_powKernel hm (μ := 0) (by simpa using hm) hμ (by simpa using hμ)
    0 1 (zPlus μ) (zMinus μ)

/-- **[BDeBDeS13, Proposition 7.2]: `H[K_β] = L_β`**: `H ∗ (−Δ)^{−β}δ = (−Δ)^{−β}H`, genuine
for `Re 2β < m`. -/
theorem isBasisConvolution_hilbert_laplacePow (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
      (powKernel m μ 1 0) (powKernel m μ 0 1) := by
  rw [chainDist_neg_one_b_eq_powKernel hm]
  simpa using isBasisConvolution_powKernel hm (μ := 0) (by simpa using hm) hμ (by simpa using hμ)
    0 1 1 0

/-- **[BDeBDeS13, Corollary 4.1]: `∂^μδ ∗ ∂^{−μ}δ = δ`**: `E_μ = ∂^{−μ}δ` is the fundamental
solution of `∂^μ`, genuine for `|Re μ| < m`. -/
theorem isBasisConvolution_diracPow_neg (hm : 0 < m) {μ : ℂ} (h₁ : -(m : ℝ) < μ.re)
    (h₂ : μ.re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zPlus μ) (zMinus μ))
      (powKernel m (-μ) (zPlus (-μ)) (zMinus (-μ))) (chainDist m (-1) 0 ChainCoeff.a) := by
  have h := isBasisConvolution_diracPow hm (ν := -μ) h₁ (by simp; linarith) (by simpa using hm)
  rwa [add_neg_cancel, zPlus_zero, zMinus_zero, ← chainDist_neg_one_a_eq_powKernel hm] at h

/-- **[BDeBDeS13, Corollary 5.1]: `∂^μH ∗ ∂^{−μ}H = δ`**: `F_μ = ∂^{−μ}H` is the fundamental
solution of `^μH = ∂^μH∗`, genuine for `|Re μ| < m`. -/
theorem isBasisConvolution_hilbertPow_neg (hm : 0 < m) {μ : ℂ} (h₁ : -(m : ℝ) < μ.re)
    (h₂ : μ.re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zMinus μ) (zPlus μ))
      (powKernel m (-μ) (zMinus (-μ)) (zPlus (-μ))) (chainDist m (-1) 0 ChainCoeff.a) := by
  have h := isBasisConvolution_hilbertPow hm (ν := -μ) h₁ (by simp; linarith) (by simpa using hm)
  rwa [add_neg_cancel, zPlus_zero, zMinus_zero, ← chainDist_neg_one_a_eq_powKernel hm] at h

/-- **[BDeBDeS13, Corollary 6.1]: `(−Δ)^βδ ∗ (−Δ)^{−β}δ = δ`**: `K_β = (−Δ)^{−β}δ` is the
fundamental solution of `(−Δ)^β`, genuine for `|Re 2β| < m`. -/
theorem isBasisConvolution_laplacePow_neg (hm : 0 < m) {β : ℂ} (h₁ : -(m : ℝ) < (2 * β).re)
    (h₂ : (2 * β).re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * β) 1 0)
      (powKernel m (2 * -β) 1 0) (chainDist m (-1) 0 ChainCoeff.a) := by
  have h := isBasisConvolution_laplacePow hm h₁ (β := -β) (by simp at h₂ ⊢; linarith)
    (by simpa using hm)
  rwa [add_neg_cancel, mul_zero, ← chainDist_neg_one_a_eq_powKernel hm] at h

/-- **[BDeBDeS13, Corollary 7.1]: `(−Δ)^βH ∗ (−Δ)^{−β}H = δ`**: `L_β = (−Δ)^{−β}H` is the
fundamental solution of `^βL = (−Δ)^βH∗`, genuine for `|Re 2β| < m`. -/
theorem isBasisConvolution_laplaceHilbertPow_neg (hm : 0 < m) {β : ℂ}
    (h₁ : -(m : ℝ) < (2 * β).re) (h₂ : (2 * β).re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * β) 0 1)
      (powKernel m (2 * -β) 0 1) (chainDist m (-1) 0 ChainCoeff.a) := by
  have h := isBasisConvolution_laplaceHilbertPow hm h₁ (β := -β) (by simp at h₂ ⊢; linarith)
    (by simpa using hm)
  rwa [add_neg_cancel, mul_zero, ← chainDist_neg_one_a_eq_powKernel hm] at h

/-- **[BDeBDeS13, §8]**: `H = (−Δ)^{1/2}δ ∗ E₁`, a factorization of `H` through a `T*` and a
`U*` kernel, `m ≥ 2`. -/
theorem isBasisConvolution_laplaceHalf_diracPow_neg_one (hm : 2 ≤ m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m 1 1 0)
      (powKernel m (-1) (zPlus (-1)) (zMinus (-1))) (chainDist m (-1) 0 ChainCoeff.b) := by
  have hz := zPlus_zMinus_two_mul_int_add_one (-1)
  rw [show 2 * ((-1 : ℤ) : ℂ) + 1 = -1 by norm_num] at hz
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [hz.1, hz.2, chainDist_neg_one_b_eq_powKernel (by omega)]
  simpa using isBasisConvolution_powKernel (m := m) (by omega) (μ := 1) (ν := -1)
    (by simp; linarith)
    (by simp; linarith) (by simp; linarith) 1 0 0 1

/-! ## The boundary values as fundamental solutions -/

/-- **[BDeBDeS13, §§5–6]: `a_{2k−1} = E_{2k} = ∂^{−2k}δ = K_k = (−Δ)^{−k}δ`**, `k ∈ ℤ`, `2k < m`. -/
theorem chainDist_two_mul_sub_one_a (hm : 0 < m) (k : ℤ) (hk : 2 * k < m) :
    chainDist m (2 * k - 1) 0 ChainCoeff.a =
        powKernel m (-(2 * k)) (zPlus (-(2 * k))) (zMinus (-(2 * k))) ∧
      chainDist m (2 * k - 1) 0 ChainCoeff.a = powKernel m (-(2 * k)) 1 0 := by
  have z := zPlus_zMinus_two_mul_int (-k)
  rw [show 2 * ((-k : ℤ) : ℂ) = -(2 * k) by push_cast; ring] at z
  rw [z.1, z.2, and_self, ChainCoeff.a_eq_ab, chainDist_ab_eq_powKernel hm (by omega),
    show -(2 * k - 1 + 1) = -(2 * k) by ring,
    (show Even (-(2 * k)) from ⟨-k, by ring⟩).neg_one_zpow]
  funext ℓ; ext φ; simp

/-- **[BDeBDeS13, §§5–7]: `b_{2k} = −E_{2k+1} = −∂^{−2k−1}δ = −L_{k+1/2} = −(−Δ)^{−k−1/2}H`**,
`k ∈ ℤ`, `2k + 1 < m`. -/
theorem chainDist_two_mul_b (hm : 0 < m) (k : ℤ) (hk : 2 * k + 1 < m) :
    chainDist m (2 * k) 0 ChainCoeff.b =
        (fun ℓ => -powKernel m (-(2 * k + 1)) (zPlus (-(2 * k + 1))) (zMinus (-(2 * k + 1))) ℓ) ∧
      chainDist m (2 * k) 0 ChainCoeff.b = fun ℓ => -powKernel m (-(2 * k + 1)) 0 1 ℓ := by
  have z := zPlus_zMinus_two_mul_int_add_one (-k - 1)
  rw [show 2 * ((-k - 1 : ℤ) : ℂ) + 1 = -(2 * k + 1) by push_cast; ring] at z
  rw [z.1, z.2, and_self, ChainCoeff.b_eq_ab, chainDist_ab_eq_powKernel hm (by omega),
    show -(2 * k + 1) = -(2 * k + 1) by ring,
    (show Odd (-(2 * k + 1)) from ⟨-k - 1, by ring⟩).neg_one_zpow]
  funext ℓ; ext φ; simp

/-- **[BDeBDeS13, §§5–7]: `a_{2k} = −F_{2k+1} = −∂^{−2k−1}H = −K_{k+1/2} = −(−Δ)^{−k−1/2}δ`**,
`k ∈ ℤ`, `2k + 1 < m`. -/
theorem chainDist_two_mul_a (hm : 0 < m) (k : ℤ) (hk : 2 * k + 1 < m) :
    chainDist m (2 * k) 0 ChainCoeff.a =
        (fun ℓ => -powKernel m (-(2 * k + 1)) (zMinus (-(2 * k + 1))) (zPlus (-(2 * k + 1))) ℓ) ∧
      chainDist m (2 * k) 0 ChainCoeff.a = fun ℓ => -powKernel m (-(2 * k + 1)) 1 0 ℓ := by
  have z := zPlus_zMinus_two_mul_int_add_one (-k - 1)
  rw [show 2 * ((-k - 1 : ℤ) : ℂ) + 1 = -(2 * k + 1) by push_cast; ring] at z
  rw [z.1, z.2, and_self, ChainCoeff.a_eq_ab, chainDist_ab_eq_powKernel hm (by omega),
    (show Odd (-(2 * k + 1)) from ⟨-k - 1, by ring⟩).neg_one_zpow]
  funext ℓ; ext φ; simp

/-- **[BDeBDeS13, §§5–7]: `b_{2k−1} = F_{2k} = ∂^{−2k}H = L_k = (−Δ)^{−k}H`**, `k ∈ ℤ`, `2k < m`. -/
theorem chainDist_two_mul_sub_one_b (hm : 0 < m) (k : ℤ) (hk : 2 * k < m) :
    chainDist m (2 * k - 1) 0 ChainCoeff.b =
        powKernel m (-(2 * k)) (zMinus (-(2 * k))) (zPlus (-(2 * k))) ∧
      chainDist m (2 * k - 1) 0 ChainCoeff.b = powKernel m (-(2 * k)) 0 1 := by
  have z := zPlus_zMinus_two_mul_int (-k)
  rw [show 2 * ((-k : ℤ) : ℂ) = -(2 * k) by push_cast; ring] at z
  rw [z.1, z.2, and_self, ChainCoeff.b_eq_ab, chainDist_ab_eq_powKernel hm (by omega),
    show -(2 * k - 1 + 1) = -(2 * k) by ring,
    (show Even (-(2 * k)) from ⟨-k, by ring⟩).neg_one_zpow]
  funext ℓ; ext φ; simp

/-! ## Reading the coefficients off the kernels -/

/-- Two distributions `P(μ, X)`, `P(ν, Y)` with the same scalar coordinate have
`(2π|ξ|)^μX₁ = (2π|ξ|)^νY₁` at some `ξ ≠ 0`. -/
theorem exists_powSymbol_eq_of_powerDist_scalarCoord (hm : 0 < m) {μ ν : ℂ}
    (hμ : -(m : ℝ) < μ.re) (hν : -(m : ℝ) < ν.re) {X Y : ChainCoeff}
    (h : powerDist m μ X (cliffordScalarCoord (m + 1)) =
      powerDist m ν Y (cliffordScalarCoord (m + 1))) :
    ∃ ξ : 𝔼, ξ ≠ 0 ∧ powSymbol μ ξ * X.one = powSymbol ν ξ * Y.one := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h₁ := isFunctionDist_fourier_powerDist hμ X (cliffordScalarCoord (m + 1))
  rw [h] at h₁
  obtain ⟨ξ, hξ, he⟩ := ((Measure.ae_ne volume (0 : 𝔼)).and
    (h₁.ae_eq (isFunctionDist_fourier_powerDist hν Y _))).exists
  refine ⟨ξ, hξ, ?_⟩
  beta_reduce at he
  rwa [chainCoeffEval_scalarCoord, chainCoeffEval_scalarCoord] at he

theorem one_eq_of_powerDist_eq (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) {X Y : ChainCoeff}
    (h : powerDist m μ X = powerDist m μ Y) : X.one = Y.one := by
  obtain ⟨ξ, hξ, he⟩ := exists_powSymbol_eq_of_powerDist_scalarCoord hm hμ hμ (congrFun h _)
  exact mul_left_cancel₀ (powSymbol_ne_zero μ hξ) he

/-- The coefficient of `h` is read through `H ∗`, which exchanges `1` and `h`. -/
theorem hil_eq_of_powerDist_eq (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) {X Y : ChainCoeff}
    (h : powerDist m μ X = powerDist m μ Y) : X.hil = Y.hil := by
  have h₀ : -(m : ℝ) < (0 : ℂ).re := by simpa using hm
  have hμ' : -(m : ℝ) < (0 + μ).re := by simpa using hμ
  have e := isBasisConvolution_powerDist hm h₀ hμ hμ' ChainCoeff.b X
  rw [h] at e
  have := one_eq_of_powerDist_eq hm hμ'
    (e.unique (isBasisConvolution_powerDist hm h₀ hμ hμ' ChainCoeff.b Y))
  simpa [ChainCoeff.mul_def, ChainCoeff.b] using this

/-- **The kernels determine their coefficients**: `αa_μT* − βb_μU* = γa_μT* − δb_μU*` forces
`α = γ`, `β = δ`, `Re μ > −m`. -/
theorem eq_of_powKernel_eq (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) {α β γ δ : ℂ}
    (h : powKernel m μ α β = powKernel m μ γ δ) : α = γ ∧ β = δ := by
  rw [powKernel_eq_powerDist hm hμ, powKernel_eq_powerDist hm hμ] at h
  have h₁ := one_eq_of_powerDist_eq hm hμ h
  have h₂ := hil_eq_of_powerDist_eq hm hμ h
  simp only [ChainCoeff.add_def, ChainCoeff.smul_def, ChainCoeff.a, ChainCoeff.b] at h₁ h₂
  exact ⟨by simpa using h₁, by simpa using h₂⟩

theorem powKernel_neg (μ α β : ℂ) :
    (fun ℓ => -powKernel m μ α β ℓ) = powKernel m μ (-α) (-β) := by
  funext ℓ; ext φ
  simp only [powKernel, neg_apply, add_apply, smul_apply, sum_apply, smul_eq_mul, neg_add,
    ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)

/-! ## The printed forms of [BDeBDeS13] -/

theorem two_cpow_half_ne_two : (2 : ℂ) ^ ((1 : ℂ) / 2) ≠ 2 := fun h => by
  have e : ((2 : ℂ) ^ ((1 : ℂ) / 2)) ^ 2 = 2 := by
    rw [← Complex.cpow_nat_mul]; norm_num
  rw [h] at e; norm_num at e

/-- **[BDeBDeS13, Proposition 5.1], as printed: `∂^μH ∗ ∂^νH = ∂^{μ+ν}H`.** It fails at
`μ = ν = 0`: `H ∗ H = δ ≠ H` (`isBasisConvolution_hilbertPow`). -/
theorem not_isBasisConvolution_hilbertPow_printed (hm : 0 < m) :
    ¬ ∀ μ ν : ℂ, -(m : ℝ) < μ.re → -(m : ℝ) < ν.re → -(m : ℝ) < (μ + ν).re →
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zMinus μ) (zPlus μ))
        (powKernel m ν (zMinus ν) (zPlus ν))
        (powKernel m (μ + ν) (zMinus (μ + ν)) (zPlus (μ + ν))) := fun h => by
  have h₀ : -(m : ℝ) < (0 : ℂ).re := by simpa using hm
  have h₀' : -(m : ℝ) < ((0 : ℂ) + 0).re := by simpa using hm
  have e := (h 0 0 h₀ h₀ h₀').unique (isBasisConvolution_hilbertPow hm h₀ h₀ h₀')
  simpa using (eq_of_powKernel_eq hm h₀' e).1

/-- **[BDeBDeS13, §7], as printed: `a_{2k−1} = 2^{−2k}Γ((m − 2k)/2)/π^{(m+2k)/2} U*_{−m+2k}`.**
It fails at `k = 0`: `a_{−1} = δ` is the scalar `T*`-kernel (`chainDist_two_mul_sub_one_a`). -/
theorem chainDist_two_mul_sub_one_a_printed (hm : 0 < m) :
    ¬ ∀ k : ℤ, 2 * k < m → chainDist m (2 * k - 1) 0 ChainCoeff.a = fun ℓ =>
      ∑ j : Fin m, (ℓ (ι (standardBasisVector j.succ)) : ℂ) •
        ((((2 : ℂ) ^ (2 * k))⁻¹ * Complex.Gamma (((m : ℂ) - 2 * k) / 2) *
          ((π : ℂ) ^ (((m : ℂ) + 2 * k) / 2))⁻¹) •
            uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k)) := fun h => by
  have h₀ : -(m : ℝ) < (0 : ℂ).re := by simpa using hm
  have e := h 0 (by simpa using hm)
  rw [(chainDist_two_mul_sub_one_a hm 0 (by simpa using hm)).2,
    uKernel_eq_powKernel (μ := 0) (by push_cast; ring) (powConstB_ne_zero (by simp; positivity)),
    show -(2 * ((0 : ℤ) : ℂ)) = 0 by simp] at e
  simpa using (eq_of_powKernel_eq hm h₀ e).1

/-- **[BDeBDeS13, §6], as printed:
`K_β = (−Δ)^{−β}δ = 2^{−β}Γ((m − 2β)/2)/π^{(m+2β)/2}T*_{−m+2β}`.**
It fails at `β = −1/2`: the power of `2` is `2^{−2β}` (`(6.3)`). -/
theorem laplacePow_neg_printed (hm : 0 < m) :
    ¬ ∀ β : ℂ, (∀ n : ℕ, β ≠ ((m : ℂ) + 2 * n) / 2) →
      (fun ℓ : Module.Dual ℝ Cl => (ℓ 1 : ℂ) • (((2 : ℂ) ^ (-β) *
        Complex.Gamma (((m : ℂ) - 2 * β) / 2) * ((π : ℂ) ^ (((m : ℂ) + 2 * β) / 2))⁻¹) •
          tStar 𝔼 (-(m : ℂ) + 2 * β))) = powKernel m (2 * -β) 1 0 := fun h => by
  have hβ : ∀ n : ℕ, (-1 / 2 : ℂ) ≠ ((m : ℂ) + 2 * n) / 2 := fun n hn => by
    have := congrArg Complex.re hn
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e := h (-1 / 2) hβ
  have hA : powConstA 𝔼 1 ≠ 0 := powConstA_ne_zero (by simp; positivity)
  rw [tKernel_eq_powKernel (μ := 1) (by ring) hA, show (2 : ℂ) * -(-1 / 2) = 1 by ring] at e
  have := (eq_of_powKernel_eq hm (by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) e).1
  rw [div_eq_one_iff_eq hA, powConstA, finrank_euclideanSpace_fin,
    show ((m : ℂ) - 2 * (-1 / 2)) / 2 = ((m : ℂ) + 1) / 2 by ring,
    show ((m : ℂ) + 2 * (-1 / 2)) / 2 = ((m : ℂ) - 1) / 2 by ring,
    show -(-1 / 2 : ℂ) = 1 / 2 by ring, Complex.cpow_one] at this
  have := mul_right_cancel₀ (inv_ne_zero (pi_cpow_ne_zero _)) this
  exact two_cpow_half_ne_two (mul_right_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by
    simp; positivity)) this)

/-- **[BDeBDeS13, §7], as printed: `(−Δ)^βH = −2^βΓ((m + 2β + 1)/2)/π^{(m−2β+1)/2}U*_{−m−2β} =
(−Δ)^βδ ∗ H`.** It fails at `β = 1/2`: the power of `2` is `2^{2β}` (`(7.1)`). -/
theorem laplacePow_hilbert_printed (hm : 0 < m) :
    ¬ ∀ β : ℂ, -(m : ℝ) < (2 * β).re →
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * β) 1 0)
        (chainDist m (-1) 0 ChainCoeff.b) (fun ℓ => ∑ j : Fin m,
          (ℓ (ι (standardBasisVector j.succ)) : ℂ) • ((-((2 : ℂ) ^ β *
            Complex.Gamma (((m : ℂ) + 2 * β + 1) / 2) *
              ((π : ℂ) ^ (((m : ℂ) - 2 * β + 1) / 2))⁻¹)) •
                uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * β))) := fun h => by
  have h₁ : -(m : ℝ) < ((2 : ℂ) * (1 / 2)).re := by
    norm_num; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e := (h (1 / 2) h₁).unique (isBasisConvolution_laplacePow_hilbert hm h₁)
  have hB : powConstB 𝔼 (2 * (1 / 2)) ≠ 0 := powConstB_ne_zero (by simp; positivity)
  rw [uKernel_eq_powKernel rfl hB] at e
  have := (eq_of_powKernel_eq hm h₁ e).2
  rw [neg_neg, div_eq_one_iff_eq hB, powConstB, finrank_euclideanSpace_fin] at this
  have := mul_right_cancel₀ (inv_ne_zero (pi_cpow_ne_zero _)) this
  have := mul_right_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)) this
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, Complex.cpow_one] at this
  exact two_cpow_half_ne_two this

/-- **[BDeBDeS13, §7], as printed: `L_β = (−Δ)^{−β}H = −2^{−β}Γ((m − 2β + 1)/2)/π^{(m+2β+1)/2}
U*_{−m+2β}`**, the convolution `(−Δ)^{−β}δ ∗ H`. It fails at `β = −1/2`: the power of `2` is
`2^{−2β}`. -/
theorem laplaceHilbertPow_neg_printed (hm : 0 < m) :
    ¬ ∀ β : ℂ, -(m : ℝ) < (2 * -β).re →
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * -β) 1 0)
        (chainDist m (-1) 0 ChainCoeff.b) (fun ℓ => ∑ j : Fin m,
          (ℓ (ι (standardBasisVector j.succ)) : ℂ) • ((-((2 : ℂ) ^ (-β) *
            Complex.Gamma (((m : ℂ) - 2 * β + 1) / 2) *
              ((π : ℂ) ^ (((m : ℂ) + 2 * β + 1) / 2))⁻¹)) •
                uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * β))) := fun h => by
  have h₁ : -(m : ℝ) < ((2 : ℂ) * -(-1 / 2)).re := by
    norm_num; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e := (h (-1 / 2) h₁).unique (isBasisConvolution_laplacePow_hilbert hm h₁)
  have hB : powConstB 𝔼 (2 * -(-1 / 2)) ≠ 0 := powConstB_ne_zero (by simp; positivity)
  rw [uKernel_eq_powKernel (by ring) hB] at e
  have := (eq_of_powKernel_eq hm h₁ e).2
  rw [neg_neg, div_eq_one_iff_eq hB, powConstB, finrank_euclideanSpace_fin,
    show ((m : ℂ) - 2 * (-1 / 2) + 1) / 2 = (m + 2 * -(-1 / 2) + 1) / 2 by ring,
    show ((m : ℂ) + 2 * (-1 / 2) + 1) / 2 = (m - 2 * -(-1 / 2) + 1) / 2 by ring] at this
  have := mul_right_cancel₀ (inv_ne_zero (pi_cpow_ne_zero _)) this
  have := mul_right_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)) this
  rw [show (2 : ℂ) * -(-1 / 2) = 1 by norm_num, show -(-1 / 2 : ℂ) = 1 / 2 by ring,
    Complex.cpow_one] at this
  exact two_cpow_half_ne_two this

/-- **[BDeBDeS13, §7], as printed: `b_{2k} = −L_{k+1/2}` with
`L_{k+1/2} = −2^{−2k+1}Γ((m − 2k)/2)/π^{(m+2k+2)/2}U*_{−m+2k+1}`.** It fails at `k = −1`: the
power of `2` is `2^{−2k−1}` (`chainDist_two_mul_b`). -/
theorem chainDist_two_mul_b_printed (hm : 0 < m) :
    ¬ ∀ k : ℤ, 2 * k + 1 < m → chainDist m (2 * k) 0 ChainCoeff.b = fun ℓ =>
      ∑ j : Fin m, (ℓ (ι (standardBasisVector j.succ)) : ℂ) •
        (((2 : ℂ) ^ (-2 * k + 1) * Complex.Gamma (((m : ℂ) - 2 * k) / 2) *
          ((π : ℂ) ^ (((m : ℂ) + 2 * k + 2) / 2))⁻¹) •
            uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k + 1)) := fun h => by
  have h₁ : -(m : ℝ) < (1 : ℂ).re := by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e := h (-1) (by omega)
  have hB : powConstB 𝔼 1 ≠ 0 := powConstB_ne_zero (by simp; positivity)
  rw [(chainDist_two_mul_b hm (-1) (by omega)).2, powKernel_neg,
    show -(2 * ((-1 : ℤ) : ℂ) + 1) = 1 by push_cast; ring,
    uKernel_eq_powKernel (μ := 1) (by push_cast; ring) hB] at e
  have := (eq_of_powKernel_eq hm h₁ e).2
  rw [neg_div, neg_inj, eq_comm, div_eq_one_iff_eq hB, powConstB, finrank_euclideanSpace_fin,
    show ((m : ℂ) - 2 * ((-1 : ℤ) : ℂ)) / 2 = (m + 1 + 1) / 2 by push_cast; ring,
    show ((m : ℂ) + 2 * ((-1 : ℤ) : ℂ) + 2) / 2 = (m - 1 + 1) / 2 by push_cast; ring,
    Complex.cpow_one] at this
  have := mul_right_cancel₀ (inv_ne_zero (pi_cpow_ne_zero _)) this
  have := mul_right_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)) this
  norm_num at this

/-- **[BDeBDeS13, §8], as printed: `H = (−Δ)^{1/2}δ`.** It fails: `H` is a `U*`-kernel and
`(−Δ)^{1/2}δ` a `T*`-kernel; `H = (−Δ)^{1/2}δ ∗ E₁`
(`isBasisConvolution_laplaceHalf_diracPow_neg_one`). -/
theorem chainDist_neg_one_b_ne_laplaceHalf (hm : 0 < m) :
    chainDist m (-1) 0 ChainCoeff.b ≠ powKernel m 1 1 0 := fun h => by
  have h₀ : -(m : ℝ) < (0 : ℂ).re := by simpa using hm
  have h₁ : -(m : ℝ) < (1 : ℂ).re := by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [chainDist_neg_one_b_eq_powKernel hm, powKernel_eq_powerDist hm h₀,
    powKernel_eq_powerDist hm h₁] at h
  obtain ⟨ξ, hξ, he⟩ := exists_powSymbol_eq_of_powerDist_scalarCoord hm h₀ h₁ (congrFun h _)
  simp [ChainCoeff.a, ChainCoeff.b] at he
  exact powSymbol_ne_zero 1 hξ he.symm

end CliffordAnalysis
