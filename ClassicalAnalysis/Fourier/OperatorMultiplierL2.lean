/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.Plancherel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operator-valued Fourier multipliers on `L²(V; F)`

For a finite-dimensional real inner product space `V` and a complete complex inner product space
`F`, with mathlib's `L²` Fourier transform (`MeasureTheory.Lp.fourierTransformₗᵢ`, Plancherel's
theorem):

* `ptwL2 L` — a continuous linear map `L : F → F` applied pointwise, `L.compLpL`;
  `fourier_ptwL2`, `fourierInv_ptwL2` — **the Fourier transform on `L²` commutes with it**, both
  sides agreeing on the Schwartz functions (`fourier_postcompCLM`), which are dense;
* `IsL2Symbol σ` — a symbol `σ : V → (F →L[ℂ] F)`, almost everywhere strongly measurable and
  bounded; `opSymbolMulL2 σ` — multiplication `G ↦ σ(ξ) G(ξ)` on `L²`, with norm at most `sup ‖σ‖`
  and adjoint the multiplication by `σ(ξ)*` (`inner_opSymbolMulL2`);
* `opFourierMultiplierL2 σ` — **the Fourier multiplier** `T_σ = 𝓕⁻ ∘ σ ∘ 𝓕`, with
  `T_σ T_τ = T_{στ}` (`opFourierMultiplierL2_comp`), `T_σ + T_τ = T_{σ+τ}`, `T_{cσ} = c T_σ`,
  `T_σ = 1` for `σ = 1` almost everywhere, `T_L = ptwL2 L` for a constant symbol
  (`opFourierMultiplierL2_const`), `‖T_σ f‖ ≤ C ‖f‖` for `‖σ‖ ≤ C`, `T_σ* = T_{σ*}`
  (`inner_opFourierMultiplierL2`), and `‖T_σ f‖ = ‖f‖` when `σ(ξ)` is an isometry for almost every
  `ξ`; `opFourierMultiplierRingHom` — a ring homomorphism from the bounded measurable symbols.

The scalar multipliers of `ClassicalAnalysis/Fourier/FourierMultiplierL2.lean` are these at
`F = ℂ` and the symbol `ξ ↦ σ(ξ) · 1`. `ClassicalAnalysis/Fourier/OperatorMultiplierSymmetry.lean`
shows that the multipliers on `ℝⁿ` commute with translations and, for symbols homogeneous of degree
`0`, with dilations.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ComplexInnerProductSpace ENNReal

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "L2" => Lp F 2 (volume : Measure V)

omit [InnerProductSpace ℂ F] in
/-- A finite sum in `L²` is the sum of the representatives, almost everywhere. -/
theorem coeFn_L2_finset_sum {ι : Type*} (s : Finset ι) (g : ι → L2) :
    ((∑ i ∈ s, g i : L2) : V → F) =ᵐ[volume] fun x => ∑ i ∈ s, (g i : V → F) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero F 2 (volume : Measure V)] with x hx
    rw [Finset.sum_empty, hx, Finset.sum_empty, Pi.zero_apply]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

/-! ## Pointwise operators -/

/-- A continuous linear map applied pointwise on `L²`. -/
abbrev ptwL2 (L : F →L[ℂ] F) : L2 →L[ℂ] L2 := L.compLpL 2 volume

theorem coeFn_ptwL2 (L : F →L[ℂ] F) (g : L2) :
    (ptwL2 L g : V → F) =ᵐ[volume] fun x => L (g x) :=
  L.coeFn_compLpL g

theorem ptwL2_comp (L M : F →L[ℂ] F) (g : L2) : ptwL2 L (ptwL2 M g) = ptwL2 (L * M) g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ptwL2 L (ptwL2 M g), coeFn_ptwL2 M g, coeFn_ptwL2 (L * M) g] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem ptwL2_one (g : L2) : ptwL2 (1 : F →L[ℂ] F) g = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ptwL2 1 g] with x h
  rw [h]
  rfl

theorem ptwL2_add (L M : F →L[ℂ] F) (g : L2) : ptwL2 (L + M) g = ptwL2 L g + ptwL2 M g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ptwL2 (L + M) g, coeFn_ptwL2 L g, coeFn_ptwL2 M g,
    Lp.coeFn_add (ptwL2 L g) (ptwL2 M g)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  rfl

theorem ptwL2_smul (c : ℂ) (L : F →L[ℂ] F) (g : L2) : ptwL2 (c • L) g = c • ptwL2 L g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ptwL2 (c • L) g, coeFn_ptwL2 L g, Lp.coeFn_smul c (ptwL2 L g)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  rfl

/-- **`ptwL2` is a ring homomorphism.** -/
def ptwL2RingHom : (F →L[ℂ] F) →+* (L2 →L[ℂ] L2) where
  toFun := ptwL2
  map_one' := ContinuousLinearMap.ext ptwL2_one
  map_mul' L M := ContinuousLinearMap.ext fun g => (ptwL2_comp L M g).symm
  map_zero' := ContinuousLinearMap.ext fun g => by
    refine Lp.ext ?_
    filter_upwards [coeFn_ptwL2 (0 : F →L[ℂ] F) g, Lp.coeFn_zero F 2 (volume : Measure V)]
      with x h1 h2
    simp only [zero_apply] at h1 ⊢
    rw [h1, h2]
    rfl
  map_add' L M := ContinuousLinearMap.ext fun g => ptwL2_add L M g

theorem ptwL2RingHom_apply (L : F →L[ℂ] F) : ptwL2RingHom (V := V) L = ptwL2 L := rfl

theorem ptwL2_toLp_schwartz (L : F →L[ℂ] F) (f : 𝓢(V, F)) :
    ptwL2 L (f.toLp 2) = (f.postcompCLM L).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ptwL2 L (f.toLp 2), f.coeFn_toLp 2, (f.postcompCLM L).coeFn_toLp 2]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp [postcompCLM_apply]

/-! ## Operator-valued symbols -/

/-- **A symbol on `L²`**: `σ : V → (F →L[ℂ] F)` almost everywhere strongly measurable and
bounded. -/
structure IsL2Symbol (σ : V → F →L[ℂ] F) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable σ volume
  bdd : ∃ C, ∀ ξ, ‖σ ξ‖ ≤ C

variable {σ τ : V → F →L[ℂ] F}

theorem IsL2Symbol.const (L : F →L[ℂ] F) : IsL2Symbol (fun _ : V => L) :=
  ⟨aestronglyMeasurable_const, ‖L‖, fun _ => le_rfl⟩

theorem IsL2Symbol.mul (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) : IsL2Symbol (fun ξ => σ ξ * τ ξ) := by
  obtain ⟨C, hC⟩ := hσ.bdd
  obtain ⟨D, hD⟩ := hτ.bdd
  refine ⟨hσ.aestronglyMeasurable.mul hτ.aestronglyMeasurable, C * D, fun ξ => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ξ)
  exact (norm_mul_le _ _).trans (mul_le_mul (hC ξ) (hD ξ) (norm_nonneg _) hC0)

theorem IsL2Symbol.add (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) : IsL2Symbol (fun ξ => σ ξ + τ ξ) := by
  obtain ⟨C, hC⟩ := hσ.bdd
  obtain ⟨D, hD⟩ := hτ.bdd
  exact ⟨hσ.aestronglyMeasurable.add hτ.aestronglyMeasurable, C + D, fun ξ => (norm_add_le _ _).trans (add_le_add (hC ξ) (hD ξ))⟩

theorem IsL2Symbol.neg (hσ : IsL2Symbol σ) : IsL2Symbol (fun ξ => -σ ξ) := by
  obtain ⟨C, hC⟩ := hσ.bdd
  exact ⟨hσ.aestronglyMeasurable.neg, C, fun ξ => by rw [norm_neg]; exact hC ξ⟩

theorem IsL2Symbol.sub (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) : IsL2Symbol (fun ξ => σ ξ - τ ξ) := by
  simpa only [sub_eq_add_neg] using hσ.add hτ.neg

theorem IsL2Symbol.sum {ι : Type*} (s : Finset ι) {σ : ι → V → F →L[ℂ] F} (h : ∀ i ∈ s, IsL2Symbol (σ i)) :
    IsL2Symbol (fun ξ => ∑ i ∈ s, σ i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsL2Symbol.const (0 : F →L[ℂ] F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A bounded measurable scalar function times a constant operator. -/
theorem IsL2Symbol.smul_const {s : V → ℂ} (hs : AEStronglyMeasurable s volume) {C : ℝ} (hC : ∀ ξ, ‖s ξ‖ ≤ C)
    (L : F →L[ℂ] F) : IsL2Symbol (fun ξ => s ξ • L) :=
  ⟨hs.smul aestronglyMeasurable_const, C * ‖L‖, fun ξ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)⟩

theorem IsL2Symbol.const_smul (c : ℂ) (hσ : IsL2Symbol σ) : IsL2Symbol (fun ξ => c • σ ξ) := by
  obtain ⟨C, hC⟩ := hσ.bdd
  exact ⟨hσ.aestronglyMeasurable.const_smul c, ‖c‖ * C, fun ξ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC ξ) (norm_nonneg _)⟩


theorem memLp_opSymbol_apply {σ : V → F →L[ℂ] F} (hσ : IsL2Symbol σ) (g : L2) :
    MemLp (fun ξ => σ ξ (g ξ)) 2 volume := by
  obtain ⟨C, hC⟩ := hσ.bdd
  exact (Lp.memLp g).of_le_mul (c := C) (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hσ.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable g)))
    (Eventually.of_forall fun ξ => (σ ξ).le_of_opNorm_le (hC ξ) _)

open scoped Classical in
/-- **Multiplication by an operator-valued symbol** on `L²` (`0` for any other `σ`). -/
def opSymbolMulL2 (σ : V → F →L[ℂ] F) : L2 →L[ℂ] L2 :=
  if h : IsL2Symbol σ then
    LinearMap.mkContinuous
      { toFun := fun g => (memLp_opSymbol_apply h g).toLp _
        map_add' := fun f g => by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_add f g] with ξ hξ
          rw [hξ, Pi.add_apply, Pi.add_apply, map_add]
        map_smul' := fun c g => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_smul c g] with ξ hξ
          rw [hξ, Pi.smul_apply, Pi.smul_apply, map_smul] }
      h.bdd.choose fun g => by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [(memLp_opSymbol_apply h g).coeFn_toLp] with ξ hξ
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hξ]
        exact (σ ξ).le_of_opNorm_le (h.bdd.choose_spec ξ) _
  else 0

theorem coeFn_opSymbolMulL2 (hσ : IsL2Symbol σ) (g : L2) :
    (opSymbolMulL2 σ g : V → F) =ᵐ[volume] fun ξ => σ ξ (g ξ) := by
  simp only [opSymbolMulL2, hσ, dite_true]
  exact (memLp_opSymbol_apply hσ g).coeFn_toLp

theorem opSymbolMulL2_comp (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) (g : L2) :
    opSymbolMulL2 σ (opSymbolMulL2 τ g) = opSymbolMulL2 (fun ξ => σ ξ * τ ξ) g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_opSymbolMulL2 hσ (opSymbolMulL2 τ g), coeFn_opSymbolMulL2 hτ g,
    coeFn_opSymbolMulL2 (hσ.mul hτ) g] with ξ h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem opSymbolMulL2_congr_ae (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) (h : σ =ᵐ[volume] τ)
    (g : L2) : opSymbolMulL2 σ g = opSymbolMulL2 τ g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_opSymbolMulL2 hσ g, coeFn_opSymbolMulL2 hτ g, h] with ξ h1 h2 h3
  rw [h1, h2, h3]

theorem opSymbolMulL2_const (L : F →L[ℂ] F) (g : L2) :
    opSymbolMulL2 (fun _ : V => L) g = ptwL2 L g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_opSymbolMulL2 (IsL2Symbol.const L) g, coeFn_ptwL2 L g] with ξ h1 h2
  rw [h1, h2]

theorem opSymbolMulL2_add (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) (g : L2) :
    opSymbolMulL2 (fun ξ => σ ξ + τ ξ) g = opSymbolMulL2 σ g + opSymbolMulL2 τ g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_opSymbolMulL2 (hσ.add hτ) g, coeFn_opSymbolMulL2 hσ g,
    coeFn_opSymbolMulL2 hτ g, Lp.coeFn_add (opSymbolMulL2 σ g) (opSymbolMulL2 τ g)]
    with ξ h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  rfl

theorem norm_opSymbolMulL2_eq (hσ : IsL2Symbol σ) (hiso : ∀ᵐ ξ, ∀ w, ‖σ ξ w‖ = ‖w‖) (g : L2) :
    ‖opSymbolMulL2 σ g‖ = ‖g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), L2_norm_sq_eq_integral (𝕜 := ℂ) (E := F),
    L2_norm_sq_eq_integral (𝕜 := ℂ) (E := F)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_opSymbolMulL2 hσ g, hiso] with ξ h1 h2
  rw [h1, h2]

theorem norm_opSymbolMulL2_le (hσ : IsL2Symbol σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (g : L2) :
    ‖opSymbolMulL2 σ g‖ ≤ C * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_opSymbolMulL2 hσ g] with ξ hξ
  rw [hξ]
  exact (σ ξ).le_of_opNorm_le (hC ξ) _

theorem opSymbolMulL2_smul (c : ℂ) (hσ : IsL2Symbol σ) (g : L2) :
    opSymbolMulL2 (fun ξ => c • σ ξ) g = c • opSymbolMulL2 σ g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_opSymbolMulL2 (hσ.const_smul c) g, coeFn_opSymbolMulL2 hσ g,
    Lp.coeFn_smul c (opSymbolMulL2 σ g)] with ξ h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  rfl

/-! ## Fourier multipliers -/

variable [CompleteSpace F]

theorem IsL2Symbol.adjoint (hσ : IsL2Symbol σ) :
    IsL2Symbol (fun ξ => ContinuousLinearMap.adjoint (σ ξ)) := by
  obtain ⟨C, hC⟩ := hσ.bdd
  exact ⟨(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := F) (F := F)).continuous
    |>.comp_aestronglyMeasurable hσ.aestronglyMeasurable, C, fun ξ => by
      rw [LinearIsometryEquiv.norm_map]
      exact hC ξ⟩

/-- **The adjoint of a symbol multiplication** is the multiplication by the pointwise adjoint. -/
theorem inner_opSymbolMulL2 (hσ : IsL2Symbol σ) (f g : L2) :
    ⟪opSymbolMulL2 σ f, g⟫ = ⟪f, opSymbolMulL2 (fun ξ => ContinuousLinearMap.adjoint (σ ξ)) g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_opSymbolMulL2 hσ f, coeFn_opSymbolMulL2 hσ.adjoint g] with ξ h1 h2
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_right]

/-- The Fourier transform commutes with a continuous linear map. -/
theorem fourier_postcompCLM (L : F →L[ℂ] F) (f : 𝓢(V, F)) (ξ : V) :
    𝓕 (f.postcompCLM L) ξ = L (𝓕 f ξ) := by
  rw [fourier_coe, fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).2 f.integrable)]
  congr 1
  funext v
  simp [postcompCLM_apply, Circle.smul_def]

/-- **The Fourier transform commutes with a pointwise operator** on `L²`. -/
theorem fourier_ptwL2 (L : F →L[ℂ] F) (g : L2) : 𝓕 (ptwL2 L g) = ptwL2 L (𝓕 g) := by
  have hc1 : Continuous fun g : L2 => 𝓕 (ptwL2 L g) :=
    (Lp.fourierTransformₗᵢ V F).continuous.comp (ptwL2 L).continuous
  have hc2 : Continuous fun g : L2 => ptwL2 L (𝓕 g) :=
    (ptwL2 L).continuous.comp (Lp.fourierTransformₗᵢ V F).continuous
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (E := V) (F := F) (p := 2)
    (μ := (volume : Measure V)) ENNReal.ofNat_ne_top).equalizer hc1 hc2 (funext fun f => ?_)) g
  simp only [Function.comp_apply, toLpCLM_apply]
  rw [ptwL2_toLp_schwartz, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
    ptwL2_toLp_schwartz]
  congr 1
  ext ξ
  rw [fourier_postcompCLM]
  simp [postcompCLM_apply]

theorem fourierInv_ptwL2 (L : F →L[ℂ] F) (g : L2) : 𝓕⁻ (ptwL2 L g) = ptwL2 L (𝓕⁻ g) := by
  have h := fourier_ptwL2 L (𝓕⁻ g)
  rw [fourier_fourierInv_eq] at h
  rw [← h, fourierInv_fourier_eq]


/-- **The Fourier multiplier** `T_σ = 𝓕⁻ ∘ σ ∘ 𝓕` on `L²(V; F)`. -/
def opFourierMultiplierL2 (σ : V → F →L[ℂ] F) : L2 →L[ℂ] L2 :=
  ((Lp.fourierTransformₗᵢ V F).symm : L2 →L[ℂ] L2) ∘L opSymbolMulL2 σ ∘L
    ((Lp.fourierTransformₗᵢ V F) : L2 →L[ℂ] L2)

theorem opFourierMultiplierL2_apply (g : L2) :
    opFourierMultiplierL2 σ g = 𝓕⁻ (opSymbolMulL2 σ (𝓕 g)) :=
  rfl

theorem fourier_opFourierMultiplierL2 (g : L2) :
    𝓕 (opFourierMultiplierL2 σ g) = opSymbolMulL2 σ (𝓕 g) := by
  rw [opFourierMultiplierL2_apply, fourier_fourierInv_eq]

theorem opFourierMultiplierL2_comp (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) (g : L2) :
    opFourierMultiplierL2 σ (opFourierMultiplierL2 τ g) =
      opFourierMultiplierL2 (fun ξ => σ ξ * τ ξ) g := by
  rw [opFourierMultiplierL2_apply, fourier_opFourierMultiplierL2, opSymbolMulL2_comp hσ hτ]
  rfl

theorem opFourierMultiplierL2_congr_ae (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ)
    (h : σ =ᵐ[volume] τ) (g : L2) : opFourierMultiplierL2 σ g = opFourierMultiplierL2 τ g := by
  rw [opFourierMultiplierL2_apply, opFourierMultiplierL2_apply, opSymbolMulL2_congr_ae hσ hτ h]

theorem opFourierMultiplierL2_const (L : F →L[ℂ] F) (g : L2) :
    opFourierMultiplierL2 (fun _ : V => L) g = ptwL2 L g := by
  rw [opFourierMultiplierL2_apply, opSymbolMulL2_const, fourierInv_ptwL2, fourierInv_fourier_eq]

theorem opFourierMultiplierL2_one_of_ae (hσ : IsL2Symbol σ) (h : σ =ᵐ[volume] fun _ => 1)
    (g : L2) : opFourierMultiplierL2 σ g = g := by
  rw [opFourierMultiplierL2_congr_ae hσ (IsL2Symbol.const 1) h, opFourierMultiplierL2_const,
    ptwL2_one]

theorem opFourierMultiplierL2_add (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) (g : L2) :
    opFourierMultiplierL2 (fun ξ => σ ξ + τ ξ) g =
      opFourierMultiplierL2 σ g + opFourierMultiplierL2 τ g := by
  rw [opFourierMultiplierL2_apply, opSymbolMulL2_add hσ hτ, fourierInv_add]
  rfl

theorem opFourierMultiplierL2_smul (c : ℂ) (hσ : IsL2Symbol σ) (g : L2) :
    opFourierMultiplierL2 (fun ξ => c • σ ξ) g = c • opFourierMultiplierL2 σ g := by
  rw [opFourierMultiplierL2_apply, opSymbolMulL2_smul c hσ]
  change (Lp.fourierTransformₗᵢ V F).symm (c • _) = _
  rw [map_smul]
  rfl

theorem opFourierMultiplierL2_sum {ι : Type*} (s : Finset ι) {σ : ι → V → F →L[ℂ] F}
    (h : ∀ i ∈ s, IsL2Symbol (σ i)) (g : L2) :
    opFourierMultiplierL2 (fun ξ => ∑ i ∈ s, σ i ξ) g = ∑ i ∈ s, opFourierMultiplierL2 (σ i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [opFourierMultiplierL2_const, ← ptwL2RingHom_apply, map_zero]
    rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [opFourierMultiplierL2_add (h a (Finset.mem_insert_self a s))
      (IsL2Symbol.sum s fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem norm_opFourierMultiplierL2_eq (hσ : IsL2Symbol σ) (hiso : ∀ᵐ ξ, ∀ w, ‖σ ξ w‖ = ‖w‖)
    (g : L2) : ‖opFourierMultiplierL2 σ g‖ = ‖g‖ := by
  rw [opFourierMultiplierL2_apply]
  change ‖(Lp.fourierTransformₗᵢ V F).symm _‖ = _
  rw [LinearIsometryEquiv.norm_map, norm_opSymbolMulL2_eq hσ hiso, Lp.norm_fourier_eq]

theorem norm_opFourierMultiplierL2_le (hσ : IsL2Symbol σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C)
    (g : L2) : ‖opFourierMultiplierL2 σ g‖ ≤ C * ‖g‖ := by
  rw [opFourierMultiplierL2_apply]
  change ‖(Lp.fourierTransformₗᵢ V F).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, ← Lp.norm_fourier_eq g]
  exact norm_opSymbolMulL2_le hσ hC (𝓕 g)

/-- **The adjoint of a Fourier multiplier**: `T_σ* = T_{σ*}`, `σ*(ξ) = σ(ξ)*`. -/
theorem inner_opFourierMultiplierL2 (hσ : IsL2Symbol σ) (f g : L2) :
    ⟪opFourierMultiplierL2 σ f, g⟫ =
      ⟪f, opFourierMultiplierL2 (fun ξ => ContinuousLinearMap.adjoint (σ ξ)) g⟫ := by
  simp only [opFourierMultiplierL2_apply]
  rw [← Lp.inner_fourier_eq, fourier_fourierInv_eq, inner_opSymbolMulL2 hσ,
    ← Lp.inner_fourier_eq (f := f), fourier_fourierInv_eq]

end ClassicalAnalysis

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

variable (V F) in
/-- The bounded measurable symbols, a subring of the functions `V → (F →L[ℂ] F)`. -/
def l2SymbolSubring : Subring (V → F →L[ℂ] F) where
  carrier := {σ | IsL2Symbol σ}
  mul_mem' h1 h2 := IsL2Symbol.mul h1 h2
  one_mem' := IsL2Symbol.const 1
  add_mem' h1 h2 := IsL2Symbol.add h1 h2
  zero_mem' := IsL2Symbol.const 0
  neg_mem' h := IsL2Symbol.neg h

/-- **The Fourier multipliers as a ring homomorphism** from the bounded measurable symbols. -/
def opFourierMultiplierRingHom :
    l2SymbolSubring V F →+* (Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)) where
  toFun σ := opFourierMultiplierL2 σ.1
  map_one' := ContinuousLinearMap.ext fun g =>
    (opFourierMultiplierL2_const (V := V) (1 : F →L[ℂ] F) g).trans (ptwL2_one g)
  map_mul' σ τ := ContinuousLinearMap.ext fun g =>
    (opFourierMultiplierL2_comp σ.2 τ.2 g).symm
  map_zero' := ContinuousLinearMap.ext fun g => by
    have h := opFourierMultiplierL2_const (V := V) (0 : F →L[ℂ] F) g
    rw [← ptwL2RingHom_apply, map_zero] at h
    exact h
  map_add' σ τ := ContinuousLinearMap.ext fun g => opFourierMultiplierL2_add σ.2 τ.2 g

theorem opFourierMultiplierRingHom_apply (σ : l2SymbolSubring V F) :
    opFourierMultiplierRingHom σ = opFourierMultiplierL2 (σ : V → F →L[ℂ] F) :=
  rfl

theorem opFourierMultiplierRingHom_congr_ae {σ τ : l2SymbolSubring V F}
    (h : (σ : V → F →L[ℂ] F) =ᵐ[volume] τ) :
    opFourierMultiplierRingHom σ = opFourierMultiplierRingHom τ :=
  ContinuousLinearMap.ext fun g => opFourierMultiplierL2_congr_ae σ.2 τ.2 h g

end ClassicalAnalysis
