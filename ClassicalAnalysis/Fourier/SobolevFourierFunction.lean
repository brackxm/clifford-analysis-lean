/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import ClassicalAnalysis.DistributionTheory.TemperedProduct

/-!
# The Sobolev spaces `W₂ˢ` through Fourier transforms that are functions

mathlib's `TemperedDistribution.MemSobolev s 2 T` asks that the Bessel potential of `T` be an `L²`
function. Here it is read on the Fourier side, in the form [BDKD05bb, §5.2, pp. 16–17] uses it:
`T ∈ W₂ˢ` iff `𝓕T` is a function `g` with `(1 + |ξ|²)^{s/2} g ∈ L²`, the weight being
`sobolevWeight s`.

* `sobolevWeight` — `(1 + |ξ|²)^{s/2}`, with `sobolevWeight_add`, `sobolevWeight_mono`,
  `norm_pow_mul_sobolevWeight_le` (`|ξ|ᵖ(1 + |ξ|²)^{t/2} ≤ (1 + |ξ|²)^{s/2}` for `t + p ≤ s`);
* `isFunctionDist_lp` — an `L²` function is the tempered distribution it defines;
* `memSobolev_two_iff` — **`T ∈ W₂ˢ` iff `𝓕T = g` with `(1 + |ξ|²)^{s/2} g ∈ L²`**;
* `exists_memSobolev_of_memLp` — every such `g` is the Fourier transform of an element of `W₂ˢ`;
* `memLp_sum_mul_of_norm_le_pow` — `(1 + |ξ|²)^{t/2} ∑ᵢ aᵢgᵢ ∈ L²` with
  `‖(1 + |ξ|²)^{t/2} ∑ᵢ aᵢgᵢ‖₂ ≤ C ∑ᵢ ‖(1 + |ξ|²)^{s/2}gᵢ‖₂` for symbols `|aᵢ(ξ)| ≤ C|ξ|ᵖ`,
  `t + p ≤ s`: a Fourier multiplier of order `p` maps `W₂ˢ` boundedly into `W₂ᵗ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter TemperedDistribution FourierTransform
open scoped SchwartzMap ENNReal

namespace ClassicalAnalysis

section Weight

variable {V : Type*} [NormedAddCommGroup V]

/-- **The Sobolev weight** `(1 + |ξ|²)^{s/2}`. -/
def sobolevWeight (s : ℝ) (ξ : V) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (s / 2)

theorem sobolevWeight_pos (s : ℝ) (ξ : V) : 0 < sobolevWeight s ξ :=
  Real.rpow_pos_of_pos (by positivity) _

theorem sobolevWeight_add (s t : ℝ) (ξ : V) :
    sobolevWeight (s + t) ξ = sobolevWeight s ξ * sobolevWeight t ξ := by
  rw [sobolevWeight, sobolevWeight, sobolevWeight, add_div, Real.rpow_add (by positivity)]

theorem sobolevWeight_zero (ξ : V) : sobolevWeight 0 ξ = 1 := by simp [sobolevWeight]

theorem sobolevWeight_mono {s t : ℝ} (h : s ≤ t) (ξ : V) : sobolevWeight s ξ ≤ sobolevWeight t ξ :=
  Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith)

theorem sobolevWeight_mul_neg (s : ℝ) (ξ : V) :
    (sobolevWeight s ξ : ℂ) * (sobolevWeight (-s) ξ : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← sobolevWeight_add, add_neg_cancel, sobolevWeight_zero,
    Complex.ofReal_one]

end Weight

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem hasTemperateGrowth_sobolevWeight (s : ℝ) :
    (fun ξ : V => (sobolevWeight s ξ : ℂ)).HasTemperateGrowth := by
  unfold sobolevWeight
  fun_prop

theorem continuous_sobolevWeight (s : ℝ) : Continuous fun ξ : V => (sobolevWeight s ξ : ℂ) :=
  (hasTemperateGrowth_sobolevWeight s).1.continuous

end Inner

section Weight

variable {V : Type*} [NormedAddCommGroup V]

/-- `|ξ|ᵖ ≤ (1 + |ξ|²)^{p/2}`. -/
theorem norm_pow_le_sobolevWeight (p : ℕ) (ξ : V) : ‖ξ‖ ^ p ≤ sobolevWeight p ξ := by
  have h1 : (‖ξ‖ ^ 2) ^ ((p : ℝ) / 2) = ‖ξ‖ ^ p := by
    rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [← h1, sobolevWeight]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)

/-- `|ξ|ᵖ(1 + |ξ|²)^{t/2} ≤ (1 + |ξ|²)^{s/2}` for `t + p ≤ s`. -/
theorem norm_pow_mul_sobolevWeight_le {p : ℕ} {s t : ℝ} (h : t + p ≤ s) (ξ : V) :
    ‖ξ‖ ^ p * sobolevWeight t ξ ≤ sobolevWeight s ξ := by
  calc ‖ξ‖ ^ p * sobolevWeight t ξ ≤ sobolevWeight p ξ * sobolevWeight t ξ :=
        mul_le_mul_of_nonneg_right (norm_pow_le_sobolevWeight p ξ) (sobolevWeight_pos t ξ).le
    _ = sobolevWeight (p + t) ξ := (sobolevWeight_add _ _ _).symm
    _ ≤ sobolevWeight s ξ := sobolevWeight_mono (by linarith) ξ

end Weight

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **An `L²` function is the tempered distribution it defines.** -/
theorem isFunctionDist_lp (f : Lp ℂ 2 (volume : Measure V)) :
    IsFunctionDist (f : 𝓢'(V, ℂ)) (f : V → ℂ) := fun φ => by
  refine ⟨(Lp.memLp f).integrable_mul (φ.memLp 2), ?_⟩
  rw [Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul, mul_comm]

/-- **`T ∈ W₂ˢ` iff `𝓕T` is a function `g` with `(1 + |ξ|²)^{s/2} g ∈ L²`.** -/
theorem memSobolev_two_iff {s : ℝ} {T : 𝓢'(V, ℂ)} :
    MemSobolev s 2 T ↔ ∃ g : V → ℂ, IsFunctionDist (𝓕 T) g ∧
      MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * g ξ) 2 := by
  rw [memSobolev_iff_exists_smulLeftCLM_fourier]
  change (∃ f' : Lp ℂ 2 (volume : Measure V),
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => (sobolevWeight s ξ : ℂ)) (𝓕 T) = f') ↔ _
  constructor
  · rintro ⟨f', hf'⟩
    have hT : 𝓕 T = TemperedDistribution.smulLeftCLM ℂ (fun ξ => (sobolevWeight (-s) ξ : ℂ))
        (f' : 𝓢'(V, ℂ)) := by
      rw [← hf', TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (hasTemperateGrowth_sobolevWeight s) (hasTemperateGrowth_sobolevWeight (-s))]
      have : ((fun ξ : V => (sobolevWeight s ξ : ℂ)) * fun ξ => (sobolevWeight (-s) ξ : ℂ)) =
          fun _ => (1 : ℂ) := funext fun ξ => sobolevWeight_mul_neg s ξ
      rw [this, TemperedDistribution.smulLeftCLM_const, one_smul]
    refine ⟨fun ξ => (sobolevWeight (-s) ξ : ℂ) * f' ξ, ?_, ?_⟩
    · rw [hT]
      exact (isFunctionDist_lp f').smulLeftCLM (hasTemperateGrowth_sobolevWeight (-s))
    · refine (Lp.memLp f').ae_eq (Eventually.of_forall fun ξ => ?_)
      simp only
      rw [← mul_assoc, sobolevWeight_mul_neg, one_mul]
  · rintro ⟨g, hg, hL⟩
    refine ⟨hL.toLp _, ?_⟩
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, hg.apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hL.coeFn_toLp] with ξ hξ
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_sobolevWeight s), smul_eq_mul,
      smul_eq_mul]
    ring

/-- **Every `g` with `(1 + |ξ|²)^{s/2} g ∈ L²` is the Fourier transform of an element of `W₂ˢ`.** -/
theorem exists_memSobolev_of_memLp {s : ℝ} {g : V → ℂ}
    (hg : MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * g ξ) 2) :
    ∃ T : 𝓢'(V, ℂ), IsFunctionDist (𝓕 T) g ∧ MemSobolev s 2 T := by
  set S := TemperedDistribution.smulLeftCLM ℂ (fun ξ => (sobolevWeight (-s) ξ : ℂ))
    ((hg.toLp _ : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ))
  have hS : IsFunctionDist S g := by
    refine ((isFunctionDist_lp _).smulLeftCLM (hasTemperateGrowth_sobolevWeight (-s))).congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with ξ hξ
    rw [hξ, ← mul_assoc, mul_comm (sobolevWeight (-s) ξ : ℂ), sobolevWeight_mul_neg, one_mul]
  have hFS : 𝓕 (𝓕⁻ S) = S := FourierTransform.fourier_fourierInv_eq S
  exact ⟨𝓕⁻ S, by rw [hFS]; exact hS, memSobolev_two_iff.2 ⟨g, by rw [hFS]; exact hS, hg⟩⟩

theorem aestronglyMeasurable_of_memLp_sobolevWeight {s : ℝ} {g : V → ℂ}
    (hg : MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * g ξ) 2) : AEStronglyMeasurable g := by
  refine ((continuous_sobolevWeight (-s)).aestronglyMeasurable.mul hg.aestronglyMeasurable).congr
    (Eventually.of_forall fun ξ => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, mul_comm (sobolevWeight (-s) ξ : ℂ), sobolevWeight_mul_neg, one_mul]

/-- `‖f‖ ≤ C ∑ᵢ ‖Gᵢ‖` with `Gᵢ ∈ L²` gives `f ∈ L²` and `‖f‖₂ ≤ C ∑ᵢ ‖Gᵢ‖₂`. -/
theorem memLp_eLpNorm_le_of_norm_le {ι : Type*} [Fintype ι] {f : V → ℂ} {G : ι → V → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hG : ∀ i, MemLp (G i) 2) (hf : AEStronglyMeasurable f)
    (h : ∀ ξ, ‖f ξ‖ ≤ C * ∑ i, ‖G i ξ‖) :
    MemLp f 2 ∧ eLpNorm f 2 ≤ ENNReal.ofReal C * ∑ i, eLpNorm (G i) 2 := by
  set H : V → ℝ := fun ξ => C * ∑ i, ‖G i ξ‖ with hHdef
  have hH : MemLp H 2 := (memLp_finsetSum Finset.univ fun i _ => (hG i).norm).const_mul C
  have hHn : ∀ ξ, ‖H ξ‖ = H ξ := fun ξ =>
    Real.norm_of_nonneg (mul_nonneg hC (Finset.sum_nonneg fun i _ => norm_nonneg _))
  have hfH : ∀ ξ, ‖f ξ‖ ≤ ‖H ξ‖ := fun ξ => by rw [hHn]; exact h ξ
  refine ⟨hH.of_le hf (Eventually.of_forall hfH), ?_⟩
  have hHs : H = C • (∑ i, fun ξ => ‖G i ξ‖) := by
    funext ξ
    simp only [hHdef, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have e1 : eLpNorm f 2 volume ≤ eLpNorm H 2 volume := eLpNorm_mono_real hf h
  have e2 : eLpNorm H 2 volume = ‖C‖ₑ * eLpNorm (∑ i, fun ξ => ‖G i ξ‖) 2 volume := by
    rw [hHs, eLpNorm_const_smul]
  have e3 : eLpNorm (∑ i, fun ξ => ‖G i ξ‖) 2 volume ≤
      ∑ i, eLpNorm (fun ξ => ‖G i ξ‖) 2 volume := eLpNorm_sum_le (by norm_num)
  have e4 : ∑ i, eLpNorm (fun ξ => ‖G i ξ‖) 2 volume = ∑ i, eLpNorm (G i) 2 volume :=
    Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hG i).aestronglyMeasurable
  rw [← Real.eNorm_of_nonneg hC, ← e4]
  exact e1.trans (e2.le.trans (mul_le_mul_right e3 _))

/-- **A Fourier multiplier of order `p` maps `W₂ˢ` boundedly into `W₂ᵗ`**, `t + p ≤ s`: for
symbols `|aᵢ(ξ)| ≤ C|ξ|ᵖ` and `(1 + |ξ|²)^{s/2} gᵢ ∈ L²`, `(1 + |ξ|²)^{t/2} ∑ᵢ aᵢgᵢ ∈ L²` with
`‖(1 + |ξ|²)^{t/2} ∑ᵢ aᵢgᵢ‖₂ ≤ C ∑ᵢ ‖(1 + |ξ|²)^{s/2}gᵢ‖₂`. -/
theorem memLp_sum_mul_of_norm_le_pow {ι : Type*} [Fintype ι] {a g : ι → V → ℂ} {p : ℕ}
    {C s t : ℝ} (hC : 0 ≤ C) (ha : ∀ i, AEStronglyMeasurable (a i))
    (hab : ∀ i ξ, ‖a i ξ‖ ≤ C * ‖ξ‖ ^ p) (hts : t + p ≤ s)
    (hg : ∀ i, MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * g i ξ) 2) :
    MemLp (fun ξ => (sobolevWeight t ξ : ℂ) * ∑ i, a i ξ * g i ξ) 2 ∧
      eLpNorm (fun ξ => (sobolevWeight t ξ : ℂ) * ∑ i, a i ξ * g i ξ) 2 ≤
        ENNReal.ofReal C * ∑ i, eLpNorm (fun ξ => (sobolevWeight s ξ : ℂ) * g i ξ) 2 := by
  refine memLp_eLpNorm_le_of_norm_le hC hg ?_ fun ξ => ?_
  · exact (continuous_sobolevWeight t).aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (ha i).mul (aestronglyMeasurable_of_memLp_sobolevWeight (hg i)))
  · have hw := sobolevWeight_pos t ξ
    calc ‖(sobolevWeight t ξ : ℂ) * ∑ i, a i ξ * g i ξ‖
        = sobolevWeight t ξ * ‖∑ i, a i ξ * g i ξ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
      _ ≤ sobolevWeight t ξ * ∑ i, ‖a i ξ * g i ξ‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ C * ∑ i, ‖(sobolevWeight s ξ : ℂ) * g i ξ‖ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos s ξ).le]
          calc sobolevWeight t ξ * (‖a i ξ‖ * ‖g i ξ‖)
              ≤ sobolevWeight t ξ * (C * ‖ξ‖ ^ p * ‖g i ξ‖) := by
                gcongr; exact hab i ξ
            _ = C * ((‖ξ‖ ^ p * sobolevWeight t ξ) * ‖g i ξ‖) := by ring
            _ ≤ C * (sobolevWeight s ξ * ‖g i ξ‖) := by
                gcongr; exact norm_pow_mul_sobolevWeight_le hts ξ

/-- A symbol `|a(ξ)| ≤ C|ξ|ᵖ` times `g`, `(1 + |ξ|²)^{s/2} g ∈ L²`, `p ≤ s`, is in `L²`, so
integrable against every Schwartz function. -/
theorem integrable_mul_mul_schwartz_of_norm_le_pow {a g : V → ℂ} {p : ℕ} {C s : ℝ} (hC : 0 ≤ C)
    (ha : AEStronglyMeasurable a) (hab : ∀ ξ, ‖a ξ‖ ≤ C * ‖ξ‖ ^ p) (hps : (p : ℝ) ≤ s)
    (hg : MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * g ξ) 2) (φ : 𝓢(V, ℂ)) :
    Integrable fun ξ => a ξ * g ξ * φ ξ := by
  have h := (memLp_sum_mul_of_norm_le_pow (ι := Unit) (g := fun _ => g) hC (fun _ => ha)
    (fun _ => hab) (t := 0) (by linarith) fun _ => hg).1
  have h' : MemLp (fun ξ => a ξ * g ξ) 2 := h.ae_eq (Eventually.of_forall fun ξ => by
    simp [sobolevWeight_zero])
  exact h'.integrable_mul (φ.memLp 2)

/-- A uniform bound from finitely many: `|aⱼ| ≤ Cⱼ|ξ|ᵖ` for each `j` gives one `C`. -/
theorem exists_uniform_norm_le_pow {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    {a : ι → V → ℂ} {p : ℕ}
    (h : ∀ j, ∃ C, 0 ≤ C ∧ ∀ ξ, ‖a j ξ‖ ≤ C * ‖ξ‖ ^ p) :
    ∃ C, 0 ≤ C ∧ ∀ j ξ, ‖a j ξ‖ ≤ C * ‖ξ‖ ^ p := by
  choose C hC0 hC using h
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, fun j ξ => (hC j ξ).trans ?_⟩
  have hξ : 0 ≤ ‖ξ‖ ^ p := pow_nonneg (norm_nonneg _) _
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ j)) hξ

end ClassicalAnalysis
