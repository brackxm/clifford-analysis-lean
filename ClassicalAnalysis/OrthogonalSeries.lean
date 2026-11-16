/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Orthogonal series of bounded functions and power series on the unit circle

Tools for the boundary values on the Lie sphere of [BDSVA, §4] (`CliffordAnalysis.Spherical.
LieSphereMonogenic`), stated for any finite measure and any complex inner product space.

## Main results

* `hasSum_integral_norm_sq_of_orthogonal` — **Parseval's identity for a normally convergent
  orthogonal series**: if `|gᵢ| ≤ Bᵢ`, `∑ Bᵢ < ∞`, and `∫ ⟨gᵢ, gⱼ⟩ dμ = 0` for `i ≠ j`, then
  `∫ |∑ᵢ gᵢ|² dμ = ∑ᵢ ∫ |gᵢ|² dμ` (`integral_norm_sq_sum_of_orthogonal` for finite sums).
* `integral_Ioc_conj_exp_mul_exp` — `∫₀^{2π} conj(e^{ipθ}) e^{iqθ} dθ = 0` for `p ≠ q`.
* `powerSeriesFun`, `RadiusGeOne` — the function `u ↦ ∑ₛ aₛ uˢ` of a real power series of radius
  at least `1`; `hasSum_integral_norm_sq_powerSeriesFun` — Parseval on the circle of radius
  `ρ < 1`; `summable_sq_and_tsum_sq_le` — if `|∑ₛ aₛ uˢ| ≤ c` on the open unit disc then
  `∑ₛ aₛ² ≤ c²`.
* `exists_memLp_tendsto_eLpNorm_of_cauchy` — a family `F_r` that is Cauchy in `L²` as `r → 1⁻`,
  with an explicit modulus, converges in `L²` (completeness of `L²`);
  `eLpNorm_two_eq_sqrt_integral`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology MeasureTheory

namespace ClassicalAnalysis

/-! ### Parseval's identity for normally convergent orthogonal series -/

section Parseval

variable {X ι V : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Countable ι]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [IsFiniteMeasure μ] [Countable ι] [CompleteSpace V] in
/-- The pointwise inner product of two square-integrable functions is integrable. -/
theorem integrable_inner_of_memLp {h w : X → V} (hh : MemLp h 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun x => inner ℂ (h x) (w x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hh.toLp h) (hw.toLp w)).congr ?_
  filter_upwards [hh.coeFn_toLp, hw.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2]

omit [Countable ι] [CompleteSpace V] in
theorem integrable_inner_of_bound {f g : X → V} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {A B : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖g x‖ ≤ B) :
    Integrable (fun x => inner ℂ (f x) (g x)) μ :=
  integrable_inner_of_memLp (MemLp.of_bound hf A (ae_of_all _ hA))
    (MemLp.of_bound hg B (ae_of_all _ hB))

omit [Countable ι] [CompleteSpace V] in
/-- The finite case: `∫ ‖∑_{i ∈ s} gᵢ‖² = ∑_{i ∈ s} ∫ ‖gᵢ‖²` for pairwise orthogonal bounded
`gᵢ`. -/
theorem integral_norm_sq_sum_of_orthogonal {g : ι → X → V} (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    {B : ι → ℝ} (hgB : ∀ i x, ‖g i x‖ ≤ B i)
    (horth : ∀ i j, i ≠ j → ∫ x, inner ℂ (g i x) (g j x) ∂μ = 0) (s : Finset ι) :
    ∫ x, ‖∑ i ∈ s, g i x‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ x, ‖g i x‖ ^ 2 ∂μ := by
  classical
  have hint : ∀ i j, Integrable (fun x => inner ℂ (g i x) (g j x)) μ := fun i j =>
    integrable_inner_of_bound (hg i) (hg j) (hgB i) (hgB j)
  have h1 : ∀ x, ‖∑ i ∈ s, g i x‖ ^ 2 =
      RCLike.re (∑ i ∈ s, ∑ j ∈ s, inner ℂ (g i x) (g j x)) := fun x => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp_rw [inner_sum]
  have h2 : ∀ i, ∫ x, ‖g i x‖ ^ 2 ∂μ = RCLike.re (∫ x, inner ℂ (g i x) (g i x) ∂μ) := fun i => by
    rw [← integral_re (hint i i)]
    simp_rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp_rw [h1, h2]
  rw [integral_re (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ← map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, Finset.sum_eq_single_of_mem i hi]
  intro j _ hji
  exact horth i j (Ne.symm hji)

/-- **Parseval's identity for a normally convergent orthogonal series**: if `gᵢ` are bounded by a
summable `Bᵢ` and pairwise orthogonal in `L²(μ)`, `μ` finite, then
`∫ ‖∑ᵢ gᵢ‖² = ∑ᵢ ∫ ‖gᵢ‖²`. -/
theorem hasSum_integral_norm_sq_of_orthogonal {g : ι → X → V}
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) {B : ι → ℝ} (hB0 : ∀ i, 0 ≤ B i)
    (hB : Summable B) (hgB : ∀ i x, ‖g i x‖ ≤ B i)
    (horth : ∀ i j, i ≠ j → ∫ x, inner ℂ (g i x) (g j x) ∂μ = 0) :
    HasSum (fun i => ∫ x, ‖g i x‖ ^ 2 ∂μ) (∫ x, ‖∑' i, g i x‖ ^ 2 ∂μ) := by
  have hsum : ∀ x, HasSum (fun i => g i x) (∑' i, g i x) := fun x =>
    (Summable.of_norm_bounded hB (fun i => hgB i x)).hasSum
  unfold HasSum
  simp_rw [← integral_norm_sq_sum_of_orthogonal hg hgB horth]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (∑' i, B i) ^ 2)
    (Eventually.of_forall fun s =>
      (Finset.aestronglyMeasurable_fun_sum s fun i _ => hg i).norm.pow 2)
    (Eventually.of_forall fun s => ae_of_all _ fun x => ?_) (integrable_const _)
    (ae_of_all _ fun x => ((hsum x).norm.pow 2))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : ‖∑ i ∈ s, g i x‖ ≤ ∑' i, B i :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hgB i x).trans
      (hB.sum_le_tsum s fun i _ => hB0 i))
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end Parseval

/-! ### The trigonometric system on `(0, 2π]` -/

/-- `∫₀^{2π} conj(e^{ipθ}) e^{iqθ} dθ = 0` for distinct naturals `p, q`. -/
theorem integral_Ioc_conj_exp_mul_exp {p q : ℕ} (hpq : p ≠ q) :
    ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), starRingEnd ℂ (Complex.exp (((p : ℝ) * θ : ℝ) * I)) *
      Complex.exp (((q : ℝ) * θ : ℝ) * I) = 0 := by
  have hc : ((q : ℂ) - p) * I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hpq.symm)) I_ne_zero
  have e : ∀ θ : ℝ, starRingEnd ℂ (Complex.exp (((p : ℝ) * θ : ℝ) * I)) *
      Complex.exp (((q : ℝ) * θ : ℝ) * I) = Complex.exp (((q : ℂ) - p) * I * θ) := fun θ => by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [e]
  rw [← intervalIntegral.integral_of_le (by positivity), integral_exp_mul_complex hc]
  have h1 : Complex.exp (((q : ℂ) - p) * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I ((q : ℤ) - p)
    rw [← this]
    congr 1
    push_cast
    ring
  rw [h1]
  simp

/-! ### Power series on the unit disc -/

/-- The function `u ↦ ∑ₛ aₛ uˢ` of a real power series `a`. -/
def powerSeriesFun (a : ℕ → ℝ) (u : ℂ) : ℂ :=
  ∑' s, (a s : ℂ) * u ^ s

/-- A real power series has radius of convergence at least `1`. -/
def RadiusGeOne (a : ℕ → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable fun s => |a s| * ρ ^ s

theorem RadiusGeOne.summable_norm {a : ℕ → ℝ} (ha : RadiusGeOne a) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable fun s => ‖(a s : ℂ) * u ^ s‖ := by
  refine (ha ‖u‖ (norm_nonneg u) hu).congr fun s => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

theorem RadiusGeOne.hasSum {a : ℕ → ℝ} (ha : RadiusGeOne a) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun s => (a s : ℂ) * u ^ s) (powerSeriesFun a u) :=
  (ha.summable_norm hu).of_norm.hasSum

/-- **Parseval on circles**: for `0 ≤ ρ < 1`,
`∫₀^{2π} |∑ₛ aₛ (ρe^{iφ})ˢ|² dφ = 2π ∑ₛ aₛ² ρ^{2s}`. -/
theorem hasSum_integral_norm_sq_powerSeriesFun {a : ℕ → ℝ} (ha : RadiusGeOne a) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun s => 2 * Real.pi * (a s ^ 2 * ρ ^ (2 * s)))
      (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖powerSeriesFun a (ρ * Complex.exp ((φ : ℂ) * I))‖ ^ 2) := by
  set g : ℕ → ℝ → ℂ := fun s φ => ((a s * ρ ^ s : ℝ) : ℂ) * Complex.exp (((s : ℝ) * φ : ℝ) * I)
  have hgn : ∀ s φ, ‖g s φ‖ = |a s| * ρ ^ s := fun s φ => by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
      mul_one, abs_pow, abs_of_nonneg hρ0]
  have h := hasSum_integral_norm_sq_of_orthogonal (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
    (g := g) (fun s => (by fun_prop : Continuous (g s)).aestronglyMeasurable)
    (B := fun s => |a s| * ρ ^ s) (fun s => by positivity) (ha ρ hρ0 hρ1)
    (fun s φ => (hgn s φ).le) (fun s t hst => by
      have e : ∀ x : ℝ, inner ℂ (g s x) (g t x) = ((a s * ρ ^ s * (a t * ρ ^ t) : ℝ) : ℂ) *
          (starRingEnd ℂ (Complex.exp (((s : ℝ) * x : ℝ) * I)) *
            Complex.exp (((t : ℝ) * x : ℝ) * I)) := fun x => by
        rw [RCLike.inner_apply']
        simp only [g, map_mul, Complex.conj_ofReal]
        push_cast
        ring
      simp_rw [e]
      rw [integral_const_mul, integral_Ioc_conj_exp_mul_exp hst, mul_zero])
  convert h using 1
  · funext s
    simp_rw [hgn]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul,
      mul_pow, sq_abs, ← pow_mul]
    ring
  · refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
    congr 2
    refine (ha.hasSum (u := ρ * Complex.exp ((φ : ℂ) * I)) ?_).tsum_eq.symm.trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ1
    · congr 1
      funext s
      simp only [g, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf

/-- **The Parseval bound for bounded power series**: if `|∑ₛ aₛ uˢ| ≤ c` on the open unit disc,
then `∑ₛ aₛ² ≤ c²`; in particular `|aₛ| ≤ c`. -/
theorem summable_sq_and_tsum_sq_le {a : ℕ → ℝ} (ha : RadiusGeOne a) {c : ℝ}
    (hc : ∀ u : ℂ, ‖u‖ < 1 → ‖powerSeriesFun a u‖ ≤ c) :
    Summable (fun s => a s ^ 2) ∧ ∑' s, a s ^ 2 ≤ c ^ 2 := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 (by simp))
  have hρ : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∑' s, a s ^ 2 * ρ ^ (2 * s) ≤ c ^ 2 := fun ρ h0 h1 => by
    have h := hasSum_integral_norm_sq_powerSeriesFun ha h0 h1
    have hle : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖powerSeriesFun a (ρ * Complex.exp ((φ : ℂ) * I))‖ ^ 2 ≤ 2 * Real.pi * c ^ 2 := by
      calc _ ≤ ∫ _φ in Set.Ioc (0 : ℝ) (2 * Real.pi), c ^ 2 := by
            refine integral_mono_of_nonneg (ae_of_all _ fun φ => by positivity)
              (integrable_const _) (ae_of_all _ fun φ => ?_)
            refine pow_le_pow_left₀ (norm_nonneg _) (hc _ ?_) 2
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Complex.norm_exp_ofReal_mul_I,
              mul_one]
            exact h1
        _ = 2 * Real.pi * c ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero,
            smul_eq_mul]
    rw [← h.tsum_eq, tsum_mul_left] at hle
    exact le_of_mul_le_mul_left hle (by positivity)
  have hfin : ∀ N, ∑ s ∈ Finset.range N, a s ^ 2 ≤ c ^ 2 := fun N => by
    have ht : Tendsto (fun ρ : ℝ => ∑ s ∈ Finset.range N, a s ^ 2 * ρ ^ (2 * s)) (𝓝[<] 1)
        (𝓝 (∑ s ∈ Finset.range N, a s ^ 2 * 1 ^ (2 * s))) :=
      ((continuous_finsetSum _ fun s _ => by fun_prop).tendsto 1).mono_left nhdsWithin_le_nhds
    simp only [one_pow, mul_one] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ'
    refine le_trans ?_ (hρ ρ hρ'.1.le hρ'.2)
    have hsumρ : Summable fun s => a s ^ 2 * ρ ^ (2 * s) := by
      have := ((hasSum_integral_norm_sq_powerSeriesFun ha hρ'.1.le hρ'.2).summable).mul_left
        (2 * Real.pi)⁻¹
      refine this.congr fun s => ?_
      field_simp
    exact hsumρ.sum_le_tsum _ fun s _ =>
      mul_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hs : Summable (fun s => a s ^ 2) :=
    summable_of_sum_range_le (fun s => sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_range_le hfin⟩

/-! ### Limits in `L²` from a Cauchy estimate -/

/-- `L²` distance of two square-integrable functions, `‖f − g‖₂ = (∫ ‖f − g‖²)^{1/2}`. -/
theorem eLpNorm_two_eq_sqrt_integral {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {f : X → V} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (√(∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow, one_div]
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **A family `F_r`, `r → 1⁻`, that is Cauchy in `L²` converges in `L²`**: if
`∫ ‖F_r − F_{r'}‖² ≤ Φ(t)` for `t ≤ r, r' < 1` and `Φ(t) → 0` as `t → 1⁻`, there is a
square-integrable `G` with `‖F_r − G‖₂ → 0` (completeness of `L²`). -/
theorem exists_memLp_tendsto_eLpNorm_of_cauchy {X V : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup V] [CompleteSpace V] {F : ℝ → X → V}
    (hF : ∀ r ∈ Set.Ioo (0 : ℝ) 1, MemLp (F r) 2 μ) {Φ : ℝ → ℝ}
    (hΦ : Tendsto Φ (𝓝[<] 1) (𝓝 0))
    (hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ico t 1, ∀ r' ∈ Set.Ico t 1,
      ∫ x, ‖F r x - F r' x‖ ^ 2 ∂μ ≤ Φ t) :
    ∃ G : X → V, MemLp G 2 μ ∧
      Tendsto (fun r => eLpNorm (fun x => F r x - G x) 2 μ) (𝓝[<] 1) (𝓝 0) := by
  classical
  set u : ℝ → Lp V 2 μ := fun r => if h : MemLp (F r) 2 μ then h.toLp _ else 0
  have hu : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (u r : X → V) =ᵐ[μ] F r := fun r hr => by
    simp only [u, hF r hr, ↓reduceDIte]
    exact MemLp.coeFn_toLp _
  have hdist : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ r' ∈ Set.Ioo (0 : ℝ) 1,
      dist (u r) (u r') = √(∫ x, ‖F r x - F r' x‖ ^ 2 ∂μ) := fun r hr r' hr' => by
    have hae : (⇑(u r) - ⇑(u r')) =ᵐ[μ] fun x => F r x - F r' x := by
      filter_upwards [hu r hr, hu r' hr'] with x h1 h2
      simp [h1, h2]
    rw [Lp.dist_def, eLpNorm_congr_ae hae,
      eLpNorm_two_eq_sqrt_integral (f := fun x => F r x - F r' x) ((hF r hr).sub (hF r' hr')),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hevent : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  have hcauchy : Cauchy ((𝓝[<] (1 : ℝ)).map u) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨t, ht, hΦt⟩ := (hevent.and (hΦ.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < ε ^ 2)))).exists
    refine ⟨u '' Set.Ico t 1, Filter.mem_map.2 (Filter.mem_of_superset (Ico_mem_nhdsLT ht.2)
      fun r hr => ⟨r, hr, rfl⟩), ?_⟩
    rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
    have hr0 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.trans_le hr.1, hr.2⟩
    have hr0' : r' ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.trans_le hr'.1, hr'.2⟩
    rw [hdist r hr0 r' hr0']
    calc √(∫ x, ‖F r x - F r' x‖ ^ 2 ∂μ) ≤ √(Φ t) := Real.sqrt_le_sqrt (hle t ht r hr r' hr')
      _ < √(ε ^ 2) := Real.sqrt_lt_sqrt ((integral_nonneg fun _ => sq_nonneg _).trans
          (hle t ht r hr r' hr')) hΦt
      _ = ε := Real.sqrt_sq hε.le
  obtain ⟨G, hG⟩ := cauchy_map_iff_exists_tendsto.1 hcauchy
  refine ⟨G, Lp.memLp G, ?_⟩
  refine (tendsto_iff_edist_tendsto_0.1 hG).congr' ?_
  filter_upwards [hevent] with r hr
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hu r hr] with x h1
  simp [h1]

end ClassicalAnalysis
