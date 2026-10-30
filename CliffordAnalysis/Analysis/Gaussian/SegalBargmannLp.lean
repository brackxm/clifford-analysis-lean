/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.SegalBargmannIsometry
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The Segal–Bargmann transform on `L²`

[DDG23, §6.1, p. 17]: `U` is an isometry of `L²(ℝ, dx₀)` into the square-integrable functions
for `e^{−y²} dx₀ dy`. In mathlib's `Lp` spaces, with the weight `e^{−y²}` absorbed into the function:

* `segalBargmann_add`, `segalBargmann_smul`, `segalBargmann_congr_ae` — `U` is linear on `L²` and
  depends only on the class of `f` modulo null functions;
* `bargmannFunction`, `memLp_bargmannFunction` — `(x, y) ↦ U[f](x + iy) e^{−y²/2}` lies in
  `L²(ℝ²)`;
* `segalBargmannLp` — the linear map `L²(ℝ) → L²(ℝ², ℂ)` it defines, and
  `norm_sq_segalBargmannLp`, **Bargmann's isometry** `‖U f‖² = √π ‖f‖²`; so `π^{−1/4} U` is a
  linear isometry (`segalBargmannLp_isometry`), injective, with closed range
  (`isClosed_range_segalBargmannLp`, through `isClosed_range_of_norm_sq_map_eq`); such a map
  multiplies inner products by the same constant (`inner_map_map_of_norm_sq_map_eq`);
* `eq_segalBargmann_of_ofReal` — `U[f]` is the unique holomorphic extension of `e^{Δ/2} f`
  [DDG23, Definition 6.1]; `U[F₀]⁽ᵏ⁾ = U[F_k]` along a chain of weak derivatives in `L²`
  (`iteratedDeriv_segalBargmann_of_isWeakDeriv`), Lemma 6.6 on `ℂ`;
* `segalBargmann_eq_integral_fourier` — **the Fourier form** [DDG23, p. 18, from its [24]],
  `U[f](z) = ∫ e^{2πiξz − 2π²ξ²} 𝓕f(ξ) dξ` with `𝓕f` the `L²` Fourier transform, through
  `⟪k̄_z, f⟫ = ⟪𝓕k̄_z, 𝓕f⟫` and the Gaussian integral `conj 𝓕[k̄_z](ξ) = √(2π) e^{2πiξz − 2π²ξ²}`
  (`conj_fourier_conj_segalBargmannKernel`);
* `heatSemigroup_eq_fourierInv`, `memLp_heatSemigroup`, `fourier_heatSemigroup` — **the heat
  semigroup is the Fourier multiplier `e^{−2π²ξ²}`**: `e^{Δ/2} f = 𝓕⁻[e^{−2π²ξ²} 𝓕f]` pointwise,
  so `e^{Δ/2} f ∈ L²` and `𝓕[e^{Δ/2} f] = e^{−2π²ξ²} 𝓕f`; `e^{Δ/2}` is a contraction on `L²`
  (`integral_sq_heatSemigroup_le`); at every time `t > 0`, `u(t, ·) = 𝓕⁻[e^{−2π²tξ²} 𝓕φ]`
  (`heatSolution_eq_integral_fourier`, `fourier_heatSolution`), a contraction
  (`integral_sq_heatSolution_le`), with **the initial condition in `L²`**, `∫ (u(t, ·) − φ)² → 0`
  (`tendsto_integral_sq_heatSolution_sub`); on the classes, `heatFlowLp` is a linear contraction of
  `L²(ℝ)` with the semigroup law (`norm_heatFlowLp_le`, `heatFlowLp_comp`);
* `segalBargmannC`, `integrable_and_integral_norm_sq_segalBargmannC`, `segalBargmannLpC`,
  `norm_sq_segalBargmannLpC` — **`U` on `L²(ℝ, ℂ)`**, as the source states it:
  `U[f] = U[Re f] + i U[Im f]`, the cross term `∫∫ Im(conj U[g] U[h]) e^{−y²}` vanishing as odd in `y`
  (`integral_im_conj_mul_segalBargmann`), so `∫∫ |U[f]|² e^{−y²} = √π ∫ |f|²`, and `π^{−1/4} U` is a
  `ℂ`-linear isometry with closed range (`segalBargmannLpC_isometry`, `isClosed_range_segalBargmannLpC`);
* `exists_segalBargmannC_eq_iff` — **the image of `L²(ℝ, ℂ)` is the Bargmann space**
  `HL²(ℂ, e^{−y²})` [DDG23, §6.1, p. 17]: an entire `F` with `∫∫ |F(x + iy)|² e^{−y²} < ∞` is `U[f]`
  (`exists_memLp_segalBargmannC_eq`). The mean value property over the plane against a radial weight
  (`integral_mul_radial_eq`, through polar coordinates, `integral_eq_integral_Ioi_integral_Ioo`) gives
  the reproducing formula at real points, `F(s) = (2π)^{−1} ∫ e^{−(z̄ − s)²/4} F(z) e^{−(Im z)²} dz`
  (`eq_integral_bargmannKernel`), the kernels being `√2 U[e^{−(t − s)²/2}]` (`segalBargmann_gaussian`);
  so the part of `F` orthogonal to the closed image vanishes on `ℝ`, hence everywhere; the real
  `L²(ℝ)` goes onto the intrinsic part, `F(z̄) = conj F(z)` (`exists_real_segalBargmann_eq_iff`), and
  `Ã(ℝ) = e^{Δ/2}(L²)` of (6.3) is the space of restrictions to `ℝ` of that part
  (`exists_heatSemigroup_eq_iff`);
* `inner_segalBargmannLpC`, `eq_integral_bargmannKernel_complex` — `⟨U f, U g⟩ = √π ⟨f, g⟩`, and **the
  reproducing formula** at every `w ∈ ℂ`, `F(w) = (2π)^{−1} ∫ e^{−(z̄ − w)²/4} F(z) e^{−(Im z)²} dz` on
  the Bargmann space, the kernel `√2 U[e^{−(t − w̄)²/2}]` (`segalBargmannC_segalBargmannKernel`);
* `bargmannMonomial`, `integral_conj_bargmannMonomial_mul_of_ne`,
  `eq_zero_of_integral_conj_bargmannMonomial_mul` — **the Bargmann functions `z^k e^{−z²/4}` are a
  complete orthogonal system of the Bargmann space**: orthogonal by the mean value property of
  `z^{k−j}` against `|z|^{2j} e^{−|z|²/2}`, complete because the reproducing kernel
  `e^{−(z̄ − s)²/4} = e^{−s²/4} ∑_k (s/2)^k/k! conj(z^k e^{−z²/4})` integrates term by term; their
  norms `∫ |z^k e^{−z²/4}|² e^{−y²} = 2π 2^k k!` (`integral_norm_sq_bargmannMonomial`);
* `bargmannSpace`, `range_segalBargmannLpC`, `segalBargmannLIE` — the Bargmann space as a closed
  subspace of `L²(ℝ²)`, the classes of `F(x + iy) e^{−y²/2}` with `F` entire, is the range of `U`, and
  **`π^{−1/4} U : L²(ℝ, ℂ) ≃ₗᵢ HL²(ℂ, e^{−y²})`**, the source's unitary isomorphism;
* `norm_sq_le_of_bargmann` — **the pointwise bound** `|F(w)|² ≤ (2π)^{−1} e^{(Im w)²} ∫∫ |F|² e^{−y²}`.

Clifford-free; an upstream candidate. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate MeasureTheory Real FourierTransform

namespace CliffordAnalysis

variable {f g : ℝ → ℝ}

/-! ## Linearity -/

theorem segalBargmann_add (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (z : ℂ) :
    segalBargmann (f + g) z = segalBargmann f z + segalBargmann g z := by
  simp only [segalBargmann, Pi.add_apply, Complex.ofReal_add, mul_add]
  rw [integral_add (integrable_segalBargmannKernel_mul hf z) (integrable_segalBargmannKernel_mul hg z),
    mul_add]

theorem segalBargmann_smul (c : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    segalBargmann (c • f) z = c * segalBargmann f z := by
  simp only [segalBargmann, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (fun y : ℝ => segalBargmannKernel z y * ((c : ℂ) * (f y : ℂ))) =
      fun y => (c : ℂ) * (segalBargmannKernel z y * f y) by funext y; ring, integral_const_mul]
  ring

theorem segalBargmann_congr_ae (h : f =ᵐ[volume] g) (z : ℂ) :
    segalBargmann f z = segalBargmann g z := by
  simp only [segalBargmann]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-! ## The weighted function in `L²(ℝ²)` -/

/-- `(x, y) ↦ U[f](x + iy) e^{−y²/2}`. -/
def bargmannFunction (f : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  segalBargmann f ((p.1 : ℂ) + p.2 * I) * (rexp (-(p.2 ^ 2) / 2) : ℂ)

theorem norm_sq_bargmannFunction (f : ℝ → ℝ) (p : ℝ × ℝ) :
    ‖bargmannFunction f p‖ ^ 2 = ‖segalBargmann f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) := by
  rw [bargmannFunction, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul]
  congr 2
  ring

theorem continuous_bargmannFunction (hf : MemLp f 2 volume) : Continuous (bargmannFunction f) :=
  ((differentiable_segalBargmann hf).continuous.comp (by fun_prop)).mul (by fun_prop)

theorem memLp_bargmannFunction (hf : MemLp f 2 volume) :
    MemLp (bargmannFunction f) 2 (volume : Measure (ℝ × ℝ)) := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_bargmannFunction hf).aestronglyMeasurable]
  simp only [norm_sq_bargmannFunction]
  rw [Measure.volume_eq_prod]
  exact integrable_norm_sq_segalBargmann hf

theorem integral_norm_sq_bargmannFunction (hf : MemLp f 2 volume) :
    ∫ p : ℝ × ℝ, ‖bargmannFunction f p‖ ^ 2 = √π * ∫ t, f t ^ 2 := by
  simp only [norm_sq_bargmannFunction]
  rw [Measure.volume_eq_prod]
  exact integral_prod_norm_sq_segalBargmann hf

/-! ## The map `L²(ℝ) → L²(ℝ²)` -/

/-- **The Segal–Bargmann transform on `L²`**: `f ↦ U[f](x + iy) e^{−y²/2}`. -/
def segalBargmannLp : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun F := (memLp_bargmannFunction (Lp.memLp F)).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun p => ?_)
    simp only [bargmannFunction, Pi.add_apply]
    rw [segalBargmann_congr_ae (Lp.coeFn_add F G), segalBargmann_add (Lp.memLp F) (Lp.memLp G),
      add_mul]
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun p => ?_)
    simp only [bargmannFunction, Pi.smul_apply]
    rw [segalBargmann_congr_ae (Lp.coeFn_smul c F), segalBargmann_smul, Complex.real_smul,
      mul_assoc]

theorem coeFn_segalBargmannLp (F : Lp ℝ 2 (volume : Measure ℝ)) :
    (segalBargmannLp F : ℝ × ℝ → ℂ) =ᵐ[volume] bargmannFunction F :=
  MemLp.coeFn_toLp (memLp_bargmannFunction (Lp.memLp F))

/-- **Bargmann's isometry on `L²`**, `‖U f‖² = √π ‖f‖²`. -/
theorem norm_sq_segalBargmannLp (F : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖segalBargmannLp F‖ ^ 2 = √π * ‖F‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral (𝕜 := ℂ), L2_norm_sq_eq_integral (𝕜 := ℝ)]
  have hae : (fun p => ‖(segalBargmannLp F : ℝ × ℝ → ℂ) p‖ ^ 2) =ᵐ[volume]
      fun p => ‖bargmannFunction F p‖ ^ 2 := by
    filter_upwards [coeFn_segalBargmannLp F] with p hp
    rw [hp]
  rw [integral_congr_ae hae]
  rw [integral_norm_sq_bargmannFunction (Lp.memLp F)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `π^{−1/4} U` is a linear isometry `L²(ℝ) → L²(ℝ², ℂ)`. -/
theorem segalBargmannLp_isometry :
    Isometry ((π ^ (-(1 / 4 : ℝ)) : ℝ) • segalBargmannLp) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun F => ?_
  have hpi : 0 < π := Real.pi_pos
  rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := norm_sq_segalBargmannLp F
  have hs : ‖segalBargmannLp F‖ = π ^ (1 / 4 : ℝ) * ‖F‖ := by
    have h4 : √π = (π ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le, Real.sqrt_eq_rpow]; norm_num
    rw [h4, ← mul_pow] at h
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
  rw [hs, ← mul_assoc, ← Real.rpow_add hpi]
  norm_num

/-- `U` is injective on `L²`. -/
theorem segalBargmannLp_injective : Function.Injective segalBargmannLp := by
  refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
  have h := norm_sq_segalBargmannLp F
  rw [hF, norm_zero] at h
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have : ‖F‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖F‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- A linear map multiplying norms by `√k`, `k > 0`, on a complete space has closed range. -/
theorem isClosed_range_of_norm_sq_map_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F) {k : ℝ} (hk : 0 < k)
    (h : ∀ x, ‖T x‖ ^ 2 = k * ‖x‖ ^ 2) : IsClosed (Set.range T) := by
  set c : ℝ := (√k)⁻¹
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have hc : c ≠ 0 := inv_ne_zero hs.ne'
  have hiso : Isometry (c • T) := by
    refine AddMonoidHomClass.isometry_of_norm _ fun x => ?_
    have hx : ‖T x‖ = √k * ‖x‖ := by
      have h2 := h x
      rw [← Real.sq_sqrt hk.le, ← mul_pow] at h2
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), hx, ← mul_assoc,
      inv_mul_cancel₀ hs.ne', one_mul]
  have hr : Set.range T = Set.range (c • T) := by
    ext G
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c⁻¹ • x, by rw [LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, by rw [LinearMap.smul_apply, map_smul]⟩
  rw [hr]
  exact hiso.isUniformInducing.isComplete_range.isClosed

/-- A linear map of real inner product spaces multiplying squared norms by `k` multiplies inner
products by `k`. -/
theorem inner_map_map_of_norm_sq_map_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →ₗ[ℝ] F) {k : ℝ}
    (h : ∀ x, ‖T x‖ ^ 2 = k * ‖x‖ ^ 2) (x y : E) :
    inner ℝ (T x) (T y) = k * inner ℝ x y := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add]
  simp only [← sq, h]
  ring

/-- **The image of `U` is closed** in `L²(ℝ², ℂ)`. -/
theorem isClosed_range_segalBargmannLp : IsClosed (Set.range segalBargmannLp) :=
  isClosed_range_of_norm_sq_map_eq _ (Real.sqrt_pos.2 Real.pi_pos) norm_sq_segalBargmannLp

/-! ## The Fourier form -/

theorem segalBargmannKernel_eq_quadratic (z : ℂ) (y : ℝ) :
    segalBargmannKernel z y = cexp ((-1 / 2 : ℂ) * y ^ 2 + z * y + (-(z ^ 2) / 2)) := by
  rw [segalBargmannKernel]; congr 1; ring

theorem integrable_segalBargmannKernel (z : ℂ) : Integrable (segalBargmannKernel z) := by
  rw [show segalBargmannKernel z = fun y : ℝ => cexp ((-1 / 2 : ℂ) * y ^ 2 + z * y + (-(z ^ 2) / 2))
    from funext (segalBargmannKernel_eq_quadratic z)]
  exact integrable_cexp_quadratic' (by norm_num) _ _

theorem memLp_segalBargmannKernel (z : ℂ) : MemLp (segalBargmannKernel z) 2 volume := by
  have hm : AEStronglyMeasurable (segalBargmannKernel z) volume :=
    (by unfold segalBargmannKernel; fun_prop : Continuous (segalBargmannKernel z)).aestronglyMeasurable
  refine ((memLp_two_exp_neg_mul_sq_sub (c := 1 / 2) (by norm_num) z.re).const_mul
    (rexp (z.im ^ 2 / 2))).of_le hm (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_segalBargmannKernel, Real.norm_of_nonneg (by positivity), ← Real.exp_add]
  apply le_of_eq; congr 1; ring

/-- `conj 𝓕[conj k_z](ξ) = √(2π) e^{2πiξz − 2π²ξ²}`, the Gaussian integral with complex centre. -/
theorem conj_fourier_conj_segalBargmannKernel (z : ℂ) (ξ : ℝ) :
    conj (𝓕 (fun y => conj (segalBargmannKernel z y)) ξ) =
      (√(2 * π) : ℂ) * cexp (2 * π * I * ξ * z - 2 * π ^ 2 * ξ ^ 2) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  have h : ∀ v : ℝ, conj (cexp (↑(-2 * π * v * ξ) * I) • conj (segalBargmannKernel z v)) =
      cexp ((-1 / 2 : ℂ) * v ^ 2 + (z + 2 * π * I * ξ) * v + (-(z ^ 2) / 2)) := fun v => by
    rw [smul_eq_mul, map_mul, Complex.conj_conj, ← Complex.exp_conj, segalBargmannKernel,
      ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [h]
  rw [integral_cexp_quadratic (by norm_num)]
  congr 1
  · rw [show (π : ℂ) / -(-1 / 2) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  · congr 1
    ring_nf
    rw [Complex.I_sq]
    ring

/-- **The Fourier form of the Segal–Bargmann transform** [DDG23, p. 18, from its [24]]: for real
`f ∈ L²(ℝ)`, `U[f](z) = ∫ e^{2πiξz − 2π²ξ²} 𝓕f(ξ) dξ`, `𝓕f` the `L²` Fourier transform of `f`; with
`p = 2πξ` and `f̃(p) = (2π)^{−1/2} 𝓕f(p/2π)`, the source's `(2π)^{−1/2} ∫ e^{−p²/2} e^{ipz} f̃(p) dp`. -/
theorem segalBargmann_eq_integral_fourier (hf : MemLp f 2 volume) (z : ℂ) :
    segalBargmann f z = ∫ ξ : ℝ, cexp (2 * π * I * ξ * z - 2 * π ^ 2 * ξ ^ 2) *
      ((𝓕 (hf.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := (hf.ofReal (K := ℂ)).toLp
  have hk : (fun y => conj (segalBargmannKernel z y)) = segalBargmannKernel (conj z) :=
    funext fun y => (segalBargmannKernel_conj z y).symm
  have hK1 : Integrable (fun y => conj (segalBargmannKernel z y)) := by
    rw [hk]; exact integrable_segalBargmannKernel _
  have hK2 : MemLp (fun y => conj (segalBargmannKernel z y)) 2 volume := by
    rw [hk]; exact memLp_segalBargmannKernel _
  set K : Lp ℂ 2 (volume : Measure ℝ) := hK2.toLp
  -- `U[f](z) = (2π)^{−1/2} ⟪K, F⟫`
  have h1 : (∫ y, segalBargmannKernel z y * f y) = inner ℂ K F := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hK2.coeFn_toLp, (hf.ofReal (K := ℂ)).coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    rfl
  -- `⟪K, F⟫ = ⟪𝓕K, 𝓕F⟫`
  have h2 : inner ℂ K F = ∫ ξ, conj ((𝓕 K : Lp ℂ 2 (volume : Measure ℝ)) ξ) *
      (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
    rw [← Lp.inner_fourier_eq, L2.inner_def]
    simp only [RCLike.inner_apply, mul_comm]
  have h3 : (fun ξ => conj ((𝓕 K : Lp ℂ 2 (volume : Measure ℝ)) ξ) *
      (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) ξ) =ᵐ[volume] fun ξ =>
      (√(2 * π) : ℂ) * (cexp (2 * π * I * ξ * z - 2 * π ^ 2 * ξ ^ 2) *
        (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) ξ) := by
    filter_upwards [coeFn_fourier_toLp_ae_eq hK1 hK2] with ξ hξ
    rw [hξ, conj_fourier_conj_segalBargmannKernel, mul_assoc]
  rw [segalBargmann, h1, h2, integral_congr_ae h3, integral_const_mul, ← mul_assoc]
  have hc : (segalBargmannConst : ℂ) * (√(2 * π) : ℂ) = 1 := by
    rw [segalBargmannConst, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
      Complex.ofReal_one]
  rw [hc, one_mul]

/-! ## The heat semigroup as a Fourier multiplier -/

/-- The Fourier multiplier `e^{−2π²ξ²} 𝓕f(ξ)` of the heat semigroup. -/
def heatMultiplier (hf : MemLp f 2 volume) (ξ : ℝ) : ℂ :=
  cexp (-(2 * π ^ 2 * ξ ^ 2)) * ((𝓕 (hf.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ

theorem memLp_gaussian_two (c : ℝ) (hc : 0 < c) :
    MemLp (fun ξ : ℝ => cexp (-(c * ξ ^ 2))) 2 volume := by
  refine (memLp_two_exp_neg_mul_sq_sub (c := c) hc 0).congr_norm
    ((by fun_prop : Continuous fun ξ : ℝ => cexp (-(c * ξ ^ 2))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 1
  norm_cast
  ring

theorem norm_heatMultiplier_le (hf : MemLp f 2 volume) (ξ : ℝ) :
    ‖heatMultiplier hf ξ‖ ≤ ‖((𝓕 (hf.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ := by
  rw [heatMultiplier, norm_mul, Complex.norm_exp]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have : (-(2 * (π : ℂ) ^ 2 * (ξ : ℂ) ^ 2)).re = -(2 * π ^ 2 * ξ ^ 2) := by
    norm_cast
  rw [this]
  have := sq_nonneg ξ
  have := sq_nonneg π
  nlinarith

theorem integrable_heatMultiplier (hf : MemLp f 2 volume) : Integrable (heatMultiplier hf) := by
  have h1 := memLp_gaussian_two (2 * π ^ 2) (by positivity)
  have h2 := Lp.memLp (𝓕 (hf.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ))
  refine (h1.integrable_mul h2).congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [heatMultiplier, Pi.mul_apply]
  push_cast
  ring_nf

theorem memLp_heatMultiplier (hf : MemLp f 2 volume) : MemLp (heatMultiplier hf) 2 volume :=
  (Lp.memLp _).of_le (integrable_heatMultiplier hf).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_heatMultiplier_le hf))

/-- `e^{Δ/2} f = 𝓕⁻[e^{−2π²ξ²} 𝓕f]` pointwise. -/
theorem heatSemigroup_eq_fourierInv (hf : MemLp f 2 volume) :
    (fun x => (heatSemigroup f x : ℂ)) = 𝓕⁻ (heatMultiplier hf) := by
  funext x
  rw [← segalBargmann_ofReal, segalBargmann_eq_integral_fourier hf, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [heatMultiplier, smul_eq_mul, RCLike.inner_apply, conj_trivial, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **`e^{Δ/2} f ∈ L²`** for `f ∈ L²`. -/
theorem memLp_heatSemigroup (hf : MemLp f 2 volume) : MemLp (heatSemigroup f) 2 volume := by
  have h := ((Lp.memLp (𝓕⁻ (memLp_heatMultiplier hf).toLp : Lp ℂ 2 (volume : Measure ℝ))).ae_eq
    (coeFn_fourierInv_toLp_ae_eq (integrable_heatMultiplier hf) (memLp_heatMultiplier hf)))
  rw [← heatSemigroup_eq_fourierInv hf] at h
  refine h.congr_norm ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Complex.continuous_re.comp_aestronglyMeasurable h.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun x => by simp)
  · simp

/-- **The heat semigroup is the Fourier multiplier `e^{−2π²ξ²}`**: `𝓕[e^{Δ/2} f] = e^{−2π²ξ²} 𝓕f` in
`L²`. -/
theorem fourier_heatSemigroup (hf : MemLp f 2 volume) :
    ((𝓕 ((memLp_heatSemigroup hf).ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
      =ᵐ[volume] heatMultiplier hf := by
  set G : Lp ℂ 2 (volume : Measure ℝ) := (memLp_heatMultiplier hf).toLp
  have hH : ((memLp_heatSemigroup hf).ofReal (K := ℂ)).toLp = 𝓕⁻ G := by
    refine Lp.ext ?_
    refine ((memLp_heatSemigroup hf).ofReal (K := ℂ)).coeFn_toLp.trans ?_
    refine (Filter.EventuallyEq.of_eq (heatSemigroup_eq_fourierInv hf)).trans ?_
    exact (coeFn_fourierInv_toLp_ae_eq (integrable_heatMultiplier hf) (memLp_heatMultiplier hf)).symm
  rw [hH, fourier_fourierInv_eq]
  exact (memLp_heatMultiplier hf).coeFn_toLp

/-- **`e^{Δ/2}` is a contraction on `L²`**: `∫ (e^{Δ/2} f)² ≤ ∫ f²`. -/
theorem integral_sq_heatSemigroup_le (hf : MemLp f 2 volume) :
    ∫ x, heatSemigroup f x ^ 2 ≤ ∫ x, f x ^ 2 := by
  set H : Lp ℂ 2 (volume : Measure ℝ) := ((memLp_heatSemigroup hf).ofReal (K := ℂ)).toLp
  set F : Lp ℂ 2 (volume : Measure ℝ) := (hf.ofReal (K := ℂ)).toLp
  have hle : ‖𝓕 H‖ ≤ ‖𝓕 F‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [fourier_heatSemigroup hf] with ξ hξ
    rw [hξ]
    exact norm_heatMultiplier_le hf ξ
  rw [Lp.norm_fourier_eq, Lp.norm_fourier_eq] at hle
  have hsq : ‖H‖ ^ 2 ≤ ‖F‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [L2_norm_sq_eq_integral (𝕜 := ℂ), L2_norm_sq_eq_integral (𝕜 := ℂ)] at hsq
  have e1 : ∫ x, ‖(H : ℝ → ℂ) x‖ ^ 2 = ∫ x, heatSemigroup f x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [((memLp_heatSemigroup hf).ofReal (K := ℂ)).coeFn_toLp] with x hx
    rw [hx]; simp
  have e2 : ∫ x, ‖(F : ℝ → ℂ) x‖ ^ 2 = ∫ x, f x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(hf.ofReal (K := ℂ)).coeFn_toLp] with x hx
    rw [hx]; simp
  rwa [e1, e2] at hsq

/-! ## The heat flow on `L²` at every time -/

section HeatFlow

open Filter Topology

/-- `conj 𝓕[ρ(t, x − ·)](ξ) = e^{2πiξx − 2π²tξ²}`. -/
theorem conj_fourier_heatKernel_sub {t : ℝ} (ht : 0 < t) (x ξ : ℝ) :
    conj (𝓕 (fun y : ℝ => ((heatKernel t (x - y) : ℝ) : ℂ)) ξ) =
      cexp (2 * π * I * ξ * x - 2 * π ^ 2 * t * ξ ^ 2) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  set c : ℝ := (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ))
  have h : ∀ v : ℝ, conj (cexp (↑(-2 * π * v * ξ) * I) • ((heatKernel t (x - v) : ℝ) : ℂ)) =
      (c : ℂ) * cexp ((-(1 / (2 * t)) : ℂ) * v ^ 2 + ((x / t : ℝ) + 2 * π * I * ξ) * v +
        (-(x ^ 2 / (2 * t)) : ℝ)) := fun v => by
    have hk : ((heatKernel t (x - v) : ℝ) : ℂ) = (c : ℂ) * cexp (((-(x - v) ^ 2 / (2 * t)) : ℝ) : ℂ) := by
      simp only [heatKernel, c, Complex.ofReal_mul, Complex.ofReal_exp]
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [smul_eq_mul, map_mul, Complex.conj_ofReal, hk, ← Complex.exp_conj, mul_left_comm,
      ← Complex.exp_add]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_cexp_quadratic (by simp; positivity)]
  have hpi : (π : ℂ) / -(-(1 / (2 * t)) : ℂ) = ((2 * π * t : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [hpi, show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, ← mul_assoc, ← Complex.ofReal_mul]
  have hc : c * √(2 * π * t) = 1 := by
    simp only [c]
    rw [Real.sqrt_mul (by positivity) t, Real.sqrt_eq_rpow t]
    have h2 : (0 : ℝ) < √(2 * π) := by positivity
    have h3 : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add ht]; norm_num
    calc (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * (√(2 * π) * t ^ (1 / 2 : ℝ))
        = ((√(2 * π))⁻¹ * √(2 * π)) * (t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ h2.ne', h3, one_mul]
  rw [hc, Complex.ofReal_one, one_mul]
  congr 1
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

variable {φ : ℝ → ℝ}

theorem memLp_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (fun y => heatKernel t (x - y)) 2 volume := by
  have h := (memLp_two_exp_neg_mul_sq_sub (c := 1 / (2 * t)) (by positivity) x).const_mul
    ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)))
  refine h.congr_norm (continuous_heatKernel_sub t x).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simp only [heatKernel]
  congr 2
  rw [neg_mul, neg_div]; congr 1; field_simp; ring

/-- **The Fourier form of the heat flow** at time `t > 0`: for real `φ ∈ L²(ℝ)`,
`u(t, x) = ∫ e^{2πiξx − 2π²tξ²} 𝓕φ(ξ) dξ`, by Parseval against the Gaussian `ρ(t, x − ·)`. -/
theorem heatSolution_eq_integral_fourier (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ((heatSolution φ t x : ℝ) : ℂ) = ∫ ξ : ℝ, cexp (2 * π * I * ξ * x - 2 * π ^ 2 * t * ξ ^ 2) *
      ((𝓕 (hφ.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := (hφ.ofReal (K := ℂ)).toLp
  have hK1 : Integrable fun y : ℝ => ((heatKernel t (x - y) : ℝ) : ℂ) :=
    (integrable_heatKernel_sub ht x).ofReal
  have hK2 : MemLp (fun y : ℝ => ((heatKernel t (x - y) : ℝ) : ℂ)) 2 volume :=
    (memLp_heatKernel_sub ht x).ofReal
  set K : Lp ℂ 2 (volume : Measure ℝ) := hK2.toLp
  have h1 : ((heatSolution φ t x : ℝ) : ℂ) = inner ℂ K F := by
    rw [L2.inner_def, heatSolution, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hK2.coeFn_toLp, (hφ.ofReal (K := ℂ)).coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
    rfl
  have h2 : inner ℂ K F = ∫ ξ, conj ((𝓕 K : Lp ℂ 2 (volume : Measure ℝ)) ξ) *
      (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
    rw [← Lp.inner_fourier_eq, L2.inner_def]
    simp only [RCLike.inner_apply, mul_comm]
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_toLp_ae_eq hK1 hK2] with ξ hξ
  rw [hξ, conj_fourier_heatKernel_sub ht]

/-- The multiplier `e^{−2π²tξ²} 𝓕φ(ξ)` of the heat flow at time `t`. -/
def heatMultiplierAt (hφ : MemLp φ 2 volume) (t ξ : ℝ) : ℂ :=
  cexp (-(2 * π ^ 2 * t * ξ ^ 2)) * ((𝓕 (hφ.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ

theorem norm_cexp_neg_heat_le {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    ‖cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have : (-(2 * (π : ℂ) ^ 2 * t * ξ ^ 2)).re = -(2 * π ^ 2 * t * ξ ^ 2) := by norm_cast
  rw [this]
  have := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (sq_nonneg π)) ht) (sq_nonneg ξ)
  linarith

theorem norm_heatMultiplierAt_le (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    ‖heatMultiplierAt hφ t ξ‖ ≤
      ‖((𝓕 (hφ.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ := by
  rw [heatMultiplierAt, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_neg_heat_le ht ξ)

theorem integrable_heatMultiplierAt (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) :
    Integrable (heatMultiplierAt hφ t) := by
  have h1 := memLp_gaussian_two (2 * π ^ 2 * t) (by positivity)
  have h2 := Lp.memLp (𝓕 (hφ.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ))
  refine (h1.integrable_mul h2).congr (Eventually.of_forall fun ξ => ?_)
  simp only [heatMultiplierAt, Pi.mul_apply]
  push_cast
  ring_nf

theorem memLp_heatMultiplierAt (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) :
    MemLp (heatMultiplierAt hφ t) 2 volume :=
  (Lp.memLp _).of_le (integrable_heatMultiplierAt hφ ht).aestronglyMeasurable
    (Eventually.of_forall (norm_heatMultiplierAt_le hφ ht.le))

theorem heatSolution_eq_fourierInv (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) :
    (fun x => ((heatSolution φ t x : ℝ) : ℂ)) = 𝓕⁻ (heatMultiplierAt hφ t) := by
  funext x
  rw [heatSolution_eq_integral_fourier hφ ht, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [heatMultiplierAt, smul_eq_mul, RCLike.inner_apply, conj_trivial, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **`u(t, ·) ∈ L²`** for `φ ∈ L²`, `t > 0`. -/
theorem memLp_heatSolution (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) :
    MemLp (heatSolution φ t) 2 volume := by
  have h := ((Lp.memLp (𝓕⁻ (memLp_heatMultiplierAt hφ ht).toLp : Lp ℂ 2 (volume : Measure ℝ))).ae_eq
    (coeFn_fourierInv_toLp_ae_eq (integrable_heatMultiplierAt hφ ht) (memLp_heatMultiplierAt hφ ht)))
  rw [← heatSolution_eq_fourierInv hφ ht] at h
  refine h.congr_norm ?_ (Eventually.of_forall fun x => ?_)
  · exact (Complex.continuous_re.comp_aestronglyMeasurable h.aestronglyMeasurable).congr
      (Eventually.of_forall fun x => by simp)
  · simp

/-- **The heat flow is the Fourier multiplier `e^{−2π²tξ²}`**: `𝓕[u(t, ·)] = e^{−2π²tξ²} 𝓕φ`. -/
theorem fourier_heatSolution (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) :
    ((𝓕 ((memLp_heatSolution hφ ht).ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
      =ᵐ[volume] heatMultiplierAt hφ t := by
  set G : Lp ℂ 2 (volume : Measure ℝ) := (memLp_heatMultiplierAt hφ ht).toLp
  have hH : ((memLp_heatSolution hφ ht).ofReal (K := ℂ)).toLp = 𝓕⁻ G := by
    refine Lp.ext ?_
    refine ((memLp_heatSolution hφ ht).ofReal (K := ℂ)).coeFn_toLp.trans ?_
    refine (EventuallyEq.of_eq (heatSolution_eq_fourierInv hφ ht)).trans ?_
    exact (coeFn_fourierInv_toLp_ae_eq (integrable_heatMultiplierAt hφ ht)
      (memLp_heatMultiplierAt hφ ht)).symm
  rw [hH, fourier_fourierInv_eq]
  exact (memLp_heatMultiplierAt hφ ht).coeFn_toLp

theorem norm_sq_toLp_ofReal_eq {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    ‖(hg.ofReal (K := ℂ)).toLp‖ ^ 2 = ∫ x, g x ^ 2 := by
  rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [(hg.ofReal (K := ℂ)).coeFn_toLp] with x hx
  rw [hx]; simp

/-- **The heat flow is a contraction of `L²`**: `∫ u(t, ·)² ≤ ∫ φ²`, `t > 0`. -/
theorem integral_sq_heatSolution_le (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) :
    ∫ x, heatSolution φ t x ^ 2 ≤ ∫ x, φ x ^ 2 := by
  set H : Lp ℂ 2 (volume : Measure ℝ) := ((memLp_heatSolution hφ ht).ofReal (K := ℂ)).toLp
  set F : Lp ℂ 2 (volume : Measure ℝ) := (hφ.ofReal (K := ℂ)).toLp
  have hle : ‖𝓕 H‖ ≤ ‖𝓕 F‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [fourier_heatSolution hφ ht] with ξ hξ
    rw [hξ]
    exact norm_heatMultiplierAt_le hφ ht.le ξ
  rw [Lp.norm_fourier_eq, Lp.norm_fourier_eq] at hle
  have hsq : ‖H‖ ^ 2 ≤ ‖F‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [norm_sq_toLp_ofReal_eq (memLp_heatSolution hφ ht), norm_sq_toLp_ofReal_eq hφ] at hsq

/-- **The initial condition in `L²`** [DDG23, (6.1), p. 17]: `∫ (u(t, ·) − φ)² → 0` as `t → 0⁺`, by
`𝓕[u(t, ·) − φ] = (e^{−2π²tξ²} − 1) 𝓕φ` and dominated convergence. -/
theorem tendsto_integral_sq_heatSolution_sub (hφ : MemLp φ 2 volume) :
    Tendsto (fun t => ∫ x, (heatSolution φ t x - φ x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := (hφ.ofReal (K := ℂ)).toLp
  set g : ℝ → ℂ := ((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
  have hg2 : Integrable fun ξ => ‖g ξ‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (𝓕 F)).aestronglyMeasurable).1 (Lp.memLp (𝓕 F))
  -- the integral as a Fourier integral
  have hrep : ∀ t > 0, ∫ x, (heatSolution φ t x - φ x) ^ 2 =
      ∫ ξ : ℝ, ‖cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) - 1‖ ^ 2 * ‖g ξ‖ ^ 2 := by
    intro t ht
    set H : Lp ℂ 2 (volume : Measure ℝ) := ((memLp_heatSolution hφ ht).ofReal (K := ℂ)).toLp
    have hD : MemLp (fun x => heatSolution φ t x - φ x) 2 volume := (memLp_heatSolution hφ ht).sub hφ
    have h1 : ∫ x, (heatSolution φ t x - φ x) ^ 2 = ‖H - F‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub H F, ((memLp_heatSolution hφ ht).ofReal (K := ℂ)).coeFn_toLp,
        (hφ.ofReal (K := ℂ)).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      simp [← Complex.ofReal_sub, sq_abs]
    have hsub : 𝓕 (H - F) = 𝓕 H - 𝓕 F := by
      rw [eq_sub_iff_add_eq, ← FourierAdd.fourier_add, sub_add_cancel]
    rw [h1, ← Lp.norm_fourier_eq, hsub, L2_norm_sq_eq_integral (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (𝓕 H) (𝓕 F), fourier_heatSolution hφ ht] with ξ h1 h2
    rw [h1, Pi.sub_apply, h2]
    simp only [heatMultiplierAt, g]
    rw [← sub_one_mul, norm_mul, mul_pow]
  have hlim : Tendsto (fun t : ℝ => ∫ ξ : ℝ, ‖cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) - 1‖ ^ 2 * ‖g ξ‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (F := fun (t : ℝ) (ξ : ℝ) => ‖cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) - 1‖ ^ 2 * ‖g ξ‖ ^ 2)
      (f := fun _ => 0) (fun ξ : ℝ => ‖g ξ‖ ^ 2)
      (Eventually.of_forall fun t => ((by fun_prop : Continuous fun ξ : ℝ =>
        ‖cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) - 1‖ ^ 2).aestronglyMeasurable.mul hg2.1))
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => Eventually.of_forall fun ξ => ?_)
      hg2 (Eventually.of_forall fun ξ => ?_)
    · simpa using this
    · have hc : ‖cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) - 1‖ ≤ 1 := by
        have hr : cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) = ((rexp (-(2 * π ^ 2 * t * ξ ^ 2)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; push_cast; ring_nf
        rw [hr, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg (by
            have := Real.exp_le_one_iff.2 (show -(2 * π ^ 2 * t * ξ ^ 2) ≤ 0 by
              have := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (sq_nonneg π))
                ht.le) (sq_nonneg ξ)
              linarith)
            linarith)]
        linarith [Real.exp_pos (-(2 * π ^ 2 * t * ξ ^ 2))]
      rw [Real.norm_of_nonneg (by positivity)]
      have : ‖cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) - 1‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) - 1)]
      nlinarith [sq_nonneg ‖g ξ‖]
    · have hc : Tendsto (fun t : ℝ => cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2))) (𝓝[>] 0) (𝓝 1) := by
        have : Continuous fun t : ℝ => cexp (-(2 * (π : ℂ) ^ 2 * t * (ξ : ℂ) ^ 2)) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have := ((hc.sub_const 1).norm.pow 2).mul_const (‖g ξ‖ ^ 2)
      simpa using this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hrep t ht).symm

variable {ψ : ℝ → ℝ}

theorem heatSolution_congr_ae (h : φ =ᵐ[volume] ψ) (t x : ℝ) :
    heatSolution φ t x = heatSolution ψ t x := by
  simp only [heatSolution]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem integrable_heatKernel_mul' (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable fun y => heatKernel t (x - y) * φ y := by
  have := integrable_mul_heatKernel_mul hφ ht (c := fun _ => 1) continuous_const zero_le_one
    (x := x) (fun y => by simp; nlinarith [sq_nonneg (x - y)])
  simpa using this

theorem heatSolution_add (hφ : MemLp φ 2 volume) (hψ : MemLp ψ 2 volume) {t : ℝ} (ht : 0 < t)
    (x : ℝ) : heatSolution (φ + ψ) t x = heatSolution φ t x + heatSolution ψ t x := by
  simp only [heatSolution, Pi.add_apply, mul_add]
  exact integral_add (integrable_heatKernel_mul' hφ ht x) (integrable_heatKernel_mul' hψ ht x)

theorem heatSolution_smul (c : ℝ) (φ : ℝ → ℝ) (t x : ℝ) :
    heatSolution (c • φ) t x = c * heatSolution φ t x := by
  simp only [heatSolution, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext y; ring

/-- **The heat flow on `L²(ℝ)`** at time `t > 0`, `e^{tΔ/2}`, a linear map of norm at most `1`. -/
def heatFlowLp {t : ℝ} (ht : 0 < t) : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun F := (memLp_heatSolution (Lp.memLp F) ht).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [heatSolution_congr_ae (Lp.coeFn_add F G), heatSolution_add (Lp.memLp F) (Lp.memLp G) ht]
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [heatSolution_congr_ae (Lp.coeFn_smul c F), heatSolution_smul]

theorem coeFn_heatFlowLp {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    (heatFlowLp ht F : ℝ → ℝ) =ᵐ[volume] heatSolution F t :=
  MemLp.coeFn_toLp (memLp_heatSolution (Lp.memLp F) ht)

theorem norm_sq_Lp_eq (F : Lp ℝ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x, (F : ℝ → ℝ) x ^ 2 := by
  rw [L2_norm_sq_eq_integral (𝕜 := ℝ)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **`e^{tΔ/2}` is a contraction of `L²`**. -/
theorem norm_heatFlowLp_le {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖heatFlowLp ht F‖ ≤ ‖F‖ := by
  have h := integral_sq_heatSolution_le (Lp.memLp F) ht
  have e1 : ‖heatFlowLp ht F‖ ^ 2 = ∫ x, heatSolution F t x ^ 2 := by
    rw [norm_sq_Lp_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_heatFlowLp ht F] with x hx
    rw [hx]
  rw [← norm_sq_Lp_eq, ← e1] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **The semigroup law on `L²`**: `e^{tΔ/2} e^{sΔ/2} = e^{(s+t)Δ/2}`. -/
theorem heatFlowLp_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    heatFlowLp ht (heatFlowLp hs F) = heatFlowLp (add_pos hs ht) F := by
  refine Lp.ext ?_
  refine (coeFn_heatFlowLp ht _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (coeFn_heatFlowLp (add_pos hs ht) F).symm
  refine Eventually.of_forall fun x => ?_
  rw [heatSolution_congr_ae (coeFn_heatFlowLp hs F),
    heatSolution_heatSolution (Lp.memLp F) hs ht]

end HeatFlow

/-! ## Complex functions -/


/-- **The Segal–Bargmann transform of a complex function**, `U[f](z) = (2π)^{−1/2} ∫ e^{−(z − y)²/2} f(y) dy`. -/
def segalBargmannC (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (segalBargmannConst : ℂ) * ∫ y, segalBargmannKernel z y * f y

/-- For real `g`, the complex transform is `U[g]`. -/
theorem segalBargmannC_ofReal (g : ℝ → ℝ) : segalBargmannC (fun y => (g y : ℂ)) = segalBargmann g :=
  rfl

section Complex

variable {f : ℝ → ℂ}

theorem integrable_segalBargmannKernel_mul_complex (hf : MemLp f 2 volume) (z : ℂ) :
    Integrable (fun y : ℝ => segalBargmannKernel z y * f y) volume :=
  (memLp_segalBargmannKernel z).integrable_mul hf

/-- `U[f] = U[Re f] + i U[Im f]`. -/
theorem segalBargmannC_eq (hf : MemLp f 2 volume) (z : ℂ) :
    segalBargmannC f z = segalBargmann (fun y => (f y).re) z + I * segalBargmann (fun y => (f y).im) z := by
  have hre : MemLp (fun y => (f y).re) 2 volume := hf.re
  have him : MemLp (fun y => (f y).im) 2 volume := hf.im
  simp only [segalBargmannC, segalBargmann]
  rw [mul_left_comm I, ← mul_add, ← integral_const_mul I,
    ← integral_add (integrable_segalBargmannKernel_mul hre z)
      ((integrable_segalBargmannKernel_mul him z).const_mul I)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  conv_lhs => rw [← Complex.re_add_im (f y)]
  ring

/-- For real `g`, `h`: `Im(conj U[g] U[h])` is odd under `z ↦ z̄`. -/
theorem im_conj_mul_segalBargmann_conj (g h : ℝ → ℝ) (z : ℂ) :
    (conj (segalBargmann g (conj z)) * segalBargmann h (conj z)).im =
      -(conj (segalBargmann g z) * segalBargmann h z).im := by
  rw [segalBargmann_conj, segalBargmann_conj, Complex.conj_conj]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **The cross term vanishes**: `∫∫ Im(conj U[g] U[h])(x + iy) e^{−y²} = 0`, the integrand odd in `y`. -/
theorem integral_im_conj_mul_segalBargmann (g h : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, (conj (segalBargmann g ((p.1 : ℂ) + p.2 * I)) *
        segalBargmann h ((p.1 : ℂ) + p.2 * I)).im * rexp (-(p.2 ^ 2)) = 0 := by
  set q : ℝ × ℝ → ℝ := fun p => (conj (segalBargmann g ((p.1 : ℂ) + p.2 * I)) *
        segalBargmann h ((p.1 : ℂ) + p.2 * I)).im * rexp (-(p.2 ^ 2))
  have hσ : MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2)) (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hodd : ∀ p : ℝ × ℝ, q (p.1, -p.2) = -q p := fun p => by
    simp only [q]
    have : ((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * I) = conj ((p.1 : ℂ) + p.2 * I) := by
      apply Complex.ext <;> simp
    rw [this, im_conj_mul_segalBargmann_conj, neg_sq, neg_mul]
  have he : MeasurableEmbedding (fun p : ℝ × ℝ => (p.1, -p.2)) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
  have h := hσ.integral_comp he q
  simp only [hodd, integral_neg] at h
  linarith

theorem differentiable_segalBargmannC (hf : MemLp f 2 volume) : Differentiable ℂ (segalBargmannC f) := by
  have h : segalBargmannC f = fun z => segalBargmann (fun y => (f y).re) z +
      I * segalBargmann (fun y => (f y).im) z := funext (segalBargmannC_eq hf)
  rw [h]
  exact (differentiable_segalBargmann hf.re).add
    ((differentiable_const I).mul (differentiable_segalBargmann hf.im))

theorem norm_sq_add_I_mul (a b : ℂ) : ‖a + I * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Bargmann's isometry for complex `f`** [DDG23, §6.1, p. 17]: for `f ∈ L²(ℝ, ℂ)` the density
`|U[f](x + iy)|² e^{−y²}` is integrable on `ℝ²` with integral `√π ∫ |f|²`. -/
theorem integrable_and_integral_norm_sq_segalBargmannC (hf : MemLp f 2 volume) :
    Integrable (fun p : ℝ × ℝ => ‖segalBargmannC f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2))) ∧
      ∫ p : ℝ × ℝ, ‖segalBargmannC f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) =
        √π * ∫ t, ‖f t‖ ^ 2 := by
  set g : ℝ → ℝ := fun y => (f y).re
  set h : ℝ → ℝ := fun y => (f y).im
  have hg : MemLp g 2 volume := hf.re
  have hh : MemLp h 2 volume := hf.im
  set A : ℝ × ℝ → ℝ := fun p => ‖segalBargmann g ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2))
  set B : ℝ × ℝ → ℝ := fun p => ‖segalBargmann h ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2))
  set X : ℝ × ℝ → ℝ := fun p => (conj (segalBargmann g ((p.1 : ℂ) + p.2 * I)) *
        segalBargmann h ((p.1 : ℂ) + p.2 * I)).im * rexp (-(p.2 ^ 2))
  have hA : Integrable A (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact integrable_norm_sq_segalBargmann hg
  have hB : Integrable B (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact integrable_norm_sq_segalBargmann hh
  have hz : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I := by fun_prop
  have hX : Integrable X (volume : Measure (ℝ × ℝ)) := by
    refine (hA.add hB).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact ((Complex.continuous_im.comp (((Complex.continuous_conj.comp
        ((differentiable_segalBargmann hg).continuous.comp hz)).mul
        ((differentiable_segalBargmann hh).continuous.comp hz)))).mul
        (by fun_prop)).aestronglyMeasurable
    · simp only [X, A, B, Pi.add_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖segalBargmann g ((p.1 : ℂ) + p.2 * I)‖ -
        ‖segalBargmann h ((p.1 : ℂ) + p.2 * I)‖), norm_nonneg (segalBargmann g ((p.1 : ℂ) + p.2 * I)),
        norm_nonneg (segalBargmann h ((p.1 : ℂ) + p.2 * I))]
  have hsplit : (fun p : ℝ × ℝ => ‖segalBargmannC f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2))) =
      fun p => A p + B p - 2 * X p := by
    funext p
    simp only [A, B, X, segalBargmannC_eq hf, norm_sq_add_I_mul]
    ring
  rw [hsplit]
  refine ⟨((hA.add hB).sub (hX.const_mul 2) :), ?_⟩
  have hAB : Integrable (fun p => A p + B p) (volume : Measure (ℝ × ℝ)) := hA.add hB
  rw [integral_sub hAB (hX.const_mul 2), integral_add hA hB, integral_const_mul,
    integral_im_conj_mul_segalBargmann g h]
  have eA : ∫ p, A p = √π * ∫ t, g t ^ 2 := by
    rw [Measure.volume_eq_prod]; exact integral_prod_norm_sq_segalBargmann hg
  have eB : ∫ p, B p = √π * ∫ t, h t ^ 2 := by
    rw [Measure.volume_eq_prod]; exact integral_prod_norm_sq_segalBargmann hh
  rw [eA, eB, mul_zero, sub_zero, ← mul_add, ← integral_add hg.integrable_sq hh.integrable_sq]
  congr 2
  funext t
  simp only [g, h, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem segalBargmannC_add {g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (z : ℂ) :
    segalBargmannC (f + g) z = segalBargmannC f z + segalBargmannC g z := by
  simp only [segalBargmannC, Pi.add_apply, mul_add]
  rw [integral_add (integrable_segalBargmannKernel_mul_complex hf z)
    (integrable_segalBargmannKernel_mul_complex hg z), mul_add]

theorem segalBargmannC_smul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    segalBargmannC (c • f) z = c * segalBargmannC f z := by
  simp only [segalBargmannC, Pi.smul_apply, smul_eq_mul]
  rw [show (fun y : ℝ => segalBargmannKernel z y * (c * f y)) =
      fun y => c * (segalBargmannKernel z y * f y) by funext y; ring, integral_const_mul]
  ring

theorem segalBargmannC_congr_ae {g : ℝ → ℂ} (h : f =ᵐ[volume] g) (z : ℂ) :
    segalBargmannC f z = segalBargmannC g z := by
  simp only [segalBargmannC]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- `(x, y) ↦ U[f](x + iy) e^{−y²/2}` for complex `f`. -/
def bargmannFunctionC (f : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  segalBargmannC f ((p.1 : ℂ) + p.2 * I) * (rexp (-(p.2 ^ 2) / 2) : ℂ)

theorem norm_sq_bargmannFunctionC (f : ℝ → ℂ) (p : ℝ × ℝ) :
    ‖bargmannFunctionC f p‖ ^ 2 = ‖segalBargmannC f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) := by
  rw [bargmannFunctionC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul]
  congr 2
  ring

theorem memLp_bargmannFunctionC (hf : MemLp f 2 volume) :
    MemLp (bargmannFunctionC f) 2 (volume : Measure (ℝ × ℝ)) := by
  have hc : Continuous (bargmannFunctionC f) :=
    ((differentiable_segalBargmannC hf).continuous.comp (by fun_prop)).mul (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp only [norm_sq_bargmannFunctionC]
  exact (integrable_and_integral_norm_sq_segalBargmannC hf).1

/-- **The Segal–Bargmann transform on `L²(ℝ, ℂ)`**, a `ℂ`-linear map `f ↦ U[f](x + iy) e^{−y²/2}`. -/
def segalBargmannLpC : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun F := (memLp_bargmannFunctionC (Lp.memLp F)).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun p => ?_)
    simp only [bargmannFunctionC, Pi.add_apply]
    rw [segalBargmannC_congr_ae (Lp.coeFn_add F G), segalBargmannC_add (Lp.memLp F) (Lp.memLp G),
      add_mul]
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun p => ?_)
    simp only [bargmannFunctionC, Pi.smul_apply, smul_eq_mul]
    rw [segalBargmannC_congr_ae (Lp.coeFn_smul c F), segalBargmannC_smul, mul_assoc]

/-- **`U` is an isometry of `L²(ℝ, ℂ)` up to `√π`** [DDG23, §6.1, p. 17]: `‖U f‖² = √π ‖f‖²`. -/
theorem norm_sq_segalBargmannLpC (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖segalBargmannLpC F‖ ^ 2 = √π * ‖F‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral (𝕜 := ℂ), L2_norm_sq_eq_integral (𝕜 := ℂ)]
  have hae : (fun p => ‖(segalBargmannLpC F : ℝ × ℝ → ℂ) p‖ ^ 2) =ᵐ[volume]
      fun p => ‖bargmannFunctionC F p‖ ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp F))] with p hp
    exact congrArg (‖·‖ ^ 2) hp
  rw [integral_congr_ae hae]
  simp only [norm_sq_bargmannFunctionC]
  exact (integrable_and_integral_norm_sq_segalBargmannC (Lp.memLp F)).2

/-- `π^{−1/4} U` is a `ℂ`-linear isometry of `L²(ℝ, ℂ)` into `L²(ℝ², ℂ)`. -/
theorem segalBargmannLpC_isometry :
    Isometry (((π ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • segalBargmannLpC) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun F => ?_
  have hpi : 0 < π := Real.pi_pos
  rw [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := norm_sq_segalBargmannLpC F
  have hs : ‖segalBargmannLpC F‖ = π ^ (1 / 4 : ℝ) * ‖F‖ := by
    have h4 : √π = (π ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le, Real.sqrt_eq_rpow]; norm_num
    rw [h4, ← mul_pow] at h
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
  rw [hs, ← mul_assoc, ← Real.rpow_add hpi]
  norm_num

/-- The image of `L²(ℝ, ℂ)` under `U` is closed. -/
theorem isClosed_range_segalBargmannLpC : IsClosed (Set.range segalBargmannLpC) := by
  have h := isClosed_range_of_norm_sq_map_eq (segalBargmannLpC.restrictScalars ℝ)
    (Real.sqrt_pos.2 Real.pi_pos) norm_sq_segalBargmannLpC
  simpa using h

end Complex

/-! ## The image is the Bargmann space -/

section Image

open Set

/-- The mean value property over `(−π, π)`: `∫_{−π}^{π} G(re^{iθ}) dθ = 2π G(0)` for `G` entire. -/
theorem setIntegral_Ioo_circleMap_eq {G : ℂ → ℂ} (hG : Differentiable ℂ G) (r : ℝ) :
    ∫ θ in Ioo (-π) π, G (circleMap 0 r θ) = (2 * π : ℂ) * G 0 := by
  have hm := (hG.diffContOnCl (s := Metric.ball (0 : ℂ) |r|)).circleAverage (R := r)
  rw [circleAverage_eq_integral_add (-π)] at hm
  have hshift : ∫ θ in (0 : ℝ)..2 * π, G (circleMap 0 r (θ + -π)) =
      ∫ θ in (-π)..π, G (circleMap 0 r θ) := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => G (circleMap 0 r θ))]
    congr 1 <;> ring
  rw [hshift] at hm
  have hio : ∫ θ in Ioo (-π) π, G (circleMap 0 r θ) = ∫ θ in (-π)..π, G (circleMap 0 r θ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  rw [hio]
  have h2 : (2 * π : ℝ) ≠ 0 := by positivity
  have := congrArg (fun w : ℂ => (2 * π : ℝ) • w) hm
  simp only [smul_smul, mul_inv_cancel₀ h2, one_smul] at this
  rw [this, Complex.real_smul]
  push_cast; ring

/-- Polar coordinates for a continuous integrable `h` on `ℂ`:
`∫ h = ∫_{r>0} ∫_{−π}^{π} r h(re^{iθ}) dθ dr`. -/
theorem integral_eq_integral_Ioi_integral_Ioo {h : ℂ → ℂ} (hc : Continuous h) (hi : Integrable h) :
    ∫ z, h z = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, (r : ℂ) * h (circleMap 0 r θ) := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hpol : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
    push_cast; ring
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • h (Complex.polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have hcont : Continuous fun p : ℝ × ℝ => p.1 • h (Complex.polarCoord.symm p) := by
      simp only [hpol, circleMap]
      exact continuous_fst.smul (hc.comp (by fun_prop))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    have hl := Complex.lintegral_comp_polarCoord_symm (fun z => ‖h z‖ₑ)
    rw [polarCoord_target] at hl
    rw [HasFiniteIntegral, ← Measure.volume_eq_prod]
    calc ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ‖p.1 • h (Complex.polarCoord.symm p)‖ₑ
        = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 • ‖h (Complex.polarCoord.symm p)‖ₑ := by
          refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
          rw [enorm_smul, Real.enorm_eq_ofReal (le_of_lt hp.1), smul_eq_mul]
      _ = ∫⁻ z, ‖h z‖ₑ := hl
      _ < ⊤ := hi.2
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp only [hpol, Complex.real_smul]

/-- **The mean value property over the plane**: for `G` entire and a continuous radial weight
`φ(|z|)` with `G φ(|·|)` and `φ(|·|)` integrable, `∫ G(z) φ(|z|) dz = G(0) ∫ φ(|z|) dz`. -/
theorem integral_mul_radial_eq {G : ℂ → ℂ} (hG : Differentiable ℂ G) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hi : Integrable fun z => G z * φ ‖z‖)
    (hi1 : Integrable fun z : ℂ => (φ ‖z‖ : ℂ)) :
    ∫ z, G z * φ ‖z‖ = G 0 * ∫ z : ℂ, (φ ‖z‖ : ℂ) := by
  have hφc : Continuous fun z : ℂ => (φ ‖z‖ : ℂ) := Complex.continuous_ofReal.comp (hφ.comp continuous_norm)
  have hc2 : Continuous fun z => G z * (φ ‖z‖ : ℂ) := hG.continuous.mul hφc
  rw [integral_eq_integral_Ioi_integral_Ioo hc2 hi,
    integral_eq_integral_Ioi_integral_Ioo hφc hi1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  have hn : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hr0]
  simp only [hn]
  rw [show (fun θ : ℝ => (r : ℂ) * (G (circleMap 0 r θ) * (φ r : ℂ))) =
      fun θ => ((r : ℂ) * (φ r : ℂ)) * G (circleMap 0 r θ) by funext θ; ring, integral_const_mul,
    setIntegral_Ioo_circleMap_eq hG, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  rw [Complex.real_smul]
  push_cast
  ring

open ComplexConjugate in
/-- `e^{−(z̄ − s)²/4} e^{−y²} = e^{(z − s)²/4} e^{−|z − s|²/2}` for real `s`. -/
theorem cexp_conj_sub_sq_mul_exp (z : ℂ) (s : ℝ) :
    cexp (-((conj z - s) ^ 2) / 4) * (rexp (-(z.im ^ 2)) : ℂ) =
      cexp ((z - s) ^ 2 / 4) * (rexp (-(‖z - s‖ ^ 2) / 2) : ℂ) := by
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hn : ‖z - s‖ ^ 2 = (z.re - s) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hn]
  apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im] <;> ring

theorem integral_gaussian_complex_plane :
    ∫ z : ℂ, (rexp (-(‖z‖ ^ 2) / 2) : ℂ) = 2 * π := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := 1 / 2) (by norm_num)
  rw [Complex.finrank_real_complex] at h
  rw [integral_complex_ofReal]
  rw [show (fun z : ℂ => rexp (-(‖z‖ ^ 2) / 2)) = fun z : ℂ => rexp (-(1 / 2) * ‖z‖ ^ 2) by
    funext z; ring_nf, h]
  norm_num
  ring

theorem integrable_gaussian_complex_plane :
    Integrable fun z : ℂ => rexp (-(‖z‖ ^ 2) / 2) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := 1 / 2)
    (by norm_num) 0 0
  refine (h.norm).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [show ((‖z‖ : ℂ) ^ 2) = ((‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  norm_num
  ring

open ComplexConjugate in
/-- **The reproducing formula at real points** for the Bargmann space: for `F` entire with
`|F(z)|² e^{−(Im z)²}` integrable on `ℂ` and `s ∈ ℝ`,
`F(s) = (2π)^{−1} ∫ e^{−(z̄ − s)²/4} F(z) e^{−(Im z)²} dz`, by the mean value property of the entire
`ζ ↦ F(ζ + s) e^{ζ²/4}` against the radial weight `e^{−|ζ|²/2}`. -/
theorem eq_integral_bargmannKernel {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hi : Integrable fun z : ℂ => ‖F z‖ ^ 2 * rexp (-(z.im ^ 2))) (s : ℝ) :
    F s = (2 * π : ℂ)⁻¹ *
      ∫ z : ℂ, cexp (-((conj z - s) ^ 2) / 4) * F z * (rexp (-(z.im ^ 2)) : ℂ) := by
  set G : ℂ → ℂ := fun ζ => F (ζ + s) * cexp (ζ ^ 2 / 4)
  have hG : Differentiable ℂ G :=
    (hF.comp (differentiable_id.add_const _)).mul (by fun_prop)
  set φ : ℝ → ℝ := fun r => rexp (-(r ^ 2) / 2)
  have hφ : Continuous φ := by fun_prop
  -- the integrand is `G(z − s) φ(|z − s|)`
  have hpt : ∀ z : ℂ, cexp (-((conj z - s) ^ 2) / 4) * F z * (rexp (-(z.im ^ 2)) : ℂ) =
      G (z - s) * (φ ‖z - s‖ : ℂ) := fun z => by
    simp only [G, φ, sub_add_cancel]
    rw [mul_right_comm, cexp_conj_sub_sq_mul_exp]
    ring
  simp_rw [hpt]
  rw [integral_sub_right_eq_self (fun z => G z * (φ ‖z‖ : ℂ)) (s : ℂ)]
  -- integrability of `G φ(|·|)`
  have hA : Integrable fun ζ : ℂ => ‖F (ζ + s)‖ ^ 2 * rexp (-(ζ.im ^ 2)) := by
    have := hi.comp_add_right (s : ℂ)
    refine this.congr (Filter.Eventually.of_forall fun ζ => ?_)
    simp
  have hGi : Integrable fun ζ : ℂ => G ζ * (φ ‖ζ‖ : ℂ) := by
    refine ((hA.add integrable_gaussian_complex_plane).div_const 2).mono'
      ((hG.continuous.mul (Complex.continuous_ofReal.comp (hφ.comp continuous_norm))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [G, φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp]
    set a := ‖F (ζ + s)‖ * rexp (-(ζ.im ^ 2) / 2)
    set b := rexp (-(ζ.re ^ 2) / 4 - ζ.im ^ 2 / 4)
    have hsplit : ‖F (ζ + s)‖ * rexp ((ζ ^ 2 / 4).re) * rexp (-(‖ζ‖ ^ 2) / 2) = a * b := by
      simp only [a, b]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      have hn : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hn]
      simp [sq, Complex.mul_re]
      ring
    have ha2 : a ^ 2 = ‖F (ζ + s)‖ ^ 2 * rexp (-(ζ.im ^ 2)) := by
      simp only [a]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hb2 : b ^ 2 = rexp (-(‖ζ‖ ^ 2) / 2) := by
      simp only [b]; rw [← Real.exp_nat_mul]; congr 1
      have hn : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hn]; push_cast; ring
    rw [hsplit, Pi.add_apply, ← ha2, ← hb2]
    nlinarith [sq_nonneg (a - b)]
  have hφi : Integrable fun ζ : ℂ => (φ ‖ζ‖ : ℂ) := integrable_gaussian_complex_plane.ofReal
  rw [integral_mul_radial_eq hG hφ hGi hφi, integral_gaussian_complex_plane]
  simp only [G, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Complex.exp_zero, mul_one]
  have : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  field_simp

/-- **The Bargmann kernels lie in the image of `U`**: `U[e^{−(t − s)²/2}](z) = 2^{−1/2} e^{−(z − s)²/4}`. -/
theorem segalBargmann_gaussian (s : ℝ) (z : ℂ) :
    segalBargmann (fun t => rexp (-((t - s) ^ 2) / 2)) z =
      ((Real.sqrt 2)⁻¹ : ℝ) * cexp (-((z - s) ^ 2) / 4) := by
  rw [segalBargmann]
  have h : ∀ t : ℝ, segalBargmannKernel z t * ((rexp (-((t - s) ^ 2) / 2) : ℝ) : ℂ) =
      cexp ((-1 : ℂ) * t ^ 2 + (z + s) * t + (-(z ^ 2 + (s : ℂ) ^ 2) / 2)) := fun t => by
    rw [segalBargmannKernel, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_cexp_quadratic (by norm_num)]
  have hpi : (π : ℂ) / -(-1) = ((π : ℝ) : ℂ) := by ring
  rw [hpi, show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow, segalBargmannConst]
  rw [show cexp (-(z ^ 2 + (s : ℂ) ^ 2) / 2 - (z + s) ^ 2 / (4 * -1)) = cexp (-((z - s) ^ 2) / 4) by
    congr 1; ring]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, mul_assoc, inv_mul_cancel₀
    (Real.sqrt_pos.2 Real.pi_pos).ne', mul_one]

/-- An entire function vanishing on `ℝ` vanishes. -/
theorem eq_zero_of_differentiable_of_ofReal {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (h : ∀ t : ℝ, Q t = 0) (z : ℂ) : Q z = 0 := by
  have han : AnalyticOnNhd ℂ Q Set.univ := hQ.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, Q w = 0 := by
    have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin (0 : ℝ) {0}ᶜ)
        (nhdsWithin (0 : ℂ) {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.congr'
          (Filter.Eventually.of_forall fun t => rfl) |> fun h => by simpa using h)
        (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
    exact ht.frequently (Filter.Eventually.of_forall h).frequently
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ _)
    hfreq (Set.mem_univ z)

/-- **`U` is the unique holomorphic extension of the convolution (6.2)** [DDG23, Definition 6.1,
p. 17]: an entire `G` with `G(x) = e^{Δ/2} f(x)` on `ℝ` is `U[f]`. -/
theorem eq_segalBargmann_of_ofReal {f : ℝ → ℝ} (hf : MemLp f 2 volume) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (h : ∀ x : ℝ, G x = heatSemigroup f x) : G = segalBargmann f := by
  funext z
  have := eq_zero_of_differentiable_of_ofReal (hG.sub (differentiable_segalBargmann hf))
    (fun t => by simp [h t, segalBargmann_ofReal]) z
  exact sub_eq_zero.1 this

/-- `U[f]′ = U[g]` for `g` a weak derivative of `f`, `f, g ∈ L²`: on `ℝ` it is Lemma 6.6, and both are
entire. -/
theorem deriv_segalBargmann_of_isWeakDeriv {f g : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hw : IsWeakDeriv f g) :
    deriv (segalBargmann f) = segalBargmann g := by
  have hd := differentiable_segalBargmann hf
  have hdd : Differentiable ℂ (deriv (segalBargmann f)) := by
    have := hd.differentiableOn.analyticOnNhd isOpen_univ
    exact fun z => ((this z (Set.mem_univ z)).deriv).differentiableAt
  funext z
  refine sub_eq_zero.1 (eq_zero_of_differentiable_of_ofReal (hdd.sub (differentiable_segalBargmann hg))
    (fun t => ?_) z)
  rw [Pi.sub_apply, sub_eq_zero]
  have h1 : HasDerivAt (fun s : ℝ => segalBargmann f s) (deriv (segalBargmann f) t) t :=
    (hd t).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => segalBargmann f s) ((heatSemigroup g t : ℝ) : ℂ) t := by
    have := (hasDerivAt_heatSemigroup_of_isWeakDeriv hf hg hw t).ofReal_comp
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [segalBargmann_ofReal]
  rw [h1.unique h2, segalBargmann_ofReal]

/-- `U[F₀]⁽ᵏ⁾ = U[F_k]` along a chain of weak derivatives in `L²`. -/
theorem iteratedDeriv_segalBargmann_of_isWeakDeriv {F : ℕ → ℝ → ℝ} {k : ℕ}
    (hw : ∀ j < k, IsWeakDeriv (F j) (F (j + 1))) (hL : ∀ j ≤ k, MemLp (F j) 2 volume) {j : ℕ}
    (hj : j ≤ k) : iteratedDeriv j (segalBargmann (F 0)) = segalBargmann (F j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    exact deriv_segalBargmann_of_isWeakDeriv (hL j (by omega)) (hL (j + 1) hj) (hw j (by omega))

/-- Integrals over `ℝ × ℝ` as integrals over `ℂ`. -/
theorem integral_prod_eq_integral_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℂ → E) : ∫ p : ℝ × ℝ, h ((p.1 : ℂ) + p.2 * I) = ∫ z : ℂ, h z := by
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding]
  congr 1; funext z
  simp [Complex.measurableEquivRealProd, Complex.re_add_im]

theorem integrable_prod_iff_integrable_complex {E : Type*} [NormedAddCommGroup E] (h : ℂ → E) :
    Integrable (fun p : ℝ × ℝ => h ((p.1 : ℂ) + p.2 * I)) ↔ Integrable h := by
  rw [← Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  simp [Function.comp_def, Complex.measurableEquivRealProd, Complex.re_add_im]

open ComplexConjugate in
/-- **The image of `U` is the Bargmann space** [DDG23, §6.1, p. 17]: every entire `F` with
`∫∫ |F(x + iy)|² e^{−y²} dx dy < ∞` is `U[f]` for some `f ∈ L²(ℝ, ℂ)`. The weighted `F` is
projected onto the closed image of `U` in `L²(ℝ²)`; the remainder `Q = F − U[f]` is entire, in the
Bargmann space and orthogonal to the kernels `U[e^{−(t − s)²/2}] = 2^{−1/2} e^{−(z − s)²/4}`, so
`Q(s) = 0` on `ℝ` by the reproducing formula, and `Q = 0`. -/
theorem exists_memLp_segalBargmannC_eq {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hi : Integrable fun p : ℝ × ℝ => ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2))) :
    ∃ f : ℝ → ℂ, MemLp f 2 volume ∧ ∀ z, F z = segalBargmannC f z := by
  set T := segalBargmannLpC
  set K : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) := LinearMap.range T
  have hKc : IsClosed (K : Set (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) := by
    rw [LinearMap.coe_range]; exact isClosed_range_segalBargmannLpC
  have : CompleteSpace K := hKc.completeSpace_coe
  have hz : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I := by fun_prop
  set W : ℝ × ℝ → ℂ := fun p => F ((p.1 : ℂ) + p.2 * I) * (rexp (-(p.2 ^ 2) / 2) : ℂ)
  have hWsq : ∀ p, ‖W p‖ ^ 2 = ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) := fun p => by
    simp only [W, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul]
    congr 2; ring
  have hWc : Continuous W :=
    (hF.continuous.comp hz).mul (Complex.continuous_ofReal.comp (by fun_prop))
  have hWm : MemLp W 2 (volume : Measure (ℝ × ℝ)) := by
    rw [memLp_two_iff_integrable_sq_norm hWc.aestronglyMeasurable]
    simp only [hWsq]
    rw [Measure.volume_eq_prod]
    exact hi
  set Wl := hWm.toLp W
  obtain ⟨f0, hf0⟩ := LinearMap.mem_range.1 (K.orthogonalProjectionOnto Wl).2
  set R := Wl - T f0
  have hR : R ∈ Kᗮ := by
    simp only [R, hf0]
    exact K.sub_starProjection_mem_orthogonal Wl
  set Q : ℂ → ℂ := fun z => F z - segalBargmannC f0 z
  have hQd : Differentiable ℂ Q := hF.sub (differentiable_segalBargmannC (Lp.memLp f0))
  have hRae : (R : ℝ × ℝ → ℂ) =ᵐ[volume] fun p => Q ((p.1 : ℂ) + p.2 * I) * (rexp (-(p.2 ^ 2) / 2) : ℂ) := by
    filter_upwards [Lp.coeFn_sub Wl (T f0), hWm.coeFn_toLp,
      MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp f0))] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2]
    change W p - ((memLp_bargmannFunctionC (Lp.memLp f0)).toLp _ : ℝ × ℝ → ℂ) p = _
    rw [h3]
    simp only [W, Q, bargmannFunctionC, sub_mul]
  have hzim : ∀ p : ℝ × ℝ, ((p.1 : ℂ) + p.2 * I).im = p.2 := fun p => by simp
  have hQi : Integrable fun z : ℂ => ‖Q z‖ ^ 2 * rexp (-(z.im ^ 2)) := by
    have hmem : MemLp (fun p : ℝ × ℝ => Q ((p.1 : ℂ) + p.2 * I) * (rexp (-(p.2 ^ 2) / 2) : ℂ)) 2
        volume := MemLp.ae_eq hRae (Lp.memLp R)
    have h2 := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
    rw [← integrable_prod_iff_integrable_complex]
    refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul, hzim]
    congr 2; ring
  have hQs : ∀ s : ℝ, Q s = 0 := by
    intro s
    set gs : ℝ → ℂ := fun t => ((rexp (-((t - s) ^ 2) / 2) : ℝ) : ℂ)
    have hgs : MemLp gs 2 volume := by
      refine ((memLp_two_exp_neg_mul_sq_sub (c := 1 / 2) (by norm_num) s).ofReal (K := ℂ)).congr_norm
        (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      simp only [gs]
      congr 3; ring
    have horth : inner ℂ (T (hgs.toLp gs)) R = 0 :=
      K.inner_right_of_mem_orthogonal (LinearMap.mem_range_self T _) hR
    rw [L2.inner_def] at horth
    have hint : ∀ᵐ p : ℝ × ℝ ∂volume, inner ℂ ((T (hgs.toLp gs) : ℝ × ℝ → ℂ) p) ((R : ℝ × ℝ → ℂ) p) =
        ((Real.sqrt 2)⁻¹ : ℝ) * (fun z : ℂ => cexp (-((conj z - s) ^ 2) / 4) * Q z *
          (rexp (-(z.im ^ 2)) : ℂ)) ((p.1 : ℂ) + p.2 * I) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp (hgs.toLp gs))), hRae]
        with p h1 h2
      change inner ℂ (((memLp_bargmannFunctionC (Lp.memLp (hgs.toLp gs))).toLp _ : ℝ × ℝ → ℂ) p) _ = _
      rw [h1, h2, RCLike.inner_apply]
      simp only [bargmannFunctionC]
      rw [segalBargmannC_congr_ae hgs.coeFn_toLp, segalBargmannC_ofReal, segalBargmann_gaussian, hzim]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_neg, map_pow,
        map_sub, map_ofNat]
      have he : ((rexp (-(p.2 ^ 2) / 2) : ℝ) : ℂ) * ((rexp (-(p.2 ^ 2) / 2) : ℝ) : ℂ) =
          ((rexp (-(p.2 ^ 2)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      rw [← he]
      ring
    rw [integral_congr_ae hint, integral_const_mul,
      integral_prod_eq_integral_complex (fun z : ℂ => cexp (-((conj z - s) ^ 2) / 4) * Q z *
        (rexp (-(z.im ^ 2)) : ℂ))] at horth
    have h2 : ((Real.sqrt 2)⁻¹ : ℝ) ≠ (0 : ℂ) := by
      exact_mod_cast (inv_ne_zero (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne')
    have hI := (mul_eq_zero.1 horth).resolve_left h2
    rw [eq_integral_bargmannKernel hQd hQi s, hI, mul_zero]
  refine ⟨f0, Lp.memLp f0, fun z => ?_⟩
  have := eq_zero_of_differentiable_of_ofReal hQd hQs z
  exact sub_eq_zero.1 this

/-- **`U(L²(ℝ, ℂ)) = HL²(ℂ, e^{−y²})`** [DDG23, §6.1, p. 17]: `F` is the Segal–Bargmann transform
of some `f ∈ L²(ℝ, ℂ)` exactly when `F` is entire and `∫∫ |F(x + iy)|² e^{−y²} dx dy < ∞`. -/
theorem exists_segalBargmannC_eq_iff (F : ℂ → ℂ) :
    (∃ f : ℝ → ℂ, MemLp f 2 volume ∧ F = segalBargmannC f) ↔ Differentiable ℂ F ∧
      Integrable fun p : ℝ × ℝ => ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨differentiable_segalBargmannC hf, (integrable_and_integral_norm_sq_segalBargmannC hf).1⟩
  · rintro ⟨hF, hi⟩
    obtain ⟨f, hf, h⟩ := exists_memLp_segalBargmannC_eq hF hi
    exact ⟨f, hf, funext h⟩

/-- **The image of the real `L²(ℝ)`** is the intrinsic part of the Bargmann space: `F = U[f]` for a
real `f ∈ L²(ℝ)` exactly when `F` is entire, `F(z̄) = conj F(z)` and
`∫∫ |F(x + iy)|² e^{−y²} < ∞`. -/
theorem exists_real_segalBargmann_eq_iff (F : ℂ → ℂ) :
    (∃ f : ℝ → ℝ, MemLp f 2 volume ∧ F = segalBargmann f) ↔ Differentiable ℂ F ∧
      (∀ z, F (conj z) = conj (F z)) ∧
      Integrable fun p : ℝ × ℝ => ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨differentiable_segalBargmann hf, segalBargmann_conj f, ?_⟩
    have := (integrable_and_integral_norm_sq_segalBargmannC (hf.ofReal (K := ℂ))).1
    exact this
  · rintro ⟨hF, hc, hi⟩
    obtain ⟨f, hf, hFf⟩ := exists_memLp_segalBargmannC_eq hF hi
    have hre : MemLp (fun t => (f t).re) 2 volume := hf.re
    have him : MemLp (fun t => (f t).im) 2 volume := hf.im
    -- intrinsic: `U[Im f] = 0`
    have hU : ∀ z, segalBargmann (fun t => (f t).im) z = 0 := by
      intro z
      have h1 := hc z
      rw [hFf, hFf, segalBargmannC_eq hf, segalBargmannC_eq hf, segalBargmann_conj,
        segalBargmann_conj, map_add, map_mul, Complex.conj_I] at h1
      have h2 : (2 * I) * conj (segalBargmann (fun t => (f t).im) z) = 0 := by
        linear_combination h1
      have h3 : conj (segalBargmann (fun t => (f t).im) z) = 0 := by
        simpa [Complex.I_ne_zero] using h2
      simpa using congrArg conj h3
    refine ⟨fun t => (f t).re, hre, funext fun z => ?_⟩
    rw [hFf, segalBargmannC_eq hf, hU, mul_zero, add_zero]

/-- **The space `Ã(ℝ)` of (6.3)** [DDG23, (6.3), p. 17]: `g = e^{Δ/2} f` for a real `f ∈ L²(ℝ)` exactly
when `g` is the restriction to `ℝ` of an intrinsic entire function in the Bargmann space, which is
then `U[f]`. -/
theorem exists_heatSemigroup_eq_iff (g : ℝ → ℝ) :
    (∃ f : ℝ → ℝ, MemLp f 2 volume ∧ g = heatSemigroup f) ↔
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ z, G (conj z) = conj (G z)) ∧
        (Integrable fun p : ℝ × ℝ => ‖G ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2))) ∧
        ∀ x : ℝ, G x = g x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hd, hc, hi⟩ := (exists_real_segalBargmann_eq_iff (segalBargmann f)).1 ⟨f, hf, rfl⟩
    exact ⟨segalBargmann f, hd, hc, hi, fun x => segalBargmann_ofReal f x⟩
  · rintro ⟨G, hd, hc, hi, hg⟩
    obtain ⟨f, hf, rfl⟩ := (exists_real_segalBargmann_eq_iff G).2 ⟨hd, hc, hi⟩
    refine ⟨f, hf, funext fun x => ?_⟩
    have := hg x
    rw [segalBargmann_ofReal] at this
    exact_mod_cast this.symm

/-- An even function integrable on `(0, ∞)` is integrable. -/
theorem integrable_of_even {g : ℝ → ℝ} (he : ∀ y, g (-y) = g y) (h : IntegrableOn g (Ioi 0)) :
    Integrable g := by
  have hneg : IntegrableOn g (Iio 0) := by
    have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := g) (s := Ioi 0)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext y; simp
    rw [hpre] at hm
    have hg : (g ∘ Neg.neg) = g := funext fun y => he y
    rw [hg] at hm
    exact hm.2 h
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact hneg.union ((integrableOn_Ici_iff_integrableOn_Ioi (f := g) (b := 0)).2 h)

/-! ### The reproducing kernel -/

/-- **`U` preserves inner products up to `√π`** on `L²(ℝ, ℂ)`. -/
theorem inner_segalBargmannLpC (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (segalBargmannLpC F) (segalBargmannLpC G) = (√π : ℂ) * inner ℂ F G := by
  set c : ℝ := π ^ (-(1 / 4 : ℝ))
  have hiso := segalBargmannLpC_isometry
  have hn : ∀ x, ‖((c : ℂ) • segalBargmannLpC) x‖ = ‖x‖ :=
    (AddMonoidHomClass.isometry_iff_norm _).1 hiso
  let L : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    { toLinearMap := (c : ℂ) • segalBargmannLpC, norm_map' := hn }
  have h := L.inner_map_map F G
  change inner ℂ (((c : ℂ) • segalBargmannLpC) F) (((c : ℂ) • segalBargmannLpC) G) = _ at h
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have hc2 : (c : ℂ) * c = ((√π)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul]; congr 1
    simp only [c]
    rw [← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le]
    norm_num
  have hs : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [← mul_assoc, hc2] at h
  rw [← h, ← mul_assoc]
  push_cast
  field_simp

/-- `U[e^{−(t − a)²/2}](z) = 2^{−1/2} e^{−(z − a)²/4}` for complex `a`. -/
theorem segalBargmannC_segalBargmannKernel (a z : ℂ) :
    segalBargmannC (segalBargmannKernel a) z = ((Real.sqrt 2)⁻¹ : ℝ) * cexp (-((z - a) ^ 2) / 4) := by
  rw [segalBargmannC]
  have h : ∀ t : ℝ, segalBargmannKernel z t * segalBargmannKernel a t =
      cexp ((-1 : ℂ) * t ^ 2 + (z + a) * t + (-(z ^ 2 + a ^ 2) / 2)) := fun t => by
    rw [segalBargmannKernel, segalBargmannKernel, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_cexp_quadratic (by norm_num)]
  have hpi : (π : ℂ) / -(-1) = ((π : ℝ) : ℂ) := by ring
  rw [hpi, show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow, segalBargmannConst]
  rw [show cexp (-(z ^ 2 + a ^ 2) / 2 - (z + a) ^ 2 / (4 * -1)) = cexp (-((z - a) ^ 2) / 4) by
    congr 1; ring]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, mul_assoc, inv_mul_cancel₀
    (Real.sqrt_pos.2 Real.pi_pos).ne', mul_one]

/-- **The reproducing formula of the Bargmann space** at every point: for `F` entire with
`∫∫ |F(x + iy)|² e^{−y²} < ∞` and `w ∈ ℂ`, `F(w) = (2π)^{−1} ∫ e^{−(z̄ − w)²/4} F(z) e^{−(Im z)²} dz`:
`F = U[f]` and the kernel is `√2 U[e^{−(t − w̄)²/2}]`, so the formula is the polarized isometry. -/
theorem eq_integral_bargmannKernel_complex {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hi : Integrable fun p : ℝ × ℝ => ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2))) (w : ℂ) :
    F w = (2 * π : ℂ)⁻¹ *
      ∫ z : ℂ, cexp (-((conj z - w) ^ 2) / 4) * F z * (rexp (-(z.im ^ 2)) : ℂ) := by
  obtain ⟨f, hf, hFf⟩ := exists_memLp_segalBargmannC_eq hF hi
  set kw := segalBargmannKernel (conj w)
  have hk : MemLp kw 2 volume := memLp_segalBargmannKernel _
  have hinner := inner_segalBargmannLpC (hk.toLp kw) (hf.toLp f)
  rw [L2.inner_def, L2.inner_def] at hinner
  have hzim : ∀ p : ℝ × ℝ, ((p.1 : ℂ) + p.2 * I).im = p.2 := fun p => by simp
  -- the left side
  have hl : ∀ᵐ p : ℝ × ℝ ∂volume, inner ℂ ((segalBargmannLpC (hk.toLp kw) : ℝ × ℝ → ℂ) p)
      ((segalBargmannLpC (hf.toLp f) : ℝ × ℝ → ℂ) p) =
      ((Real.sqrt 2)⁻¹ : ℝ) * (fun z : ℂ => cexp (-((conj z - w) ^ 2) / 4) * F z *
        (rexp (-(z.im ^ 2)) : ℂ)) ((p.1 : ℂ) + p.2 * I) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp (hk.toLp kw))),
      MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp (hf.toLp f)))] with p h1 h2
    change inner ℂ (((memLp_bargmannFunctionC (Lp.memLp (hk.toLp kw))).toLp _ : ℝ × ℝ → ℂ) p)
      (((memLp_bargmannFunctionC (Lp.memLp (hf.toLp f))).toLp _ : ℝ × ℝ → ℂ) p) = _
    rw [h1, h2, RCLike.inner_apply]
    simp only [bargmannFunctionC]
    rw [segalBargmannC_congr_ae hk.coeFn_toLp, segalBargmannC_congr_ae hf.coeFn_toLp,
      segalBargmannC_segalBargmannKernel, ← hFf, hzim]
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_neg, map_pow,
      map_sub, map_ofNat, Complex.conj_conj]
    have he : ((rexp (-(p.2 ^ 2) / 2) : ℝ) : ℂ) * ((rexp (-(p.2 ^ 2) / 2) : ℝ) : ℂ) =
        ((rexp (-(p.2 ^ 2)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [← he]
    ring
  -- the right side
  have hr : ∀ᵐ t : ℝ ∂volume, inner ℂ ((hk.toLp kw : ℝ → ℂ) t) ((hf.toLp f : ℝ → ℂ) t) =
      segalBargmannKernel w t * f t := by
    filter_upwards [hk.coeFn_toLp, hf.coeFn_toLp] with t h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    simp only [kw, segalBargmannKernel_conj, Complex.conj_conj]
  rw [integral_congr_ae hl, integral_congr_ae hr, integral_const_mul,
    integral_prod_eq_integral_complex (fun z : ℂ => cexp (-((conj z - w) ^ 2) / 4) * F z *
      (rexp (-(z.im ^ 2)) : ℂ))] at hinner
  have hU : ∫ t, segalBargmannKernel w t * f t = (√(2 * π) : ℂ) * F w := by
    rw [hFf, segalBargmannC, ← mul_assoc, segalBargmannConst, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  rw [hU] at hinner
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) ≠ (0 : ℂ) := by
    exact_mod_cast (inv_ne_zero (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne')
  have hprod : (√2 : ℝ) * √π * √(2 * π) = 2 * π := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
    rw [show 2 * π * (2 * π) = (2 * π) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hs2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hprodC : (√2 : ℂ) * √π * √(2 * π) = 2 * π := by exact_mod_cast hprod
  set Ival := ∫ z : ℂ, cexp (-((conj z - w) ^ 2) / 4) * F z * (rexp (-(z.im ^ 2)) : ℂ)
  have hI : Ival = (√2 : ℂ) * √π * √(2 * π) * F w := by
    have := congrArg (fun x => (√2 : ℂ) * x) hinner
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs2, one_mul] at this
    rw [this]; ring
  rw [hI, hprodC, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-! ### The Bargmann functions -/

theorem integrable_gaussian_complex_plane' {b : ℝ} (hb : 0 < b) :
    Integrable fun z : ℂ => rexp (-b * ‖z‖ ^ 2) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := b)
    (by simpa using hb) 0 0
  refine (h.norm).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [show ((‖z‖ : ℂ) ^ 2) = ((‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `|z|^m e^{−|z|²/2}` is integrable on `ℂ`: it is below `e^{−|z|²/2} + 4^m m! e^{−|z|²/4}`. -/
theorem integrable_pow_norm_mul_gaussian (m : ℕ) :
    Integrable fun z : ℂ => ‖z‖ ^ m * rexp (-(‖z‖ ^ 2) / 2) := by
  have h1 := integrable_gaussian_complex_plane' (b := 1 / 2) (by norm_num)
  have h2 := (integrable_gaussian_complex_plane' (b := 1 / 4) (by norm_num)).const_mul
    (4 ^ m * (m.factorial : ℝ))
  refine (h1.add h2).mono' (by fun_prop : Continuous fun z : ℂ =>
    ‖z‖ ^ m * rexp (-(‖z‖ ^ 2) / 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  -- `r^m ≤ 1 + 4^m m! e^{r²/4}`
  have hexp := Real.pow_div_factorial_le_exp (x := r ^ 2 / 4) (by positivity) m
  have hpow : r ^ m ≤ 1 + r ^ (2 * m) := by
    rcases le_or_gt r 1 with h | h
    · have := pow_le_one₀ hr h (n := m); nlinarith [pow_nonneg hr (2 * m)]
    · have : r ^ m ≤ r ^ (2 * m) := pow_le_pow_right₀ h.le (by omega)
      linarith
  have hkey : r ^ (2 * m) ≤ 4 ^ m * m.factorial * rexp (r ^ 2 / 4) := by
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [div_le_iff₀ hf, div_pow] at hexp
    have h4 : (0 : ℝ) < 4 ^ m := by positivity
    rw [div_le_iff₀ h4, ← pow_mul] at hexp
    nlinarith [hexp]
  have he : rexp (r ^ 2 / 4) * rexp (-(r ^ 2) / 2) = rexp (-(1 / 4) * r ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc r ^ m * rexp (-(r ^ 2) / 2) ≤ (1 + 4 ^ m * m.factorial * rexp (r ^ 2 / 4)) *
        rexp (-(r ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (hpow.trans (by linarith)) (Real.exp_pos _).le
    _ = rexp (-(1 / 2) * r ^ 2) + 4 ^ m * m.factorial * rexp (-(1 / 4) * r ^ 2) := by
        rw [add_mul, one_mul, mul_assoc, he]; ring_nf

/-- The Bargmann functions `z^k e^{−z²/4}`. -/
def bargmannMonomial (k : ℕ) (z : ℂ) : ℂ := z ^ k * cexp (-(z ^ 2) / 4)

theorem differentiable_bargmannMonomial (k : ℕ) : Differentiable ℂ (bargmannMonomial k) := by
  unfold bargmannMonomial; fun_prop

/-- `conj(e_j) e_k e^{−y²} = z̄^j z^k e^{−|z|²/2}`. -/
theorem conj_bargmannMonomial_mul (j k : ℕ) (z : ℂ) :
    conj (bargmannMonomial j z) * bargmannMonomial k z * (rexp (-(z.im ^ 2)) : ℂ) =
      conj z ^ j * z ^ k * (rexp (-(‖z‖ ^ 2) / 2) : ℂ) := by
  simp only [bargmannMonomial, map_mul, map_pow, ← Complex.exp_conj, map_div₀, map_neg, map_ofNat]
  have h : cexp (-(conj z ^ 2) / 4) * cexp (-(z ^ 2) / 4) * (rexp (-(z.im ^ 2)) : ℂ) =
      (rexp (-(‖z‖ ^ 2) / 2) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hn]
    apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im] <;> ring
  calc _ = conj z ^ j * z ^ k * (cexp (-(conj z ^ 2) / 4) * cexp (-(z ^ 2) / 4) *
        (rexp (-(z.im ^ 2)) : ℂ)) := by ring
    _ = _ := by rw [h]

/-- **The Bargmann functions are orthogonal** in `HL²(ℂ, e^{−y²})`: `∫ conj(e_j) e_k e^{−y²} = 0` for
`j < k`, by the mean value property of `z^{k−j}` against the radial weight `|z|^{2j} e^{−|z|²/2}`. -/
theorem integral_conj_bargmannMonomial_mul_of_lt {j k : ℕ} (hjk : j < k) :
    ∫ z : ℂ, conj (bargmannMonomial j z) * bargmannMonomial k z * (rexp (-(z.im ^ 2)) : ℂ) = 0 := by
  simp_rw [conj_bargmannMonomial_mul]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  have hpt : ∀ z : ℂ, conj z ^ j * z ^ (j + d + 1) * (rexp (-(‖z‖ ^ 2) / 2) : ℂ) =
      z ^ (d + 1) * ((‖z‖ ^ (2 * j) * rexp (-(‖z‖ ^ 2) / 2) : ℝ) : ℂ) := fun z => by
    have hzz : conj z ^ j * z ^ j = ((‖z‖ ^ (2 * j) : ℝ) : ℂ) := by
      rw [← mul_pow, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; ring
    rw [show z ^ (j + d + 1) = z ^ j * z ^ (d + 1) by ring]
    calc _ = (conj z ^ j * z ^ j) * z ^ (d + 1) * (rexp (-(‖z‖ ^ 2) / 2) : ℂ) := by ring
      _ = _ := by rw [hzz]; push_cast; ring
  simp_rw [hpt]
  have hφ : Continuous fun r : ℝ => r ^ (2 * j) * rexp (-(r ^ 2) / 2) := by fun_prop
  have hi1 : Integrable fun z : ℂ => (((‖z‖ ^ (2 * j) * rexp (-(‖z‖ ^ 2) / 2)) : ℝ) : ℂ) :=
    (integrable_pow_norm_mul_gaussian (2 * j)).ofReal
  have hi : Integrable fun z : ℂ => z ^ (d + 1) *
      (((‖z‖ ^ (2 * j) * rexp (-(‖z‖ ^ 2) / 2)) : ℝ) : ℂ) := by
    refine (integrable_pow_norm_mul_gaussian (d + 1 + 2 * j)).mono'
      (by fun_prop : Continuous fun z : ℂ => z ^ (d + 1) *
        (((‖z‖ ^ (2 * j) * rexp (-(‖z‖ ^ 2) / 2)) : ℝ) : ℂ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      ← pow_add]
  have h := integral_mul_radial_eq (G := fun z : ℂ => z ^ (d + 1)) (by fun_prop) hφ hi hi1
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul] at h
  exact h

/-- **Orthogonality** of `z^j e^{−z²/4}` and `z^k e^{−z²/4}`, `j ≠ k`, in `HL²(ℂ, e^{−y²})`. -/
theorem integral_conj_bargmannMonomial_mul_of_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ z : ℂ, conj (bargmannMonomial j z) * bargmannMonomial k z * (rexp (-(z.im ^ 2)) : ℂ) = 0 := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact integral_conj_bargmannMonomial_mul_of_lt h
  · have h0 := integral_conj_bargmannMonomial_mul_of_lt h
    have hc : ∫ z : ℂ, conj (bargmannMonomial j z) * bargmannMonomial k z * (rexp (-(z.im ^ 2)) : ℂ) =
        conj (∫ z : ℂ, conj (bargmannMonomial k z) * bargmannMonomial j z *
          (rexp (-(z.im ^ 2)) : ℂ)) := by
      rw [← integral_conj]
      congr 1; funext z
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring
    rw [hc, h0, map_zero]

/-- The Bargmann functions lie in the Bargmann space: `|z^k e^{−z²/4}|² e^{−y²} = |z|^{2k} e^{−|z|²/2}`. -/
theorem integrable_norm_sq_bargmannMonomial (k : ℕ) :
    Integrable fun z : ℂ => ‖bargmannMonomial k z‖ ^ 2 * rexp (-(z.im ^ 2)) := by
  refine (integrable_pow_norm_mul_gaussian (2 * k)).congr (Filter.Eventually.of_forall fun z => ?_)
  have h := congrArg (fun w : ℂ => w.re) (conj_bargmannMonomial_mul k k z)
  have hl : (conj (bargmannMonomial k z) * bargmannMonomial k z * (rexp (-(z.im ^ 2)) : ℂ)).re =
      ‖bargmannMonomial k z‖ ^ 2 * rexp (-(z.im ^ 2)) := by
    rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hr : (conj z ^ k * z ^ k * (rexp (-(‖z‖ ^ 2) / 2) : ℂ)).re = ‖z‖ ^ (2 * k) * rexp (-(‖z‖ ^ 2) / 2) := by
    rw [← mul_pow, mul_comm (conj z), Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    norm_cast
  simp only [hl, hr] at h
  exact h.symm

theorem hasSum_pow_div_factorial_cexp (w : ℂ) :
    HasSum (fun k : ℕ => w ^ k / k.factorial) (cexp w) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp w

theorem hasSum_pow_div_factorial_rexp (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / k.factorial) (rexp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- **The Bargmann functions are complete**: an `F` in the Bargmann space orthogonal to every
`z^k e^{−z²/4}` vanishes. The reproducing kernel `e^{−(z̄ − s)²/4} = e^{−s²/4} ∑_k (s/2)^k/k! conj(e_k)`
is integrated term by term, the sum of the norms being dominated by
`e^{−s²/4} e^{|s||z|/2} |e^{−z̄²/4}| |F| e^{−y²}`, integrable by Cauchy–Schwarz. -/
theorem eq_zero_of_integral_conj_bargmannMonomial_mul {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hi : Integrable fun z : ℂ => ‖F z‖ ^ 2 * rexp (-(z.im ^ 2)))
    (h : ∀ k, ∫ z : ℂ, conj (bargmannMonomial k z) * F z * (rexp (-(z.im ^ 2)) : ℂ) = 0)
    (z : ℂ) : F z = 0 := by
  refine eq_zero_of_differentiable_of_ofReal hF (fun s => ?_) z
  rw [eq_integral_bargmannKernel hF hi s]
  set c : ℕ → ℂ := fun k => cexp (-((s : ℂ) ^ 2) / 4) * ((s : ℂ) / 2) ^ k / k.factorial
  set f : ℕ → ℂ → ℂ := fun k z => c k * (conj (bargmannMonomial k z) * F z * (rexp (-(z.im ^ 2)) : ℂ))
  have hsum : ∀ z : ℂ, HasSum (fun k => f k z)
      (cexp (-((conj z - s) ^ 2) / 4) * F z * (rexp (-(z.im ^ 2)) : ℂ)) := fun z => by
    have he := (hasSum_pow_div_factorial_cexp (conj z * s / 2)).mul_left
      (cexp (-((s : ℂ) ^ 2) / 4) * cexp (-(conj z ^ 2) / 4) * F z * (rexp (-(z.im ^ 2)) : ℂ))
    convert he using 1
    · funext k
      simp only [f, c, bargmannMonomial, map_mul, map_pow, ← Complex.exp_conj, map_div₀, map_neg,
        map_ofNat]
      rw [mul_div_assoc (conj z) (s : ℂ) 2, mul_pow]
      ring
    · rw [show cexp (-((conj z - s) ^ 2) / 4) = cexp (-((s : ℂ) ^ 2) / 4) * cexp (-(conj z ^ 2) / 4) *
          cexp (conj z * s / 2) by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring]
      ring
  have hFc := hF.continuous
  have hcm : ∀ k, Continuous (f k) := fun k => by
    simp only [f, bargmannMonomial]
    exact continuous_const.mul ((((Complex.continuous_conj.comp ((continuous_id.pow k).mul
      (by fun_prop))).mul hFc).mul (Complex.continuous_ofReal.comp (by fun_prop))))
  -- the dominating function
  set K : ℂ → ℝ := fun z => ‖cexp (-((s : ℂ) ^ 2) / 4)‖ * ‖cexp (-(conj z ^ 2) / 4)‖ * ‖F z‖ *
    rexp (-(z.im ^ 2))
  have hnorm : ∀ k z, ‖f k z‖ = K z * ((|s| * ‖z‖ / 2) ^ k / k.factorial) := fun k z => by
    simp only [f, c, K, bargmannMonomial, norm_mul, norm_div, norm_pow, Complex.norm_conj,
      map_mul, map_pow, ← Complex.exp_conj, map_div₀, map_neg, map_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_natCast, Complex.norm_ofNat,
      Real.norm_eq_abs, mul_pow, div_pow]
    ring
  have hB : ∀ z, HasSum (fun k => ‖f k z‖) (K z * rexp (|s| * ‖z‖ / 2)) := fun z => by
    simp only [hnorm]
    exact (hasSum_pow_div_factorial_rexp _).mul_left _
  -- integrability of the dominating function
  have hKi : Integrable fun z : ℂ => K z * rexp (|s| * ‖z‖ / 2) := by
    set C := ‖cexp (-((s : ℂ) ^ 2) / 4)‖
    have hG := integrable_gaussian_complex_plane' (b := 1 / 4) (by norm_num)
    refine (((hG.const_mul (rexp (s ^ 2))).add hi).const_mul (C / 2)).mono'
      (by fun_prop : Continuous fun z : ℂ => K z * rexp (|s| * ‖z‖ / 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have hC : 0 ≤ C := norm_nonneg _
    have hKn : 0 ≤ K z * rexp (|s| * ‖z‖ / 2) := by simp only [K]; positivity
    rw [Real.norm_of_nonneg hKn, Pi.add_apply]
    set a := rexp (|s| * ‖z‖ / 2) * ‖cexp (-(conj z ^ 2) / 4)‖ * rexp (-(z.im ^ 2) / 2)
    set b := ‖F z‖ * rexp (-(z.im ^ 2) / 2)
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hce : ‖cexp (-(conj z ^ 2) / 4)‖ = rexp (-(z.re ^ 2 - z.im ^ 2) / 4) := by
      rw [Complex.norm_exp]; congr 1; simp [sq, Complex.mul_re]
    have hsplit : K z * rexp (|s| * ‖z‖ / 2) = C * (a * b) := by
      simp only [K, a, b, C]
      have : rexp (-(z.im ^ 2)) = rexp (-(z.im ^ 2) / 2) * rexp (-(z.im ^ 2) / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    have ha2 : a ^ 2 ≤ rexp (s ^ 2) * rexp (-(1 / 4) * ‖z‖ ^ 2) := by
      simp only [a]
      rw [hce, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hab : |s| * ‖z‖ ≤ s ^ 2 + ‖z‖ ^ 2 / 4 := by
        nlinarith [sq_nonneg (|s| - ‖z‖ / 2), sq_abs s, norm_nonneg z, abs_nonneg s]
      rw [hn] at hab ⊢
      push_cast
      nlinarith [hab]
    have hb2 : b ^ 2 = ‖F z‖ ^ 2 * rexp (-(z.im ^ 2)) := by
      simp only [b]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [hsplit]
    have hab2 : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
    calc C * (a * b) ≤ C * ((a ^ 2 + b ^ 2) / 2) := mul_le_mul_of_nonneg_left hab2 hC
      _ ≤ C * ((rexp (s ^ 2) * rexp (-(1 / 4) * ‖z‖ ^ 2) + ‖F z‖ ^ 2 * rexp (-(z.im ^ 2))) / 2) := by
          rw [← hb2]; gcongr
      _ = _ := by ring
  have hlin : ∑' k, ∫⁻ z, ‖f k z‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun k => (hcm k).aestronglyMeasurable.enorm]
    have : ∀ z, ∑' k, ‖f k z‖ₑ = ENNReal.ofReal (K z * rexp (|s| * ‖z‖ / 2)) := fun z => by
      simp_rw [← ofReal_norm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) (hB z).summable, (hB z).tsum_eq]
    simp_rw [this]
    have hf := hKi.hasFiniteIntegral
    rw [HasFiniteIntegral] at hf
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) hf)
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (by simp only [K]; positivity)]
  have hexch := integral_tsum (fun k => (hcm k).aestronglyMeasurable) hlin
  have hzero : ∀ k, ∫ z, f k z = 0 := fun k => by
    simp only [f]
    rw [integral_const_mul, h k, mul_zero]
  rw [show (fun z : ℂ => cexp (-((conj z - s) ^ 2) / 4) * F z * (rexp (-(z.im ^ 2)) : ℂ)) =
      fun z => ∑' k, f k z from funext fun z => (hsum z).tsum_eq.symm, hexch]
  simp [hzero]

/-! ### The pointwise bound and the norms -/

theorem integral_norm_sq_segalBargmannKernel (z : ℂ) :
    ∫ t : ℝ, ‖segalBargmannKernel z t‖ ^ 2 = √π * rexp (z.im ^ 2) := by
  have h : ∀ t : ℝ, ‖segalBargmannKernel z t‖ ^ 2 = rexp (z.im ^ 2) * rexp (-(1 * (t - z.re) ^ 2)) :=
    fun t => by
      rw [norm_segalBargmannKernel, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t => rexp (-(1 * t ^ 2))) z.re]
  have hg : ∫ t : ℝ, rexp (-(1 * t ^ 2)) = √π := by
    have := integral_gaussian 1
    simp only [div_one] at this
    simpa [neg_mul] using this
  rw [hg]; ring

/-- **The pointwise bound in the Bargmann space**: `|F(w)|² ≤ (2π)^{−1} e^{(Im w)²} ∫∫ |F|² e^{−y²}`,
so evaluation at `w` is continuous; by `F(w) = (2π)^{−1/2} ⟨e^{−(t − w̄)²/2}, f⟩` and Cauchy–Schwarz
in `L²(ℝ)`. -/
theorem norm_sq_le_of_bargmann {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hi : Integrable fun p : ℝ × ℝ => ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2))) (w : ℂ) :
    ‖F w‖ ^ 2 ≤ (2 * π)⁻¹ * rexp (w.im ^ 2) *
      ∫ p : ℝ × ℝ, ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) := by
  obtain ⟨f, hf, hFf⟩ := exists_memLp_segalBargmannC_eq hF hi
  set kw := segalBargmannKernel (conj w)
  have hk : MemLp kw 2 volume := memLp_segalBargmannKernel _
  have hin : inner ℂ (hk.toLp kw) (hf.toLp f) = ∫ t, segalBargmannKernel w t * f t := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp, hf.coeFn_toLp] with t h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    simp only [kw, segalBargmannKernel_conj, Complex.conj_conj]
  have hFw : F w = (segalBargmannConst : ℂ) * inner ℂ (hk.toLp kw) (hf.toLp f) := by
    rw [hin, hFf, segalBargmannC]
  have hCS := norm_inner_le_norm (𝕜 := ℂ) (hk.toLp kw) (hf.toLp f)
  have hk2 : ‖hk.toLp kw‖ ^ 2 = √π * rexp (w.im ^ 2) := by
    rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
    rw [integral_congr_ae (hk.coeFn_toLp.mono fun t ht => by rw [ht])]
    rw [integral_norm_sq_segalBargmannKernel, Complex.conj_im, neg_sq]
  have hf2 : √π * ‖hf.toLp f‖ ^ 2 =
      ∫ p : ℝ × ℝ, ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) := by
    rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
    rw [integral_congr_ae (hf.coeFn_toLp.mono fun t ht => by rw [ht])]
    rw [← (integrable_and_integral_norm_sq_segalBargmannC hf).2]
    simp_rw [hFf]
  have hc2 : segalBargmannConst ^ 2 = (2 * π)⁻¹ := segalBargmannConst_sq
  have hc0 : 0 ≤ segalBargmannConst := by unfold segalBargmannConst; positivity
  rw [hFw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, mul_pow, hc2, ← hf2]
  have hsq : ‖inner ℂ (hk.toLp kw) (hf.toLp f)‖ ^ 2 ≤ ‖hk.toLp kw‖ ^ 2 * ‖hf.toLp f‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hCS 2
  rw [hk2] at hsq
  have hpi : 0 < (2 * π)⁻¹ := by positivity
  calc (2 * π)⁻¹ * ‖inner ℂ (hk.toLp kw) (hf.toLp f)‖ ^ 2
      ≤ (2 * π)⁻¹ * (√π * rexp (w.im ^ 2) * ‖hf.toLp f‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hpi.le
    _ = _ := by ring

/-- **The norms of the Bargmann functions**: `∫ |z^k e^{−z²/4}|² e^{−y²} = 2π 2^k k!`. -/
theorem integral_norm_sq_bargmannMonomial (k : ℕ) :
    ∫ z : ℂ, ‖bargmannMonomial k z‖ ^ 2 * rexp (-(z.im ^ 2)) = 2 * π * 2 ^ k * k.factorial := by
  have hpt : ∀ z : ℂ, ‖bargmannMonomial k z‖ ^ 2 * rexp (-(z.im ^ 2)) =
      ‖z‖ ^ (2 * k) * rexp (-(‖z‖ ^ 2) / 2) := fun z => by
    have h := congrArg (fun w : ℂ => w.re) (conj_bargmannMonomial_mul k k z)
    have hl : (conj (bargmannMonomial k z) * bargmannMonomial k z * (rexp (-(z.im ^ 2)) : ℂ)).re =
        ‖bargmannMonomial k z‖ ^ 2 * rexp (-(z.im ^ 2)) := by
      rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hr : (conj z ^ k * z ^ k * (rexp (-(‖z‖ ^ 2) / 2) : ℂ)).re =
        ‖z‖ ^ (2 * k) * rexp (-(‖z‖ ^ 2) / 2) := by
      rw [← mul_pow, mul_comm (conj z), Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
      norm_cast
    simp only [hl, hr] at h
    exact h
  simp_rw [hpt]
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k : ℕ) : ℝ)) (b := 1 / 2)
    (by norm_num) (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    (by norm_num)
  have hcongr : ∫ z : ℂ, ‖z‖ ^ (2 * k) * rexp (-(‖z‖ ^ 2) / 2) =
      ∫ x : ℂ, ‖x‖ ^ ((2 * k : ℕ) : ℝ) * rexp (-(1 / 2) * ‖x‖ ^ (2 : ℝ)) := by
    congr 1; funext x
    rw [Real.rpow_natCast, Real.rpow_two]
    congr 2; ring
  rw [hcongr, h]
  have hq : (((2 * k : ℕ) : ℝ) + 2) / 2 = (k : ℝ) + 1 := by push_cast; ring
  rw [hq, Real.Gamma_nat_eq_factorial, show -(((2 * k : ℕ) : ℝ) + 2) / 2 = -((k + 1 : ℕ) : ℝ) by
    push_cast; ring, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [one_div, inv_pow, inv_inv, pow_succ]
  field_simp

/-! ### The unitary isomorphism -/

/-- **The Bargmann space** `HL²(ℂ, e^{−y²})` inside `L²(ℝ²)`: the classes of `F(x + iy) e^{−y²/2}`,
`F` entire. -/
def bargmannSpace : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) where
  carrier := {G | ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    (G : ℝ × ℝ → ℂ) =ᵐ[volume] fun p => F ((p.1 : ℂ) + p.2 * I) * (rexp (-(p.2 ^ 2) / 2) : ℂ)}
  add_mem' := by
    rintro G H ⟨F, hF, hG⟩ ⟨F', hF', hH⟩
    refine ⟨F + F', hF.add hF', ?_⟩
    filter_upwards [Lp.coeFn_add G H, hG, hH] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.add_apply, add_mul]
  zero_mem' := ⟨0, differentiable_const 0, by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with p h
    rw [h]; simp⟩
  smul_mem' := by
    rintro c G ⟨F, hF, hG⟩
    refine ⟨c • F, hF.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c G, hG] with p h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **The image of `U` is the Bargmann space**, as subspaces of `L²(ℝ²)`. -/
theorem range_segalBargmannLpC : LinearMap.range segalBargmannLpC = bargmannSpace := by
  ext G
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨segalBargmannC f, differentiable_segalBargmannC (Lp.memLp f),
      MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp f))⟩
  · rintro ⟨F, hF, hG⟩
    have hmem : MemLp (fun p : ℝ × ℝ => F ((p.1 : ℂ) + p.2 * I) * (rexp (-(p.2 ^ 2) / 2) : ℂ)) 2
        volume := MemLp.ae_eq hG (Lp.memLp G)
    have hi : Integrable fun p : ℝ × ℝ => ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) := by
      have h2 := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
      refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        ← Real.exp_nat_mul]
      congr 2; ring
    obtain ⟨f, hf, hFf⟩ := exists_memLp_segalBargmannC_eq hF hi
    refine ⟨hf.toLp f, Lp.ext ?_⟩
    refine (MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp (hf.toLp f)))).trans ?_
    refine Filter.EventuallyEq.trans ?_ hG.symm
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [bargmannFunctionC]
    rw [segalBargmannC_congr_ae hf.coeFn_toLp, ← hFf]

/-- **`U` is a unitary isomorphism of `L²(ℝ, ℂ)` onto the Bargmann space** [DDG23, §6.1, p. 17],
normalized: `π^{−1/4} U : L²(ℝ, ℂ) ≃ₗᵢ HL²(ℂ, e^{−y²})`. -/
def segalBargmannLIE : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] bargmannSpace :=
  let c : ℂ := ((π ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
  let L : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    { toLinearMap := c • segalBargmannLpC,
      norm_map' := (AddMonoidHomClass.isometry_iff_norm _).1 segalBargmannLpC_isometry }
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  L.equivRange.trans (LinearIsometryEquiv.ofEq _ _ (by
    change LinearMap.range (c • segalBargmannLpC) = bargmannSpace
    rw [LinearMap.range_smul _ _ hc, range_segalBargmannLpC]))

/-- The Bargmann space is closed in `L²(ℝ²)`. -/
theorem isClosed_bargmannSpace :
    IsClosed (bargmannSpace : Set (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) := by
  rw [← range_segalBargmannLpC, LinearMap.coe_range]
  exact isClosed_range_segalBargmannLpC

theorem coe_segalBargmannLIE (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (segalBargmannLIE f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) =
      (((π ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) • segalBargmannLpC f :=
  rfl

end Image

end CliffordAnalysis
