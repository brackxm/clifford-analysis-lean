/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.HyperplaneRadon
public import ClassicalAnalysis.PotentialTheory.DiracPowerFundamental
public import ClassicalAnalysis.Fourier.ConvolutionKernelSymbols
public import ClassicalAnalysis.PotentialTheory.ScaleInvariantHarmonic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import ClassicalAnalysis.Gegenbauer.Basic

/-!
# The Radon transform of convolutions with Fourier multipliers

For a tempered `K` whose Fourier transform is a function `σ`, smooth off the origin, and a
Schwartz function `f` whose Fourier transform has compact support off the origin, `K ∗ f` is a
Schwartz function with `F[K ∗ f] = σF[f]` (`exists_schwartz_temperedConvolve`), so that the central
slice theorem gives `F_{s→q}[R[K ∗ f](n, s)](q) = σ(qn) F[f](qn)`
(`fourier_radonTransform_temperedConvolve`).  The Hilbert transform of the line,
`𝓗 = i (1/π) Pv(1/u) ∗`, has the symbol `sgn` (`lineHilbert_eq_fourierInv`), and `∂ₛᵖ𝓗` the symbol
`sgn(q)(2πiq)ᵖ` (`iteratedDeriv_lineHilbert_eq_fourierInv`); the Clifford cases are
`Transform/HyperplaneRadonHilbert.lean`.

* `radonTransform_eq_iteratedDeriv` — **[BDKD07, (5.13)]**: `R[g] = Q(n) ∂ₛᵖ R[f]` when
  `F[g] = (2πi)ᵖ Q F[f]`, `Q` homogeneous of degree `p` on `ℝn`;
* `radonTransform_vectorRieszKernel` — the Radon transform of the Riesz kernel `x/|x|^{m+1}` off the
  origin, `π^{(m−1)/2}/Γ((m + 1)/2) n/u`, for [BDKD07, (5.7)];
* `gegenbauerPolynomial_one_eval_eq_rodrigues`, `integral_Ioi_gegenbauer_one` — [BDKD07, (5.5)] and
  the integral of (5.6);
* `fourier_eq_delta_of_isFunctionDist_exp` — [BDKD07, (6.3)], `F[exp(2πi⟨a, x⟩)] = δ_a`;
* `not_isFunctionDist_fourier_hilbert_line_sign_printed`, `not_forall_lineHilbert_eq_fourierInv_printed`
  — the errata of [BDKD07, (5.11)] and (6.2);
* `fourier_iterate_lineDerivOp_one`, `iteratedDeriv_eq_iterate_lineDerivOp` — `dᵖ/dsᵖ` on `𝓢(ℝ)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Module Real
open scoped FourierTransform InnerProductSpace SchwartzMap ContDiff LineDeriv

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : V}

/-! ## The line: derivatives and the Hilbert transform -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- `F[gᵖ](q) = (2πiq)ᵖ F[g](q)` on `𝓢(ℝ)`, `gᵖ = ∂₁ᵖg`. -/
theorem fourier_iterate_lineDerivOp_one (g : 𝓢(ℝ, E)) (p : ℕ) (q : ℝ) :
    𝓕 ((fun h : 𝓢(ℝ, E) => ∂_{(1 : ℝ)} h)^[p] g) q =
      ((2 * π * Complex.I * q) ^ p : ℂ) • 𝓕 g q := by
  have h2 : (inner ℝ · (1 : ℝ) : ℝ → ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply h2, ih, ← Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
    ring

omit [CompleteSpace E] in
/-- `dᵖ/dsᵖ g = ∂₁ᵖg` on `𝓢(ℝ)`. -/
theorem iteratedDeriv_eq_iterate_lineDerivOp (g : 𝓢(ℝ, E)) (p : ℕ) :
    iteratedDeriv p ⇑g = ⇑((fun h : 𝓢(ℝ, E) => ∂_{(1 : ℝ)} h)^[p] g) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext s
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]

end Line

/-- **The Hilbert transform of the line on `𝓢(ℝ)`**: `i (1/π) Pv(1/u) ∗ g = i (1/π) U*_{−1} ∗ g`
has the symbol `sgn q = q/|q|`. -/
theorem lineHilbert_eq_fourierInv (g : 𝓢(ℝ, ℂ)) (s : ℝ) :
    Complex.I * temperedConvolve (((1 / π : ℝ) : ℂ) • uStar ℝ 1 (-1)) g s =
      𝓕⁻ (fun q : ℝ => ((q / |q| : ℝ) : ℂ) * 𝓕 g q) s := by
  rw [temperedConvolve_hilbert_line (Module.finrank_self ℝ) 1 g s, Real.fourierInv_eq',
    Real.fourierInv_eq', ← smul_eq_mul, ← integral_smul]
  congr 1
  funext q
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## Fourier multipliers on the hyperplanes -/

/-- **`σg` is a Schwartz function** for `σ` smooth off the origin and `g` smooth with compact
support off the origin (`g = F[f]`). -/
theorem exists_schwartz_mul_fourier {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {σ : W → ℂ}
    (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ) {g : W → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hg0 : (0 : W) ∉ tsupport g) : ∃ h : 𝓢(W, ℂ), ∀ ξ, h ξ = σ ξ * g ξ := by
  have hsm : ContDiff ℝ ∞ fun ξ => g ξ • σ ξ :=
    contDiff_smul_of_tsupport_subset isOpen_compl_singleton hg
      (subset_compl_singleton_iff.2 hg0) hσ
  exact ⟨(hgc.smul_right (f' := σ)).toSchwartzMap hsm, fun ξ => by
    change g ξ • σ ξ = σ ξ * g ξ
    rw [smul_eq_mul, mul_comm]⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `q ↦ F[f](qn)` has compact support off the origin when `F[f]` does. -/
theorem hasCompactSupport_comp_smul (hn : ‖n‖ = 1) {g : V → ℂ} (hgc : HasCompactSupport g) :
    HasCompactSupport fun q : ℝ => g (q • n) :=
  hgc.comp_isClosedEmbedding (isClosedEmbedding_smul_left (norm_ne_zero_iff.1 (by simp [hn])))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem zero_notMem_tsupport_comp_smul {g : V → ℂ} (hg0 : (0 : V) ∉ tsupport g) :
    (0 : ℝ) ∉ tsupport fun q : ℝ => g (q • n) := fun h =>
  hg0 (by simpa using tsupport_comp_subset_preimage g (f := fun q : ℝ => q • n) (by fun_prop) h)

theorem fourier_zero_of_notMem {f : 𝓢(V, ℂ)} (hf0 : (0 : V) ∉ tsupport ⇑(𝓕 f : 𝓢(V, ℂ))) :
    𝓕 f 0 = 0 :=
  image_eq_zero_of_notMem_tsupport hf0

/-- **`R[f](n, s) = F⁻¹[q ↦ F[f](qn)](s)`** for Schwartz `f`. -/
theorem radonTransform_eq_fourierInv (hn : ‖n‖ = 1) (f : 𝓢(V, ℂ)) (s : ℝ) :
    radonTransform n f s = 𝓕⁻ (fun q : ℝ => 𝓕 f (q • n)) s := by
  rw [← radonSchwartz_apply hn, ← FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ))
    (radonSchwartz n hn f), SchwartzMap.fourierInv_coe]
  refine congrArg (fun g : ℝ → ℂ => 𝓕⁻ g s) (funext fun q => ?_)
  exact fourier_radonSchwartz hn f q

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fourierInv_const_mul (c : ℂ) (g : ℝ → ℂ) (s : ℝ) :
    𝓕⁻ (fun q => c * g q) s = c * 𝓕⁻ g s :=
  congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ g c) s

/-- **`K ∗ f` is a Schwartz function** for `F[K] = σ` smooth off the origin and `F[f]` with
compact support off the origin, with `F[K ∗ f] = σ F[f]`. -/
theorem exists_schwartz_temperedConvolve {K : 𝓢'(V, ℂ)} {σ : V → ℂ}
    (hK : IsFunctionDist (𝓕 K) σ) (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ) {f : 𝓢(V, ℂ)}
    (hfc : HasCompactSupport ⇑(𝓕 f : 𝓢(V, ℂ))) (hf0 : (0 : V) ∉ tsupport ⇑(𝓕 f : 𝓢(V, ℂ))) :
    ∃ g : 𝓢(V, ℂ), ⇑g = temperedConvolve K f ∧ ∀ ξ, 𝓕 g ξ = σ ξ * 𝓕 f ξ := by
  obtain ⟨h, hh⟩ := exists_schwartz_mul_fourier hσ ((𝓕 f).smooth ⊤) hfc hf0
  refine ⟨𝓕⁻ h, funext fun y => ?_, fun ξ => by rw [FourierTransform.fourier_fourierInv_eq, hh]⟩
  rw [temperedConvolve_eq_fourierInv_of_isFunctionDist hK, SchwartzMap.fourierInv_coe]
  exact congrArg (fun g : V → ℂ => 𝓕⁻ g y) (funext fun ξ => hh ξ)

/-- **The central slice of a Fourier multiplier** [BDKD07, proofs of Propositions 5.3–5.5,
(5.10)]: `F_{s→q}[R[K ∗ f](n, s)](q) = σ(qn) F[f](qn)`. -/
theorem fourier_radonTransform_temperedConvolve (hn : ‖n‖ = 1) {K : 𝓢'(V, ℂ)} {σ : V → ℂ}
    (hK : IsFunctionDist (𝓕 K) σ) (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ) {f : 𝓢(V, ℂ)}
    (hfc : HasCompactSupport ⇑(𝓕 f : 𝓢(V, ℂ))) (hf0 : (0 : V) ∉ tsupport ⇑(𝓕 f : 𝓢(V, ℂ)))
    (q : ℝ) :
    𝓕 (radonTransform n (temperedConvolve K f)) q = σ (q • n) * 𝓕 f (q • n) := by
  obtain ⟨g, hg, hgF⟩ := exists_schwartz_temperedConvolve hK hσ hfc hf0
  rw [← hg, fourier_radonTransform hn g.integrable, ← SchwartzMap.fourier_coe, hgF]

/-- **`∂ₛᵖ 𝓗[g] = F⁻¹[sgn(q) (2πiq)ᵖ F[g]]`** on `𝓢(ℝ)`, `𝓗 = i (1/π) Pv(1/u) ∗`, for `F[g]` with
compact support off the origin (so that `sgn F[g]` is a Schwartz function). -/
theorem iteratedDeriv_lineHilbert_eq_fourierInv {g : 𝓢(ℝ, ℂ)}
    (hgc : HasCompactSupport ⇑(𝓕 g : 𝓢(ℝ, ℂ))) (hg0 : (0 : ℝ) ∉ tsupport ⇑(𝓕 g : 𝓢(ℝ, ℂ)))
    (p : ℕ) (s : ℝ) :
    iteratedDeriv p (fun t => Complex.I * temperedConvolve
        (((1 / π : ℝ) : ℂ) • uStar ℝ 1 (-1)) g t) s =
      𝓕⁻ (fun q : ℝ => ((q / |q| : ℝ) : ℂ) * (2 * π * Complex.I * q) ^ p * 𝓕 g q) s := by
  have hsg : ContDiffOn ℝ ∞ (fun q : ℝ => ((q / |q| : ℝ) : ℂ)) {0}ᶜ := fun q hq =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp q
      (contDiffAt_id.div (contDiffAt_abs hq) (abs_ne_zero.2 hq))).contDiffWithinAt
  obtain ⟨h, hh⟩ := exists_schwartz_mul_fourier hsg ((𝓕 g).smooth ⊤) hgc hg0
  have e1 : (fun t => Complex.I * temperedConvolve (((1 / π : ℝ) : ℂ) • uStar ℝ 1 (-1)) g t) =
      ⇑(𝓕⁻ h : 𝓢(ℝ, ℂ)) := funext fun t => by
    rw [lineHilbert_eq_fourierInv, SchwartzMap.fourierInv_coe]
    exact congrArg (fun g : ℝ → ℂ => 𝓕⁻ g t) (funext fun q => (hh q).symm)
  rw [e1, iteratedDeriv_eq_iterate_lineDerivOp,
    ← FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ))
      ((fun h : 𝓢(ℝ, ℂ) => ∂_{(1 : ℝ)} h)^[p] (𝓕⁻ h)), SchwartzMap.fourierInv_coe]
  refine congrArg (fun g : ℝ → ℂ => 𝓕⁻ g s) (funext fun q => ?_)
  rw [fourier_iterate_lineDerivOp_one, FourierTransform.fourier_fourierInv_eq, hh, smul_eq_mul]
  ring

/-- `F[f]` restricted to the line `ℝn` has compact support off the origin when `F[f]` does. -/
theorem fourier_radonSchwartz_support (hn : ‖n‖ = 1) {f : 𝓢(V, ℂ)}
    (hfc : HasCompactSupport ⇑(𝓕 f : 𝓢(V, ℂ))) (hf0 : (0 : V) ∉ tsupport ⇑(𝓕 f : 𝓢(V, ℂ))) :
    HasCompactSupport ⇑(𝓕 (radonSchwartz n hn f) : 𝓢(ℝ, ℂ)) ∧
      (0 : ℝ) ∉ tsupport ⇑(𝓕 (radonSchwartz n hn f) : 𝓢(ℝ, ℂ)) := by
  have e : ⇑(𝓕 (radonSchwartz n hn f) : 𝓢(ℝ, ℂ)) = fun q : ℝ => 𝓕 f (q • n) :=
    funext (fourier_radonSchwartz hn f)
  rw [e]
  exact ⟨hasCompactSupport_comp_smul hn hfc, zero_notMem_tsupport_comp_smul hf0⟩

/-- **[BDKD07, (5.13)]**: if `F[g] = (2πi)ᵖ Q F[f]` with `Q(qn) = qᵖQ(n)`, i.e. `g = Q(∂)f`,
then `R[g](n, s) = Q(n) ∂ₛᵖ R[f](n, s)`. -/
theorem radonTransform_eq_iteratedDeriv (hn : ‖n‖ = 1) {f g : 𝓢(V, ℂ)} {Q : V → ℂ} {p : ℕ}
    (hg : ∀ ξ, 𝓕 g ξ = (2 * π * Complex.I) ^ p * Q ξ * 𝓕 f ξ)
    (hQ : ∀ q : ℝ, Q (q • n) = (q : ℂ) ^ p * Q n) (s : ℝ) :
    radonTransform n g s = Q n * iteratedDeriv p (radonTransform n f) s := by
  rw [← coe_radonSchwartz hn f, iteratedDeriv_eq_iterate_lineDerivOp,
    radonTransform_eq_fourierInv hn,
    ← FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ))
      ((fun h : 𝓢(ℝ, ℂ) => ∂_{(1 : ℝ)} h)^[p] (radonSchwartz n hn f)),
    SchwartzMap.fourierInv_coe, ← fourierInv_const_mul]
  refine congrArg (fun g : ℝ → ℂ => 𝓕⁻ g s) (funext fun q => ?_)
  rw [fourier_iterate_lineDerivOp_one, fourier_radonSchwartz, hg, hQ, smul_eq_mul]
  ring

/-! ## The Radon transform of the Riesz kernel -/

/-- `∫₀^∞ r^{k−1}(u² + r²)^{−(k+2)/2} dr = 1/(ku²)`, `k ≥ 1`, `u ≠ 0`: the derivative of
`r^k(u² + r²)^{−k/2}/(ku²)`. -/
theorem integral_Ioi_pow_mul_rpow_neg {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u ≠ 0) :
    ∫ r in Ioi (0 : ℝ), r ^ (k - 1) * (u ^ 2 + r ^ 2) ^ (-((k : ℝ) + 2) / 2) = 1 / (k * u ^ 2) := by
  have hu2 : 0 < u ^ 2 := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set g : ℝ → ℝ := fun r => r ^ k * (u ^ 2 + r ^ 2) ^ (-(k : ℝ) / 2) / (k * u ^ 2)
  have hpos : ∀ r : ℝ, 0 < u ^ 2 + r ^ 2 := fun r => by positivity
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt g (r ^ (k - 1) * (u ^ 2 + r ^ 2) ^ (-((k : ℝ) + 2) / 2)) r := by
    intro r _
    have h1 := hasDerivAt_pow k r
    have h2 := (((hasDerivAt_id r).pow 2).const_add (u ^ 2)).rpow_const
      (p := -(k : ℝ) / 2) (Or.inl (hpos r).ne')
    convert (h1.mul h2).div_const (k * u ^ 2) using 1
    · funext x
      simp [g]
    have e : (u ^ 2 + r ^ 2) ^ (-(k : ℝ) / 2) =
        (u ^ 2 + r ^ 2) * (u ^ 2 + r ^ 2) ^ (-((k : ℝ) + 2) / 2) := by
      rw [show -(k : ℝ) / 2 = 1 + (-((k : ℝ) + 2) / 2) by ring, Real.rpow_add (hpos r),
        Real.rpow_one]
    have e2 : (u ^ 2 + r ^ 2) ^ (-(k : ℝ) / 2 - 1) = (u ^ 2 + r ^ 2) ^ (-((k : ℝ) + 2) / 2) := by
      congr 1; ring
    simp only [id, Pi.pow_apply]
    rw [e2, e]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hlim : Tendsto g atTop (𝓝 (1 / (k * u ^ 2))) := by
    have hq : Tendsto (fun r : ℝ => r ^ 2 / (u ^ 2 + r ^ 2)) atTop (𝓝 1) := by
      have : Tendsto (fun r : ℝ => 1 - u ^ 2 / (u ^ 2 + r ^ 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop (by norm_num)).comp tendsto_id)))
      rw [sub_zero] at this
      refine this.congr' (Eventually.of_forall fun r => ?_)
      have := hpos r
      field_simp
      ring
    have hc : Tendsto (fun r : ℝ => (r ^ 2 / (u ^ 2 + r ^ 2)) ^ ((k : ℝ) / 2) / (k * u ^ 2)) atTop
        (𝓝 (1 / (k * u ^ 2))) := by
      have := ((Real.continuousAt_rpow_const 1 ((k : ℝ) / 2) (Or.inl one_ne_zero)).tendsto.comp
        hq).div_const (k * u ^ 2)
      simpa [Function.comp_def] using this
    refine hc.congr' (eventually_atTop.2 ⟨1, fun r hr => ?_⟩)
    have hr0 : 0 ≤ r := by linarith
    simp only [g]
    rw [Real.div_rpow (by positivity) (hpos r).le, show (r ^ 2) ^ ((k : ℝ) / 2) = r ^ k by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast r k, ← Real.rpow_mul hr0]; congr 1; ring,
      neg_div, Real.rpow_neg (hpos r).le]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (g := g) (a := 0) ?_ hderiv
    (fun r hr => by have := hpos r; have : 0 < r := hr; positivity) hlim
  · rw [h]
    simp [g, zero_pow (by omega : k ≠ 0)]
  · exact (by fun_prop : Continuous fun r : ℝ => r ^ k).continuousWithinAt.mul
      ((((by fun_prop : Continuous fun r : ℝ => u ^ 2 + r ^ 2).continuousAt.rpow_const
        (Or.inl (hpos 0).ne'))).continuousWithinAt) |>.div_const _

/-- `(u² + |y|²)^{−r/2}` is integrable for `u ≠ 0`, `r > dim`. -/
theorem integrable_rpow_neg_sq_add_norm_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {u : ℝ}
    (hu : u ≠ 0) {r : ℝ} (hr : (finrank ℝ W : ℝ) < r) :
    Integrable fun y : W => (u ^ 2 + ‖y‖ ^ 2) ^ (-r / 2) := by
  have hu' : |u|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.2 hu)
  refine (((integrable_rpow_neg_one_add_norm_sq (E := W) (μ := volume) hr).comp_smul hu').const_mul
    ((u ^ 2) ^ (-r / 2))).congr (Eventually.of_forall fun y => ?_)
  have hu2 : 0 < u ^ 2 := by positivity
  simp only
  rw [← Real.mul_rpow hu2.le (by positivity), norm_smul, norm_inv, norm_abs_eq_norm,
    Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
  congr 1
  field_simp

/-- `y ↦ (u² + |y|²)^{−(k+2)/2} y` is integrable on `W`, `k = dim W`, `u ≠ 0`. -/
theorem integrable_rpow_neg_sq_add_norm_sq_smul {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {u : ℝ}
    (hu : u ≠ 0) :
    Integrable fun y : W => (u ^ 2 + ‖y‖ ^ 2) ^ (-((finrank ℝ W : ℝ) + 2) / 2) • y := by
  refine (integrable_rpow_neg_sq_add_norm_sq (W := W) hu (r := (finrank ℝ W : ℝ) + 1)
    (by linarith)).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  have hp : 0 < u ^ 2 + ‖y‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hy : ‖y‖ ≤ (u ^ 2 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg u])
  calc (u ^ 2 + ‖y‖ ^ 2) ^ (-((finrank ℝ W : ℝ) + 2) / 2) * ‖y‖
      ≤ (u ^ 2 + ‖y‖ ^ 2) ^ (-((finrank ℝ W : ℝ) + 2) / 2) * (u ^ 2 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ = (u ^ 2 + ‖y‖ ^ 2) ^ (-((finrank ℝ W : ℝ) + 1) / 2) := by
        rw [← Real.rpow_add hp]; congr 1; ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- The hyperplane section of the Riesz kernel `x/|x|^{m+1}`, `m = dim V`, at `u ≠ 0`, in the
frame `x = un + y`. -/
theorem vectorRieszKernel_smul_add (hn : ‖n‖ = 1) {u : ℝ} (y : (ℝ ∙ n)ᗮ) :
    (‖u • n + (y : V)‖ ^ 2) ^ (-((finrank ℝ V : ℝ) + 1) / 2) • (u • n + (y : V)) =
      (u ^ 2 + ‖y‖ ^ 2) ^ (-((finrank ℝ (ℝ ∙ n)ᗮ : ℝ) + 2) / 2) • (u • n) +
        (u ^ 2 + ‖y‖ ^ 2) ^ (-((finrank ℝ (ℝ ∙ n)ᗮ : ℝ) + 2) / 2) • (y : V) := by
  have hk := finrank_orthogonal_add_one hn
  rw [norm_smul_add_sq hn, smul_add, ← hk]
  push_cast
  ring_nf

/-- **The hyperplane sections of the Riesz kernel are integrable** off the origin, `u ≠ 0`. -/
theorem integrable_vectorRieszKernel_slice (hn : ‖n‖ = 1) {u : ℝ} (hu : u ≠ 0) :
    Integrable fun y : (ℝ ∙ n)ᗮ =>
      (‖u • n + (y : V)‖ ^ 2) ^ (-((finrank ℝ V : ℝ) + 1) / 2) • (u • n + (y : V)) := by
  simp only [vectorRieszKernel_smul_add hn]
  exact ((integrable_rpow_neg_sq_add_norm_sq hu
    (r := (finrank ℝ (ℝ ∙ n)ᗮ : ℝ) + 2) (by linarith)).smul_const _).add
    (((ℝ ∙ n)ᗮ.subtypeL.integrable_comp (integrable_rpow_neg_sq_add_norm_sq_smul hu)).congr
      (Eventually.of_forall fun y => by simp))

/-- **The Radon transform of the Riesz kernel** `x/|x|^{m+1}`, `m = dim V ≥ 2`, `u ≠ 0`:
`R[x/|x|^{m+1}](n, u) = π^{(m−1)/2}/Γ((m + 1)/2) n/u`: the part of `y ⊥ n` is odd, and
`∫_{n^⊥} (u² + |y|²)^{−(m+1)/2} dy = |B^{m−1}|/u²`. -/
theorem radonTransform_vectorRieszKernel (hd : 2 ≤ finrank ℝ V) (hn : ‖n‖ = 1) {u : ℝ} (hu : u ≠ 0) :
    radonTransform n (fun x : V => (‖x‖ ^ 2) ^ (-((finrank ℝ V : ℝ) + 1) / 2) • x) u =
      (π ^ (((finrank ℝ V : ℝ) - 1) / 2) / Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) / u) • n := by
  set K := (ℝ ∙ n)ᗮ
  set k := finrank ℝ K with hkdef
  have hk := finrank_orthogonal_add_one hn
  rw [← hkdef] at hk
  have hk1 : 1 ≤ k := by omega
  have hd' : (finrank ℝ V : ℝ) = k + 1 := by rw [← hk]; push_cast; ring
  have : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set a : ℝ := -((k : ℝ) + 2) / 2
  have hA : Integrable fun y : K => (u ^ 2 + ‖y‖ ^ 2) ^ a :=
    integrable_rpow_neg_sq_add_norm_sq hu (r := (k : ℝ) + 2) (by rw [← hkdef]; linarith)
  have hB : Integrable fun y : K => (u ^ 2 + ‖y‖ ^ 2) ^ a • (y : V) :=
    (K.subtypeL.integrable_comp (integrable_rpow_neg_sq_add_norm_sq_smul hu)).congr
      (Eventually.of_forall fun y => by simp [a, hkdef])
  have hodd : ∫ y : K, (u ^ 2 + ‖y‖ ^ 2) ^ a • (y : V) = 0 := by
    have h := integral_neg_eq_self (fun y : K => (u ^ 2 + ‖y‖ ^ 2) ^ a • (y : V)) volume
    simp only [norm_neg, Submodule.coe_neg, smul_neg, integral_neg] at h
    set I := ∫ y : K, (u ^ 2 + ‖y‖ ^ 2) ^ a • (y : V)
    have h2 : (2 : ℝ) • I = 0 := by
      rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel I
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hrad : ∫ y : K, (u ^ 2 + ‖y‖ ^ 2) ^ a =
      volume.real (Metric.ball (0 : K) 1) / u ^ 2 := by
    have h := integral_fun_norm_addHaar (volume : Measure K) (fun r => (u ^ 2 + r ^ 2) ^ a)
    simp only [smul_eq_mul, nsmul_eq_mul] at h
    rw [h, ← hkdef, (integral_Ioi_pow_mul_rpow_neg hk1 hu :
      ∫ r in Ioi (0 : ℝ), r ^ (k - 1) * (u ^ 2 + r ^ 2) ^ a = _)]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
  simp only [radonTransform, vectorRieszKernel_smul_add hn]
  rw [integral_add (hA.smul_const (u • n)) hB, hodd, add_zero, integral_smul_const, hrad,
    smul_smul, Measure.real, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), ← hkdef]
  congr 1
  have hu0 : u ^ 2 ≠ 0 := by positivity
  rw [show ((finrank ℝ V : ℝ) + 1) / 2 = (k : ℝ) / 2 + 1 by rw [hd']; ring,
    show ((finrank ℝ V : ℝ) - 1) / 2 = (k : ℝ) / 2 by rw [hd']; ring, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  field_simp

/-! ## The Gegenbauer route to `R[H]` -/

/-- **[BDKD07, (5.5)]**: Rodrigues' formula for `C₁^ν`, `ν = (m − 2)/2`, `m ≥ 2`, `|t| < 1`:
`C₁^ν(t) = −(m − 2)/(m − 1) (1 − t²)^{1/2−ν} d/dt[(1 − t²)^{ν+1/2}]`. -/
theorem gegenbauerPolynomial_one_eval_eq_rodrigues {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : |t| < 1) :
    (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval t =
      -(((m : ℝ) - 2) / ((m : ℝ) - 1)) * (1 - t ^ 2) ^ (1 / 2 - ((m : ℝ) - 2) / 2) *
        deriv (fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2 + 1 / 2)) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hd := (((hasDerivAt_id t).pow 2).const_sub 1).rpow_const
    (p := ((m : ℝ) - 2) / 2 + 1 / 2) (Or.inl hpos.ne')
  simp only [Pi.pow_apply, id] at hd
  rw [hd.deriv, gegenbauerPolynomial_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have e : (1 - t ^ 2) ^ (1 / 2 - ((m : ℝ) - 2) / 2) *
      (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2 + 1 / 2 - 1) = 1 := by
    rw [← Real.rpow_add hpos, show 1 / 2 - ((m : ℝ) - 2) / 2 + (((m : ℝ) - 2) / 2 + 1 / 2 - 1) =
      0 by ring, Real.rpow_zero]
  generalize (1 - t ^ 2) ^ (1 / 2 - ((m : ℝ) - 2) / 2) = A at e ⊢
  generalize (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2 + 1 / 2 - 1) = B at e ⊢
  field_simp
  linear_combination (-2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * t) * e

/-- The integral of [BDKD07, (5.6)] for `u > 0`: `∫_u^∞ r^{−2} C₁^ν(u/r) (1 − u²/r²)^{ν−1/2} dr =
(m − 2)/((m − 1)u)`, the derivative of `(m − 2)/((m − 1)u) (1 − u²/r²)^{(m−1)/2}`. -/
theorem integral_Ioi_gegenbauer_one_of_pos {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : 0 < u) :
    ∫ r in Ioi u, (r ^ 2)⁻¹ * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (u / r) *
        (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) =
      ((m : ℝ) - 2) / (((m : ℝ) - 1) * u) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  set c : ℝ := ((m : ℝ) - 2) / (((m : ℝ) - 1) * u)
  set g : ℝ → ℝ := fun r => c * (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 1) / 2)
  have hbase : ∀ r ∈ Ioi u, 0 < 1 - u ^ 2 / r ^ 2 := fun r hr => by
    have hr : u < r := hr
    have hr0 : 0 < r := lt_trans hu hr
    have : u ^ 2 / r ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hderiv : ∀ r ∈ Ioi u, HasDerivAt g ((r ^ 2)⁻¹ *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (u / r) *
        (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2)) r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_trans hu hr).ne'
    have h1 : HasDerivAt (fun r : ℝ => 1 - u ^ 2 / r ^ 2) (2 * u ^ 2 / r ^ 3) r := by
      have := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0)).const_mul (u ^ 2) |>.const_sub 1
      convert this using 1
      · funext x; simp [div_eq_mul_inv]
      · field_simp; ring
    have h2 := (h1.rpow_const (p := ((m : ℝ) - 1) / 2) (Or.inl (hbase r hr).ne')).const_mul c
    convert h2 using 1
    rw [gegenbauerPolynomial_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      show ((m : ℝ) - 1) / 2 - 1 = ((m : ℝ) - 2) / 2 - 1 / 2 by ring]
    simp only [c]
    field_simp
  have hlim : Tendsto g atTop (𝓝 c) := by
    have h0 : Tendsto (fun r : ℝ => 1 - u ^ 2 / r ^ 2) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    rw [sub_zero] at h0
    have := ((Real.continuousAt_rpow_const 1 (((m : ℝ) - 1) / 2) (Or.inl one_ne_zero)).tendsto.comp
      h0).const_mul c
    simpa [g, Function.comp_def] using this
  have hcont : ContinuousWithinAt g (Ici u) u := by
    have hc1 : ContinuousAt (fun r : ℝ => 1 - u ^ 2 / r ^ 2) u := by
      fun_prop (disch := exact pow_ne_zero 2 hu.ne')
    have := ((Real.continuousAt_rpow_const _ (((m : ℝ) - 1) / 2) (Or.inr (by linarith))).comp
      hc1).const_mul c
    exact this.continuousWithinAt
  have hnn : ∀ r ∈ Ioi u, 0 ≤ (r ^ 2)⁻¹ *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (u / r) *
        (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) := by
    intro r hr
    have hr' : 0 < r := lt_trans hu hr
    rw [gegenbauerPolynomial_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have : 0 ≤ 2 * (((m : ℝ) - 2) / 2) * (u / r) := by
      have : 0 ≤ (m : ℝ) - 2 := by linarith
      positivity
    have := Real.rpow_nonneg (hbase r hr).le (((m : ℝ) - 2) / 2 - 1 / 2)
    positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim]
  simp [g, div_self (pow_ne_zero 2 hu.ne'), Real.zero_rpow (by linarith : ((m : ℝ) - 1) / 2 ≠ 0)]

/-- **The integral of [BDKD07, (5.6)]** for `u ≠ 0`:
`∫_{|u|}^∞ r^{−2} C₁^ν(u/r) (1 − u²/r²)^{ν−1/2} dr = (m − 2)/((m − 1)u)`; for `u < 0` by
`C₁^ν(−t) = −C₁^ν(t)`. -/
theorem integral_Ioi_gegenbauer_one {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : u ≠ 0) :
    ∫ r in Ioi |u|, (r ^ 2)⁻¹ * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (u / r) *
        (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) =
      ((m : ℝ) - 2) / (((m : ℝ) - 1) * u) := by
  rcases hu.lt_or_gt with hu | hu
  · have h := integral_Ioi_gegenbauer_one_of_pos hm (neg_pos.2 hu)
    rw [abs_of_neg hu]
    have e : ∀ r : ℝ, (r ^ 2)⁻¹ * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (u / r) *
        (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) =
        -((r ^ 2)⁻¹ * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (-u / r) *
          (1 - (-u) ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2)) := fun r => by
      simp only [gegenbauerPolynomial_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, neg_sq]
      ring
    simp_rw [e]
    rw [integral_neg, h]
    field_simp
  · rw [abs_of_pos hu]
    exact integral_Ioi_gegenbauer_one_of_pos hm hu

/-! ## The plane wave `exp(2πi⟨a, x⟩)` -/

/-- **[BDKD07, Example 6.1, (6.3)]**: the Fourier transform of the plane wave `exp(2πi⟨a, x⟩)`,
read as a tempered distribution, is `δ(y − a)`. -/
theorem fourier_eq_delta_of_isFunctionDist_exp {a : V} {T : 𝓢'(V, ℂ)}
    (hT : IsFunctionDist T fun x => Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I)) :
    𝓕 T = TemperedDistribution.delta a := by
  ext φ
  rw [TemperedDistribution.fourier_apply, hT.apply, TemperedDistribution.delta_apply]
  have h := congrArg (fun g : 𝓢(V, ℂ) => g a)
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(V, ℂ)) φ)
  rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  funext x
  rw [smul_eq_mul, real_inner_comm, SchwartzMap.fourier_coe]

/-! ## Two printed symbols of the line kernel -/

/-- `∫ sgn(q) β(q) dq > 0` for the bump `β` about `1`. -/
theorem integral_sign_mul_quarterBump_pos :
    0 < ∫ q : ℝ, q / |q| * quarterBump (1 : ℝ) q := by
  refine integral_mul_quarterBump_pos (by simp) (fun q hq => ?_) (fun q hq => ?_)
  · exact (continuousAt_id.div (continuous_abs.continuousAt) (abs_ne_zero.2 hq))
  · have h := (inner_gt_of_dist_lt (c := (1 : ℝ)) (by simp) hq).1
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at h
    rw [abs_of_pos (by linarith), div_self (by linarith)]
    norm_num

/-- **Erratum to [BDKD07, (5.11)]**: the printed `F_{s→q}[H(s)](q) = sgn(q)` for the kernel
`H = (1/π) Pv(1/s)` of the line fails; its symbol is `−i sgn(q)` (`temperedConvolve_hilbert_line`, as
the paper's own Proof 1 of Proposition 5.3 states): against `f = F⁻¹β`, `β` a bump about `1`, the
two would give `∫ sgn β = −i ∫ sgn β`, while `∫ sgn β > 0`. -/
theorem not_isFunctionDist_fourier_hilbert_line_sign_printed :
    ¬ IsFunctionDist (𝓕 ((((1 / π : ℝ) : ℂ)) • uStar ℝ 1 (-1)))
      (fun q : ℝ => ((q / |q| : ℝ) : ℂ)) := by
  intro h
  set f := 𝓕⁻ (quarterBumpSchwartz ℝ (1 : ℝ))
  have h1 := temperedConvolve_eq_fourierInv_of_isFunctionDist h f 0
  rw [temperedConvolve_hilbert_line (Module.finrank_self ℝ) 1 f 0] at h1
  have e1 := fourierInv_mul_quarterBump_zero (1 : ℝ) (fun q : ℝ => ((q / |q| : ℝ) : ℂ))
  have e2 := fourierInv_mul_quarterBump_zero (1 : ℝ)
    (fun q : ℝ => -Complex.I * ((⟪q, (1 : ℝ)⟫_ℝ / ‖q‖ : ℝ) : ℂ))
  rw [e1, e2] at h1
  have hJ := integral_sign_mul_quarterBump_pos
  set J := ∫ q : ℝ, q / |q| * quarterBump (1 : ℝ) q
  have hJ1 : ∫ q : ℝ, ((q / |q| : ℝ) : ℂ) * ((quarterBump (1 : ℝ) q : ℝ) : ℂ) = (J : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext q; push_cast; ring
  have hJ2 : ∫ q : ℝ, -Complex.I * ((⟪q, (1 : ℝ)⟫_ℝ / ‖q‖ : ℝ) : ℂ) *
      ((quarterBump (1 : ℝ) q : ℝ) : ℂ) = -Complex.I * J := by
    rw [← hJ1, ← integral_const_mul]; congr 1; funext q
    simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]; ring
  rw [hJ1, hJ2] at h1
  have := congrArg Complex.im h1
  simp at this
  linarith

/-- **Erratum to [BDKD07, (6.2)]**: the printed `F[𝓗[f]](t) = i sgn(t) F[f](t)` for `m = 1` fails;
`𝓗_{y→x} = i(H ∗ ·)`, `H = (1/π) Pv(1/t)`, has the symbol `sgn(t)` (`lineHilbert_eq_fourierInv`, as
[BDKD07, §4.1] states): against `f = F⁻¹β` at `0` the two would give `∫ sgn β = i ∫ sgn β`. -/
theorem not_forall_lineHilbert_eq_fourierInv_printed :
    ¬ ∀ (g : 𝓢(ℝ, ℂ)) (s : ℝ),
      Complex.I * temperedConvolve (((1 / π : ℝ) : ℂ) • uStar ℝ 1 (-1)) g s =
        𝓕⁻ (fun q : ℝ => Complex.I * ((q / |q| : ℝ) : ℂ) * 𝓕 g q) s := by
  intro h
  set f := 𝓕⁻ (quarterBumpSchwartz ℝ (1 : ℝ))
  have h1 := h f 0
  rw [lineHilbert_eq_fourierInv, fourierInv_mul_quarterBump_zero (1 : ℝ)
    (fun q : ℝ => ((q / |q| : ℝ) : ℂ)), fourierInv_mul_quarterBump_zero (1 : ℝ)
    (fun q : ℝ => Complex.I * ((q / |q| : ℝ) : ℂ))] at h1
  have hJ := integral_sign_mul_quarterBump_pos
  set J := ∫ q : ℝ, q / |q| * quarterBump (1 : ℝ) q
  have hJ1 : ∫ q : ℝ, ((q / |q| : ℝ) : ℂ) * ((quarterBump (1 : ℝ) q : ℝ) : ℂ) = (J : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext q; push_cast; ring
  have hJ2 : ∫ q : ℝ, Complex.I * ((q / |q| : ℝ) : ℂ) * ((quarterBump (1 : ℝ) q : ℝ) : ℂ) =
      Complex.I * J := by
    rw [← hJ1, ← integral_const_mul]; congr 1; funext q; ring
  rw [hJ1, hJ2] at h1
  have := congrArg Complex.im h1
  simp at this
  linarith

end ClassicalAnalysis
