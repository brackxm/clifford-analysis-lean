/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.EvenCliffordFourierKernel
public import CliffordAnalysis.Transform.EvenCliffordFourierClosedForms
public import CliffordAnalysis.Transform.CliffordHermiteMonogenicOperators

/-!
# Theorem 1 on Schwartz functions

[BDeSS10, §6, Theorem 1, p. 726].  For even `m ≥ 2` and `σ = ±1`,
`Transform/EvenCliffordFourierKernel.lean` proves Theorem 1 on the span `𝒟` of the Clifford–Hermite
functions.  Here it is extended to every `f ∈ 𝓢(ℝᵐ; ℂ_m)`: the Clifford–Fourier transform
`𝓕_{𝓗^σ} = exp(−iπ/2 (𝓗 + σΓ))` of `L²(ℝᵐ; ℂ_m)` is, almost everywhere, the integral transform

`𝓕_{𝓗^σ}[f](ξ) = (2π)^{−m/2} ∫_{ℝᵐ} K_σ(x, ξ) f(x) dV(x)`

with the kernel (10), proved in weak form: both sides are tested against `𝒟`.

* **The kernel** — `exists_evenCliffordFourierKernel_eq`, `K_σ = F(|x ∧ ξ|², ⟨x, ξ⟩) +
  G(|x ∧ ξ|², ⟨x, ξ⟩) (x ∧ ξ)` with real `F`, `G` (`exists_kernelOddShift_scalarBivectorKernel`,
  the `(F, G)` calculus iterated); `inner_evenCliffordFourierKernel_swap` — **the symmetry**
  `⟪K_σ(x, ξ) a, b⟫ = ⟪a, K_σ(ξ, x) b⟫`; `hasTemperateGrowth_evenCliffordFourierKernel`.
* **Self-adjointness** — `inner_evenCliffordFourierL2`, `⟪𝓕_{𝓗^σ} u, v⟫ = ⟪u, 𝓕_{𝓗^σ} v⟫`, the
  eigenvalues being `±1` for even `m` (`star_evenCliffordFourierEigen`);
  `integral_inner_evenCliffordFourierIntegral` — the integral transform is formally self-adjoint on
  `𝓢(ℝᵐ; ℂ_m)`, by Fubini (`integrable_inner_evenCliffordFourierKernel`);
  `exists_norm_evenCliffordFourierIntegral_le` — it grows at most polynomially.
* **Uniqueness** — `ae_eq_zero_of_integral_inner_gaussPoly`, from
  `ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian_weighted` of `Smooth/GaussianDensity.lean`: a
  function with `∫ |w|² e^{−|x|²/2} < ∞` orthogonal to
  every `e^{−|x|²/2} Q(√2 x)` vanishes, by the density of the polynomials in
  `L²(e^{−|x|²/2} dx)` (`Smooth/GaussianDensity.lean`).
* **Theorem 1** — `evenCliffordFourierL2_toLp_ae_eq_integral`: `𝓕_{𝓗^σ}[f] = (2π)^{−m/2} ∫ K_σ(x, ·)
  f(x) dx` almost everywhere, for every Schwartz `f`; `memLp_evenCliffordFourierIntegral`,
  `evenCliffordFourierL2_toLp_eq_toLp` — the integral is square integrable and is `𝓕_{𝓗^σ}[f]` in
  `L²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The kernel (10) is of the form `F + G (x ∧ ξ)` -/

/-- **`Q(−Γ_ξ + c)` preserves the kernels `F(|x ∧ ξ|², ⟨x, ξ⟩) + G(|x ∧ ξ|², ⟨x, ξ⟩) (x ∧ ξ)`**
with smooth `F`, `G`: the `(F, G)` calculus `kernelOddShift_succ_of_eq`, iterated. -/
theorem exists_kernelOddShift_scalarBivectorKernel (n : ℕ) (c : ℝ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ∃ F' G' : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F' ∧ ContDiff ℝ ∞ G' ∧
      kernelOddShift n c (scalarBivectorKernel (m := m) F G) = scalarBivectorKernel F' G' := by
  induction n with
  | zero => exact ⟨F, G, hF, hG, rfl⟩
  | succ n ih =>
    obtain ⟨F', G', hF', hG', hk⟩ := ih
    refine ⟨fun z => z.1 * (fderiv ℝ G' z (0, 1) - 2 * z.2 * fderiv ℝ G' z (1, 0)) -
        ((m : ℝ) - 1) * z.2 * G' z + (c + 2 * n + 1) * F' z,
      fun z => -(fderiv ℝ F' z (0, 1) - 2 * z.2 * fderiv ℝ F' z (1, 0)) - ((m : ℝ) - 2) * G' z +
        (c + 2 * n + 1) * G' z, ?_, ?_,
      kernelOddShift_succ_of_eq hk (hasFDerivAt_partials_of_contDiff hF')
        (hasFDerivAt_partials_of_contDiff hG') (fun _ => rfl) (fun _ => rfl)⟩
    · have h1 := (hG'.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := ((0, 1) : ℝ × ℝ)))
      have h2 := (hG'.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := ((1, 0) : ℝ × ℝ)))
      fun_prop
    · have h1 := (hF'.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := ((0, 1) : ℝ × ℝ)))
      have h2 := (hF'.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := ((1, 0) : ℝ × ℝ)))
      fun_prop

/-- **The kernel (10) is `F(|x ∧ ξ|², ⟨x, ξ⟩) + G(|x ∧ ξ|², ⟨x, ξ⟩) (x ∧ ξ)`** for real `F`, `G`:
the even and odd parts of `J(x ∧ ξ)` are of this form, and so is their image under `Q(−Γ_ξ + c)`. -/
theorem exists_evenCliffordFourierKernel_eq (hm : 2 ≤ m) (σ : ℝ) :
    ∃ F G : ℝ × ℝ → ℝ, evenCliffordFourierKernel m σ = scalarBivectorKernel F G := by
  have hν : -1 < fourierBesselIndex m := by
    rw [fourierBesselIndex]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨F₀, G₀, -, -, h₀⟩ := exists_kernelOddShift_scalarBivectorKernel (m := m) (m / 2 - 1) 0
    (F := fun z => besselProfile (fourierBesselIndex m) z.1) (G := 0)
    ((contDiff_besselProfile hν).comp contDiff_fst) contDiff_const
  obtain ⟨F₁, G₁, -, -, h₁⟩ := exists_kernelOddShift_scalarBivectorKernel (m := m) (m / 2 - 1) 1
    (F := 0) (G := fun z => besselProfile (fourierBesselIndex m + 1) z.1 / ((m : ℝ) - 1))
        contDiff_const
    (((contDiff_besselProfile (by linarith)).comp contDiff_fst).div_const _)
  refine ⟨fun z => evenDimConstant m * (F₀ z - σ * F₁ z),
    fun z => evenDimConstant m * (G₀ z - σ * G₁ z), funext fun p => ?_⟩
  rw [evenCliffordFourierKernel, kernelEvenPart_fourierBesselKernel,
    kernelOddPart_fourierBesselKernel, h₀, h₁]
  simp only [scalarBivectorKernel]
  rw [← map_smul, ← map_sub, ← map_smul]
  congr 1
  module

/-- The conjugate of the bivector `x ∧ ξ` is `−(x ∧ ξ)`. -/
theorem cliffordConj_euclideanWedge (x ξ : E) : cliffordConj (euclideanWedge x ξ) =
    -euclideanWedge x ξ := by
  rw [← euclideanWedge_swap, euclideanWedge_eq x ξ, euclideanWedge_eq ξ x, real_inner_comm ξ x,
    map_add, cliffordConj_mul, Algebra.algebraMap_eq_smul_one, map_smul, cliffordConj_one,
    euclideanVec, euclideanVec, cliffordConj_ι, cliffordConj_ι, neg_mul_neg]

/-- `F + G (ξ ∧ x)` is the Clifford conjugate of `F + G (x ∧ ξ)`: `|x ∧ ξ|²` and `⟨x, ξ⟩` are
symmetric, and `ξ ∧ x = −(x ∧ ξ)` is the conjugate of `x ∧ ξ`. -/
theorem scalarBivectorKernel_swap (F G : ℝ × ℝ → ℝ) (x ξ : E) :
    ∃ a : EuclideanCliffordAlgebra m, scalarBivectorKernel F G (x, ξ) = cliffordC m a ∧
      scalarBivectorKernel F G (ξ, x) = cliffordC m (cliffordConj a) := by
  refine ⟨_, rfl, ?_⟩
  simp only [scalarBivectorKernel, map_add, map_smul, cliffordConj_one, cliffordConj_euclideanWedge,
    wedgeNormSq_comm, real_inner_comm x ξ, euclideanWedge_swap x ξ]

/-- **The symmetry of the kernel (10)**: `⟪K_σ(x, ξ) a, b⟫ = ⟪a, K_σ(ξ, x) b⟫` in `ℂ_m`, since
`K_σ(ξ, x)` is the Clifford conjugate of `K_σ(x, ξ)` (`inner_cliffordMulC`). -/
theorem inner_evenCliffordFourierKernel_swap (hm : 2 ≤ m) (σ : ℝ) (x ξ : E)
    (a b : CliffordCoordVec m) :
    inner ℂ (cliffordCoordMul (evenCliffordFourierKernel m σ (x, ξ)) a) b =
      inner ℂ a (cliffordCoordMul (evenCliffordFourierKernel m σ (ξ, x)) b) := by
  obtain ⟨F, G, hK⟩ := exists_evenCliffordFourierKernel_eq hm σ
  obtain ⟨c, h1, h2⟩ := scalarBivectorKernel_swap F G x ξ
  rw [hK, h1, h2, cliffordCoordMul_cliffordC_left, cliffordCoordMul_cliffordC_left,
    inner_cliffordMulC]

/-! ## `𝓕_{𝓗^σ}` is self-adjoint for even `m` -/

/-- For even `m` and `σ = ±1` the eigenvalues `exp(−iπ/2 (s + k + σγ_{s,k}))` are real (`±1`). -/
theorem star_evenCliffordFourierEigen (hme : Even m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s k : ℕ) :
    starRingEnd ℂ (evenCliffordFourierEigen m σ s k) = evenCliffordFourierEigen m σ s k := by
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' s <;> rcases hσ with rfl | rfl
  · rw [evenCliffordFourierEigen_one_two_mul]; simp
  · rw [evenCliffordFourierEigen_neg_one_two_mul]; simp
  · rw [evenCliffordFourierEigen_one_two_mul_add_one, neg_pow Complex.I, hme.neg_one_pow, one_mul,
      complex_I_pow_of_even hme]
    simp
  · rw [evenCliffordFourierEigen_neg_one_two_mul_add_one, complex_I_pow_of_even hme]
    simp

/-- **`𝓕_{𝓗^σ}` is self-adjoint on `L²(ℝᵐ; ℂ_m)`** for even `m` and `σ = ±1`:
`⟪𝓕_{𝓗^σ} u, v⟫ = ⟪u, 𝓕_{𝓗^σ} v⟫`, a multiplier of the Clifford–Hermite Hilbert sum by real
numbers. -/
theorem inner_evenCliffordFourierL2 (hme : Even m) (hm : 0 < m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (u v : ComplexCliffordL2 m) :
    inner ℂ (evenCliffordFourierL2 hm σ u) v = inner ℂ u (evenCliffordFourierL2 hm σ v) := by
  simp only [evenCliffordFourierL2, cliffordSpectralExp]
  rw [inner_hilbertSumMultiplier _ _ fun i => by
    rw [RCLike.norm_conj]; exact (norm_cexp_neg_I_mul _).le]
  congr 2
  refine continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm)
    fun i w hw => ?_
  rw [hilbertSumMultiplier_of_mem _ _ hw, hilbertSumMultiplier_of_mem _ _ hw]
  exact congrArg (· • w) (star_evenCliffordFourierEigen hme hσ i.1 i.2)

/-! ## The integral transform on Schwartz functions -/

/-- The kernel (10) has temperate growth. -/
theorem hasTemperateGrowth_evenCliffordFourierKernel (hm : 2 ≤ m) (σ : ℝ) :
    (evenCliffordFourierKernel m σ).HasTemperateGrowth := by
  have hJ := hasTemperateGrowth_fourierBesselKernel (m := m) hm
  have h0 := hasTemperateGrowth_kernelOddShift (m / 2 - 1) 0 (hasTemperateGrowth_kernelEvenPart hJ)
  have h1 := hasTemperateGrowth_kernelOddShift (m / 2 - 1) 1 (hasTemperateGrowth_kernelOddPart hJ)
  exact (Function.HasTemperateGrowth.const _).fun_smul
    (h0.fun_sub ((Function.HasTemperateGrowth.const σ).fun_smul h1))

/-- The integral transform with the kernel (10) as a kernel integral. -/
theorem evenCliffordFourierIntegral_eq_kernelIntegral (σ : ℝ) (f : E → CliffordCoordVec m) :
    evenCliffordFourierIntegral m σ f =
      fourierBesselConst m •
        kernelIntegral (cliffordCoordMulR m) (evenCliffordFourierKernel m σ) f :=
  rfl

/-- The integral transform of a Schwartz function with the kernel (10) is continuous. -/
theorem continuous_evenCliffordFourierIntegral (hm : 2 ≤ m) (σ : ℝ) (f : CliffordSchwartz m) :
    Continuous (evenCliffordFourierIntegral m σ f) := by
  rw [evenCliffordFourierIntegral_eq_kernelIntegral]
  exact (continuous_kernelIntegral _ (hasTemperateGrowth_evenCliffordFourierKernel hm σ)
    f).const_smul _

/-- **The integral transform of a Schwartz function grows at most polynomially**:
`|(2π)^{−m/2} ∫ K_σ(x, ξ) f(x) dx| ≤ C (1 + |ξ|)ᴺ`. -/
theorem exists_norm_evenCliffordFourierIntegral_le (hm : 2 ≤ m) (σ : ℝ) (f : CliffordSchwartz m) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξ, ‖evenCliffordFourierIntegral m σ f ξ‖ ≤ C * (1 + ‖ξ‖) ^ N := by
  obtain ⟨N, C, hC, hK⟩ := exists_norm_kernel_le (hasTemperateGrowth_evenCliffordFourierKernel hm σ)
  set I := ∫ x, (1 + ‖x‖) ^ N * ‖f x‖
  have hI : 0 ≤ I := integral_nonneg fun x => by positivity
  refine ⟨N, |fourierBesselConst m| * (‖cliffordCoordMulR m‖ * C * I), by positivity, fun ξ => ?_⟩
  rw [evenCliffordFourierIntegral_eq_kernelIntegral, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_assoc]
  gcongr
  calc ‖kernelIntegral (cliffordCoordMulR m) (evenCliffordFourierKernel m σ) f ξ‖
      ≤ ∫ x, ‖cliffordCoordMulR m‖ * C * (1 + ‖ξ‖) ^ N * ((1 + ‖x‖) ^ N * ‖f x‖) :=
        norm_integral_le_of_norm_le ((f.integrable_one_add_norm_pow_mul N).const_mul _)
          (Filter.Eventually.of_forall fun x => norm_kernel_integrand_le _ hK f x ξ)
    _ = ‖cliffordCoordMulR m‖ * C * I * (1 + ‖ξ‖) ^ N := by
        rw [integral_const_mul]; ring

/-- `(x, ξ) ↦ ⟪K_σ(x, ξ) f(x), g(ξ)⟫` is integrable on `ℝᵐ × ℝᵐ` for Schwartz `f`, `g`. -/
theorem integrable_inner_evenCliffordFourierKernel (hm : 2 ≤ m) (σ : ℝ) (f g : CliffordSchwartz m) :
    Integrable (Function.uncurry fun x ξ =>
      inner ℂ (cliffordCoordMul (evenCliffordFourierKernel m σ (x, ξ)) (f x)) (g ξ))
      ((volume : Measure E).prod volume) := by
  have hKt := hasTemperateGrowth_evenCliffordFourierKernel (m := m) hm σ
  obtain ⟨N, C, -, hK⟩ := exists_norm_kernel_le hKt
  have hb := ((f.integrable_one_add_norm_pow_mul N).const_mul (‖cliffordCoordMulR m‖ * C)).mul_prod
    (g.integrable_one_add_norm_pow_mul N)
  refine hb.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact ((cliffordCoordMulR m).continuous₂.comp (hKt.1.continuous.prodMk
      (f.continuous.comp continuous_fst))).inner (g.continuous.comp continuous_snd)
  · obtain ⟨x, ξ⟩ := p
    calc ‖inner ℂ (cliffordCoordMul (evenCliffordFourierKernel m σ (x, ξ)) (f x)) (g ξ)‖
        ≤ ‖cliffordCoordMulR m (evenCliffordFourierKernel m σ (x, ξ)) (f x)‖ * ‖g ξ‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖cliffordCoordMulR m‖ * C * (1 + ‖ξ‖) ^ N * ((1 + ‖x‖) ^ N * ‖f x‖) * ‖g ξ‖ := by
          gcongr; exact norm_kernel_integrand_le _ hK f x ξ
      _ = _ := by ring

/-- **The integral transform with the kernel (10) is formally self-adjoint**: for Schwartz `f`, `g`,
`∫ ⟪𝓕_σ f, g⟫ = ∫ ⟪f, 𝓕_σ g⟫`, by Fubini and the symmetry of the kernel. -/
theorem integral_inner_evenCliffordFourierIntegral (hm : 2 ≤ m) (σ : ℝ) (f g : CliffordSchwartz m) :
    ∫ ξ, inner ℂ (evenCliffordFourierIntegral m σ f ξ) (g ξ) =
      ∫ x, inner ℂ (f x) (evenCliffordFourierIntegral m σ g x) := by
  have hKt := hasTemperateGrowth_evenCliffordFourierKernel (m := m) hm σ
  have hl : ∀ ξ, inner ℂ (evenCliffordFourierIntegral m σ f ξ) (g ξ) =
      (fourierBesselConst m : ℂ) *
        ∫ x, inner ℂ (cliffordCoordMul (evenCliffordFourierKernel m σ (x, ξ)) (f x)) (g ξ) :=
      fun ξ => by
    have hi : Integrable fun x =>
        cliffordCoordMul (evenCliffordFourierKernel m σ (x, ξ)) (f x) := by
      simpa only [cliffordCoordMulR_apply] using integrable_kernel (cliffordCoordMulR m) hKt f ξ
    rw [evenCliffordFourierIntegral, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
      inner_integral_left_eq_integral_inner hi]
  have hr : ∀ x, inner ℂ (f x) (evenCliffordFourierIntegral m σ g x) =
      (fourierBesselConst m : ℂ) *
        ∫ ξ, inner ℂ (cliffordCoordMul (evenCliffordFourierKernel m σ (x, ξ)) (f x)) (g ξ) :=
      fun x => by
    have hi : Integrable fun ξ =>
        cliffordCoordMul (evenCliffordFourierKernel m σ (ξ, x)) (g ξ) := by
      simpa only [cliffordCoordMulR_apply] using integrable_kernel (cliffordCoordMulR m) hKt g x
    rw [evenCliffordFourierIntegral, ← Complex.coe_smul, inner_smul_right, ← integral_inner hi]
    simp only [inner_evenCliffordFourierKernel_swap hm σ]
  simp only [hl, hr]
  rw [integral_const_mul, integral_const_mul,
    integral_integral_swap (integrable_inner_evenCliffordFourierKernel hm σ f g)]

/-! ## Uniqueness through the Clifford–Hermite span -/

/-- **A `ℂ_m`-valued `w` with `∫ |w|² e^{−|x|²/2} < ∞` orthogonal to every `e^{−|x|²/2} Q(√2 x)`
vanishes**, coordinate by coordinate. -/
theorem ae_eq_zero_of_integral_inner_gaussPoly {w : E → CliffordCoordVec m}
    (hwm : AEStronglyMeasurable w volume)
    (hw : Integrable fun x => Real.exp (-(‖x‖ ^ 2) / 2) * ‖w x‖ ^ 2)
    (hi : ∀ Q : CliffordPolynomial m, Integrable fun x => inner ℂ (gaussPoly m Q x) (w x))
    (h : ∀ Q : CliffordPolynomial m, ∫ x, inner ℂ (gaussPoly m Q x) (w x) = 0) :
    w =ᵐ[volume] 0 := by
  have hpt : ∀ (A : Finset (Fin m)) (p : MvPolynomial (Fin m) ℝ) (x : E),
      inner ℂ (gaussPoly m (CliffordPolynomial.tmul (euclideanCliffordBasis m A) p) x) (w x) =
        ((MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) * w x A :=
    fun A p x => by
      rw [gaussPoly_tmul_basis_apply, inner_smul_left, EuclideanSpace.inner_single_left,
        Complex.conj_ofReal, map_one, one_mul]
  have hA : ∀ A : Finset (Fin m), (fun x => w x A) =ᵐ[volume] 0 := by
    intro A
    have hAm : AEStronglyMeasurable (fun x => w x A) volume :=
      (EuclideanSpace.proj A : CliffordCoordVec m →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hwm
    refine ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian_weighted hAm
      (hw.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)) (fun p => ?_) (fun p => ?_)
    · exact (by fun_prop : Continuous fun x : E =>
        Real.exp (-(‖x‖ ^ 2) / 2)).aestronglyMeasurable.mul (hAm.norm.pow 2)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sq_nonneg _)]
      gcongr
      exact PiLp.norm_apply_le (w x) A
    · simpa only [hpt] using hi (CliffordPolynomial.tmul (euclideanCliffordBasis m A) p)
    · simpa only [hpt] using h (CliffordPolynomial.tmul (euclideanCliffordBasis m A) p)
  filter_upwards [ae_all_iff.2 hA] with x hx
  ext A
  exact hx A

/-! ## Theorem 1 on `𝓢(ℝᵐ; ℂ_m)` -/

/-- **[BDeSS10, §6, Theorem 1, p. 726] on all Schwartz functions**: for even `m ≥ 2`, `σ = ±1` and
`f ∈ 𝓢(ℝᵐ; ℂ_m)`, `𝓕_{𝓗^σ}[f](ξ) = (2π)^{−m/2} ∫ K_σ(x, ξ) f(x) dx` for almost every `ξ`.  The
difference `w` of the two sides has `∫ |w|² e^{−|ξ|²/2} < ∞` (the integral grows polynomially) and
is orthogonal to `𝒟`: for `g ∈ 𝒟`, `⟪𝓕f, g⟫ = ⟪f, 𝓕g⟫` (`inner_evenCliffordFourierL2`),
`𝓕g = 𝓕_σ g` on `𝒟` (`evenCliffordFourierSeries_apply_eq_integral`) and `∫ ⟪f, 𝓕_σ g⟫ =
∫ ⟪𝓕_σ f, g⟫` (`integral_inner_evenCliffordFourierIntegral`). -/
theorem evenCliffordFourierL2_toLp_ae_eq_integral (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz m) :
    (evenCliffordFourierL2 (two_pos.trans_le hm) σ (f.toLp 2) : E → CliffordCoordVec m)
      =ᵐ[volume] evenCliffordFourierIntegral m σ f := by
  have hm0 : 0 < m := two_pos.trans_le hm
  set u := evenCliffordFourierL2 hm0 σ (f.toLp 2) with hu
  set V := evenCliffordFourierIntegral m σ f
  have hVc : Continuous V := continuous_evenCliffordFourierIntegral hm σ f
  obtain ⟨N, C, -, hV⟩ := exists_norm_evenCliffordFourierIntegral_le hm σ f
  have hu2 : Integrable fun x => ‖(u : E → CliffordCoordVec m) x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hg := (ClassicalAnalysis.gaussianSchwartz E).integrable_one_add_norm_pow_mul (2 * N)
  simp only [ClassicalAnalysis.gaussianSchwartz_apply, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hg
  have hi1 : ∀ Q : CliffordPolynomial m,
      Integrable fun x => inner ℂ (gaussPoly m Q x) ((u : E → CliffordCoordVec m) x) := fun Q =>
    (L2.integrable_inner ((gaussPoly m Q).toLp 2) u).congr (by
      filter_upwards [SchwartzMap.coeFn_toLp (gaussPoly m Q) 2 volume] with x hx
      rw [hx])
  have hi2 : ∀ Q : CliffordPolynomial m, Integrable fun x => inner ℂ (gaussPoly m Q x) (V x) :=
    fun Q => (((gaussPoly m Q).integrable_one_add_norm_pow_mul N).const_mul C).mono'
      ((gaussPoly m Q).continuous.inner hVc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        calc ‖inner ℂ (gaussPoly m Q x) (V x)‖ ≤ ‖gaussPoly m Q x‖ * ‖V x‖ := norm_inner_le_norm _ _
          _ ≤ ‖gaussPoly m Q x‖ * (C * (1 + ‖x‖) ^ N) := by gcongr; exact hV x
          _ = _ := by ring)
  have hw0 : (fun x => (u : E → CliffordCoordVec m) x - V x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_inner_gaussPoly
      ((Lp.aestronglyMeasurable u).sub hVc.aestronglyMeasurable) ?_ (fun Q => ?_) (fun Q => ?_)
    · refine ((hu2.const_mul 2).add (hg.const_mul (2 * C ^ 2))).mono' ?_
        (Filter.Eventually.of_forall fun x => ?_)
      · exact (by fun_prop : Continuous fun x : E =>
          Real.exp (-(‖x‖ ^ 2) / 2)).aestronglyMeasurable.mul
            (((Lp.aestronglyMeasurable u).sub hVc.aestronglyMeasurable).norm.pow 2)
      · have e0 := (Real.exp_pos (-(‖x‖ ^ 2) / 2)).le
        have e1 : Real.exp (-(‖x‖ ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := sq_nonneg ‖x‖; linarith)
        have hV2 : ‖V x‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ (2 * N) := by
          rw [pow_mul', ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hV x) 2
        have hs : ‖(u : E → CliffordCoordVec m) x - V x‖ ^ 2 ≤
            2 * ‖(u : E → CliffordCoordVec m) x‖ ^ 2 + 2 * ‖V x‖ ^ 2 := by
          have := norm_sub_le ((u : E → CliffordCoordVec m) x) (V x)
          nlinarith [norm_nonneg ((u : E → CliffordCoordVec m) x - V x),
            sq_nonneg (‖(u : E → CliffordCoordVec m) x‖ - ‖V x‖)]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (sq_nonneg _)]
        calc Real.exp (-(‖x‖ ^ 2) / 2) * ‖(u : E → CliffordCoordVec m) x - V x‖ ^ 2
            ≤ Real.exp (-(‖x‖ ^ 2) / 2) * (2 * ‖(u : E → CliffordCoordVec m) x‖ ^ 2 +
                2 * (C ^ 2 * (1 + ‖x‖) ^ (2 * N))) := by gcongr; linarith
          _ ≤ 2 * ‖(u : E → CliffordCoordVec m) x‖ ^ 2 +
                2 * C ^ 2 * ((1 + ‖x‖) ^ (2 * N) * Real.exp (-‖x‖ ^ 2 / 2)) := by
              have h1 : 0 ≤ ‖(u : E → CliffordCoordVec m) x‖ ^ 2 := sq_nonneg _
              have h2 : 0 ≤ C ^ 2 * (1 + ‖x‖) ^ (2 * N) := by positivity
              nlinarith [mul_le_mul_of_nonneg_right e1 h1, mul_nonneg e0 h2]
    · exact ((hi1 Q).sub (hi2 Q)).congr
        (Filter.Eventually.of_forall fun x => (inner_sub_right _ _ _).symm)
    · have hφ := gaussPoly_mem_cliffordHermiteSpan hm0 Q
      have e1 : ∫ x, inner ℂ (gaussPoly m Q x) ((u : E → CliffordCoordVec m) x) =
          inner ℂ ((gaussPoly m Q).toLp 2) u := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [SchwartzMap.coeFn_toLp (gaussPoly m Q) 2 volume] with x hx
        rw [hx]
      have e2 : inner ℂ ((gaussPoly m Q).toLp 2) u = ∫ x, inner ℂ (gaussPoly m Q x) (V x) := by
        rw [hu, ← inner_evenCliffordFourierL2 hme hm0 hσ, ← toLp_evenCliffordFourierSeries hm0 σ hφ,
          SchwartzMap.inner_toL2_toL2_eq _ _ volume]
        simp_rw [evenCliffordFourierSeries_apply_eq_integral hme hm hσ hφ]
        exact integral_inner_evenCliffordFourierIntegral hm σ _ f
      simp only [inner_sub_right]
      rw [integral_sub (hi1 Q) (hi2 Q), e1, e2, sub_self]
  filter_upwards [hw0] with x hx
  exact sub_eq_zero.1 hx

/-- The integral transform of a Schwartz function with the kernel (10) is square integrable. -/
theorem memLp_evenCliffordFourierIntegral (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz m) :
    MemLp (evenCliffordFourierIntegral m σ f) 2 volume :=
  (Lp.memLp _).ae_eq (evenCliffordFourierL2_toLp_ae_eq_integral hme hm hσ f)

/-- **Theorem 1 in `L²`**: `𝓕_{𝓗^σ}[f]` is the class of `ξ ↦ (2π)^{−m/2} ∫ K_σ(x, ξ) f(x) dx`. -/
theorem evenCliffordFourierL2_toLp_eq_toLp (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz m) :
    evenCliffordFourierL2 (two_pos.trans_le hm) σ (f.toLp 2) =
      (memLp_evenCliffordFourierIntegral hme hm hσ f).toLp _ :=
  Lp.ext ((evenCliffordFourierL2_toLp_ae_eq_integral hme hm hσ f).trans (MemLp.coeFn_toLp _).symm)

end CliffordAnalysis
