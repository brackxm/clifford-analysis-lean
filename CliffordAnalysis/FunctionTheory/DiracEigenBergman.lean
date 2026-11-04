/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.PolymonogenicBergmanModule

/-!
# Square-integrable eigenfunctions of the Dirac operator

[BSVA, §1]: for `λ ∈ ℝ` and an open `Ω ⊆ ℝⁿ`, `WL₂(Ω)` is the set of `f : Ω → ℝ_n` with
`∂ₓ f = λ f` in `Ω` and `f ∈ L₂(Ω)` (`IsDiracEigenL2`), `∂ₓ = ∑ eⱼ∂ⱼ` (`smoothDirac`), with the
norm `‖f‖ = (∫_Ω |f|²)^{1/2}` (`diracEigenNorm`). Point evaluation is bounded:
`|f(t)| ≤ C ‖f‖` for `B̄(t, r) ⊆ Ω`, `C` depending on `r` and `λ` (`norm_le_diracEigenNorm`,
[BSVA, Theorem 1.1]), and uniformly on compact subsets of `Ω` (`exists_norm_le_diracEigenNorm`,
Theorem 1.2); `WL₂(Ω)` is complete (`exists_tendsto_diracEigenNorm`), so its functions vanishing
off `Ω` form a real Hilbert space `DiracEigenSpace μ hΩ` and a left `ℝ_m`-module through
`a · f = f ā`, on which `(f, g) = ∫_Ω \overline{f} g` (`diracEigenInner`) is a Clifford inner
product (`DiracEigenSpace.isCliffordInner`); the Riesz theorem of
`Polynomial/CliffordHilbertModule.lean` then gives the reproducing kernel
(`exists_diracEigenKernel`, Theorem 1.3), as for [DB78] in
`FunctionTheory/PolymonogenicBergmanModule.lean`. On `ℝⁿ` with the weight `e^{−|x|²/2}`
(`IsDiracEigenGaussL2`, `diracEigenGaussNorm`) point evaluation is bounded too
(`norm_le_diracEigenGaussNorm`), from Theorem 1.1 on a ball, where the weight is bounded below;
pointwise limits, Theorem 1.3 on unit balls and Fatou make it complete
(`exists_tendsto_diracEigenGaussNorm`), and the Riesz theorem gives its reproducing kernel for
`(f, g) = ∫ e^{−r²/2} \overline{f} g` (`exists_diracEigenGaussKernel`, Theorem 2.1). Point
evaluation is bounded for polymonogenic functions, `∂ₓ^p f = 0`, `m ≥ 2`
(`norm_le_diracEigenGaussNorm_of_polymonogenic`, Theorem 3.1): a `C^p` such `f` is smooth and
polyharmonic ([BCRS89, §2]), reproduced by a bounded radial kernel supported in the unit ball
(`Harmonic/PolyharmonicConvergence.lean`), and `∫_B |f| ≤ (vol B)^{1/2}(∫_B |f|²)^{1/2}`
(`integral_le_sqrt_mul_sqrt`).

The proof is not the paper's, which uses the Cauchy formula with the Bessel kernel `E_λ`: the lift
`F(x₀, x) = e^{−λx₀} f(x)` (`diracEigenLift`) satisfies `(∂₀ + ∂ₓ) F = e^{−λx₀}(−λf + ∂ₓf) = 0`
(`ckPointDirac_diracEigenLift`), so it is monogenic for the CK operator of
`FunctionTheory/PolymonogenicBergmanModule.lean` on the cylinder `]−(r+1), r+1[ × Ω`
(`diracEigenLiftDomain`), where its `L₂` norm is `(∫ e^{−2λx₀} dx₀)^{1/2} ‖f‖`
(`ckBergmanNorm_diracEigenLift`), and [DB78, Theorem 3.2] bounds `F(0, t) = f(t)`. For the
completeness the lifts of a Cauchy sequence are Cauchy in `ML²₁` of the cylinder, whose limit
[DB78, Theorem 3.3] is again a lift `e^{−λx₀} g(x)`, the pointwise limit; `g` is an eigenfunction
since `(∂₀ + ∂ₓ)` kills the limit, and square-integrable by Fubini.

The paper's own statements: `Literature/BrackxEtAl1994BergmanKernels.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **`WL₂(Ω)`** [BSVA, §1]: `f` is `C¹` in `Ω`, `∂ₓ f = λ f` in `Ω`, and `f ∈ L₂(Ω)`. -/
def IsDiracEigenL2 (μ : ℝ) (Ω : Set (EuclideanPoint n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) Ω ∧ EqOn (smoothDirac f) (fun x => μ • f x) Ω ∧
    Integrable (fun x => ‖CliffordSelf.ofCl (f x)‖ ^ 2) (volume.restrict Ω)

/-- The norm of `L₂(Ω)`, `‖f‖ = (∫_Ω |f|²)^{1/2}`. -/
def diracEigenNorm (Ω : Set (EuclideanPoint n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : ℝ :=
  √(∫ x in Ω, ‖CliffordSelf.ofCl (f x)‖ ^ 2)

/-- The lift `F(x₀, x) = e^{−λx₀} f(x)` to `ℝ^{n+1}`. -/
def diracEigenLift (μ : ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
  fun y => Real.exp (-(μ * y 0)) • f (Fin.tail y)

/-- The cylinder `]−(r+1), r+1[ × Ω`. -/
def diracEigenLiftDomain (r : ℝ) (Ω : Set (EuclideanPoint n)) : Set (EuclideanPoint (n + 1)) :=
  {y | |y 0| < r + 1 ∧ Fin.tail y ∈ Ω}

theorem contDiff_fin_tail : ContDiff ℝ ∞ (fun y : EuclideanPoint (n + 1) => Fin.tail y) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) i.succ

theorem isOpen_diracEigenLiftDomain {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (r : ℝ) :
    IsOpen (diracEigenLiftDomain r Ω) :=
  (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
    (hΩ.preimage contDiff_fin_tail.continuous)

theorem euclideanClosedBall_subset_diracEigenLiftDomain {Ω : Set (EuclideanPoint n)} {r : ℝ}
    {t : EuclideanPoint n} (h : euclideanClosedBall t r ⊆ Ω) :
    euclideanClosedBall (Fin.cons 0 t) r ⊆ diracEigenLiftDomain r Ω := by
  intro y hy
  simp only [euclideanClosedBall, mem_ofPred_eq] at hy
  have hsq : euclideanNormSq (y - Fin.cons 0 t) =
      y 0 ^ 2 + euclideanNormSq (Fin.tail y - t) := by
    simp [euclideanNormSq, Fin.sum_univ_succ, Fin.tail]
  have hr : 0 ≤ r := (euclideanNorm_nonneg _).trans hy
  refine ⟨?_, h ?_⟩
  · have : |y 0| ≤ euclideanNorm (y - Fin.cons 0 t) := by
      rw [euclideanNorm, hsq, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _))
    linarith
  · simp only [euclideanClosedBall, mem_ofPred_eq]
    refine le_trans ?_ hy
    rw [euclideanNorm, euclideanNorm, hsq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- `Fin.tail` as a continuous linear map. -/
def finTailCLM (n : ℕ) : EuclideanPoint (n + 1) →L[ℝ] EuclideanPoint n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 1) => ℝ) i.succ

theorem finTailCLM_apply (y : EuclideanPoint (n + 1)) : finTailCLM n y = Fin.tail y := rfl

/-- **`(∂₀ + ∂ₓ)(e^{−λx₀} f(x)) = e^{−λx₀}(∂ₓf(x) − λf(x))`**. -/
theorem ckPointDirac_diracEigenLift (μ : ℝ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun x => 𝔈 n (f x)) (Fin.tail y)) :
    ckPointDirac (diracEigenLift μ f) y =
      Real.exp (-(μ * y 0)) • (smoothDirac f (Fin.tail y) - μ • f (Fin.tail y)) := by
  have hφ : HasFDerivAt (fun y : EuclideanPoint (n + 1) => Real.exp (-(μ * y 0)))
      (Real.exp (-(μ * y 0)) • (-(μ • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) => ℝ) 0))) y :=
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt).const_smul
      μ).neg).exp
  have hH : HasFDerivAt (fun y => 𝔈 n (f (Fin.tail y)))
      ((fderiv ℝ (fun x => 𝔈 n (f x)) (Fin.tail y)).comp (finTailCLM n)) y :=
    hf.hasFDerivAt.comp y (finTailCLM n).hasFDerivAt
  have hG : HasFDerivAt (fun y => 𝔈 n (diracEigenLift μ f y))
      (Real.exp (-(μ * y 0)) • (fderiv ℝ (fun x => 𝔈 n (f x)) (Fin.tail y)).comp (finTailCLM n) +
        (Real.exp (-(μ * y 0)) • (-(μ • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (n + 1) => ℝ) 0))).smulRight (𝔈 n (f (Fin.tail y)))) y := by
    have := hφ.smul hH
    simp only [diracEigenLift, map_smul]
    exact this
  have hpart : ∀ j, ckPartial j (diracEigenLift μ f) y = (𝔈 n).symm
      (Real.exp (-(μ * y 0)) • fderiv ℝ (fun x => 𝔈 n (f x)) (Fin.tail y)
          (Fin.tail (standardBasisVector j)) +
        (Real.exp (-(μ * y 0)) * -(μ * standardBasisVector j 0)) • 𝔈 n (f (Fin.tail y))) :=
    fun j => by
      rw [ckPartial, hG.fderiv]
      simp [finTailCLM_apply, smul_eq_mul]
  have h0 : Fin.tail (standardBasisVector (0 : Fin (n + 1))) = 0 := by
    funext i; simp [Fin.tail, standardBasisVector]
  have hs : ∀ i : Fin n, Fin.tail (standardBasisVector i.succ) = Pi.single i 1 := fun i => by
    funext k; simp [Fin.tail, standardBasisVector, Pi.single_apply]
  simp only [ckPointDirac, hpart, h0, hs, map_zero, smul_zero, zero_add]
  simp [standardBasisVector, smoothDirac, smoothPartial_eq_fderiv _ hf, smul_sub,
    Finset.smul_sum]
  rw [mul_smul]
  abel

/-- `x ↦ (x₀, (x₁, …, xₙ))`, measure preserving. -/
theorem measurePreserving_piFinSuccAbove_zero :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) volume
      (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0

theorem piFinSuccAbove_zero_apply (y : EuclideanPoint (n + 1)) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 y = (y 0, Fin.tail y) := by
  simp [MeasurableEquiv.piFinSuccAbove]

theorem diracEigenLiftDomain_eq (r : ℝ) (Ω : Set (EuclideanPoint n)) :
    diracEigenLiftDomain r Ω = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 ⁻¹'
      (Ioo (-(r + 1)) (r + 1) ×ˢ Ω) := by
  ext y
  simp [diracEigenLiftDomain, abs_lt]

/-- `|F(x₀, x)|² = e^{−2λx₀} |f(x)|²`. -/
theorem norm_ckSelf_diracEigenLift_sq (μ : ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint (n + 1)) :
    ‖ckSelf (diracEigenLift μ f) 0 y‖ ^ 2 =
      Real.exp (-(μ * y 0)) ^ 2 * ‖CliffordSelf.ofCl (f (Fin.tail y))‖ ^ 2 := by
  have : ckSelf (diracEigenLift μ f) 0 y =
      Real.exp (-(μ * y 0)) • CliffordSelf.ofCl (f (Fin.tail y)) := rfl
  rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem integrableOn_exp_sq (μ r : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-(μ * s)) ^ 2) (Ioo (-(r + 1)) (r + 1)) :=
  ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(μ * s)) ^ 2).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

/-- `∫_{]−(r+1), r+1[ × Ω} |F|² = (∫ e^{−2λx₀} dx₀) ∫_Ω |f|²`, and `|F|²` is integrable. -/
theorem integral_ckSelf_diracEigenLift (μ r : ℝ) {Ω : Set (EuclideanPoint n)}
    (hΩm : MeasurableSet Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : Integrable (fun x => ‖CliffordSelf.ofCl (f x)‖ ^ 2) (volume.restrict Ω)) :
    Integrable (fun y => ‖ckSelf (diracEigenLift μ f) 0 y‖ ^ 2)
        (volume.restrict (diracEigenLiftDomain r Ω)) ∧
      ∫ y in diracEigenLiftDomain r Ω, ‖ckSelf (diracEigenLift μ f) 0 y‖ ^ 2 =
        (∫ s in Ioo (-(r + 1)) (r + 1), Real.exp (-(μ * s)) ^ 2) *
          ∫ x in Ω, ‖CliffordSelf.ofCl (f x)‖ ^ 2 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  set g : ℝ × EuclideanPoint n → ℝ := fun p =>
    Real.exp (-(μ * p.1)) ^ 2 * ‖CliffordSelf.ofCl (f p.2)‖ ^ 2
  have hfun : (fun y => ‖ckSelf (diracEigenLift μ f) 0 y‖ ^ 2) = g ∘ e := by
    funext y
    simp only [Function.comp, g, norm_ckSelf_diracEigenLift_sq, e, piFinSuccAbove_zero_apply]
  have hS : MeasurableSet (Ioo (-(r + 1)) (r + 1) ×ˢ Ω) := measurableSet_Ioo.prod hΩm
  have hres : (volume.prod volume).restrict (Ioo (-(r + 1)) (r + 1) ×ˢ Ω) =
      (volume.restrict (Ioo (-(r + 1)) (r + 1))).prod (volume.restrict Ω) :=
    (Measure.prod_restrict _ _).symm
  rw [hfun, diracEigenLiftDomain_eq]
  refine ⟨?_, ?_⟩
  · refine (measurePreserving_piFinSuccAbove_zero.integrableOn_comp_preimage
      e.measurableEmbedding).2 ?_
    rw [IntegrableOn, hres]
    exact Integrable.mul_prod (integrableOn_exp_sq μ r) hf
  · change ∫ y in e ⁻¹' (Ioo (-(r + 1)) (r + 1) ×ˢ Ω), g (e y) = _
    rw [measurePreserving_piFinSuccAbove_zero.setIntegral_preimage_emb e.measurableEmbedding,
      hres]
    exact integral_prod_mul (fun s : ℝ => Real.exp (-(μ * s)) ^ 2)
      (fun x => ‖CliffordSelf.ofCl (f x)‖ ^ 2)

/-- The lift of an eigenfunction in `WL₂(Ω)` is in `ML²₁` of the cylinder. -/
theorem IsDiracEigenL2.isCKBergman {μ r : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f) :
    IsCKBergman 1 (diracEigenLiftDomain r Ω) (diracEigenLift μ f) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ 1 (fun y => 𝔈 n (f (Fin.tail y))) (diracEigenLiftDomain r Ω) :=
      hf.1.comp (contDiff_fin_tail.contDiffOn.of_le (by norm_cast)) fun y hy => hy.2
    have h2 : ContDiffOn ℝ 1 (fun y : EuclideanPoint (n + 1) => Real.exp (-(μ * y 0)))
        (diracEigenLiftDomain r Ω) := by fun_prop
    have := h2.smul h1
    simp only [diracEigenLift, map_smul]
    exact this
  · intro y hy
    have hd : DifferentiableAt ℝ (fun x => 𝔈 n (f x)) (Fin.tail y) :=
      (hf.1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hy.2)
    rw [Function.iterate_one, ckPointDirac_diracEigenLift μ hd, hf.2.1 hy.2, sub_self, smul_zero]
    rfl
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact (integral_ckSelf_diracEigenLift μ r hΩ.measurableSet hf.2.2).1

/-- `‖F‖ = (∫ e^{−2λx₀} dx₀)^{1/2} ‖f‖` on the cylinder. -/
theorem ckBergmanNorm_diracEigenLift {μ r : ℝ} {Ω : Set (EuclideanPoint n)} (hΩm : MeasurableSet Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : Integrable (fun x => ‖CliffordSelf.ofCl (f x)‖ ^ 2) (volume.restrict Ω)) :
    ckBergmanNorm 1 (diracEigenLiftDomain r Ω) (diracEigenLift μ f) =
      √(∫ s in Ioo (-(r + 1)) (r + 1), Real.exp (-(μ * s)) ^ 2) * diracEigenNorm Ω f := by
  have hK : 0 ≤ ∫ s in Ioo (-(r + 1)) (r + 1), Real.exp (-(μ * s)) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun s _ => sq_nonneg _
  rw [ckBergmanNorm, diracEigenNorm, ← Real.sqrt_mul hK,
    ← (integral_ckSelf_diracEigenLift μ r hΩm hf).2]
  simp only [Finset.sum_range_one]

/-- **[BSVA, Theorem 1.1]**: point evaluation is bounded on `WL₂(Ω)`: `|f(t)| ≤ C ‖f‖` for
`B̄(t, r) ⊆ Ω`, with `C` depending only on `r` and `λ`. -/
theorem norm_le_diracEigenNorm (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (μ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ {t : EuclideanPoint n}, euclideanClosedBall t r ⊆ Ω →
      ∀ {f : EuclideanPoint n → EuclideanCliffordAlgebra n}, IsDiracEigenL2 μ Ω f →
        ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenNorm Ω f := by
  obtain ⟨C, hC⟩ := norm_le_ckBergmanNorm (k := 1) one_pos hn
    (isOpen_diracEigenLiftDomain hΩ r) hr
  refine ⟨C * √(∫ s in Ioo (-(r + 1)) (r + 1), Real.exp (-(μ * s)) ^ 2), fun {t} ht {f} hf => ?_⟩
  have h := hC (euclideanClosedBall_subset_diracEigenLiftDomain ht) (hf.isCKBergman hΩ)
  have hval : diracEigenLift μ f (Fin.cons 0 t) = f t := by simp [diracEigenLift]
  rw [hval, ckBergmanNorm_diracEigenLift hΩ.measurableSet hf.2.2, ← mul_assoc] at h
  exact h

/-- **[BSVA, Theorem 1.2]**: on a compact `K ⊆ Ω`, `sup_K |f| ≤ C ‖f‖` for `f ∈ WL₂(Ω)`: the
seminorms of the Fréchet module of eigenfunctions are weaker than the norm of `WL₂(Ω)`. -/
theorem exists_norm_le_diracEigenNorm (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (μ : ℝ) {K : Set (EuclideanPoint n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenL2 μ Ω f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenNorm Ω f := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨C, hC⟩ := norm_le_diracEigenNorm hn hΩ μ hδ
  refine ⟨C, fun f hf t ht => hC (fun y hy => hδK ?_) hf⟩
  refine Metric.mem_cthickening_of_dist_le y t δ K ht ?_
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hδ.le).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_euclideanNorm (y - t) i).trans hy

/-! ## [BSVA, Theorem 1.3]: completeness -/

theorem ofCl_eq_cliffordSelfCoordEquiv (a : EuclideanCliffordAlgebra n) :
    CliffordSelf.ofCl a = cliffordSelfCoordEquiv n (𝔈 n a) := by
  rw [cliffordSelfCoordEquiv_apply, LinearEquiv.symm_apply_apply]

theorem IsDiracEigenL2.continuousOn_ofCl {μ : ℝ} {Ω : Set (EuclideanPoint n)}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f) :
    ContinuousOn (fun x => CliffordSelf.ofCl (f x)) Ω := by
  simp_rw [ofCl_eq_cliffordSelfCoordEquiv]
  exact (cliffordSelfCoordEquiv n).continuous.comp_continuousOn hf.1.continuousOn

/-- `|f − g|²` is integrable for `f, g ∈ WL₂(Ω)`. -/
theorem IsDiracEigenL2.integrable_sub {μ : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f)
    (hg : IsDiracEigenL2 μ Ω g) :
    Integrable (fun x => ‖CliffordSelf.ofCl (f x - g x)‖ ^ 2) (volume.restrict Ω) := by
  refine Integrable.mono' ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact (((hf.continuousOn_ofCl.sub hg.continuousOn_ofCl).norm).pow 2).aestronglyMeasurable
      hΩ.measurableSet
  · have h : ‖CliffordSelf.ofCl (f x - g x)‖ ≤
        ‖CliffordSelf.ofCl (f x)‖ + ‖CliffordSelf.ofCl (g x)‖ :=
      norm_sub_le (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) h,
      sq_nonneg (‖CliffordSelf.ofCl (f x)‖ - ‖CliffordSelf.ofCl (g x)‖)]

theorem diracEigenLift_sub (μ : ℝ) (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    (fun y => diracEigenLift μ f y - diracEigenLift μ g y) =
      diracEigenLift μ (fun x => f x - g x) := by
  funext y; simp [diracEigenLift, smul_sub]

theorem integral_exp_sq_pos (μ : ℝ) :
    0 < ∫ s in Ioo (-(0 + 1 : ℝ)) (0 + 1), Real.exp (-(μ * s)) ^ 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun s => sq_nonneg _)
    (integrableOn_exp_sq μ 0)]
  have : Function.support (fun s : ℝ => Real.exp (-(μ * s)) ^ 2) = univ :=
    Function.support_eq_univ fun s => by positivity
  rw [this, univ_inter, Real.volume_Ioo]
  norm_num

/-- **[BSVA, Theorem 1.3]**, the completeness from which the paper obtains the reproducing kernel:
a Cauchy sequence of `WL₂(Ω)` converges in `WL₂(Ω)`. -/
theorem exists_tendsto_diracEigenNorm (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {μ : ℝ} {f : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ∀ i, IsDiracEigenL2 μ Ω (f i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, diracEigenNorm Ω (fun x => f r x - f s x) < ε) :
    ∃ g, IsDiracEigenL2 μ Ω g ∧
      Tendsto (fun i => diracEigenNorm Ω (fun x => g x - f i x)) atTop (𝓝 0) := by
  set D := diracEigenLiftDomain 0 Ω
  have hD : IsOpen D := isOpen_diracEigenLiftDomain hΩ 0
  set K := ∫ s in Ioo (-(0 + 1 : ℝ)) (0 + 1), Real.exp (-(μ * s)) ^ 2
  have hK : 0 < K := integral_exp_sq_pos μ
  have hF : ∀ i, IsCKBergman 1 D (diracEigenLift μ (f i)) := fun i => (hf i).isCKBergman hΩ
  have hnorm : ∀ r s, ckBergmanNorm 1 D (fun y => diracEigenLift μ (f r) y -
      diracEigenLift μ (f s) y) = √K * diracEigenNorm Ω (fun x => f r x - f s x) := fun r s => by
    rw [diracEigenLift_sub]
    exact ckBergmanNorm_diracEigenLift hΩ.measurableSet ((hf r).integrable_sub hΩ (hf s))
  obtain ⟨G, hG, hGt⟩ := exists_tendsto_ckBergmanNorm one_pos hn hD hF fun ε hε => by
    obtain ⟨N, hN⟩ := hC (ε / √K) (div_pos hε (Real.sqrt_pos.2 hK))
    refine ⟨N, fun r hr s hs => ?_⟩
    rw [hnorm]
    have := hN r hr s hs
    rwa [lt_div_iff₀ (Real.sqrt_pos.2 hK), mul_comm] at this
  -- pointwise convergence on `D`
  have hpt : ∀ y ∈ D, Tendsto (fun i => CliffordSelf.ofCl (diracEigenLift μ (f i) y)) atTop
      (𝓝 (CliffordSelf.ofCl (G y))) := by
    intro y hy
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD y hy
    obtain ⟨C, hC⟩ := norm_le_ckBergmanNorm (k := 1) one_pos hn hD (half_pos hε)
    have hsub : euclideanClosedBall y (ε / 2) ⊆ D := fun z hz => hεD (by
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun i => ?_)
        (half_lt_self hε)
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_euclideanNorm (z - y) i).trans hz)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
      (by simpa using hGt.const_mul C)
    have := hC hsub (hG.sub hn hD (hF i))
    rw [← norm_neg]
    convert this using 2
    change -(diracEigenLift μ (f i) y - G y) = G y - diracEigenLift μ (f i) y
    abel
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x => G (Fin.cons 0 x) with hgdef
  have hcons : ∀ x ∈ Ω, (Fin.cons 0 x : EuclideanPoint (n + 1)) ∈ D := fun x hx =>
    ⟨by simp, by simpa using hx⟩
  have hGg : EqOn G (diracEigenLift μ g) D := by
    intro y hy
    have h1 := hpt y hy
    have h2 := (hpt _ (hcons _ hy.2)).const_smul (Real.exp (-(μ * y 0)))
    have he : ∀ i, CliffordSelf.ofCl (diracEigenLift μ (f i) y) =
        Real.exp (-(μ * y 0)) •
          CliffordSelf.ofCl (diracEigenLift μ (f i) (Fin.cons 0 (Fin.tail y))) :=
      fun i => by simp [diracEigenLift]; rfl
    simp_rw [← he] at h2
    have := tendsto_nhds_unique h1 h2
    exact this
  have hcd : ContDiff ℝ ∞ (fun x : EuclideanPoint n => (Fin.cons 0 x : EuclideanPoint (n + 1))) :=
    contDiff_pi.2 fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using contDiff_const
      · simpa using contDiff_apply ℝ (fun _ : Fin n => ℝ) i
  have hg1 : ContDiffOn ℝ 1 (fun x => 𝔈 n (g x)) Ω :=
    hG.1.comp (hcd.contDiffOn.of_le (by norm_cast)) fun x hx => hcons x hx
  have hgL : IsDiracEigenL2 μ Ω g := by
    refine ⟨hg1, fun x hx => ?_, ?_⟩
    · have hd : DifferentiableAt ℝ (fun x => 𝔈 n (g x))
          (Fin.tail (Fin.cons 0 x : EuclideanPoint (n + 1))) := by
        rw [Fin.tail_cons]
        exact (hg1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
      have h0 : ckPointDirac G (Fin.cons 0 x) = 0 := by
        have := hG.2.1 (hcons x hx)
        rwa [Function.iterate_one] at this
      rw [ckPointDirac_eq_of_eventuallyEq (Filter.eventually_of_mem (hD.mem_nhds (hcons x hx))
        hGg), ckPointDirac_diracEigenLift μ hd] at h0
      simpa [sub_eq_zero] using h0
    · have hI : Integrable (fun y => ‖ckSelf (diracEigenLift μ g) 0 y‖ ^ 2)
          (volume.restrict D) := by
        refine (hG.2.2 0 one_pos).congr ?_
        filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
        change ‖CliffordSelf.ofCl (G y)‖ ^ 2 = ‖CliffordSelf.ofCl (diracEigenLift μ g y)‖ ^ 2
        rw [hGg hy]
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hI' : IntegrableOn (fun p : ℝ × EuclideanPoint n =>
          Real.exp (-(μ * p.1)) ^ 2 * ‖CliffordSelf.ofCl (g p.2)‖ ^ 2)
          (Ioo (-(0 + 1 : ℝ)) (0 + 1) ×ˢ Ω) (volume.prod volume) := by
        refine (measurePreserving_piFinSuccAbove_zero.integrableOn_comp_preimage
          e.measurableEmbedding).1 ?_
        rw [← diracEigenLiftDomain_eq]
        have hfun : ((fun p : ℝ × EuclideanPoint n =>
            Real.exp (-(μ * p.1)) ^ 2 * ‖CliffordSelf.ofCl (g p.2)‖ ^ 2) ∘ e) =
            fun y => ‖ckSelf (diracEigenLift μ g) 0 y‖ ^ 2 := by
          funext y
          simp [norm_ckSelf_diracEigenLift_sq, e]
        rw [hfun]
        exact hI
      rw [IntegrableOn, ← Measure.prod_restrict] at hI'
      have : (ae (volume.restrict (Ioo (-(0 + 1 : ℝ)) (0 + 1)))).NeBot :=
        ae_restrict_neBot.2 (by simp)
      obtain ⟨t, ht⟩ := hI'.prod_right_ae.exists
      refine (ht.const_mul (Real.exp (-(μ * t)) ^ 2)⁻¹).congr
        (Filter.Eventually.of_forall fun x => ?_)
      have : Real.exp (-(μ * t)) ^ 2 ≠ 0 := by positivity
      field_simp
  refine ⟨g, hgL, ?_⟩
  have hdist : ∀ i, diracEigenNorm Ω (fun x => g x - f i x) =
      ckBergmanNorm 1 D (fun y => G y - diracEigenLift μ (f i) y) / √K := fun i => by
    rw [eq_div_iff (Real.sqrt_pos.2 hK).ne', mul_comm,
      ← ckBergmanNorm_diracEigenLift hΩ.measurableSet (hgL.integrable_sub hΩ (hf i)),
      ← diracEigenLift_sub]
    simp only [ckBergmanNorm]
    congr 1
    refine setIntegral_congr_fun hD.measurableSet fun y hy => ?_
    simp only [Finset.sum_range_one]
    change ‖CliffordSelf.ofCl (_ - _)‖ ^ 2 = ‖CliffordSelf.ofCl (_ - _)‖ ^ 2
    rw [hGg hy]
  simp_rw [hdist]
  simpa using hGt.div_const √K

/-! ## [BSVA, Theorem 1.3]: the reproducing kernel -/

/-- **`(f, g) = ∫_Ω \overline{f} g`**, the `ℝ_m`-valued inner product of `WL₂(Ω)`. -/
def diracEigenInner (Ω : Set (EuclideanPoint n))
    (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  (∫ x in Ω, cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f x)))
    (cliffordSelfConj n (CliffordSelf.ofCl (g x))) : CliffordSelf n).toCl

theorem IsDiracEigenL2.differentiableAt {μ : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f)
    {x : EuclideanPoint n} (hx : x ∈ Ω) : DifferentiableAt ℝ (cliffordCoordinates f) x :=
  (hf.1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)

theorem isDiracEigenL2_zero (μ : ℝ) (Ω : Set (EuclideanPoint n)) :
    IsDiracEigenL2 μ Ω (fun _ => (0 : EuclideanCliffordAlgebra n)) := by
  refine ⟨by simpa using contDiffOn_const, fun x _ => ?_, ?_⟩
  · have h : smoothDirac (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) x = 0 := by
      have h0 : (fun _ : Finset (Fin n) => (0 : ℝ)) = 0 := rfl
      simp [smoothDirac, smoothPartial, h0]
    simp [h]
  · show Integrable (fun _ => ‖(0 : CliffordSelf n)‖ ^ 2) _
    simp

theorem IsDiracEigenL2.add {μ : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f)
    (hg : IsDiracEigenL2 μ Ω g) : IsDiracEigenL2 μ Ω (fun x => f x + g x) := by
  refine ⟨by simpa [map_add] using hf.1.add hg.1, fun x hx => ?_, ?_⟩
  · rw [smoothDirac_add_apply (hf.differentiableAt hΩ hx) (hg.differentiableAt hΩ hx),
      hf.2.1 hx, hg.2.1 hx]
    simp only [smul_add]
  · refine Integrable.mono' ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2))
      (((hf.continuousOn_ofCl.add hg.continuousOn_ofCl).norm.pow 2).aestronglyMeasurable
        hΩ.measurableSet) (Filter.Eventually.of_forall fun x => ?_)
    have h : ‖CliffordSelf.ofCl (f x + g x)‖ ≤
        ‖CliffordSelf.ofCl (f x)‖ + ‖CliffordSelf.ofCl (g x)‖ :=
      norm_add_le (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) h,
      sq_nonneg (‖CliffordSelf.ofCl (f x)‖ - ‖CliffordSelf.ofCl (g x)‖)]

theorem IsDiracEigenL2.mul_const {μ : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f)
    (c : EuclideanCliffordAlgebra n) : IsDiracEigenL2 μ Ω (fun x => f x * c) := by
  have hcoord : (fun y => 𝔈 n (f y * c)) = fun y => ckMulRightCoord c (𝔈 n (f y)) :=
    funext fun y => (ckMulRightCoord_apply c (f y)).symm
  refine ⟨by rw [hcoord]; exact (ckMulRightCoord c).contDiff.comp_contDiffOn hf.1,
    fun x hx => ?_, ?_⟩
  · rw [smoothDirac_mul_const_apply (hf.differentiableAt hΩ hx), hf.2.1 hx, smul_mul_assoc]
  · obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ a : EuclideanCliffordAlgebra n,
        ‖CliffordSelf.ofCl (a * c)‖ ≤ L * ‖CliffordSelf.ofCl a‖ := by
      set T : CliffordSelf n →L[ℝ] CliffordSelf n :=
        (cliffordSelfCoordEquiv n : EuclideanCliffordCoordinates n →L[ℝ] CliffordSelf n) ∘L
          ckMulRightCoord c ∘L
          ((cliffordSelfCoordEquiv n).symm : CliffordSelf n →L[ℝ] EuclideanCliffordCoordinates n)
      refine ⟨‖T‖, fun a => ?_⟩
      have := T.le_opNorm (CliffordSelf.ofCl a)
      convert this using 2
      simp [T, ofCl_eq_cliffordSelfCoordEquiv, ckMulRightCoord_apply]
    have hc : ContinuousOn (fun x => CliffordSelf.ofCl (f x * c)) Ω := by
      simp_rw [ofCl_eq_cliffordSelfCoordEquiv, ← ckMulRightCoord_apply]
      exact (cliffordSelfCoordEquiv n).continuous.comp_continuousOn
        ((ckMulRightCoord c).continuous.comp_continuousOn hf.1.continuousOn)
    refine Integrable.mono' (hf.2.2.const_mul (L ^ 2))
      ((hc.norm.pow 2).aestronglyMeasurable hΩ.measurableSet)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL (f x)) 2

theorem IsDiracEigenL2.indicator {μ : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f) :
    IsDiracEigenL2 μ Ω (Ω.indicator f) := by
  have he : EqOn (Ω.indicator f) f Ω := fun y hy => indicator_of_mem hy f
  refine ⟨hf.1.congr fun y hy => by rw [he hy], fun x hx => ?_,
    hf.2.2.congr ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => by simp only [he hx])⟩
  rw [smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩ.mem_nhds hx)
    fun y hy => he hy), hf.2.1 hx]
  simp only [he hx]

theorem IsDiracEigenL2.integrable_inner {μ : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f)
    (hg : IsDiracEigenL2 μ Ω g) :
    Integrable (fun x => inner ℝ (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x)))
      (volume.restrict Ω) := by
  refine ((hf.2.2.add hg.2.2).div_const 2).mono'
    ((hf.continuousOn_ofCl.inner hg.continuousOn_ofCl).aestronglyMeasurable hΩ.measurableSet)
    (.of_forall fun x => ?_)
  show ‖inner ℝ (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x))‖ ≤
    (‖CliffordSelf.ofCl (f x)‖ ^ 2 + ‖CliffordSelf.ofCl (g x)‖ ^ 2) / 2
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖CliffordSelf.ofCl (f x)‖ - ‖CliffordSelf.ofCl (g x)‖)]

theorem IsDiracEigenL2.integrable_conjMul {μ : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f)
    (hg : IsDiracEigenL2 μ Ω g) :
    Integrable (fun x => cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f x)))
      (cliffordSelfConj n (CliffordSelf.ofCl (g x)))) (volume.restrict Ω) := by
  have hnc : ∀ a : CliffordSelf n, ‖cliffordSelfConj n a‖ = ‖a‖ := fun a => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_cliffordSelf, inner_cliffordSelf]
    exact cliffordInnerZero_cliffordConj _ _
  refine ((hf.2.2.add hg.2.2).div_const 2).mono'
    ((cliffordSelfConjMul.continuous₂.comp_continuousOn
      (((cliffordSelfConj n).continuous.comp_continuousOn hf.continuousOn_ofCl).prodMk
        ((cliffordSelfConj n).continuous.comp_continuousOn
          hg.continuousOn_ofCl))).aestronglyMeasurable hΩ.measurableSet) (.of_forall fun x => ?_)
  show ‖cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f x)))
      (cliffordSelfConj n (CliffordSelf.ofCl (g x)))‖ ≤
    (‖CliffordSelf.ofCl (f x)‖ ^ 2 + ‖CliffordSelf.ofCl (g x)‖ ^ 2) / 2
  refine (norm_cliffordSelfConjMul_le _ _).trans ?_
  rw [hnc, hnc]
  nlinarith [sq_nonneg (‖CliffordSelf.ofCl (f x)‖ - ‖CliffordSelf.ofCl (g x)‖)]

/-- The trace of `(f, g)` is the real inner product `∫_Ω (f, g)₀`. -/
theorem cliffordTrace_diracEigenInner {μ : ℝ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenL2 μ Ω f)
    (hg : IsDiracEigenL2 μ Ω g) :
    cliffordTrace n (diracEigenInner Ω f g) =
      ∫ x in Ω, inner ℝ (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x)) := by
  have h1 : cliffordTrace n (diracEigenInner Ω f g) = cliffordSelfTrace (∫ x in Ω,
      cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f x)))
        (cliffordSelfConj n (CliffordSelf.ofCl (g x)))) := rfl
  rw [h1, ← cliffordSelfTrace.integral_comp_comm (hf.integrable_conjMul hΩ hg)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show cliffordTrace n (cliffordConj (f x) * cliffordConj (cliffordConj (g x))) =
    cliffordInnerZero n (f x) (g x)
  rw [cliffordConj_cliffordConj, cliffordTrace_mul_eq_cliffordInnerZero, cliffordConj_cliffordConj,
    cliffordInnerZero_comm]

/-- The functions of `WL₂(Ω)` vanishing off `Ω`, a real vector space. -/
def diracEigenSubmodule (μ : ℝ) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) :
    Submodule ℝ (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  carrier := {f | IsDiracEigenL2 μ Ω f ∧ ∀ x ∉ Ω, f x = 0}
  zero_mem' := ⟨isDiracEigenL2_zero μ Ω, fun _ _ => rfl⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hΩ hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  smul_mem' r f hf := by
    have e : r • f = fun x => f x * algebraMap ℝ (EuclideanCliffordAlgebra n) r :=
      funext fun x => by rw [Pi.smul_apply, Algebra.smul_def, Algebra.commutes]
    rw [e]
    exact ⟨hf.1.mul_const hΩ _, fun x hx => by simp [hf.2 x hx]⟩

/-- **`WL₂(Ω)`** as a type: its functions vanishing off `Ω`. -/
def DiracEigenSpace (μ : ℝ) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) : Type :=
  diracEigenSubmodule μ hΩ

namespace DiracEigenSpace

variable {μ : ℝ} {Ω : Set (EuclideanPoint n)} {hΩ : IsOpen Ω}

instance : AddCommGroup (DiracEigenSpace μ hΩ) :=
  inferInstanceAs (AddCommGroup (diracEigenSubmodule μ hΩ))

instance : Module ℝ (DiracEigenSpace μ hΩ) :=
  inferInstanceAs (Module ℝ (diracEigenSubmodule μ hΩ))

/-- The function of an element. -/
def val (f : DiracEigenSpace μ hΩ) : EuclideanPoint n → EuclideanCliffordAlgebra n :=
  Subtype.val (show diracEigenSubmodule μ hΩ from f)

theorem val_mem (f : DiracEigenSpace μ hΩ) : IsDiracEigenL2 μ Ω f.val :=
  (show diracEigenSubmodule μ hΩ from f).2.1

theorem val_eq_zero (f : DiracEigenSpace μ hΩ) {x : EuclideanPoint n} (hx : x ∉ Ω) :
    f.val x = 0 :=
  (show diracEigenSubmodule μ hΩ from f).2.2 x hx

theorem val_injective : Function.Injective (val : DiracEigenSpace μ hΩ → _) :=
  fun f g h => Subtype.val_injective (a₁ := (show diracEigenSubmodule μ hΩ from f))
    (a₂ := (show diracEigenSubmodule μ hΩ from g)) h

theorem val_add (f g : DiracEigenSpace μ hΩ) : (f + g).val = fun x => f.val x + g.val x :=
  rfl

theorem val_sub (f g : DiracEigenSpace μ hΩ) : (f - g).val = fun x => f.val x - g.val x :=
  rfl

theorem val_smul (r : ℝ) (f : DiracEigenSpace μ hΩ) :
    (r • f).val = fun x => f.val x * algebraMap ℝ (EuclideanCliffordAlgebra n) r :=
  funext fun x => by
    show r • f.val x = _
    rw [Algebra.smul_def, Algebra.commutes]

/-- The element of a function of `WL₂(Ω)` vanishing off `Ω`. -/
def mk (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (hf : IsDiracEigenL2 μ Ω f)
    (h0 : ∀ x ∉ Ω, f x = 0) : DiracEigenSpace μ hΩ :=
  show diracEigenSubmodule μ hΩ from ⟨f, hf, h0⟩

theorem val_mk (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (hf : IsDiracEigenL2 μ Ω f)
    (h0 : ∀ x ∉ Ω, f x = 0) : (mk (hΩ := hΩ) f hf h0).val = f :=
  rfl

/-- The left `ℝ_m`-action `a · f = f ā`: `WL₂(Ω)` is a right `ℝ_m`-module, read as a left one
through the conjugation. -/
instance : SMul (EuclideanCliffordAlgebra n) (DiracEigenSpace μ hΩ) :=
  ⟨fun a f => mk (fun x => f.val x * cliffordConj a) (f.val_mem.mul_const hΩ _)
    fun x hx => by simp [f.val_eq_zero hx]⟩

theorem val_cliffordSmul (a : EuclideanCliffordAlgebra n) (f : DiracEigenSpace μ hΩ) :
    (a • f).val = fun x => f.val x * cliffordConj a :=
  rfl

instance : Module (EuclideanCliffordAlgebra n) (DiracEigenSpace μ hΩ) where
  one_smul f := val_injective (by rw [val_cliffordSmul, cliffordConj_one]; simp)
  mul_smul a b f := val_injective (by
    simp only [val_cliffordSmul, cliffordConj_mul, mul_assoc])
  smul_zero a := val_injective (by
    rw [val_cliffordSmul]; funext x; exact zero_mul _)
  smul_add a f g := val_injective (by
    simp only [val_cliffordSmul, val_add, add_mul])
  add_smul a b f := val_injective (by
    simp only [val_cliffordSmul, val_add, map_add, mul_add])
  zero_smul f := val_injective (by
    simp only [val_cliffordSmul, map_zero, mul_zero]; rfl)

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra n) (DiracEigenSpace μ hΩ) where
  smul_assoc r a f := val_injective (by
    simp only [val_cliffordSmul, val_smul, map_smul]
    funext x
    rw [mul_assoc, Algebra.smul_def, Algebra.commutes])

end DiracEigenSpace

namespace DiracEigenSpace

variable {μ : ℝ} {Ω : Set (EuclideanPoint n)} {hΩ : IsOpen Ω}

/-- `∫_Ω (f, g)₀`, a real inner product (`n ≥ 1`). -/
instance instCore [hn : Fact (1 ≤ n)] : InnerProductSpace.Core ℝ (DiracEigenSpace μ hΩ) where
  inner f g := ∫ x in Ω, inner ℝ (CliffordSelf.ofCl (f.val x)) (CliffordSelf.ofCl (g.val x))
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial]
    exact integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
    exact setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  add_left f g h := by
    rw [← integral_add (f.val_mem.integrable_inner hΩ h.val_mem)
      (g.val_mem.integrable_inner hΩ h.val_mem)]
    exact integral_congr_ae (.of_forall fun x => inner_add_left _ _ _)
  smul_left f g r := by
    simp only [starRingEnd_apply, star_trivial]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h : CliffordSelf.ofCl ((r • f).val x) = r • CliffordSelf.ofCl (f.val x) := by
      rw [val_smul]
      show CliffordSelf.ofCl (f.val x * algebraMap ℝ _ r) = CliffordSelf.ofCl (r • f.val x)
      rw [Algebra.smul_def, Algebra.commutes]
    simp only [h, inner_smul_left, starRingEnd_apply, star_trivial]
  definite f h := by
    have h1 : diracEigenNorm Ω f.val = 0 := by
      have h2 : (∫ x in Ω, inner ℝ (CliffordSelf.ofCl (f.val x))
          (CliffordSelf.ofCl (f.val x))) = 0 := h
      simp only [real_inner_self_eq_norm_sq] at h2
      rw [diracEigenNorm, h2, Real.sqrt_zero]
    refine val_injective (funext fun x => ?_)
    by_cases hx : x ∈ Ω
    · obtain ⟨C, hC⟩ := exists_norm_le_diracEigenNorm hn.out hΩ μ isCompact_singleton
        (singleton_subset_iff.2 hx)
      have := hC f.val f.val_mem x rfl
      rw [h1, mul_zero] at this
      exact norm_le_zero_iff.1 this
    · exact f.val_eq_zero hx

variable [Fact (1 ≤ n)]

instance : NormedAddCommGroup (DiracEigenSpace μ hΩ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (DiracEigenSpace μ hΩ) :=
  InnerProductSpace.ofCore _

theorem inner_eq (f g : DiracEigenSpace μ hΩ) : inner ℝ f g =
    ∫ x in Ω, inner ℝ (CliffordSelf.ofCl (f.val x)) (CliffordSelf.ofCl (g.val x)) :=
  rfl

theorem norm_eq (f : DiracEigenSpace μ hΩ) : ‖f‖ = diracEigenNorm Ω f.val := by
  rw [norm_eq_sqrt_real_inner, inner_eq, diracEigenNorm]
  simp only [real_inner_self_eq_norm_sq]

/-- **[BSVA, Theorem 1.3]**, the completeness: `WL₂(Ω)` is a Hilbert space. -/
instance : CompleteSpace (DiracEigenSpace μ hΩ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨f, hf, hlim⟩ := exists_tendsto_diracEigenNorm (Fact.out : 1 ≤ n) hΩ
    (f := fun i => (u i).val) (fun i => (u i).val_mem) fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun r hr s hs => ?_⟩
      have := hN r hr s hs
      rwa [dist_eq_norm, norm_eq, val_sub] at this
  set g : DiracEigenSpace μ hΩ := mk (Ω.indicator f) (hf.indicator hΩ)
    fun x hx => indicator_of_notMem hx f
  refine ⟨g, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine hlim.congr fun i => ?_
  have h1 : diracEigenNorm Ω (fun x => f x - (u i).val x) =
      diracEigenNorm Ω (fun x => g.val x - (u i).val x) := by
    unfold diracEigenNorm
    congr 1
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp [g, val_mk, indicator_of_mem hx]
  rw [h1, ← val_sub, ← norm_eq, norm_sub_rev]

/-- **`(f, g)`**, `ℝ_m`-valued, left-linear for `a · f = f ā`. -/
def cliffordInner (f g : DiracEigenSpace μ hΩ) : EuclideanCliffordAlgebra n :=
  diracEigenInner Ω f.val g.val

/-- **`WL₂(Ω)` is a Hilbert `ℝ_m`-module.** -/
theorem isCliffordInner : IsCliffordInner (cliffordInner (μ := μ) (hΩ := hΩ)) where
  add_left f f' g := by
    simp only [cliffordInner, diracEigenInner]
    have e : (∫ x in Ω, cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl
        ((f + f').val x))) (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) =
        (∫ x in Ω, cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f.val x)))
          (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) +
        ∫ x in Ω, cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f'.val x)))
          (cliffordSelfConj n (CliffordSelf.ofCl (g.val x))) := by
      rw [← integral_add (f.val_mem.integrable_conjMul hΩ g.val_mem)
        (f'.val_mem.integrable_conjMul hΩ g.val_mem)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      show cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f.val x) +
        CliffordSelf.ofCl (f'.val x))) _ = _
      rw [map_add, map_add]
      rfl
    rw [e]
    rfl
  smul_left a f g := by
    simp only [cliffordInner, diracEigenInner]
    have e : (∫ x in Ω, cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl
        ((a • f).val x))) (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) =
        ∫ x in Ω, cliffordSelfLeftMul a (cliffordSelfConjMul (cliffordSelfConj n
          (CliffordSelf.ofCl (f.val x))) (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      rw [val_cliffordSmul]
      show CliffordSelf.ofCl (cliffordConj (f.val x * cliffordConj a) *
        cliffordConj (cliffordConj (g.val x))) =
        CliffordSelf.ofCl (a * (cliffordConj (f.val x) * cliffordConj (cliffordConj (g.val x))))
      rw [cliffordConj_mul, cliffordConj_cliffordConj, mul_assoc]
    rw [e, integral_cliffordSelfLeftMul _ a (f.val_mem.integrable_conjMul hΩ g.val_mem)]
    rfl
  trace_eq_inner f g := cliffordTrace_diracEigenInner hΩ f.val_mem g.val_mem

omit [Fact (1 ≤ n)] in
/-- **Conjugate symmetry** `(g, f) = \overline{(f, g)}`. -/
theorem cliffordInner_comm (f g : DiracEigenSpace μ hΩ) :
    cliffordInner g f = cliffordConj (cliffordInner f g) := by
  have h1 : cliffordConj (cliffordInner f g) = cliffordSelfConj n (∫ x in Ω,
      cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f.val x)))
        (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) := rfl
  rw [h1, ← (cliffordSelfConj n).integral_comp_comm (f.val_mem.integrable_conjMul hΩ g.val_mem)]
  simp only [cliffordInner, diracEigenInner]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  show CliffordSelf.ofCl (cliffordConj (g.val x) * cliffordConj (cliffordConj (f.val x))) =
    CliffordSelf.ofCl
      (cliffordConj (cliffordConj (f.val x) * cliffordConj (cliffordConj (g.val x))))
  rw [cliffordConj_mul, cliffordConj_cliffordConj, cliffordConj_cliffordConj]

/-- Evaluation at `t ∈ Ω`, bounded by [BSVA, Theorem 1.1]. -/
def evalCLM (t : EuclideanPoint n) (ht : t ∈ Ω) : DiracEigenSpace μ hΩ →L[ℝ] CliffordSelf n :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => CliffordSelf.ofCl (f.val t)
      map_add' := fun f g => by rw [val_add]; rfl
      map_smul' := fun r f => by
        rw [val_smul, RingHom.id_apply]
        show CliffordSelf.ofCl (f.val t * algebraMap ℝ _ r) = CliffordSelf.ofCl (r • f.val t)
        rw [Algebra.smul_def, Algebra.commutes] }
    (by
      obtain ⟨C, hC⟩ := exists_norm_le_diracEigenNorm (Fact.out : 1 ≤ n) hΩ μ
        isCompact_singleton (singleton_subset_iff.2 ht)
      exact ⟨C, fun f => by
        rw [norm_eq]
        exact hC f.val f.val_mem t rfl⟩)

/-- `f ↦ \overline{f(t)}`, left `ℝ_m`-linear for `a · f = f ā`. -/
def evalConj (t : EuclideanPoint n) :
    DiracEigenSpace μ hΩ →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n where
  toFun f := cliffordConj (f.val t)
  map_add' f g := by rw [val_add]; exact map_add _ _ _
  map_smul' a f := by
    rw [val_cliffordSmul, RingHom.id_apply, smul_eq_mul]
    show cliffordConj (f.val t * cliffordConj a) = a * cliffordConj (f.val t)
    rw [cliffordConj_mul, cliffordConj_cliffordConj]

theorem continuous_traceFunctional_evalConj (t : EuclideanPoint n) (ht : t ∈ Ω) :
    Continuous (traceFunctional ∅ (evalConj (μ := μ) (hΩ := hΩ) t)) := by
  have h : (traceFunctional ∅ (evalConj (μ := μ) (hΩ := hΩ) t) :
      DiracEigenSpace μ hΩ → ℝ) = fun f => cliffordSelfTrace (cliffordSelfConj n
        (evalCLM (μ := μ) (hΩ := hΩ) t ht f)) :=
    funext fun f => by
      rw [traceFunctional_apply, euclideanCliffordMonomial_empty, one_mul]
      rfl
  rw [h]
  exact cliffordSelfTrace.continuous.comp ((cliffordSelfConj n).continuous.comp
    (evalCLM (μ := μ) (hΩ := hΩ) t ht).continuous)

/-- The representer of evaluation at `t`: some `g_t` with `f(t) = (g_t, f)`. -/
theorem exists_reproducing (t : EuclideanPoint n) (ht : t ∈ Ω) :
    ∃ g : DiracEigenSpace μ hΩ, ∀ f : DiracEigenSpace μ hΩ, f.val t = cliffordInner g f := by
  obtain ⟨g, hg⟩ := exists_eq_cliffordInner (isCliffordInner (μ := μ) (hΩ := hΩ))
    (evalConj t) (continuous_traceFunctional_evalConj t ht)
  refine ⟨g, fun f => ?_⟩
  have h := hg f
  rw [cliffordInner_comm f g, ← h]
  exact (cliffordConj_cliffordConj _).symm

end DiracEigenSpace

/-- **[BSVA, Theorem 1.3]**: `WL₂(Ω)` is a right Hilbert module with reproducing kernel: there is
`B(x, t)` with `B(·, t) ∈ WL₂(Ω)` and `f(t) = (B(·, t), f) = ∫_Ω \overline{B(x, t)} f(x)` for all
`f ∈ WL₂(Ω)` and `t ∈ Ω`, `n ≥ 1`. -/
theorem exists_diracEigenKernel (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (μ : ℝ) :
    ∃ B : EuclideanPoint n → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ t ∈ Ω, IsDiracEigenL2 μ Ω (fun x => B x t)) ∧
      ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenL2 μ Ω f → ∀ t ∈ Ω,
        f t = diracEigenInner Ω (fun x => B x t) f := by
  have : Fact (1 ≤ n) := ⟨hn⟩
  classical
  choose! g hg using fun t (ht : t ∈ Ω) =>
    DiracEigenSpace.exists_reproducing (μ := μ) (hΩ := hΩ) t ht
  refine ⟨fun x t => (g t).val x, fun t _ => (g t).val_mem, fun f hf t ht => ?_⟩
  have h := hg t ht (DiracEigenSpace.mk (hΩ := hΩ) (Ω.indicator f) (hf.indicator hΩ)
    fun x hx => indicator_of_notMem hx f)
  rw [DiracEigenSpace.val_mk, indicator_of_mem ht] at h
  rw [h]
  simp only [DiracEigenSpace.cliffordInner, diracEigenInner, DiracEigenSpace.val_mk]
  congr 1
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  simp only [indicator_of_mem hx]

end CliffordAnalysis

namespace CliffordAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-! ## [BSVA, Theorem 2.1]: the Gaussian weight on `ℝⁿ` -/

/-- **`WL₂(ℝⁿ, e^{−r²/2})`** [BSVA, §2]: `f` is `C¹`, `∂ₓ f = λ f` in `ℝⁿ`, and
`∫ e^{−|x|²/2} |f|² < ∞`. -/
def IsDiracEigenGaussL2 (μ : ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ 1 (fun y => 𝔈 n (f y)) ∧ (∀ x, smoothDirac f x = μ • f x) ∧
    Integrable fun x => Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (f x)‖ ^ 2

/-- The weighted norm `(∫ e^{−|x|²/2} |f|²)^{1/2}`. -/
def diracEigenGaussNorm (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : ℝ :=
  √(∫ x, Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (f x)‖ ^ 2)

/-- **[BSVA, Theorem 2.1]**, the bound its proof verifies: for every `x ∈ ℝⁿ` there is `C(x)` with
`|f(x)| ≤ C(x) ‖f‖` for all `f ∈ WL₂(ℝⁿ, e^{−r²/2})`. -/
theorem norm_le_diracEigenGaussNorm (hn : 1 ≤ n) (μ : ℝ) (x : EuclideanPoint n) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenGaussL2 μ f →
      ‖CliffordSelf.ofCl (f x)‖ ≤ C * diracEigenGaussNorm f := by
  set Ω := euclideanBall x 2
  have hΩ : IsOpen Ω := isOpen_euclideanBall x 2
  obtain ⟨C, hC⟩ := norm_le_diracEigenNorm hn hΩ μ one_pos
  set R := euclideanNorm x + 2
  refine ⟨|C| * √(Real.exp (R ^ 2 / 2)), fun f hf => ?_⟩
  have hcont : ContinuousOn (fun y => CliffordSelf.ofCl (f y)) Ω := by
    simp_rw [ofCl_eq_cliffordSelfCoordEquiv]
    exact (cliffordSelfCoordEquiv n).continuous.comp_continuousOn hf.1.continuous.continuousOn
  have hw : ∀ y ∈ Ω, ‖CliffordSelf.ofCl (f y)‖ ^ 2 ≤ Real.exp (R ^ 2 / 2) *
      (Real.exp (-(euclideanNormSq y / 2)) * ‖CliffordSelf.ofCl (f y)‖ ^ 2) := fun y hy => by
    have hy' : euclideanNorm y ≤ R := by
      have := euclideanNorm_add_le x (y - x)
      simp only [add_sub_cancel] at this
      have h2 : euclideanNorm (y - x) < 2 := hy
      simp only [R]; linarith
    have hsq : euclideanNormSq y ≤ R ^ 2 := by
      rw [← sq_euclideanNorm]
      exact pow_le_pow_left₀ (euclideanNorm_nonneg y) hy' 2
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by linarith))
  have hint : Integrable (fun y => ‖CliffordSelf.ofCl (f y)‖ ^ 2) (volume.restrict Ω) := by
    refine Integrable.mono' ((hf.2.2.restrict).const_mul (Real.exp (R ^ 2 / 2)))
      ((hcont.norm.pow 2).aestronglyMeasurable hΩ.measurableSet) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hw y hy
  have hL : IsDiracEigenL2 μ Ω f := ⟨hf.1.contDiffOn, fun y _ => hf.2.1 y, hint⟩
  have h1 := hC (t := x) (fun y (hy : euclideanNorm (y - x) ≤ 1) =>
    (show euclideanNorm (y - x) < 2 by linarith)) hL
  have h2 : diracEigenNorm Ω f ≤ √(Real.exp (R ^ 2 / 2)) * diracEigenGaussNorm f := by
    rw [diracEigenNorm, diracEigenGaussNorm, ← Real.sqrt_mul (Real.exp_pos _).le]
    refine Real.sqrt_le_sqrt ?_
    rw [← integral_const_mul]
    calc ∫ y in Ω, ‖CliffordSelf.ofCl (f y)‖ ^ 2
        ≤ ∫ y in Ω, Real.exp (R ^ 2 / 2) *
            (Real.exp (-(euclideanNormSq y / 2)) * ‖CliffordSelf.ofCl (f y)‖ ^ 2) :=
          setIntegral_mono_on hint (hf.2.2.const_mul _).integrableOn hΩ.measurableSet hw
      _ ≤ ∫ y, Real.exp (R ^ 2 / 2) *
            (Real.exp (-(euclideanNormSq y / 2)) * ‖CliffordSelf.ofCl (f y)‖ ^ 2) :=
          setIntegral_le_integral (hf.2.2.const_mul _) (Filter.Eventually.of_forall fun y =>
            by positivity)
  have hN : 0 ≤ diracEigenNorm Ω f := Real.sqrt_nonneg _
  calc ‖CliffordSelf.ofCl (f x)‖ ≤ C * diracEigenNorm Ω f := h1
    _ ≤ |C| * diracEigenNorm Ω f := mul_le_mul_of_nonneg_right (le_abs_self C) hN
    _ ≤ |C| * (√(Real.exp (R ^ 2 / 2)) * diracEigenGaussNorm f) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    _ = _ := by ring

/-! ## [BSVA, Theorem 2.1]: the reproducing kernel of `WL₂(ℝ^m, e^{−r²/2})` -/

theorem IsDiracEigenGaussL2.continuous_ofCl {μ : ℝ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenGaussL2 μ f) :
    Continuous (fun x => CliffordSelf.ofCl (f x)) := by
  simp_rw [ofCl_eq_cliffordSelfCoordEquiv]
  exact (cliffordSelfCoordEquiv n).continuous.comp hf.1.continuous

/-- On a ball `B(x, ρ)` a function of `WL₂(ℝ^m, e^{−r²/2})` is in `WL₂(B(x, ρ))`, with
`‖f‖_{B(x, ρ)} ≤ e^{(|x| + ρ)²/4} ‖f‖`. -/
theorem IsDiracEigenGaussL2.ball {μ : ℝ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsDiracEigenGaussL2 μ f) (x : EuclideanPoint n) (ρ : ℝ) :
    IsDiracEigenL2 μ (euclideanBall x ρ) f ∧ diracEigenNorm (euclideanBall x ρ) f ≤
      √(Real.exp ((euclideanNorm x + ρ) ^ 2 / 2)) * diracEigenGaussNorm f := by
  set Ω := euclideanBall x ρ
  have hΩ : IsOpen Ω := isOpen_euclideanBall x ρ
  set R := euclideanNorm x + ρ
  have hw : ∀ y ∈ Ω, ‖CliffordSelf.ofCl (f y)‖ ^ 2 ≤ Real.exp (R ^ 2 / 2) *
      (Real.exp (-(euclideanNormSq y / 2)) * ‖CliffordSelf.ofCl (f y)‖ ^ 2) := fun y hy => by
    have hy' : euclideanNorm y ≤ R := by
      have := euclideanNorm_add_le x (y - x)
      simp only [add_sub_cancel] at this
      have h2 : euclideanNorm (y - x) < ρ := hy
      simp only [R]; linarith
    have hsq : euclideanNormSq y ≤ R ^ 2 := by
      rw [← sq_euclideanNorm]
      exact pow_le_pow_left₀ (euclideanNorm_nonneg y) hy' 2
    rw [← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by linarith))
  have hint : Integrable (fun y => ‖CliffordSelf.ofCl (f y)‖ ^ 2) (volume.restrict Ω) := by
    refine Integrable.mono' ((hf.2.2.restrict).const_mul (Real.exp (R ^ 2 / 2)))
      ((hf.continuous_ofCl.norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hw y hy
  refine ⟨⟨hf.1.contDiffOn, fun y _ => hf.2.1 y, hint⟩, ?_⟩
  rw [diracEigenNorm, diracEigenGaussNorm, ← Real.sqrt_mul (Real.exp_pos _).le]
  refine Real.sqrt_le_sqrt ?_
  rw [← integral_const_mul]
  calc ∫ y in Ω, ‖CliffordSelf.ofCl (f y)‖ ^ 2
      ≤ ∫ y in Ω, Real.exp (R ^ 2 / 2) *
          (Real.exp (-(euclideanNormSq y / 2)) * ‖CliffordSelf.ofCl (f y)‖ ^ 2) :=
        setIntegral_mono_on hint (hf.2.2.const_mul _).integrableOn hΩ.measurableSet hw
    _ ≤ ∫ y, Real.exp (R ^ 2 / 2) *
          (Real.exp (-(euclideanNormSq y / 2)) * ‖CliffordSelf.ofCl (f y)‖ ^ 2) :=
        setIntegral_le_integral (hf.2.2.const_mul _) (Filter.Eventually.of_forall fun y =>
          by positivity)

theorem isDiracEigenGaussL2_zero (μ : ℝ) :
    IsDiracEigenGaussL2 μ (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) := by
  refine ⟨by simpa using contDiff_const, fun x => ?_, ?_⟩
  · have h0 : (fun _ : Finset (Fin n) => (0 : ℝ)) = 0 := rfl
    simp [smoothDirac, smoothPartial, h0]
  · show Integrable (fun x => Real.exp (-(euclideanNormSq x / 2)) * ‖(0 : CliffordSelf n)‖ ^ 2)
    simp

theorem IsDiracEigenGaussL2.add {μ : ℝ} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsDiracEigenGaussL2 μ f) (hg : IsDiracEigenGaussL2 μ g) :
    IsDiracEigenGaussL2 μ (fun x => f x + g x) := by
  refine ⟨by simpa [map_add] using hf.1.add hg.1, fun x => ?_, ?_⟩
  · rw [smoothDirac_add_apply (hf.1.differentiable one_ne_zero x)
      (hg.1.differentiable one_ne_zero x), hf.2.1 x, hg.2.1 x, smul_add]
  · refine Integrable.mono' ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2))
      (((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous.div_const 2).neg.rexp.mul
        ((hf.continuous_ofCl.add hg.continuous_ofCl).norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h : ‖CliffordSelf.ofCl (f x + g x)‖ ≤
        ‖CliffordSelf.ofCl (f x)‖ + ‖CliffordSelf.ofCl (g x)‖ :=
      norm_add_le (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x))
    have hsq : ‖CliffordSelf.ofCl (f x + g x)‖ ^ 2 ≤
        2 * ‖CliffordSelf.ofCl (f x)‖ ^ 2 + 2 * ‖CliffordSelf.ofCl (g x)‖ ^ 2 := by
      nlinarith [mul_self_le_mul_self (norm_nonneg _) h,
        sq_nonneg (‖CliffordSelf.ofCl (f x)‖ - ‖CliffordSelf.ofCl (g x)‖)]
    have hw := Real.exp_pos (-(euclideanNormSq x / 2))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    nlinarith

theorem IsDiracEigenGaussL2.mul_const {μ : ℝ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsDiracEigenGaussL2 μ f) (c : EuclideanCliffordAlgebra n) :
    IsDiracEigenGaussL2 μ (fun x => f x * c) := by
  have hcoord : (fun y => 𝔈 n (f y * c)) = fun y => ckMulRightCoord c (𝔈 n (f y)) :=
    funext fun y => (ckMulRightCoord_apply c (f y)).symm
  refine ⟨by rw [hcoord]; exact (ckMulRightCoord c).contDiff.comp hf.1, fun x => ?_, ?_⟩
  · rw [smoothDirac_mul_const_apply (hf.1.differentiable one_ne_zero x), hf.2.1 x,
      smul_mul_assoc]
  · obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ a : EuclideanCliffordAlgebra n,
        ‖CliffordSelf.ofCl (a * c)‖ ≤ L * ‖CliffordSelf.ofCl a‖ := by
      set T : CliffordSelf n →L[ℝ] CliffordSelf n :=
        (cliffordSelfCoordEquiv n : EuclideanCliffordCoordinates n →L[ℝ] CliffordSelf n) ∘L
          ckMulRightCoord c ∘L
          ((cliffordSelfCoordEquiv n).symm : CliffordSelf n →L[ℝ] EuclideanCliffordCoordinates n)
      refine ⟨‖T‖, fun a => ?_⟩
      have := T.le_opNorm (CliffordSelf.ofCl a)
      convert this using 2
      simp [T, ofCl_eq_cliffordSelfCoordEquiv, ckMulRightCoord_apply]
    have hc : Continuous (fun x => CliffordSelf.ofCl (f x * c)) := by
      simp_rw [ofCl_eq_cliffordSelfCoordEquiv, ← ckMulRightCoord_apply]
      exact (cliffordSelfCoordEquiv n).continuous.comp
        ((ckMulRightCoord c).continuous.comp hf.1.continuous)
    refine Integrable.mono' (hf.2.2.const_mul (L ^ 2))
      ((((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous.div_const 2).neg.rexp.mul
        (hc.norm.pow 2)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    have hw := Real.exp_pos (-(euclideanNormSq x / 2))
    have h2 : ‖CliffordSelf.ofCl (f x * c)‖ ^ 2 ≤ L ^ 2 * ‖CliffordSelf.ofCl (f x)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hL (f x)) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith

theorem IsDiracEigenGaussL2.sub {μ : ℝ} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsDiracEigenGaussL2 μ f) (hg : IsDiracEigenGaussL2 μ g) :
    IsDiracEigenGaussL2 μ (fun x => f x - g x) := by
  have h := hf.add (hg.mul_const (-1))
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at h
  exact h

/-- **[BSVA, Theorem 2.1]**, completeness: a Cauchy sequence of `WL₂(ℝ^m, e^{−r²/2})` converges
in it. -/
theorem exists_tendsto_diracEigenGaussNorm (hn : 1 ≤ n) {μ : ℝ}
    {f : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ∀ i, IsDiracEigenGaussL2 μ (f i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, diracEigenGaussNorm (fun x => f r x - f s x) < ε) :
    ∃ g, IsDiracEigenGaussL2 μ g ∧
      Tendsto (fun i => diracEigenGaussNorm (fun x => g x - f i x)) atTop (𝓝 0) := by
  -- pointwise limits
  have hcs : ∀ x, CauchySeq (fun i => CliffordSelf.ofCl (f i x)) := fun x => by
    obtain ⟨C, hCx⟩ := norm_le_diracEigenGaussNorm hn μ x
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hC (ε / (|C| + 1)) (by positivity)
    refine ⟨N, fun r hr s hs => ?_⟩
    rw [dist_eq_norm]
    have h1 := hCx _ ((hf r).sub (hf s))
    have h2 := hN r hr s hs
    have hN0 : 0 ≤ diracEigenGaussNorm (fun x => f r x - f s x) := Real.sqrt_nonneg _
    calc ‖CliffordSelf.ofCl (f r x) - CliffordSelf.ofCl (f s x)‖
        = ‖CliffordSelf.ofCl (f r x - f s x)‖ := rfl
      _ ≤ C * diracEigenGaussNorm (fun x => f r x - f s x) := h1
      _ ≤ (|C| + 1) * diracEigenGaussNorm (fun x => f r x - f s x) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hN0
      _ < (|C| + 1) * (ε / (|C| + 1)) := by gcongr
      _ = ε := by field_simp
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hcs x)
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x => (G x).toCl with hgdef
  have hgt : ∀ x, Tendsto (fun i => CliffordSelf.ofCl (f i x)) atTop
      (𝓝 (CliffordSelf.ofCl (g x))) := hG
  -- on each unit ball, `g` is the limit in `WL₂` of the ball
  have hloc : ∀ x, ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
      IsDiracEigenL2 μ (euclideanBall x 1) h ∧ EqOn h g (euclideanBall x 1) := fun x => by
    set Ω := euclideanBall x 1
    have hΩ : IsOpen Ω := isOpen_euclideanBall x 1
    set K := √(Real.exp ((euclideanNorm x + 1) ^ 2 / 2))
    have hK : 0 < K := Real.sqrt_pos.2 (Real.exp_pos _)
    have hfi : ∀ i, IsDiracEigenL2 μ Ω (f i) := fun i => ((hf i).ball x 1).1
    obtain ⟨h, hh, hlim⟩ := exists_tendsto_diracEigenNorm hn hΩ hfi fun ε hε => by
      obtain ⟨N, hN⟩ := hC (ε / K) (div_pos hε hK)
      refine ⟨N, fun r hr s hs => ?_⟩
      have h1 := (((hf r).sub (hf s)).ball x 1).2
      have h2 := hN r hr s hs
      calc _ ≤ K * diracEigenGaussNorm (fun x => f r x - f s x) := h1
        _ < K * (ε / K) := by gcongr
        _ = ε := by field_simp
    refine ⟨h, hh, fun y hy => ?_⟩
    obtain ⟨C, hCy⟩ := exists_norm_le_diracEigenNorm hn hΩ μ isCompact_singleton
      (singleton_subset_iff.2 hy)
    have hsub : ∀ i, IsDiracEigenL2 μ Ω (fun z => h z - f i z) := fun i => by
      have := hh.add hΩ ((hfi i).mul_const hΩ (-1))
      simp only [mul_neg, mul_one, ← sub_eq_add_neg] at this
      exact this
    have ht : Tendsto (fun i => CliffordSelf.ofCl (f i y)) atTop
        (𝓝 (CliffordSelf.ofCl (h y))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
        (by simpa using hlim.const_mul C)
      rw [← norm_neg]
      have := hCy _ (hsub i) y rfl
      convert this using 2
      change -(f i y - h y) = h y - f i y
      abel
    have := tendsto_nhds_unique ht (hgt y)
    exact this
  have hev : ∀ x, g =ᶠ[𝓝 x] (hloc x).choose := fun x =>
    Filter.eventually_of_mem ((isOpen_euclideanBall x 1).mem_nhds (by
      simp [euclideanBall, euclideanNorm, euclideanNormSq]))
      fun y hy => ((hloc x).choose_spec.2 hy).symm
  have hg1 : ContDiff ℝ 1 (fun y => 𝔈 n (g y)) := contDiff_iff_contDiffAt.2 fun x => by
    have hx : x ∈ euclideanBall x 1 := by simp [euclideanBall, euclideanNorm, euclideanNormSq]
    refine (((hloc x).choose_spec.1.1).contDiffAt
      ((isOpen_euclideanBall x 1).mem_nhds hx)).congr_of_eventuallyEq ?_
    exact (hev x).mono fun y hy => by simp only [hy]
  have hgD : ∀ x, smoothDirac g x = μ • g x := fun x => by
    have hx : x ∈ euclideanBall x 1 := by simp [euclideanBall, euclideanNorm, euclideanNormSq]
    rw [smoothDirac_congr_of_eventuallyEq (hev x), (hloc x).choose_spec.1.2.1 hx]
    exact congrArg (μ • ·) ((hloc x).choose_spec.2 hx)
  have hgc : Continuous (fun x => CliffordSelf.ofCl (g x)) := by
    simp_rw [ofCl_eq_cliffordSelfCoordEquiv]
    exact (cliffordSelfCoordEquiv n).continuous.comp hg1.continuous
  have hwc : Continuous fun x : EuclideanPoint n => Real.exp (-(euclideanNormSq x / 2)) :=
    ((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous.div_const 2).neg.rexp
  -- Fatou: `∫ e^{−|x|²/2} |g − f_s|² ≤ ε²` for `s ≥ N`
  have hfatou : ∀ ε > 0, ∃ N, ∀ s ≥ N,
      Integrable (fun x => Real.exp (-(euclideanNormSq x / 2)) *
        ‖CliffordSelf.ofCl (g x - f s x)‖ ^ 2) ∧
      ∫ x, Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (g x - f s x)‖ ^ 2 ≤
        ε ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun s hs => ?_⟩
    set F : ℕ → EuclideanPoint n → ENNReal := fun r x =>
      ENNReal.ofReal (Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (f r x - f s x)‖ ^ 2)
    have hFt : ∀ x, Tendsto (fun r => F r x) atTop (𝓝 (ENNReal.ofReal
        (Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (g x - f s x)‖ ^ 2))) :=
      fun x => by
        have h1 : Tendsto (fun r => CliffordSelf.ofCl (f r x) - CliffordSelf.ofCl (f s x)) atTop
            (𝓝 (CliffordSelf.ofCl (g x) - CliffordSelf.ofCl (f s x))) := (hgt x).sub_const _
        exact ENNReal.tendsto_ofReal ((h1.norm.pow 2).const_mul _)
    have hFm : ∀ r, AEMeasurable (F r) := fun r =>
      (ENNReal.continuous_ofReal.comp (hwc.mul
        (((hf r).continuous_ofCl.sub (hf s).continuous_ofCl).norm.pow 2))).measurable.aemeasurable
    have hlint : ∀ r ≥ N, ∫⁻ x, F r x ≤ ENNReal.ofReal (ε ^ 2) := fun r hr => by
      have hi := ((hf r).sub (hf s)).2.2
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun x => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h2 := (hN r hr s hs).le
      have h0 : 0 ≤ ∫ x, Real.exp (-(euclideanNormSq x / 2)) *
          ‖CliffordSelf.ofCl (f r x - f s x)‖ ^ 2 :=
        integral_nonneg fun x => by positivity
      have h3 := Real.sq_sqrt h0
      rw [diracEigenGaussNorm] at h2
      nlinarith [Real.sqrt_nonneg (∫ x, Real.exp (-(euclideanNormSq x / 2)) *
          ‖CliffordSelf.ofCl (f r x - f s x)‖ ^ 2)]
    have hfat : ∫⁻ x, ENNReal.ofReal (Real.exp (-(euclideanNormSq x / 2)) *
        ‖CliffordSelf.ofCl (g x - f s x)‖ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := by
      calc _ = ∫⁻ x, liminf (fun r => F r x) atTop :=
            lintegral_congr fun x => ((hFt x).liminf_eq).symm
        _ ≤ liminf (fun r => ∫⁻ x, F r x) atTop := lintegral_liminf_le' hFm
        _ ≤ ENNReal.ofReal (ε ^ 2) := Filter.liminf_le_of_frequently_le'
            (Filter.Eventually.frequently (Filter.eventually_atTop.2 ⟨N, hlint⟩))
    have hmeas : AEStronglyMeasurable (fun x => Real.exp (-(euclideanNormSq x / 2)) *
        ‖CliffordSelf.ofCl (g x - f s x)‖ ^ 2) :=
      (hwc.mul ((hgc.sub (hf s).continuous_ofCl).norm.pow 2)).aestronglyMeasurable
    have hint : Integrable (fun x => Real.exp (-(euclideanNormSq x / 2)) *
        ‖CliffordSelf.ofCl (g x - f s x)‖ ^ 2) :=
      ⟨hmeas, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by
        positivity)).2 (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => by positivity)
      hmeas]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfat
  obtain ⟨N1, hN1⟩ := hfatou 1 one_pos
  have hgint : Integrable (fun x => Real.exp (-(euclideanNormSq x / 2)) *
      ‖CliffordSelf.ofCl (g x)‖ ^ 2) := by
    refine Integrable.mono' (((hN1 N1 le_rfl).1.const_mul 2).add ((hf N1).2.2.const_mul 2))
      (hwc.mul (hgc.norm.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have h : ‖CliffordSelf.ofCl (g x)‖ ≤
        ‖CliffordSelf.ofCl (g x - f N1 x)‖ + ‖CliffordSelf.ofCl (f N1 x)‖ := by
      have := norm_add_le (CliffordSelf.ofCl (g x - f N1 x)) (CliffordSelf.ofCl (f N1 x))
      have he : CliffordSelf.ofCl (g x - f N1 x) + CliffordSelf.ofCl (f N1 x) =
          CliffordSelf.ofCl (g x) := by
        change g x - f N1 x + f N1 x = g x
        abel
      rwa [he] at this
    have hsq : ‖CliffordSelf.ofCl (g x)‖ ^ 2 ≤
        2 * ‖CliffordSelf.ofCl (g x - f N1 x)‖ ^ 2 + 2 * ‖CliffordSelf.ofCl (f N1 x)‖ ^ 2 := by
      nlinarith [mul_self_le_mul_self (norm_nonneg _) h,
        sq_nonneg (‖CliffordSelf.ofCl (g x - f N1 x)‖ - ‖CliffordSelf.ofCl (f N1 x)‖)]
    have hw := Real.exp_pos (-(euclideanNormSq x / 2))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    nlinarith
  refine ⟨g, ⟨hg1, hgD, hgint⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hfatou (ε / 2) (half_pos hε)
  refine ⟨N, fun s hs => ?_⟩
  have h0 : 0 ≤ diracEigenGaussNorm (fun x => g x - f s x) := Real.sqrt_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  calc diracEigenGaussNorm (fun x => g x - f s x) ≤ √((ε / 2) ^ 2) :=
        Real.sqrt_le_sqrt (hN s hs).2
    _ = ε / 2 := Real.sqrt_sq (by positivity)
    _ < ε := half_lt_self hε

/-- **`(f, g) = ∫ e^{−r²/2} \overline{f} g`**, the inner product of `WL₂(ℝ^m, e^{−r²/2})`. -/
def diracEigenGaussInner (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (∫ x, Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
    (cliffordSelfConj n (CliffordSelf.ofCl (f x))) (cliffordSelfConj n (CliffordSelf.ofCl (g x))) :
      CliffordSelf n).toCl

theorem IsDiracEigenGaussL2.integrable_inner {μ : ℝ}
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenGaussL2 μ f)
    (hg : IsDiracEigenGaussL2 μ g) :
    Integrable (fun x => Real.exp (-(euclideanNormSq x / 2)) *
      inner ℝ (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x))) := by
  refine ((hf.2.2.add hg.2.2).div_const 2).mono'
    ((((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous.div_const 2).neg.rexp.mul
      (hf.continuous_ofCl.inner hg.continuous_ofCl)).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  have hw := Real.exp_pos (-(euclideanNormSq x / 2))
  have hi := abs_real_inner_le_norm (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x))
  show ‖Real.exp (-(euclideanNormSq x / 2)) *
      inner ℝ (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x))‖ ≤
    (Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (f x)‖ ^ 2 +
      Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (g x)‖ ^ 2) / 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
  nlinarith [sq_nonneg (‖CliffordSelf.ofCl (f x)‖ - ‖CliffordSelf.ofCl (g x)‖),
    mul_le_mul_of_nonneg_left hi hw.le]

theorem IsDiracEigenGaussL2.integrable_conjMul {μ : ℝ}
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenGaussL2 μ f)
    (hg : IsDiracEigenGaussL2 μ g) :
    Integrable (fun x => Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
      (cliffordSelfConj n (CliffordSelf.ofCl (f x)))
      (cliffordSelfConj n (CliffordSelf.ofCl (g x)))) := by
  have hnc : ∀ a : CliffordSelf n, ‖cliffordSelfConj n a‖ = ‖a‖ := fun a => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_cliffordSelf, inner_cliffordSelf]
    exact cliffordInnerZero_cliffordConj _ _
  refine ((hf.2.2.add hg.2.2).div_const 2).mono'
    ((((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous.div_const 2).neg.rexp.smul
      (cliffordSelfConjMul.continuous₂.comp
        (((cliffordSelfConj n).continuous.comp hf.continuous_ofCl).prodMk
          ((cliffordSelfConj n).continuous.comp hg.continuous_ofCl)))).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  have hw := Real.exp_pos (-(euclideanNormSq x / 2))
  have hm := norm_cliffordSelfConjMul_le (cliffordSelfConj n (CliffordSelf.ofCl (f x)))
    (cliffordSelfConj n (CliffordSelf.ofCl (g x)))
  rw [hnc, hnc] at hm
  show ‖Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
      (cliffordSelfConj n (CliffordSelf.ofCl (f x)))
      (cliffordSelfConj n (CliffordSelf.ofCl (g x)))‖ ≤
    (Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (f x)‖ ^ 2 +
      Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (g x)‖ ^ 2) / 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  nlinarith [sq_nonneg (‖CliffordSelf.ofCl (f x)‖ - ‖CliffordSelf.ofCl (g x)‖),
    mul_le_mul_of_nonneg_left hm hw.le]

/-- The trace of `(f, g)` is the real inner product `∫ e^{−r²/2} (f, g)₀`. -/
theorem cliffordTrace_diracEigenGaussInner {μ : ℝ}
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsDiracEigenGaussL2 μ f)
    (hg : IsDiracEigenGaussL2 μ g) :
    cliffordTrace n (diracEigenGaussInner f g) = ∫ x, Real.exp (-(euclideanNormSq x / 2)) *
      inner ℝ (CliffordSelf.ofCl (f x)) (CliffordSelf.ofCl (g x)) := by
  have h1 : cliffordTrace n (diracEigenGaussInner f g) = cliffordSelfTrace (∫ x,
      Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
        (cliffordSelfConj n (CliffordSelf.ofCl (f x)))
        (cliffordSelfConj n (CliffordSelf.ofCl (g x)))) := rfl
  rw [h1, ← cliffordSelfTrace.integral_comp_comm (hf.integrable_conjMul hg)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [map_smul, smul_eq_mul]
  congr 1
  show cliffordTrace n (cliffordConj (f x) * cliffordConj (cliffordConj (g x))) =
    cliffordInnerZero n (f x) (g x)
  rw [cliffordConj_cliffordConj, cliffordTrace_mul_eq_cliffordInnerZero, cliffordConj_cliffordConj,
    cliffordInnerZero_comm]

/-- `WL₂(ℝ^m, e^{−r²/2})`, a real vector space. -/
def diracEigenGaussSubmodule (n : ℕ) (μ : ℝ) :
    Submodule ℝ (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  carrier := {f | IsDiracEigenGaussL2 μ f}
  zero_mem' := isDiracEigenGaussL2_zero μ
  add_mem' {f g} hf hg := hf.add hg
  smul_mem' r f hf := by
    have e : r • f = fun x => f x * algebraMap ℝ (EuclideanCliffordAlgebra n) r :=
      funext fun x => by rw [Pi.smul_apply, Algebra.smul_def, Algebra.commutes]
    rw [e]
    exact IsDiracEigenGaussL2.mul_const hf _

/-- **`WL₂(ℝ^m, e^{−r²/2})`** as a type. -/
def DiracEigenGaussSpace (n : ℕ) (μ : ℝ) : Type :=
  diracEigenGaussSubmodule n μ

namespace DiracEigenGaussSpace

variable {μ : ℝ}

instance : AddCommGroup (DiracEigenGaussSpace n μ) :=
  inferInstanceAs (AddCommGroup (diracEigenGaussSubmodule n μ))

instance : Module ℝ (DiracEigenGaussSpace n μ) :=
  inferInstanceAs (Module ℝ (diracEigenGaussSubmodule n μ))

/-- The function of an element. -/
def val (f : DiracEigenGaussSpace n μ) : EuclideanPoint n → EuclideanCliffordAlgebra n :=
  Subtype.val (show diracEigenGaussSubmodule n μ from f)

theorem val_mem (f : DiracEigenGaussSpace n μ) : IsDiracEigenGaussL2 μ f.val :=
  (show diracEigenGaussSubmodule n μ from f).2

theorem val_injective : Function.Injective (val : DiracEigenGaussSpace n μ → _) :=
  fun f g h => Subtype.val_injective (a₁ := (show diracEigenGaussSubmodule n μ from f))
    (a₂ := (show diracEigenGaussSubmodule n μ from g)) h

theorem val_add (f g : DiracEigenGaussSpace n μ) : (f + g).val = fun x => f.val x + g.val x :=
  rfl

theorem val_sub (f g : DiracEigenGaussSpace n μ) : (f - g).val = fun x => f.val x - g.val x :=
  rfl

theorem val_smul (r : ℝ) (f : DiracEigenGaussSpace n μ) :
    (r • f).val = fun x => f.val x * algebraMap ℝ (EuclideanCliffordAlgebra n) r :=
  funext fun x => by
    show r • f.val x = _
    rw [Algebra.smul_def, Algebra.commutes]

/-- The element of a function of `WL₂(ℝ^m, e^{−r²/2})`. -/
def mk (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (hf : IsDiracEigenGaussL2 μ f) :
    DiracEigenGaussSpace n μ :=
  show diracEigenGaussSubmodule n μ from ⟨f, hf⟩

theorem val_mk (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (hf : IsDiracEigenGaussL2 μ f) : (mk f hf).val = f :=
  rfl

/-- The left `ℝ_m`-action `a · f = f ā`. -/
instance : SMul (EuclideanCliffordAlgebra n) (DiracEigenGaussSpace n μ) :=
  ⟨fun a f => mk (fun x => f.val x * cliffordConj a) (f.val_mem.mul_const _)⟩

theorem val_cliffordSmul (a : EuclideanCliffordAlgebra n) (f : DiracEigenGaussSpace n μ) :
    (a • f).val = fun x => f.val x * cliffordConj a :=
  rfl

instance : Module (EuclideanCliffordAlgebra n) (DiracEigenGaussSpace n μ) where
  one_smul f := val_injective (by rw [val_cliffordSmul, cliffordConj_one]; simp)
  mul_smul a b f := val_injective (by
    simp only [val_cliffordSmul, cliffordConj_mul, mul_assoc])
  smul_zero a := val_injective (by
    rw [val_cliffordSmul]; funext x; exact zero_mul _)
  smul_add a f g := val_injective (by
    simp only [val_cliffordSmul, val_add, add_mul])
  add_smul a b f := val_injective (by
    simp only [val_cliffordSmul, val_add, map_add, mul_add])
  zero_smul f := val_injective (by
    simp only [val_cliffordSmul, map_zero, mul_zero]; rfl)

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra n) (DiracEigenGaussSpace n μ) where
  smul_assoc r a f := val_injective (by
    simp only [val_cliffordSmul, val_smul, map_smul]
    funext x
    rw [mul_assoc, Algebra.smul_def, Algebra.commutes])

/-- `∫ e^{−r²/2} (f, g)₀`, a real inner product (`n ≥ 1`). -/
instance instCore [hn : Fact (1 ≤ n)] : InnerProductSpace.Core ℝ (DiracEigenGaussSpace n μ) where
  inner f g := ∫ x, Real.exp (-(euclideanNormSq x / 2)) *
    inner ℝ (CliffordSelf.ofCl (f.val x)) (CliffordSelf.ofCl (g.val x))
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial]
    exact integral_congr_ae (.of_forall fun x => by beta_reduce; rw [real_inner_comm])
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
    exact integral_nonneg fun x => by positivity
  add_left f g h := by
    rw [← integral_add (f.val_mem.integrable_inner h.val_mem)
      (g.val_mem.integrable_inner h.val_mem)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show _ * inner ℝ (CliffordSelf.ofCl (f.val x) + CliffordSelf.ofCl (g.val x)) _ = _
    rw [inner_add_left, mul_add]
  smul_left f g r := by
    simp only [starRingEnd_apply, star_trivial]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h : CliffordSelf.ofCl ((r • f).val x) = r • CliffordSelf.ofCl (f.val x) := by
      rw [val_smul]
      show CliffordSelf.ofCl (f.val x * algebraMap ℝ _ r) = CliffordSelf.ofCl (r • f.val x)
      rw [Algebra.smul_def, Algebra.commutes]
    simp only [h, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  definite f h := by
    have h1 : diracEigenGaussNorm f.val = 0 := by
      have h2 : (∫ x, Real.exp (-(euclideanNormSq x / 2)) * inner ℝ (CliffordSelf.ofCl (f.val x))
          (CliffordSelf.ofCl (f.val x))) = 0 := h
      simp only [real_inner_self_eq_norm_sq] at h2
      rw [diracEigenGaussNorm, h2, Real.sqrt_zero]
    refine val_injective (funext fun x => ?_)
    obtain ⟨C, hC⟩ := norm_le_diracEigenGaussNorm hn.out μ x
    have := hC f.val f.val_mem
    rw [h1, mul_zero] at this
    exact norm_le_zero_iff.1 this

variable [Fact (1 ≤ n)]

instance : NormedAddCommGroup (DiracEigenGaussSpace n μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (DiracEigenGaussSpace n μ) :=
  InnerProductSpace.ofCore _

theorem inner_eq (f g : DiracEigenGaussSpace n μ) : inner ℝ f g =
    ∫ x, Real.exp (-(euclideanNormSq x / 2)) *
      inner ℝ (CliffordSelf.ofCl (f.val x)) (CliffordSelf.ofCl (g.val x)) :=
  rfl

theorem norm_eq (f : DiracEigenGaussSpace n μ) : ‖f‖ = diracEigenGaussNorm f.val := by
  rw [norm_eq_sqrt_real_inner, inner_eq, diracEigenGaussNorm]
  simp only [real_inner_self_eq_norm_sq]

/-- **[BSVA, Theorem 2.1]**, the completeness: `WL₂(ℝ^m, e^{−r²/2})` is a Hilbert space. -/
instance : CompleteSpace (DiracEigenGaussSpace n μ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨f, hf, hlim⟩ := exists_tendsto_diracEigenGaussNorm (Fact.out : 1 ≤ n)
    (f := fun i => (u i).val) (fun i => (u i).val_mem) fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun r hr s hs => ?_⟩
      have := hN r hr s hs
      rwa [dist_eq_norm, norm_eq, val_sub] at this
  refine ⟨mk f hf, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine hlim.congr fun i => ?_
  rw [norm_sub_rev, norm_eq, val_sub]
  rfl

/-- **`(f, g)`**, `ℝ_m`-valued, left-linear for `a · f = f ā`. -/
def cliffordInner (f g : DiracEigenGaussSpace n μ) : EuclideanCliffordAlgebra n :=
  diracEigenGaussInner f.val g.val

/-- **`WL₂(ℝ^m, e^{−r²/2})` is a Hilbert `ℝ_m`-module.** -/
theorem isCliffordInner : IsCliffordInner (cliffordInner (n := n) (μ := μ)) where
  add_left f f' g := by
    simp only [cliffordInner, diracEigenGaussInner]
    have e : (∫ x, Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
        (cliffordSelfConj n (CliffordSelf.ofCl ((f + f').val x)))
        (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) =
        (∫ x, Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
          (cliffordSelfConj n (CliffordSelf.ofCl (f.val x)))
          (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) +
        ∫ x, Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
          (cliffordSelfConj n (CliffordSelf.ofCl (f'.val x)))
          (cliffordSelfConj n (CliffordSelf.ofCl (g.val x))) := by
      rw [← integral_add (f.val_mem.integrable_conjMul g.val_mem)
        (f'.val_mem.integrable_conjMul g.val_mem)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      show _ • cliffordSelfConjMul (cliffordSelfConj n (CliffordSelf.ofCl (f.val x) +
        CliffordSelf.ofCl (f'.val x))) _ = _
      rw [map_add, map_add, add_apply, smul_add]
    rw [e]
    rfl
  smul_left a f g := by
    simp only [cliffordInner, diracEigenGaussInner]
    have e : (∫ x, Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
        (cliffordSelfConj n (CliffordSelf.ofCl ((a • f).val x)))
        (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) =
        ∫ x, cliffordSelfLeftMul a (Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
          (cliffordSelfConj n (CliffordSelf.ofCl (f.val x)))
          (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      beta_reduce
      rw [map_smul]
      congr 1
      rw [val_cliffordSmul]
      show CliffordSelf.ofCl (cliffordConj (f.val x * cliffordConj a) *
        cliffordConj (cliffordConj (g.val x))) =
        CliffordSelf.ofCl (a * (cliffordConj (f.val x) * cliffordConj (cliffordConj (g.val x))))
      rw [cliffordConj_mul, cliffordConj_cliffordConj, mul_assoc]
    rw [e, integral_cliffordSelfLeftMul _ a (f.val_mem.integrable_conjMul g.val_mem)]
    rfl
  trace_eq_inner f g := cliffordTrace_diracEigenGaussInner f.val_mem g.val_mem

omit [Fact (1 ≤ n)] in
/-- **Conjugate symmetry** `(g, f) = \overline{(f, g)}`. -/
theorem cliffordInner_comm (f g : DiracEigenGaussSpace n μ) :
    cliffordInner g f = cliffordConj (cliffordInner f g) := by
  have h1 : cliffordConj (cliffordInner f g) = cliffordSelfConj n (∫ x,
      Real.exp (-(euclideanNormSq x / 2)) • cliffordSelfConjMul
        (cliffordSelfConj n (CliffordSelf.ofCl (f.val x)))
        (cliffordSelfConj n (CliffordSelf.ofCl (g.val x)))) := rfl
  rw [h1, ← (cliffordSelfConj n).integral_comp_comm (f.val_mem.integrable_conjMul g.val_mem)]
  simp only [cliffordInner, diracEigenGaussInner]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [map_smul]
  congr 1
  show CliffordSelf.ofCl (cliffordConj (g.val x) * cliffordConj (cliffordConj (f.val x))) =
    CliffordSelf.ofCl
      (cliffordConj (cliffordConj (f.val x) * cliffordConj (cliffordConj (g.val x))))
  rw [cliffordConj_mul, cliffordConj_cliffordConj, cliffordConj_cliffordConj]

/-- Evaluation at `t`, bounded by [BSVA, Theorem 2.1]. -/
def evalCLM (t : EuclideanPoint n) : DiracEigenGaussSpace n μ →L[ℝ] CliffordSelf n :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => CliffordSelf.ofCl (f.val t)
      map_add' := fun f g => by rw [val_add]; rfl
      map_smul' := fun r f => by
        rw [val_smul, RingHom.id_apply]
        show CliffordSelf.ofCl (f.val t * algebraMap ℝ _ r) = CliffordSelf.ofCl (r • f.val t)
        rw [Algebra.smul_def, Algebra.commutes] }
    (by
      obtain ⟨C, hC⟩ := norm_le_diracEigenGaussNorm (Fact.out : 1 ≤ n) μ t
      exact ⟨C, fun f => by
        rw [norm_eq]
        exact hC f.val f.val_mem⟩)

/-- `f ↦ \overline{f(t)}`, left `ℝ_m`-linear for `a · f = f ā`. -/
def evalConj (t : EuclideanPoint n) :
    DiracEigenGaussSpace n μ →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n where
  toFun f := cliffordConj (f.val t)
  map_add' f g := by rw [val_add]; exact map_add _ _ _
  map_smul' a f := by
    rw [val_cliffordSmul, RingHom.id_apply, smul_eq_mul]
    show cliffordConj (f.val t * cliffordConj a) = a * cliffordConj (f.val t)
    rw [cliffordConj_mul, cliffordConj_cliffordConj]

theorem continuous_traceFunctional_evalConj (t : EuclideanPoint n) :
    Continuous (traceFunctional ∅ (evalConj (n := n) (μ := μ) t)) := by
  have h : (traceFunctional ∅ (evalConj (n := n) (μ := μ) t) :
      DiracEigenGaussSpace n μ → ℝ) = fun f => cliffordSelfTrace (cliffordSelfConj n
        (evalCLM (n := n) (μ := μ) t f)) :=
    funext fun f => by
      rw [traceFunctional_apply, euclideanCliffordMonomial_empty, one_mul]
      rfl
  rw [h]
  exact cliffordSelfTrace.continuous.comp ((cliffordSelfConj n).continuous.comp
    (evalCLM (n := n) (μ := μ) t).continuous)

/-- The representer of evaluation at `t`: some `g_t` with `f(t) = (g_t, f)`. -/
theorem exists_reproducing (t : EuclideanPoint n) :
    ∃ g : DiracEigenGaussSpace n μ, ∀ f : DiracEigenGaussSpace n μ,
      f.val t = cliffordInner g f := by
  obtain ⟨g, hg⟩ := exists_eq_cliffordInner (isCliffordInner (n := n) (μ := μ))
    (evalConj t) (continuous_traceFunctional_evalConj t)
  refine ⟨g, fun f => ?_⟩
  have h := hg f
  rw [cliffordInner_comm f g, ← h]
  exact (cliffordConj_cliffordConj _).symm

end DiracEigenGaussSpace

/-- **[BSVA, Theorem 2.1]**: `WL₂(ℝ^m, e^{−r²/2})` is a Hilbert module with reproducing kernel:
there is `B(x, t)` with `B(·, t) ∈ WL₂(ℝ^m, e^{−r²/2})` and
`f(t) = (B(·, t), f) = ∫ e^{−|x|²/2} \overline{B(x, t)} f(x)` for all its `f` and all `t`. -/
theorem exists_diracEigenGaussKernel (hn : 1 ≤ n) (μ : ℝ) :
    ∃ B : EuclideanPoint n → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ t, IsDiracEigenGaussL2 μ (fun x => B x t)) ∧
      ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenGaussL2 μ f → ∀ t,
        f t = diracEigenGaussInner (fun x => B x t) f := by
  have : Fact (1 ≤ n) := ⟨hn⟩
  choose g hg using fun t => DiracEigenGaussSpace.exists_reproducing (n := n) (μ := μ) t
  exact ⟨fun x t => (g t).val x, fun t => (g t).val_mem, fun f hf t =>
    hg t (DiracEigenGaussSpace.mk f hf)⟩

/-! ## [BSVA, Theorem 3.1]: polymonogenic functions with the Gaussian weight -/

/-- `∫ g ≤ (μ univ)^{1/2} (∫ g²)^{1/2}` for a finite measure, by `g ≤ (g²/t + t)/2`. -/
theorem integral_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, g x ∂μ ≤ √(μ.real Set.univ) * √(∫ x, g x ^ 2 ∂μ) := by
  set V := μ.real Set.univ
  set I := ∫ x, g x ^ 2 ∂μ
  have hV : 0 ≤ V := measureReal_nonneg
  have hI : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hbound : ∀ t > 0, ∫ x, g x ∂μ ≤ (I / t + t * V) / 2 := fun t ht => by
    have h : ∀ x, g x ≤ (g x ^ 2 / t + t) / 2 := fun x => by
      rw [le_div_iff₀ two_pos, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
      nlinarith [sq_nonneg (g x - t)]
    calc ∫ x, g x ∂μ ≤ ∫ x, (g x ^ 2 / t + t) / 2 ∂μ := integral_mono hg
          (((hg2.div_const t).add (integrable_const t)).div_const 2) h
      _ = (I / t + t * V) / 2 := by
          rw [integral_div, integral_add (hg2.div_const t) (integrable_const t),
            integral_div, integral_const, smul_eq_mul, mul_comm]
  rcases hI.eq_or_lt with hI0 | hIpos
  · rw [← hI0, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hbound (2 * ε / (V + 1)) (by positivity)
    rw [← hI0, zero_div, zero_add] at this
    refine this.trans ?_
    rw [zero_add, div_le_iff₀ two_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rcases hV.eq_or_lt with hV0 | hVpos
    · have := hbound 1 one_pos
      have h2 : ∀ t > 0, ∫ x, g x ∂μ ≤ I / t / 2 := fun t ht => by
        have := hbound t ht; rw [← hV0, mul_zero, add_zero] at this; exact this
      rw [← hV0, Real.sqrt_zero, zero_mul]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      refine (h2 (I / ε) (by positivity)).trans ?_
      rw [div_div_cancel₀ hIpos.ne']
      linarith
    · refine (hbound (√I / √V) (by positivity)).trans (le_of_eq ?_)
      have hsI := Real.sq_sqrt hI
      have hsV := Real.sq_sqrt hV
      have h1 : 0 < √I := Real.sqrt_pos.2 hIpos
      have h2 : 0 < √V := Real.sqrt_pos.2 hVpos
      field_simp
      nlinarith [hsI, hsV]

/-- **[BSVA, Theorem 3.1]**, the bound its proof verifies: for every `x ∈ ℝ^m`, `m ≥ 2`, there is
a constant `C(x)` with `|f(x)| ≤ C(x) ‖f‖` for every `f ∈ C^p(ℝ^m)` polymonogenic of order `p`,
`∂ₓ^p f = 0`, with `∫ e^{−|x|²/2} |f|² < ∞`.  Such an `f` is smooth and polyharmonic
([BCRS89, §2]) and is reproduced by a bounded radial kernel supported in the unit ball
(`integral_radial_smul_eq_of_polyharmonic`). -/
theorem norm_le_diracEigenGaussNorm_of_polymonogenic (hn : 2 ≤ n) {p : ℕ}
    (x : EuclideanPoint n) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n,
      ContDiff ℝ p (fun y => 𝔈 n (f y)) → (∀ y, smoothDirac^[p] f y = 0) →
      Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) * ‖CliffordSelf.ofCl (f y)‖ ^ 2) →
        ‖CliffordSelf.ofCl (f x)‖ ≤ C * diracEigenGaussNorm f := by
  set e := euclideanSpaceEquiv n
  set x' := e.symm x
  obtain ⟨Φ, hΦ, hΦR, -, hmom⟩ := exists_polyharmonicKernel (N := n) ((p + 1) / 2) one_pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  set B := Metric.closedBall x' 1
  set V := (volume.restrict B).real Set.univ
  set R := ‖x'‖ + 1
  set c := ‖((cliffordSelfCoordEquiv n).symm : CliffordSelf n →L[ℝ] EuclideanCliffordCoordinates n)‖
  set c' := ‖(cliffordSelfCoordEquiv n : EuclideanCliffordCoordinates n →L[ℝ] CliffordSelf n)‖
  refine ⟨c' * (|M| * (c * (√V * √(Real.exp (R ^ 2 / 2))))), fun f hf hD hint => ?_⟩
  have hcd : CliffordContDiffOn p f Set.univ := hf.contDiffOn
  have hsm := cliffordSmoothOn_of_smoothDirac_iterate_eqOn_zero (by omega) isOpen_univ hcd
    fun y _ => hD y
  have hΔ := smoothLaplacian_iterate_eqOn_zero_of_smoothDirac_iterate isOpen_univ hcd
    fun y _ => hD y
  have hid := integral_radial_smul_eq_of_polyharmonic hn (hΦ.of_le (by norm_cast)) one_pos hΦR
    hmom isOpen_univ hsm (fun y _ => hΔ y trivial) (x := x') (ρ := 2) (by norm_num)
    fun _ _ => trivial
  have hx : cliffordCoordinatesL2 f x' = 𝔈 n (f x) := by
    simp only [cliffordCoordinatesL2, cliffordCoordinates, x', e,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hx] at hid
  -- `g(y) = |f(e y)|₀`
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ‖CliffordSelf.ofCl (f (e y))‖
  have hgc : Continuous g := by
    simp only [g, ofCl_eq_cliffordSelfCoordEquiv]
    exact ((cliffordSelfCoordEquiv n).continuous.comp
      (hf.continuous.comp e.continuous)).norm
  have hcoord : ∀ y, ‖cliffordCoordinatesL2 f y‖ ≤ c * g y := fun y => by
    have : cliffordCoordinatesL2 f y = ((cliffordSelfCoordEquiv n).symm :
        CliffordSelf n →L[ℝ] EuclideanCliffordCoordinates n) (CliffordSelf.ofCl (f (e y))) := by
      simp [cliffordCoordinatesL2, cliffordCoordinates, ofCl_eq_cliffordSelfCoordEquiv, e]
    rw [this]
    exact ContinuousLinearMap.le_opNorm _ _
  -- the kernel bound
  have h1 : ‖𝔈 n (f x)‖ ≤ |M| * (c * ∫ y in B, g y) := by
    rw [← hid]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ y, ‖Φ ‖y - x'‖ • cliffordCoordinatesL2 f y‖ ≤
        B.indicator (fun y => |M| * (c * g y)) y := fun y => by
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, norm_smul]
        have hy' : ‖y - x'‖ ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, by
          simpa [B, dist_eq_norm] using hy⟩
        exact mul_le_mul ((hM _ hy').trans (le_abs_self M)) (hcoord y) (norm_nonneg _)
          (abs_nonneg M)
      · rw [indicator_of_notMem hy, hΦR _ (by
          simp only [B, Metric.mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le)]
        simp
    have hintB : Integrable (B.indicator fun y => |M| * (c * g y)) :=
      (((continuous_const.mul (continuous_const.mul hgc)).continuousOn).integrableOn_compact
        (isCompact_closedBall x' 1)).integrable_indicator measurableSet_closedBall
    refine (integral_mono_of_nonneg (.of_forall fun y => norm_nonneg _) hintB
      (.of_forall hle)).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_closedBall, integral_const_mul, integral_const_mul]
  -- Cauchy–Schwarz on the ball and the weight
  have hfin : IsFiniteMeasure (volume.restrict B) := by
    rw [isFiniteMeasure_restrict]; exact (isCompact_closedBall x' 1).measure_lt_top.ne
  have hgB : Integrable g (volume.restrict B) :=
    hgc.continuousOn.integrableOn_compact (isCompact_closedBall x' 1)
  have hg2B : Integrable (fun y => g y ^ 2) (volume.restrict B) :=
    (hgc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x' 1)
  have h2 := integral_le_sqrt_mul_sqrt hgB hg2B
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    Real.exp (-(euclideanNormSq (e y) / 2)) * g y ^ 2
  have hwint : Integrable w := by
    have := measurePreserving_euclideanSpaceEquiv.integrable_comp_emb
      (euclideanSpaceEquiv n).toHomeomorph.measurableEmbedding |>.2 hint
    exact this
  have h3 : ∫ y in B, g y ^ 2 ≤ Real.exp (R ^ 2 / 2) * ∫ y, w y := by
    rw [← integral_const_mul]
    have hw0 : ∀ y, 0 ≤ Real.exp (R ^ 2 / 2) * w y := fun y =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have h3b : ∫ y in B, Real.exp (R ^ 2 / 2) * w y ≤ ∫ y, Real.exp (R ^ 2 / 2) * w y :=
      setIntegral_le_integral (hwint.const_mul _) (.of_forall hw0)
    refine le_trans ?_ h3b
    refine setIntegral_mono_on hg2B (hwint.const_mul _).integrableOn
      measurableSet_closedBall fun y hy => ?_
    have hyR : ‖y‖ ≤ R := by
      have : ‖y - x'‖ ≤ 1 := by simpa [B, dist_eq_norm] using hy
      simp only [R]; linarith [norm_sub_norm_le y x']
    have hsq : euclideanNormSq (e y) ≤ R ^ 2 := by
      rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]
      exact pow_le_pow_left₀ (norm_nonneg y) hyR 2
    simp only [w]
    rw [← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by linarith))
  have hw : ∫ y, w y = diracEigenGaussNorm f ^ 2 := by
    rw [diracEigenGaussNorm, Real.sq_sqrt (integral_nonneg fun y => by positivity)]
    exact integral_euclideanSpaceEquiv (fun z => Real.exp (-(euclideanNormSq z / 2)) *
      ‖CliffordSelf.ofCl (f z)‖ ^ 2)
  have hN : 0 ≤ diracEigenGaussNorm f := Real.sqrt_nonneg _
  have h4 : √(∫ y in B, g y ^ 2) ≤ √(Real.exp (R ^ 2 / 2)) * diracEigenGaussNorm f := by
    rw [← Real.sqrt_sq hN, ← Real.sqrt_mul (Real.exp_pos _).le, ← hw]
    exact Real.sqrt_le_sqrt h3
  have h5 : ‖CliffordSelf.ofCl (f x)‖ ≤ c' * ‖𝔈 n (f x)‖ := by
    rw [ofCl_eq_cliffordSelfCoordEquiv]
    exact ContinuousLinearMap.le_opNorm
      (cliffordSelfCoordEquiv n : EuclideanCliffordCoordinates n →L[ℝ] CliffordSelf n) _
  have hc : 0 ≤ c := by simp only [c]; positivity
  have hc' : 0 ≤ c' := by simp only [c']; positivity
  calc ‖CliffordSelf.ofCl (f x)‖ ≤ c' * ‖𝔈 n (f x)‖ := h5
    _ ≤ c' * (|M| * (c * (√V * √(∫ y in B, g y ^ 2)))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hc'
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc) (abs_nonneg M)
    _ ≤ c' * (|M| * (c * (√V * (√(Real.exp (R ^ 2 / 2)) * diracEigenGaussNorm f)))) := by
        gcongr
    _ = _ := by ring
end CliffordAnalysis
