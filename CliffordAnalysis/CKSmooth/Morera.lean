/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.Morera
import CliffordAnalysis.CKSmooth.Identification
import CliffordAnalysis.CKSmooth.Exponential

/-!
# Cauchy's and Morera's theorems on boxes in the `(x₀, x)` model

In the source's model, `(∂₀ + D) F = 0` with `e₀ = 1`, the oriented surface element is `dσ = n₀ + ∑ⱼ eⱼ nⱼ`
[DSS92, II.0.2.1, p. 144]. On a box `[a, b]` in the coordinates `(x₀, x₁, …, xₙ)` the flux `∫_{∂[a, b]} dσ F` is
`ckBoxFlux`: the faces `xᵢ = aᵢ`, `bᵢ` with the normals `∓eᵢ`, `e₀ = 1`.

* `boxFlux_ckIdentificationCoordinates` — under the `e₀` identification `ψ` it is the flux of [BDS82, 9.4] times
  `e₀`: `∫_{∂I} dσ ψ(F) = e₀ ψ(∫_{∂I} dσ F)`, since `eᵢ₊₁ ψ(v) = e₀ ψ(eᵢ v)`
  (`cliffordCoordinateMulι_ckIdentificationCoordinates`).
* `ckBoxFlux_eq_zero` — **Cauchy's theorem** [DSS92, II.0.2.1, Corollary 2, p. 145]: the flux of a solution through
  a box in its domain vanishes.
* `smoothCKMonogenicOnNhd_of_ckBoxFlux_eq_zero`, `smoothCKMonogenicOnNhd_iff_ckBoxFlux_eq_zero` — **Morera's
  theorem** [DSS92, II.0.2.3, Theorem 1, p. 150], `n ≥ 1`: a continuous function with vanishing flux through every
  box in an open set solves `(∂₀ + D) F = 0` there.
* `ckBoxFluxMul_eq_integral` — **Stokes' formula** [DSS92, II.0.2.1, Theorem, p. 144] on boxes,
  `∫_{∂[a, b]} g dσ f = ∫ ((g ∂) f + g (∂ f))`, `∂ = ∂₀ + D`, through the right operator in coordinates
  (`euclideanCliffordCoordinateEquiv_smoothCKRightDirac`); `ckBoxFluxMul_eq_zero` — Cauchy's theorem for `g` right and
  `f` left monogenic [DSS92, II.0.2.1, Corollary 1, p. 145].

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- Multiplication by the generator `eᵢ` of the normal `n₀ + ∑ⱼ eⱼ nⱼ`, `e₀ = 1`, in coordinates. -/
def ckNormalMul (i : Fin (n + 1)) : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  Fin.cases (ContinuousLinearMap.id ℝ _) (fun j => cliffordCoordinateMulι j) i

/-- The flux `∫_{∂[a, b]} dσ g` in the `(x₀, x)` model, `dσ = n₀ + ∑ⱼ eⱼ nⱼ` [DSS92, II.0.2.1, p. 144], of `g` given in
the coordinates `(x₀, x₁, …, xₙ)`: the face `xᵢ = bᵢ` carries the normal `eᵢ` and `xᵢ = aᵢ` the normal `−eᵢ`,
`e₀ = 1`. -/
def ckBoxFlux (a b : EuclideanPoint (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n) : EuclideanCliffordCoordinates n :=
  ∑ i, ckNormalMul i
    ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (b i) x)) -
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (a i) x))

/-- `eᵢ ψ(v) = e₀ ψ(eᵢ v)` in coordinates, `e₀ = 1` on the right: `ι_succ_eq_ckE0_mul_ckIdentification`. -/
theorem cliffordCoordinateMulι_ckIdentificationCoordinates (i : Fin (n + 1))
    (v : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMulι i (ckIdentificationCoordinates n v) =
      cliffordCoordinateMulι 0 (ckIdentificationCoordinates n (ckNormalMul i v)) := by
  obtain ⟨a, rfl⟩ := (euclideanCliffordCoordinateEquiv n).surjective v
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ckNormalMul]
  · simp only [ckNormalMul, Fin.cases_succ, cliffordCoordinateMulι, ckIdentificationCoordinates,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul]
    rw [ι_succ_eq_ckE0_mul_ckIdentification, mul_assoc]

/-- **The flux under the `e₀` identification**: `∫_{∂[a, b]} dσ ψ(g) = e₀ ψ(∫_{∂[a, b]} dσ g)` for `g` continuous on
the box, the left flux that of [BDS82, 9.4] (`boxFlux`), the right one in the `(x₀, x)` model. -/
theorem boxFlux_ckIdentificationCoordinates {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n} (hg : ContinuousOn g (Icc a b)) :
    boxFlux a b (ckIdentificationCoordinates n ∘ g) =
      cliffordCoordinateMulι 0 (ckIdentificationCoordinates n (ckBoxFlux a b g)) := by
  unfold boxFlux ckBoxFlux
  simp only [map_sum, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ckIdentificationCoordinates n).integral_comp_comm (integrableOn_face hg i ⟨hab i, le_rfl⟩),
    (ckIdentificationCoordinates n).integral_comp_comm (integrableOn_face hg i ⟨le_rfl, hab i⟩), ← map_sub,
    cliffordCoordinateMulι_ckIdentificationCoordinates]

/-- `w ↦ e₀ ψ(w)` is injective in coordinates: `e₀² = −1` and `ψ` is injective. -/
theorem cliffordCoordinateMulι_zero_ckIdentificationCoordinates_eq_zero {w : EuclideanCliffordCoordinates n}
    (h : cliffordCoordinateMulι 0 (ckIdentificationCoordinates n w) = 0) : w = 0 := by
  obtain ⟨a, rfl⟩ := (euclideanCliffordCoordinateEquiv n).surjective w
  simp only [cliffordCoordinateMulι, ckIdentificationCoordinates, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_eq_zero_iff _ (LinearEquiv.injective _)] at h
  have h' := congrArg (ckE0 n * ·) h
  simp only [← mul_assoc, ckE0_mul_ckE0, neg_one_mul, neg_eq_zero, mul_zero] at h'
  rw [ckIdentification_injective (h'.trans (map_zero _).symm), map_zero]

/-- The coordinates of `ψ ∘ F ∘ split` are `ψ` applied to those of `F ∘ split`. -/
theorem cliffordCoordinates_ckIdentification_ckSplitCLM (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordCoordinates (fun z => ckIdentification n (F (ckSplitCLM n z))) =
      ckIdentificationCoordinates n ∘ (ckCoordinates F ∘ ckSplitCLM n) := by
  funext z
  simp [ckIdentificationCoordinates, cliffordCoordinates, ckCoordinates]

/-- **Cauchy's theorem on a box** [DSS92, II.0.2.1, Corollary 2, p. 145]: for `F` solving `(∂₀ + D) F = 0` on an open
`O` and a box `[a, b]` inside it, `∫_{∂[a, b]} dσ F = 0` — [BDS82, 9.4] for `ψ ∘ F ∘ split`
(`boxFlux_ckIdentificationCoordinates`). -/
theorem ckBoxFlux_eq_zero {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)} (hO : IsOpen O)
    (hsub : Icc a b ⊆ ckSplitCLM n ⁻¹' O) (hF : SmoothCKMonogenicOnNhd F O) :
    ckBoxFlux a b (ckCoordinates F ∘ ckSplitCLM n) = 0 := by
  have hU : IsOpen (ckSplitCLM n ⁻¹' O) := hO.preimage (ckSplitCLM n).continuous
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1
    (smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification.1 hF)
  have h := boxFlux_eq_zero hab hU hsub (hs.cliffordContDiffOn 1) hD
  have hc : ContinuousOn (ckCoordinates F ∘ ckSplitCLM n) (Icc a b) := fun y hy =>
    ((hF _ (hsub hy)).1.continuousAt.comp (ckSplitCLM n).continuous.continuousAt).continuousWithinAt
  rw [cliffordCoordinates_ckIdentification_ckSplitCLM, boxFlux_ckIdentificationCoordinates hab hc] at h
  exact cliffordCoordinateMulι_zero_ckIdentificationCoordinates_eq_zero h

/-- **Morera's theorem** [DSS92, II.0.2.3, Theorem 1, p. 150], `n ≥ 1`: `F` with coordinates continuous on an open `O`
and `∫_{∂[a, b]} dσ F = 0` for every box `[a, b]` in `O` solves `(∂₀ + D) F = 0` on `O` — [BDS82, 10.4]
(`smoothMonogenicOnNhd_of_boxFlux_eq_zero`) for `ψ ∘ F ∘ split`. -/
theorem smoothCKMonogenicOnNhd_of_ckBoxFlux_eq_zero (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)} (hO : IsOpen O)
    (hF : ContinuousOn (ckCoordinates F) O)
    (hflux : ∀ a b, a ≤ b → Icc a b ⊆ ckSplitCLM n ⁻¹' O → ckBoxFlux a b (ckCoordinates F ∘ ckSplitCLM n) = 0) :
    SmoothCKMonogenicOnNhd F O := by
  have hc : ContinuousOn (ckCoordinates F ∘ ckSplitCLM n) (ckSplitCLM n ⁻¹' O) :=
    hF.comp (ckSplitCLM n).continuous.continuousOn fun z hz => hz
  rw [smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification]
  refine smoothMonogenicOnNhd_of_boxFlux_eq_zero (by omega) (hO.preimage (ckSplitCLM n).continuous) ?_
    fun a b hab hsub => ?_
  · rw [cliffordCoordinates_ckIdentification_ckSplitCLM]
    exact (ckIdentificationCoordinates n).continuous.comp_continuousOn hc
  · rw [cliffordCoordinates_ckIdentification_ckSplitCLM, boxFlux_ckIdentificationCoordinates hab (hc.mono hsub),
      hflux a b hab hsub, map_zero, map_zero]

/-- **Morera's theorem** [DSS92, II.0.2.1, Corollary 2, p. 145; II.0.2.3, Theorem 1, p. 150], `n ≥ 1`: `F` solves
`(∂₀ + D) F = 0` on an open `O` iff its coordinates are continuous there with `∫_{∂[a, b]} dσ F = 0` for every box
`[a, b]` in `O`. -/
theorem smoothCKMonogenicOnNhd_iff_ckBoxFlux_eq_zero (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)} (hO : IsOpen O) :
    SmoothCKMonogenicOnNhd F O ↔ ContinuousOn (ckCoordinates F) O ∧
      ∀ a b, a ≤ b → Icc a b ⊆ ckSplitCLM n ⁻¹' O → ckBoxFlux a b (ckCoordinates F ∘ ckSplitCLM n) = 0 :=
  ⟨fun h => ⟨fun p hp => (h p hp).1.continuousAt.continuousWithinAt,
      fun _ _ hab hsub => ckBoxFlux_eq_zero hab hO hsub h⟩,
    fun h => smoothCKMonogenicOnNhd_of_ckBoxFlux_eq_zero hn hO h.1 h.2⟩

/-! ### The two-sided Stokes formula -/

/-- **`∂₀ + D` acting on the right, in coordinates**: `G (∂₀ + D) = ∂₀G + ∑ⱼ ∂ⱼG eⱼ` at a point where the coordinates
are differentiable. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKRightDirac
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    euclideanCliffordCoordinateEquiv n (smoothCKRightDirac G p) =
      fderiv ℝ (ckCoordinates G) p ((1 : ℝ), (0 : EuclideanPoint n)) +
        ∑ j, (cliffordMulCoord n).flip (euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)))
          (fderiv ℝ (ckCoordinates G) p ((0 : ℝ), standardBasisVector j)) := by
  rw [smoothCKRightDirac, map_add]
  have hG' : HasFDerivAt (ckCoordinates G) (fderiv ℝ (ckCoordinates G) p) (p.1, p.2) := hG.hasFDerivAt
  congr 1
  · have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint n)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hc := hG'.comp_hasDerivAt p.1 hl
    rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
    funext s
    exact (hasDerivAt_pi.1 hc s).deriv
  · have hr : HasFDerivAt (fun x : EuclideanPoint n => (p.1, x))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) p.2 := hasFDerivAt_prodMk_right p.1 p.2
    have hc := hG'.comp p.2 hr
    have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => G (p.1, x)) p.2 := hc.differentiableAt
    simp only [smoothRightDirac, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.flip_apply, ← cliffordMulCoord_apply]
    congr 2
    have hfd : fderiv ℝ (cliffordCoordinates fun x => G (p.1, x)) p.2 =
        (fderiv ℝ (ckCoordinates G) p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) := hc.fderiv
    rw [← cliffordCoordinates_apply (smoothPartial j fun x => G (p.1, x)),
      cliffordCoordinates_smoothPartial_apply j _ _ hd, hfd]
    rfl

/-- The generators of the normal `n₀ + ∑ⱼ eⱼ nⱼ`, `e₀ = 1`, as Clifford elements. -/
def ckNormal (i : Fin (n + 1)) : EuclideanCliffordAlgebra n :=
  Fin.cases 1 (fun j => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) i

/-- The flux `∫_{∂[a, b]} g dσ f` in the `(x₀, x)` model [DSS92, II.0.2.1, p. 144], `dσ = n₀ + ∑ⱼ eⱼ nⱼ`, of `g`, `f`
given on `ℝ × ℝⁿ`, the box in the coordinates `(x₀, x₁, …, xₙ)`. -/
def ckBoxFluxMul (a b : EuclideanPoint (n + 1)) (g f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n :=
  ∑ i, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), euclideanCliffordCoordinateEquiv n
      (g (ckSplitCLM n (i.insertNth (b i) x)) * ckNormal i * f (ckSplitCLM n (i.insertNth (b i) x)))) -
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), euclideanCliffordCoordinateEquiv n
      (g (ckSplitCLM n (i.insertNth (a i) x)) * ckNormal i * f (ckSplitCLM n (i.insertNth (a i) x))))


/-- **Stokes' formula on a box in the `(x₀, x)` model** [DSS92, II.0.2.1, Theorem, p. 144]: for `g`, `f` with coordinates
of class `C¹` on an open `O ⊆ ℝ × ℝⁿ` and a box `[a, b]` in it, `∫_{∂[a, b]} g dσ f = ∫_{[a, b]} ((g ∂) f + g (∂ f))`,
`∂ = ∂₀ + D` acting on the right of `g` and on the left of `f`, `dσ = n₀ + ∑ⱼ eⱼ nⱼ`; the divergence theorem on boxes
for the field `i ↦ g eᵢ f`. -/
theorem ckBoxFluxMul_eq_integral {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)} (hO : IsOpen O)
    (hsub : Icc a b ⊆ ckSplitCLM n ⁻¹' O) (hg : ContDiffOn ℝ 1 (ckCoordinates g) O)
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) O) :
    ckBoxFluxMul a b g f = ∫ y in Icc a b, euclideanCliffordCoordinateEquiv n
      (smoothCKRightDirac g (ckSplitCLM n y) * f (ckSplitCLM n y) +
        g (ckSplitCLM n y) * smoothCKDirac f (ckSplitCLM n y)) := by
  have hMe : ∀ v w : EuclideanCliffordCoordinates n, cliffordMulCoord n v w =
      euclideanCliffordCoordinateEquiv n ((euclideanCliffordCoordinateEquiv n).symm v *
        (euclideanCliffordCoordinateEquiv n).symm w) := fun v w => by
    rw [← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hdg : ∀ p ∈ O, HasFDerivAt (ckCoordinates g) (fderiv ℝ (ckCoordinates g) p) p := fun p hp =>
    ((hg.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hdf : ∀ p ∈ O, HasFDerivAt (ckCoordinates f) (fderiv ℝ (ckCoordinates f) p) p := fun p hp =>
    ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨G, hGdef⟩ : ∃ G : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n,
      G = ckCoordinates g ∘ ckSplitCLM n := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n,
      F = ckCoordinates f ∘ ckSplitCLM n := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : Fin (n + 1) → EuclideanCliffordCoordinates n,
      E = fun i => euclideanCliffordCoordinateEquiv n (ckNormal i) := ⟨_, rfl⟩
  have hdG : ∀ y ∈ ckSplitCLM n ⁻¹' O,
      HasFDerivAt G ((fderiv ℝ (ckCoordinates g) (ckSplitCLM n y)).comp (ckSplitCLM n)) y := fun y hy => by
    rw [hGdef]; exact (hdg _ hy).comp y (ckSplitCLM n).hasFDerivAt
  have hdF : ∀ y ∈ ckSplitCLM n ⁻¹' O,
      HasFDerivAt F ((fderiv ℝ (ckCoordinates f) (ckSplitCLM n y)).comp (ckSplitCLM n)) y := fun y hy => by
    rw [hFdef]; exact (hdf _ hy).comp y (ckSplitCLM n).hasFDerivAt
  obtain ⟨Φ', hΦ'def⟩ : ∃ Φ' : Fin (n + 1) → EuclideanPoint (n + 1) →
      EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n,
      Φ' = fun i y => (cliffordMulCoord n (cliffordMulCoord n (G y) (E i))).comp
          ((fderiv ℝ (ckCoordinates f) (ckSplitCLM n y)).comp (ckSplitCLM n)) +
        ((cliffordMulCoord n).flip (F y)).comp (((cliffordMulCoord n).flip (E i)).comp
          ((fderiv ℝ (ckCoordinates g) (ckSplitCLM n y)).comp (ckSplitCLM n))) := ⟨_, rfl⟩
  have hΦ : ∀ i, ∀ y ∈ ckSplitCLM n ⁻¹' O,
      HasFDerivAt (fun y => cliffordMulCoord n (cliffordMulCoord n (G y) (E i)) (F y)) (Φ' i y) y := by
    intro i y hy
    have h := (cliffordMulCoord n).hasFDerivAt_of_bilinear
      (((cliffordMulCoord n).flip (E i)).hasFDerivAt.comp y (hdG y hy)) (hdF y hy)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [hΦ'def]
    simp only [add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, Function.comp_apply]
  -- the divergence is the integrand
  have hS : ∀ y ∈ ckSplitCLM n ⁻¹' O, ∑ i, Φ' i y (Pi.single i 1) =
      euclideanCliffordCoordinateEquiv n (smoothCKRightDirac g (ckSplitCLM n y) * f (ckSplitCLM n y) +
        g (ckSplitCLM n y) * smoothCKDirac f (ckSplitCLM n y)) := by
    intro y hy
    have hR := euclideanCliffordCoordinateEquiv_smoothCKRightDirac (hdg _ hy).differentiableAt
    have hL := euclideanCliffordCoordinateEquiv_smoothCKDirac (hdf _ hy).differentiableAt
    rw [Fin.sum_univ_succ, hΦ'def]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      show (Pi.single 0 1 : EuclideanPoint (n + 1)) = standardBasisVector 0 from rfl,
      show ∀ j : Fin n, (Pi.single j.succ 1 : EuclideanPoint (n + 1)) = standardBasisVector j.succ from
        fun j => rfl,
      ckSplitCLM_standardBasisVector_zero, ckSplitCLM_standardBasisVector_succ]
    rw [map_add, ← cliffordMulCoord_apply, ← cliffordMulCoord_apply, hR, hL]
    simp only [hMe, hEdef, hGdef, hFdef, cliffordCoordinateMulι, ckNormal, Fin.cases_zero, Fin.cases_succ,
      ckCoordinates, LinearEquiv.symm_apply_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.mulLeft_apply,
      ContinuousLinearMap.flip_apply, map_add, map_sum, add_apply, sum_apply, mul_one, mul_add,
      Finset.mul_sum, mul_assoc, Finset.sum_add_distrib]
    abel
  have hG : ContinuousOn G (ckSplitCLM n ⁻¹' O) := by
    rw [hGdef]; exact hg.continuousOn.comp (ckSplitCLM n).continuous.continuousOn fun y hy => hy
  have hF : ContinuousOn F (ckSplitCLM n ⁻¹' O) := by
    rw [hFdef]; exact hf.continuousOn.comp (ckSplitCLM n).continuous.continuousOn fun y hy => hy
  have hg' : ContinuousOn (fun y => fderiv ℝ (ckCoordinates g) (ckSplitCLM n y)) (ckSplitCLM n ⁻¹' O) :=
    (hg.continuousOn_fderiv_of_isOpen hO le_rfl).comp (ckSplitCLM n).continuous.continuousOn fun y hy => hy
  have hf' : ContinuousOn (fun y => fderiv ℝ (ckCoordinates f) (ckSplitCLM n y)) (ckSplitCLM n ⁻¹' O) :=
    (hf.continuousOn_fderiv_of_isOpen hO le_rfl).comp (ckSplitCLM n).continuous.continuousOn fun y hy => hy
  have hcont : ContinuousOn (fun y => ∑ i, Φ' i y (Pi.single i 1)) (ckSplitCLM n ⁻¹' O) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h1 : ContinuousOn (fun y => cliffordMulCoord n (cliffordMulCoord n (G y) (E i))
        (fderiv ℝ (ckCoordinates f) (ckSplitCLM n y) (ckSplitCLM n (Pi.single i 1)))) (ckSplitCLM n ⁻¹' O) :=
      ((cliffordMulCoord n).continuous.comp_continuousOn (((cliffordMulCoord n).continuous.comp_continuousOn
        hG).clm_apply continuousOn_const)).clm_apply (hf'.clm_apply continuousOn_const)
    have h2 : ContinuousOn (fun y => cliffordMulCoord n ((cliffordMulCoord n).flip (E i)
        (fderiv ℝ (ckCoordinates g) (ckSplitCLM n y) (ckSplitCLM n (Pi.single i 1)))) (F y))
        (ckSplitCLM n ⁻¹' O) := by
      have hX : ContinuousOn (fun y => (cliffordMulCoord n).flip (E i)
          (fderiv ℝ (ckCoordinates g) (ckSplitCLM n y) (ckSplitCLM n (Pi.single i 1)))) (ckSplitCLM n ⁻¹' O) :=
        ((cliffordMulCoord n).flip (E i)).continuous.comp_continuousOn (hg'.clm_apply continuousOn_const)
      exact ((cliffordMulCoord n).continuous.comp_continuousOn hX).clm_apply hF
    refine (h1.add h2).congr fun y _ => ?_
    rw [hΦ'def]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Pi.add_apply]
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i y => cliffordMulCoord n (cliffordMulCoord n (G y) (E i)) (F y)) Φ' ∅ countable_empty
    (fun i => ((cliffordMulCoord n).continuous.comp_continuousOn (((cliffordMulCoord n).continuous.comp_continuousOn
      (hG.mono hsub)).clm_apply continuousOn_const)).clm_apply (hF.mono hsub))
    (fun y hy i => hΦ i y (hsub ⟨fun j => (hy.1 j trivial).1.le, fun j => (hy.1 j trivial).2.le⟩))
    ((hcont.mono hsub).integrableOn_compact isCompact_Icc)
  rw [← setIntegral_congr_fun measurableSet_Icc fun y hy => hS y (hsub hy), hdiv, ckBoxFluxMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hMe, hEdef, hGdef, hFdef, ckCoordinates, Function.comp_apply, LinearEquiv.symm_apply_apply]

/-- **Cauchy's theorem, two-sided** [DSS92, II.0.2.1, Corollary 1, p. 145]: `∫_{∂[a, b]} g dσ f = 0` for `g`
satisfying `g (∂₀ + D) = 0` and `f` satisfying `(∂₀ + D) f = 0` on an open set containing the box, both of class `C¹`
(`ckBoxFluxMul_eq_integral`). -/
theorem ckBoxFluxMul_eq_zero {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)} (hO : IsOpen O)
    (hsub : Icc a b ⊆ ckSplitCLM n ⁻¹' O) (hg : ContDiffOn ℝ 1 (ckCoordinates g) O)
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) O) (hgD : ∀ p ∈ O, smoothCKRightDirac g p = 0)
    (hfD : ∀ p ∈ O, smoothCKDirac f p = 0) :
    ckBoxFluxMul a b g f = 0 := by
  rw [ckBoxFluxMul_eq_integral hab hO hsub hg hf,
    setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : EuclideanCliffordCoordinates n)) fun y hy => by
      rw [hgD _ (hsub hy), hfD _ (hsub hy), zero_mul, mul_zero, add_zero, map_zero]]
  simp


end CliffordAnalysis
