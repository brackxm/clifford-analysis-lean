/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.GeneralizedCliffordHermiteHeat

/-!
# The first order system for the generalized Clifford–Hermite transforms

[BS01b, §3.1], p. 12: for a signal `f` with integrable coordinates, the transforms
`F_{n,k}(a, b, s) = ∫ ψ̄^{a,b,s}_{n,k}(x) f(x) dx` (`genCliffordHermiteSpinTransform`) satisfy the "special
wavelet system"

`√(2t) ∂_b F_{n,k}(√(2t), b, s) − F_{n+1,k}(√(2t), b, s) = 0`,
`√(2t) (∂_t − (m + 2(n + k))/(4t)) F_{n,k}(√(2t), b, s) + ∂_b F_{n+1,k}(√(2t), b, s) = 0`.

The derivatives pass under the integral sign because the kernels and their derivatives are bounded
(the wavelets are Schwartz functions) and `f` is integrable:

* `smoothDirac_cliffordIntegral_comp_sub_mul` — `∂_b ∫ Θ(x − b) f(x) dx = ∫ (∂_b Θ(x − b)) f(x) dx` for
  `Θ` of class `C¹` with bounded values and derivative;
* `hasDerivAt_cliffordIntegral_mul` — `∂_t ∫ G_t(x) f(x) dx = ∫ (∂_t G_t(x)) f(x) dx` for bounded `G`, `∂_t G`;
* `smul_smoothDirac_genCliffordHermiteSpinTransform_sub`, `hasDerivAt_genCliffordHermiteSpinTransform_system` —
  the system, read off the pointwise identities of `Transform/GeneralizedCliffordHermiteHeat.lean`;
* `not_forall_hasDerivAt_genCliffordHermiteSpinTransform_system_printed` — the printed coefficient
  `m + 2(n − k)` of the second equation is false, `m ≥ 2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "Cl" => EuclideanCliffordAlgebra m
local notation "U" => EuclideanCliffordCoordinates m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-! ## Coordinates -/

theorem euclideanCliffordCoordinateEquiv_cliffordIntegral (F : EuclideanPoint m → Cl) :
    𝔈 (cliffordIntegral F) = ∫ x, 𝔈 (F x) := by
  rw [cliffordIntegral, LinearEquiv.apply_symm_apply]

/-- The Dirac operator read off a derivative: `D ↦ ∑ᵢ eᵢ D(eᵢ)`, in coordinates. -/
def cliffordDiracCoord : (EuclideanPoint m →L[ℝ] U) →L[ℝ] U :=
  ∑ i : Fin m, (cliffordMulCoord m (𝔈 (ιₘ (standardBasisVector i)))).comp
    (ContinuousLinearMap.apply ℝ U (standardBasisVector i))

theorem cliffordDiracCoord_apply (D : EuclideanPoint m →L[ℝ] U) :
    cliffordDiracCoord D = ∑ i, cliffordMulCoord m (𝔈 (ιₘ (standardBasisVector i))) (D (standardBasisVector i)) := by
  simp [cliffordDiracCoord]

theorem cliffordDiracCoord_comp_flip (T : EuclideanPoint m →L[ℝ] U) (v : U) :
    cliffordDiracCoord (((cliffordMulCoord m).flip v).comp T) = cliffordMulCoord m (cliffordDiracCoord T) v := by
  simp only [cliffordDiracCoord_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ← cliffordMulCoord_assoc, map_sum, FunLike.coe_sum, Finset.sum_apply]

/-- `∂h(b)` in coordinates, from the derivative of the coordinates. -/
theorem euclideanCliffordCoordinateEquiv_smoothDirac_eq_cliffordDiracCoord {h : EuclideanPoint m → Cl} {b : EuclideanPoint m}
    (hh : DifferentiableAt ℝ (cliffordCoordinates h) b) :
    𝔈 (smoothDirac h b) = cliffordDiracCoord (fderiv ℝ (cliffordCoordinates h) b) := by
  rw [cliffordDiracCoord_apply, smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, ← cliffordMulCoord_apply, ← cliffordCoordinates_smoothPartial_apply i h b hh]
  rfl

/-! ## Differentiation under the integral sign -/

theorem aestronglyMeasurable_cliffordMulCoord {u v : EuclideanPoint m → U} (hu : Continuous u)
    (hv : AEStronglyMeasurable v) : AEStronglyMeasurable fun x => cliffordMulCoord m (u x) (v x) :=
  (cliffordMulCoord m).aestronglyMeasurable_comp₂ hu.aestronglyMeasurable hv

/-- **The Dirac operator under the integral sign**: for `Θ` of class `C¹` with bounded values and
derivative and `f` with integrable coordinates, `∂_b ∫ Θ(x − b) f(x) dx = ∫ (∂_b Θ(x − b)) f(x) dx`. -/
theorem smoothDirac_cliffordIntegral_comp_sub_mul {Θ : EuclideanPoint m → Cl}
    (hΘ : ContDiff ℝ 1 (cliffordCoordinates Θ)) {M : ℝ} (hM0 : ∀ y, ‖cliffordCoordinates Θ y‖ ≤ M)
    (hM : ∀ y, ‖fderiv ℝ (cliffordCoordinates Θ) y‖ ≤ M)
    {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f)) (b : EuclideanPoint m) :
    smoothDirac (fun b' => cliffordIntegral (fun x => Θ (x - b') * f x)) b =
      cliffordIntegral (fun x => smoothDirac (fun b' => Θ (x - b')) b * f x) := by
  set B := cliffordMulCoord m
  set h := cliffordCoordinates Θ
  set g := cliffordCoordinates f
  have hcont : Continuous h := hΘ.continuous
  have hdiff : Differentiable ℝ h := hΘ.differentiable one_ne_zero
  have hint : cliffordCoordinates (fun b' => cliffordIntegral (fun x => Θ (x - b') * f x)) =
      fun b' => ∫ x, B (h (x - b')) (g x) := by
    funext b'
    simp only [cliffordCoordinates, euclideanCliffordCoordinateEquiv_cliffordIntegral, ← cliffordMulCoord_apply]
    rfl
  have hdx : ∀ x b', HasFDerivAt (fun b' => h (x - b')) (-(fderiv ℝ h (x - b'))) b' := fun x b' => by
    have := (hdiff (x - b')).hasFDerivAt.comp b' ((hasFDerivAt_id b').const_sub x)
    simpa [Function.comp_def] using this
  set F' : EuclideanPoint m → EuclideanPoint m → EuclideanPoint m →L[ℝ] U :=
    fun b' x => (B.flip (g x)).comp (-(fderiv ℝ h (x - b')))
  have hbound : ∀ b' x, ‖F' b' x‖ ≤ ‖B‖ * M * ‖g x‖ := fun b' x => by
    calc ‖F' b' x‖ ≤ ‖B.flip (g x)‖ * ‖-(fderiv ℝ h (x - b'))‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖B.flip‖ * ‖g x‖) * M := by
          gcongr
          · exact (B.flip).le_opNorm _
          · rw [norm_neg]; exact hM _
      _ = ‖B‖ * M * ‖g x‖ := by rw [ContinuousLinearMap.opNorm_flip]; ring
  have hgm : AEStronglyMeasurable g := hf.aestronglyMeasurable
  have hFm : ∀ b', AEStronglyMeasurable fun x => B (h (x - b')) (g x) := fun b' =>
    aestronglyMeasurable_cliffordMulCoord (hcont.comp (continuous_id.sub continuous_const)) hgm
  have hF'm : AEStronglyMeasurable (F' b) := by
    have hc : Continuous fun x => -(fderiv ℝ h (x - b)) :=
      ((hΘ.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const)).neg
    exact (ContinuousLinearMap.compL ℝ (EuclideanPoint m) U U).aestronglyMeasurable_comp₂
      (B.flip.continuous.comp_aestronglyMeasurable hgm) hc.aestronglyMeasurable
  have hbint : Integrable fun x => ‖B‖ * M * ‖g x‖ := hf.norm.const_mul _
  have hFint : Integrable fun x => B (h (x - b)) (g x) := by
    refine hbint.mono' (hFm b) (Eventually.of_forall fun x => ?_)
    calc ‖B (h (x - b)) (g x)‖ ≤ ‖B‖ * ‖h (x - b)‖ * ‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * M * ‖g x‖ := by gcongr; exact hM0 _
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F' := F') (x₀ := b)
    (F := fun b' x => B (h (x - b')) (g x)) univ_mem (Eventually.of_forall hFm) hFint hF'm
    (Eventually.of_forall fun x b' _ => hbound b' x) hbint
    (Eventually.of_forall fun x b' _ => ((B.flip (g x)).hasFDerivAt.comp b' (hdx x b')))
  have hF'int : Integrable (F' b) :=
    hbint.mono' hF'm (Eventually.of_forall fun x => hbound b x)
  apply (𝔈).injective
  rw [euclideanCliffordCoordinateEquiv_smoothDirac_eq_cliffordDiracCoord (by rw [hint]; exact hD.differentiableAt), hint, hD.fderiv,
    ← cliffordDiracCoord.integral_comp_comm hF'int, euclideanCliffordCoordinateEquiv_cliffordIntegral]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [F']
  rw [cliffordDiracCoord_comp_flip, ← cliffordMulCoord_apply,
    euclideanCliffordCoordinateEquiv_smoothDirac_eq_cliffordDiracCoord (hdx x b).differentiableAt]
  congr 2
  exact congrArg _ ((hdx x b).fderiv).symm

/-- **The `t`-derivative under the integral sign**: for kernels `G_t` continuous in `x` with
`∂_t G_t = G'_t` and both bounded near `t`, `∂_t ∫ G_t(x) f(x) dx = ∫ G'_t(x) f(x) dx`. -/
theorem hasDerivAt_cliffordIntegral_mul {G G' : ℝ → EuclideanPoint m → Cl} {t ε M : ℝ} (hε : 0 < ε)
    (hG : ∀ r, Continuous (cliffordCoordinates (G r))) (hG' : Continuous (cliffordCoordinates (G' t)))
    (hb : ∀ r ∈ Metric.ball t ε, ∀ x, ‖𝔈 (G r x)‖ ≤ M ∧ ‖𝔈 (G' r x)‖ ≤ M)
    (hd : ∀ r ∈ Metric.ball t ε, ∀ x, HasDerivAt (fun r => 𝔈 (G r x)) (𝔈 (G' r x)) r)
    {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f)) :
    HasDerivAt (fun r => 𝔈 (cliffordIntegral fun x => G r x * f x))
      (𝔈 (cliffordIntegral fun x => G' t x * f x)) t := by
  set B := cliffordMulCoord m
  set g := cliffordCoordinates f
  have hgm : AEStronglyMeasurable g := hf.aestronglyMeasurable
  simp only [euclideanCliffordCoordinateEquiv_cliffordIntegral, ← cliffordMulCoord_apply]
  have hbint : Integrable fun x => ‖B‖ * M * ‖g x‖ := hf.norm.const_mul _
  have hle : ∀ u : U, ∀ x, ‖u‖ ≤ M → ‖B u (g x)‖ ≤ ‖B‖ * M * ‖g x‖ := fun u x hu => by
    calc ‖B u (g x)‖ ≤ ‖B‖ * ‖u‖ * ‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * M * ‖g x‖ := by gcongr
  have ht : t ∈ Metric.ball t ε := Metric.mem_ball_self hε
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => ‖B‖ * M * ‖g x‖)
    (Metric.ball_mem_nhds t hε)
    (Eventually.of_forall fun r => aestronglyMeasurable_cliffordMulCoord (hG r) hgm)
    (hbint.mono' (aestronglyMeasurable_cliffordMulCoord (hG t) hgm)
      (Eventually.of_forall fun x => hle _ x (hb t ht x).1))
    (aestronglyMeasurable_cliffordMulCoord hG' hgm)
    (Eventually.of_forall fun x r hr => hle _ x (hb r hr x).2) hbint
    (Eventually.of_forall fun x r hr => ?_)).2
  have := (B.flip (g x)).hasFDerivAt.comp_hasDerivAt r (hd r hr x)
  simpa [Function.comp_def] using this

/-! ## Bounds for the kernels -/

/-- The real parts of the coordinates of `ℂ_m`. -/
def cliffordReCoords : V →L[ℝ] U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v A => (v A).re
      map_add' := fun v w => by funext A; simp
      map_smul' := fun c v => by funext A; simp }

theorem cliffordReCoords_cliffordC (a : Cl) : cliffordReCoords (cliffordC m a) = 𝔈 a := by
  funext A
  simp [cliffordReCoords, cliffordC]

/-- A Schwartz function read through continuous linear maps is `C¹` with bounded values and derivative. -/
theorem exists_bound_schwartz_comp (Ψ : SchwartzMap E V) (L : V →L[ℝ] U) (T : EuclideanPoint m →L[ℝ] E) :
    ContDiff ℝ 1 (fun y => L (Ψ (T y))) ∧
      ∃ M, ∀ y, ‖L (Ψ (T y))‖ ≤ M ∧ ‖fderiv ℝ (fun y => L (Ψ (T y))) y‖ ≤ M := by
  refine ⟨L.contDiff.comp ((Ψ.smooth 1).comp T.contDiff),
    ‖L‖ * SchwartzMap.seminorm ℝ 0 0 Ψ + ‖L‖ * (SchwartzMap.seminorm ℝ 0 1 Ψ * ‖T‖), fun y => ⟨?_, ?_⟩⟩
  · calc ‖L (Ψ (T y))‖ ≤ ‖L‖ * ‖Ψ (T y)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * SchwartzMap.seminorm ℝ 0 0 Ψ := by gcongr; exact SchwartzMap.norm_le_seminorm ℝ _ _
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hd : HasFDerivAt (fun y => L (Ψ (T y))) (L.comp ((fderiv ℝ Ψ (T y)).comp T)) y :=
      L.hasFDerivAt.comp y ((Ψ.differentiableAt.hasFDerivAt).comp y T.hasFDerivAt)
    rw [hd.fderiv]
    have h1 : ‖fderiv ℝ Ψ (T y)‖ ≤ SchwartzMap.seminorm ℝ 0 1 Ψ := by
      rw [← norm_iteratedFDeriv_one]; exact Ψ.norm_iteratedFDeriv_le_seminorm ℝ 1 _
    calc ‖L.comp ((fderiv ℝ Ψ (T y)).comp T)‖ ≤ ‖L‖ * (‖fderiv ℝ Ψ (T y)‖ * ‖T‖) :=
          (L.opNorm_comp_le _).trans (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖L‖ * (SchwartzMap.seminorm ℝ 0 1 Ψ * ‖T‖) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

section Transform

variable {k : ℕ} {P : CliffordPolynomial m}

/-- `(ψ^{a,b,s}_{n,k})‾(x) = a^{−m/2} s ψ_{n,k}(s̄ (x − b) s / a)`. -/
theorem cliffordConj_genCliffordHermiteSpinFamily_apply (n : ℕ) (a : ℝ) (b : EuclideanPoint m) (s : Spin)
    (x : EuclideanPoint m) :
    cliffordConj (genCliffordHermiteSpinFamily P k n a b s x) =
      (a ^ (-(m : ℝ) / 2)) • ((s : Cl) * genCliffordHermiteWavelet P k n (spinPointRotation s (a⁻¹ • (x - b)))) := by
  rw [genCliffordHermiteSpinFamily, cliffordConj.map_smul, cliffordConj_mul, cliffordConj_eq_star (star _), star_star,
    cliffordConj_cliffordConj]

theorem genCliffordHermiteSpinFamily_sub (n : ℕ) (a : ℝ) (b : EuclideanPoint m) (s : Spin) (x : EuclideanPoint m) :
    genCliffordHermiteSpinFamily P k n a b s x = genCliffordHermiteSpinFamily P k n a 0 s (x - b) := by
  simp only [genCliffordHermiteSpinFamily, sub_zero]

/-- The kernel `y ↦ (ψ^{a,0,s}_{n,k})‾(y)` in coordinates, a Schwartz function read through continuous
linear maps: `a^{−m/2} s ψ_{n,k}(s̄ y s/a)`. -/
theorem cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (s : Spin) :
    cliffordCoordinates (fun y => cliffordConj (genCliffordHermiteSpinFamily P k n a 0 s y)) =
      fun y => ((a ^ (-(m : ℝ) / 2)) • (cliffordMulCoord m (𝔈 (s : Cl))).comp cliffordReCoords)
        (genCliffordHermiteWaveletSchwartz m P k n
          (((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
            ((spinPointRotation s : EuclideanPoint m →L[ℝ] EuclideanPoint m).comp
              (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanPoint m)))) y)) := by
  funext y
  simp only [cliffordCoordinates, cliffordConj_genCliffordHermiteSpinFamily_apply, sub_zero, map_smul,
    ← cliffordMulCoord_apply, smul_apply, ContinuousLinearMap.comp_apply,
    genCliffordHermiteWaveletSchwartz_apply hP hPm, cliffordReCoords_cliffordC]
  rfl

/-- The kernel `y ↦ (ψ^{a,0,s}_{n,k})‾(y)` is `C¹` with bounded values and derivative. -/
theorem cliffordConj_genCliffordHermiteSpinFamily_bounds (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (s : Spin) :
    ContDiff ℝ 1 (cliffordCoordinates fun y => cliffordConj (genCliffordHermiteSpinFamily P k n a 0 s y)) ∧
      ∃ M, ∀ y, ‖cliffordCoordinates (fun y => cliffordConj (genCliffordHermiteSpinFamily P k n a 0 s y)) y‖ ≤ M ∧
        ‖fderiv ℝ (cliffordCoordinates fun y => cliffordConj (genCliffordHermiteSpinFamily P k n a 0 s y)) y‖ ≤ M := by
  rw [cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm]
  exact exists_bound_schwartz_comp _ _ _

/-- `y ↦ s ψ_{n,k}(y)` is bounded, in coordinates. -/
theorem exists_bound_mul_genCliffordHermiteWavelet (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (s : Spin) :
    ∃ C, ∀ z, ‖𝔈 ((s : Cl) * genCliffordHermiteWavelet P k n z)‖ ≤ C := by
  obtain ⟨-, C, hC⟩ := exists_bound_schwartz_comp (genCliffordHermiteWaveletSchwartz m P k n)
    ((cliffordMulCoord m (𝔈 (s : Cl))).comp cliffordReCoords) (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap
  refine ⟨C, fun z => ?_⟩
  have h := (hC z).1
  simp only [ContinuousLinearMap.comp_apply, genCliffordHermiteWaveletSchwartz_apply hP hPm,
    cliffordReCoords_cliffordC, cliffordMulCoord_apply] at h
  exact h

/-- **The generalized Clifford–Hermite transform** `F_{n,k}(a, b, s) = ∫ ψ̄^{a,b,s}_{n,k}(x) f(x) dx` of a
signal `f` with values in `ℝ_{0,m}`. -/
def genCliffordHermiteSpinTransform (P : CliffordPolynomial m) (k n : ℕ) (f : EuclideanPoint m → Cl) (a : ℝ) (b : EuclideanPoint m) (s : Spin) :
    Cl :=
  cliffordIntegral fun x => cliffordConj (genCliffordHermiteSpinFamily P k n a b s x) * f x

/-- **`∂_b F_{n,k}(a, b, s) = a⁻¹ F_{n+1,k}(a, b, s)`**, for `f` with integrable coordinates. -/
theorem smoothDirac_genCliffordHermiteSpinTransform (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f))
    (a : ℝ) (b : EuclideanPoint m) (s : Spin) :
    smoothDirac (fun b' => genCliffordHermiteSpinTransform P k n f a b' s) b =
      a⁻¹ • genCliffordHermiteSpinTransform P k (n + 1) f a b s := by
  obtain ⟨hC, M, hM⟩ := cliffordConj_genCliffordHermiteSpinFamily_bounds hP hPm n a s
  have h := smoothDirac_cliffordIntegral_comp_sub_mul hC (fun y => (hM y).1) (fun y => (hM y).2) hf b
  have hT : ∀ (j : ℕ) (b' : EuclideanPoint m), genCliffordHermiteSpinTransform P k j f a b' s =
      cliffordIntegral (fun x => cliffordConj (genCliffordHermiteSpinFamily P k j a 0 s (x - b')) * f x) :=
    fun j b' => by
      simp only [genCliffordHermiteSpinTransform]
      congr 1
      funext x
      rw [genCliffordHermiteSpinFamily_sub]
  rw [show (fun b' => genCliffordHermiteSpinTransform P k n f a b' s) = fun b' =>
    cliffordIntegral (fun x => cliffordConj (genCliffordHermiteSpinFamily P k n a 0 s (x - b')) * f x) from
      funext (hT n), h, hT (n + 1), ← cliffordIntegral_real_smul]
  congr 1
  funext x
  have h2 := smoothDirac_cliffordConj_genCliffordHermiteSpinFamily hP hPm n a s b x
  have e : (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x)) =
      fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a 0 s (x - b')) :=
    funext fun b' => by rw [genCliffordHermiteSpinFamily_sub]
  rw [e, genCliffordHermiteSpinFamily_sub] at h2
  rw [h2, smul_mul_assoc]

/-- `Δ_b (ψ^{a,b,s}_{n,k})‾ = −a^{−2} (ψ^{a,b,s}_{n+2,k})‾`. -/
theorem smoothLaplacian_cliffordConj_genCliffordHermiteSpinFamily (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ) (s : Spin) (b x : EuclideanPoint m) :
    smoothLaplacian (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x)) b =
      -((a⁻¹ * a⁻¹) • cliffordConj (genCliffordHermiteSpinFamily P k (n + 1 + 1) a b s x)) := by
  have hH := cliffordSmooth_cliffordConj_genCliffordHermiteSpinFamily hP hPm n a s x
  have hD : smoothDirac (fun b' => cliffordConj (genCliffordHermiteSpinFamily P k n a b' s x)) =
      a⁻¹ • fun b' => cliffordConj (genCliffordHermiteSpinFamily P k (n + 1) a b' s x) :=
    funext fun b' => smoothDirac_cliffordConj_genCliffordHermiteSpinFamily hP hPm n a s b' x
  have hsq := congrFun (smoothDirac_sq hH) b
  rw [hD, smoothDirac_real_smul, Pi.smul_apply, smoothDirac_cliffordConj_genCliffordHermiteSpinFamily hP hPm,
    smul_smul, Pi.neg_apply] at hsq
  rw [hsq, neg_neg]

end Transform

section System

variable {k : ℕ} {P : CliffordPolynomial m}

theorem integrable_cliffordMulCoord_of_bound {u : EuclideanPoint m → U} (hu : Continuous u) {C : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f)) :
    Integrable fun x => cliffordMulCoord m (u x) (cliffordCoordinates f x) :=
  (hf.norm.const_mul (‖cliffordMulCoord m‖ * C)).mono'
    (aestronglyMeasurable_cliffordMulCoord hu hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ((cliffordMulCoord m).le_opNorm₂ _ _).trans (by gcongr; exact hC x))

theorem continuous_cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) (a : ℝ)
    (b : EuclideanPoint m) (s : Spin) :
    Continuous (cliffordCoordinates fun x => cliffordConj (genCliffordHermiteSpinFamily P k n a b s x)) :=
  ((cliffordConj_genCliffordHermiteSpinFamily_bounds hP hPm n a s).1.continuous.comp
    (continuous_sub_right b)).congr fun x => by
      simp only [Function.comp_apply, cliffordCoordinates]
      rw [← genCliffordHermiteSpinFamily_sub]

theorem norm_cliffordConj_genCliffordHermiteSpinFamily_le (n : ℕ) (s : Spin) {C : ℝ}
    (hC : ∀ z, ‖𝔈 ((s : Cl) * genCliffordHermiteWavelet P k n z)‖ ≤ C) {a : ℝ} (ha : 0 ≤ a)
    (b x : EuclideanPoint m) :
    ‖𝔈 (cliffordConj (genCliffordHermiteSpinFamily P k n a b s x))‖ ≤ a ^ (-(m : ℝ) / 2) * C := by
  rw [cliffordConj_genCliffordHermiteSpinFamily_apply, map_smul, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg ha _)]
  exact mul_le_mul_of_nonneg_left (hC _) (Real.rpow_nonneg ha _)

/-- **The first equation of the special wavelet system** [BS01b, §3.1], p. 12:
`√(2t) ∂_b F_{n,k}(√(2t), b, s) − F_{n+1,k}(√(2t), b, s) = 0`, `t > 0`. -/
theorem smul_smoothDirac_genCliffordHermiteSpinTransform_sub (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f))
    (s : Spin) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) :
    √(2 * t) • smoothDirac (fun b' => genCliffordHermiteSpinTransform P k n f √(2 * t) b' s) b -
      genCliffordHermiteSpinTransform P k (n + 1) f √(2 * t) b s = 0 := by
  rw [smoothDirac_genCliffordHermiteSpinTransform hP hPm n hf, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 (mul_pos two_pos ht)).ne', one_smul, sub_self]

/-- **The second equation of the special wavelet system** [BS01b, §3.1], p. 12, corrected:
`√(2t) (∂_t − (m + 2(n + k))/(4t)) F_{n,k}(√(2t), b, s) + ∂_b F_{n+1,k}(√(2t), b, s) = 0`, `t > 0`. -/
theorem hasDerivAt_genCliffordHermiteSpinTransform_system (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f))
    (s : Spin) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinTransform P k n f √(2 * r) b s))
      (𝔈 (-((√(2 * t))⁻¹ • smoothDirac (fun b' => genCliffordHermiteSpinTransform P k (n + 1) f √(2 * t) b' s) b) +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteSpinTransform P k n f √(2 * t) b s)) t := by
  set c : ℝ := (m : ℝ) + 2 * (n + k)
  have hc0 : 0 ≤ c := by positivity
  set G : ℝ → EuclideanPoint m → Cl := fun r x => cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * r) b s x)
  set G2 : ℝ → EuclideanPoint m → Cl :=
    fun r x => cliffordConj (genCliffordHermiteSpinFamily P k (n + 1 + 1) √(2 * r) b s x)
  set G' : ℝ → EuclideanPoint m → Cl :=
    fun r x => (c / (4 * r)) • G r x - ((√(2 * r))⁻¹ * (√(2 * r))⁻¹) • G2 r x
  obtain ⟨C1, hC1⟩ := exists_bound_mul_genCliffordHermiteWavelet hP hPm n s
  obtain ⟨C2, hC2⟩ := exists_bound_mul_genCliffordHermiteWavelet hP hPm (n + 1 + 1) s
  have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC2' : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  set K : ℝ := (√t) ^ (-(m : ℝ) / 2)
  have hK : 0 ≤ K := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hball : ∀ r ∈ Metric.ball t (t / 2), t / 2 < r := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; linarith
  have hKr : ∀ r ∈ Metric.ball t (t / 2), (√(2 * r)) ^ (-(m : ℝ) / 2) ≤ K := fun r hr =>
    Real.rpow_le_rpow_of_nonpos hst (Real.sqrt_le_sqrt (by linarith [hball r hr]))
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have hGb : ∀ r ∈ Metric.ball t (t / 2), ∀ x, ‖𝔈 (G r x)‖ ≤ K * C1 := fun r hr x =>
    (norm_cliffordConj_genCliffordHermiteSpinFamily_le n s hC1 (Real.sqrt_nonneg _) b x).trans
      (mul_le_mul_of_nonneg_right (hKr r hr) hC1')
  have hG2b : ∀ r ∈ Metric.ball t (t / 2), ∀ x, ‖𝔈 (G2 r x)‖ ≤ K * C2 := fun r hr x =>
    (norm_cliffordConj_genCliffordHermiteSpinFamily_le (n + 1 + 1) s hC2 (Real.sqrt_nonneg _) b x).trans
      (mul_le_mul_of_nonneg_right (hKr r hr) hC2')
  set M : ℝ := K * C1 + c / (2 * t) * (K * C1) + 1 / t * (K * C2)
  have hb : ∀ r ∈ Metric.ball t (t / 2), ∀ x, ‖𝔈 (G r x)‖ ≤ M ∧ ‖𝔈 (G' r x)‖ ≤ M := fun r hr x => by
    have hr0 : 0 < r := by linarith [hball r hr]
    have h1 : c / (4 * r) ≤ c / (2 * t) := div_le_div_of_nonneg_left hc0 (by positivity) (by linarith [hball r hr])
    have h2 : (√(2 * r))⁻¹ * (√(2 * r))⁻¹ ≤ 1 / t := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
      exact inv_anti₀ ht (by linarith [hball r hr])
    have hpos : 0 ≤ c / (2 * t) * (K * C1) + 1 / t * (K * C2) := by positivity
    refine ⟨(hGb r hr x).trans (by simp only [M]; linarith), ?_⟩
    calc ‖𝔈 (G' r x)‖ ≤ ‖𝔈 ((c / (4 * r)) • G r x)‖ + ‖𝔈 (((√(2 * r))⁻¹ * (√(2 * r))⁻¹) • G2 r x)‖ := by
          simp only [G', map_sub]; exact norm_sub_le _ _
      _ ≤ c / (2 * t) * (K * C1) + 1 / t * (K * C2) := by
          rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
          exact add_le_add (mul_le_mul h1 (hGb r hr x) (norm_nonneg _) (by positivity))
            (mul_le_mul h2 (hG2b r hr x) (norm_nonneg _) (by positivity))
      _ ≤ M := by simp only [M]; linarith [mul_nonneg hK hC1']
  have hd : ∀ r ∈ Metric.ball t (t / 2), ∀ x, HasDerivAt (fun r => 𝔈 (G r x)) (𝔈 (G' r x)) r := fun r hr x => by
    have hr0 : 0 < r := by linarith [hball r hr]
    refine (hasDerivAt_cliffordConj_genCliffordHermiteSpinFamily_sqrt hP hPm n s hr0 b x).congr_deriv ?_
    rw [smoothLaplacian_cliffordConj_genCliffordHermiteSpinFamily hP hPm, neg_add_eq_sub]
  have hG' : Continuous (cliffordCoordinates (G' t)) := by
    have e : cliffordCoordinates (G' t) = fun x => (c / (4 * t)) • cliffordCoordinates (G t) x -
        ((√(2 * t))⁻¹ * (√(2 * t))⁻¹) • cliffordCoordinates (G2 t) x := by
      funext x; simp only [cliffordCoordinates, G', map_sub, map_smul]
    rw [e]
    exact ((continuous_cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm n
      √(2 * t) b s).const_smul (c / (4 * t))).sub
        ((continuous_cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm (n + 1 + 1) √(2 * t) b s).const_smul
          ((√(2 * t))⁻¹ * (√(2 * t))⁻¹))
  have key := hasDerivAt_cliffordIntegral_mul (G := G) (G' := G') (half_pos ht)
    (fun r => continuous_cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm n _ b s) hG' hb hd hf
  refine key.congr_deriv ?_
  have I1 := integrable_cliffordMulCoord_of_bound
    (continuous_cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm n √(2 * t) b s)
    (hGb t (Metric.mem_ball_self (half_pos ht))) hf
  have I2 := integrable_cliffordMulCoord_of_bound
    (continuous_cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm (n + 1 + 1) √(2 * t) b s)
    (hG2b t (Metric.mem_ball_self (half_pos ht))) hf
  have J1 : Integrable (fun x => 𝔈 (G t x * f x)) := I1.congr (Eventually.of_forall fun x => cliffordMulCoord_apply _ _)
  have J2 : Integrable (fun x => 𝔈 (G2 t x * f x)) := I2.congr (Eventually.of_forall fun x => cliffordMulCoord_apply _ _)
  rw [smoothDirac_genCliffordHermiteSpinTransform hP hPm (n + 1) hf, euclideanCliffordCoordinateEquiv_cliffordIntegral]
  simp only [G', sub_mul, smul_mul_assoc, map_sub, map_smul]
  have J1' : Integrable (fun x => (c / (4 * t)) • 𝔈 (G t x * f x)) := J1.smul (c / (4 * t))
  have J2' : Integrable (fun x => ((√(2 * t))⁻¹ * (√(2 * t))⁻¹) • 𝔈 (G2 t x * f x)) := J2.smul ((√(2 * t))⁻¹ * (√(2 * t))⁻¹)
  rw [integral_sub J1' J2', integral_smul, integral_smul, genCliffordHermiteSpinTransform,
    genCliffordHermiteSpinTransform, map_add, map_neg, map_smul, map_smul, map_smul,
    euclideanCliffordCoordinateEquiv_cliffordIntegral, euclideanCliffordCoordinateEquiv_cliffordIntegral]
  rw [show (∫ x, 𝔈 (G t x * f x)) = ∫ x, 𝔈 (cliffordConj (genCliffordHermiteSpinFamily P k n √(2 * t) b s x) * f x)
    from rfl, show (∫ x, 𝔈 (G2 t x * f x)) =
      ∫ x, 𝔈 (cliffordConj (genCliffordHermiteSpinFamily P k (n + 1 + 1) √(2 * t) b s x) * f x) from rfl]
  module

end System

/-- **The printed second equation of the special wavelet system is false**, `m ≥ 2`: with
`(m + 2(n − k))/(4t)`, it fails for `n = 0`, `k = 1`, `s = 1`, `t = 1/2`, `b = 0` and some indicator
signal, since it would make `∫_S ψ̄^{1,0,1}_{0,1} = 0` for every set `S` of finite measure. -/
theorem not_forall_hasDerivAt_genCliffordHermiteSpinTransform_system_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ (b : EuclideanPoint m) (f : EuclideanPoint m → Cl),
      Integrable (cliffordCoordinates f) →
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinTransform P k n f √(2 * r) b s))
        (𝔈 (-((√(2 * t))⁻¹ • smoothDirac (fun b' => genCliffordHermiteSpinTransform P k (n + 1) f √(2 * t) b' s) b) +
          (((m : ℝ) + 2 * ((n : ℝ) - k)) / (4 * t)) • genCliffordHermiteSpinTransform P k n f √(2 * t) b s)) t := by
  intro h
  obtain ⟨P, hP, hPm, hne⟩ := exists_monogenic_degree_one hm
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  set G : EuclideanPoint m → Cl := fun x => cliffordConj (genCliffordHermiteSpinFamily P 1 0 √(2 * (1 / 2)) 0 1 x)
  have hzero : ∀ f : EuclideanPoint m → Cl, Integrable (cliffordCoordinates f) →
      genCliffordHermiteSpinTransform P 1 0 f √(2 * (1 / 2)) 0 1 = 0 := fun f hf => by
    have h3 := smul_eq_of_hasDerivAt_add (h 1 P hP hPm 0 1 (1 / 2) ht 0 f hf)
      (hasDerivAt_genCliffordHermiteSpinTransform_system hP hPm 0 hf 1 ht 0)
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h3
    exact h3.resolve_left (by norm_num; intro hh; linarith)
  have hGc : Continuous (cliffordCoordinates G) :=
    continuous_cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm 0 _ 0 1
  obtain ⟨C, hC⟩ := exists_bound_mul_genCliffordHermiteWavelet hP hPm 0 1
  have hGb : ∀ x, ‖cliffordCoordinates G x‖ ≤ (√(2 * (1 / 2))) ^ (-(m : ℝ) / 2) * C := fun x =>
    norm_cliffordConj_genCliffordHermiteSpinFamily_le 0 1 hC (Real.sqrt_nonneg _) 0 x
  have hae : cliffordCoordinates G =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun S hS hSf => ?_) (fun S hS hSf => ?_)
    · exact (integrableOn_const hSf.ne).mono' hGc.aestronglyMeasurable (Eventually.of_forall hGb)
    · have hind : cliffordCoordinates (S.indicator fun _ => (1 : Cl)) = S.indicator fun _ => 𝔈 1 := by
        funext x; by_cases hx : x ∈ S <;> simp [cliffordCoordinates, hx]
      have hfi : Integrable (cliffordCoordinates (S.indicator fun _ => (1 : Cl))) := by
        rw [hind]; exact (integrableOn_const hSf.ne).integrable_indicator hS
      have h0 := congrArg 𝔈 (hzero _ hfi)
      rw [genCliffordHermiteSpinTransform, euclideanCliffordCoordinateEquiv_cliffordIntegral, map_zero] at h0
      rw [← integral_indicator hS, ← h0]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ S <;> simp [cliffordCoordinates, hx, G]
  have hG0 := (Continuous.ae_eq_iff_eq volume hGc continuous_const).1 hae
  have hx := congrFun hG0 ((spinPointRotation 1).symm (Pi.single (⟨0, by omega⟩ : Fin m) 1))
  refine genCliffordHermiteSpinFamily_ne_zero hne 1 ?_
  have h1 := congrArg cliffordConj ((𝔈).injective (hx.trans (map_zero 𝔈).symm))
  simpa [G, cliffordConj_cliffordConj] using h1

end CliffordAnalysis
