/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.AxialHarmonicUniqueness
public import CliffordAnalysis.GeneralizedPower.HarmonicFueterSce
public import CliffordAnalysis.GeneralizedPower.HarmonicCKPlaneWave

/-!
# The factorized Fueter–Sce map and the harmonic generalized CK extension

[DG26, Theorem 5.6, (5.5), p. 15; Corollary 5.7, (5.9), p. 16; Proposition 5.9, (5.12), (5.13),
p. 17]. For `m = 2M + 3` odd and `f` intrinsic holomorphic,

`Δ^{(m−3)/2} 𝒟 [f(x₀ + x)] = γ_m HGCK[f^{(m−2)}, 0]`

near every point of the axis (`eqOn_smoothCKLaplacian_iterate_smoothCKDirac_harmonicGeneralizedCK`),
`γ_m = fueterSceConst ((m − 1)/2)` the constant of [DDG23, Theorem 4.2]: the left side is axially
harmonic and scalar, `(1 − m)∏ 2(m − 3 − 2t) ∂_s^M b(x₀, |x|²)` (`GeneralizedPower/HarmonicFueterSce.lean`),
its value on the axis is `γ_m f^{(m−2)}(x₀)` by the axis values of `∂_s^M b`, its second initial
function is zero, and an axially harmonic function is the harmonic extension of its initial
functions (`eqOn_harmonicGeneralizedCK_of_axial`). For `m = 3` this is `𝒟 f = −2 HGCK[f′, 0]`
(Corollary 5.7), where the printed (5.9) has lost the factor `−2`
(`smoothCKDirac_sq_ne_printed`). The scalar and vector parts of `Δ^{(m−1)/2}[f(x₀ + x)]` are
`γ_m HGCK[f^{(m−1)}, 0]` and `(γ_m/m) HGCK[0, f^{(m)}]` (Proposition 5.9).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Complex ComplexConjugate MeasureTheory
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The harmonic extension only sees the germs of its initial functions at `x₀`. -/
theorem harmonicGeneralizedCK_congr {A₀ B₀ A₁ B₁ : ℝ → EuclideanCliffordCoordinates n}
    {p : ℝ × EuclideanPoint n} (h₀ : A₀ =ᶠ[𝓝 p.1] B₀) (h₁ : A₁ =ᶠ[𝓝 p.1] B₁) :
    harmonicGeneralizedCK n A₀ A₁ p = harmonicGeneralizedCK n B₀ B₁ p := by
  simp only [harmonicGeneralizedCK, generalizedCKBesselEvenOp_congr h₀,
    generalizedCKBesselOddOp_congr h₁]

/-- **An axially harmonic function with real coefficients is the harmonic extension of its
initial functions** near every axis point, `n ≥ 1`: `F = a(x₀, |x|²) + x b(x₀, |x|²)` harmonic on
`axialDomain n U` is `HGCK[a(·, 0), b(·, 0)]` near `(t₀, 0)`. -/
theorem eqOn_harmonicGeneralizedCK_of_smoothAxial (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKHarmonicOnNhd F (axialDomain n U)) (hFa : EqOn F (smoothAxial n a b)
      (axialDomain n U)) {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) :
    ∃ ε > 0, EqOn F (harmonicGeneralizedCK n (fun t => a (t, 0) • 𝔈 1) (fun t => b (t, 0) • 𝔈 1))
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  set a' : Finset (Fin n) → ℝ × ℝ → ℝ := fun S => if S = ∅ then a else fun _ => 0
  set b' : Finset (Fin n) → ℝ × ℝ → ℝ := fun S => if S = ∅ then b else fun _ => 0
  have hsum : ∀ p, ∑ S, smoothAxial n (a' S) (b' S) p * euclideanCliffordBasis n S =
      smoothAxial n a b p := fun p => by
    rw [Finset.sum_eq_single ∅ (fun S _ hS => by simp [a', b', hS, smoothAxial]) (by simp)]
    simp [a', b', euclideanCliffordBasis_empty]
  have hΩ := isOpen_axialDomain (n := n) hU
  have hF' : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a' S) (b' S) p * euclideanCliffordBasis n S)
      (axialDomain n U) := hF.congr hΩ fun p hp => by rw [hsum, hFa hp]
  obtain ⟨-, -, ε, hε, hEq⟩ := eqOn_harmonicGeneralizedCK_of_axial hn hU
    (a := a') (b := b') (fun S => by by_cases h : S = ∅ <;> simp [a', h, ha, contDiffOn_const])
    (fun S => by by_cases h : S = ∅ <;> simp [b', h, hb, contDiffOn_const]) hF' ht₀
  have e0 : (fun t => 𝔈 (∑ S, smoothAxial n (a' S) (b' S) (t, 0) * euclideanCliffordBasis n S)) =
      fun t => a (t, 0) • 𝔈 1 := by
    funext t; rw [hsum]; simp [smoothAxial, euclideanNormSq]
  have e1 : (fun t => 𝔈 (∑ S, b' S (t, 0) • euclideanCliffordBasis n S)) =
      fun t => b (t, 0) • 𝔈 1 := by
    funext t
    rw [Finset.sum_eq_single ∅ (fun S _ hS => by simp [b', hS]) (by simp)]
    simp [b', euclideanCliffordBasis_empty]
  rw [e0, e1] at hEq
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hU _ ht₀
  refine ⟨min ε ε₂, lt_min hε hε₂, fun p hp => ?_⟩
  have hp1 := Metric.ball_subset_ball (min_le_left ε ε₂) hp
  have hp2 : p ∈ axialDomain n U := hball (Metric.ball_subset_ball (min_le_right ε ε₂) hp)
  rw [hFa hp2, ← hsum]
  exact hEq hp1

/-- `γ_{M+1} = (1 − (2M + 3)) ∏_{t<M} 2(2M − 2t) · c_M/(2M + 1)`, `c_M = fueterAxisConst M`. -/
private theorem fueterSceConst_succ_eq (M : ℕ) :
    fueterSceConst (M + 1) = (1 - ((2 * M + 3 : ℕ) : ℝ)) *
      (∏ t ∈ Finset.range M, 2 * (((2 * M + 3 : ℕ) : ℝ) - 3 - 2 * t)) *
        fueterAxisConst M / (2 * M + 1) := by
  have hP : ∏ t ∈ Finset.range M, 2 * (((2 * M + 3 : ℕ) : ℝ) - 3 - 2 * t) =
      4 ^ M * M.factorial := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ']
      have : ∏ t ∈ Finset.range M, 2 * (((2 * (M + 1) + 3 : ℕ) : ℝ) - 3 - 2 * ((t + 1 : ℕ) : ℝ)) =
          ∏ t ∈ Finset.range M, 2 * (((2 * M + 3 : ℕ) : ℝ) - 3 - 2 * t) :=
        Finset.prod_congr rfl fun t _ => by push_cast; ring
      rw [this, ih, Nat.factorial_succ]
      push_cast
      ring
  rw [hP, fueterSceConst, fueterAxisConst, fueterAxisConst, Finset.prod_range_succ,
    Nat.factorial_succ]
  have hQ : ∏ i ∈ Finset.range M, (4 * (i : ℝ) + 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  have h2 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- **The factorized Fueter–Sce map is a multiple of the harmonic generalized CK extension of
`f^{(m−2)}`** [DG26, Theorem 5.6, (5.5), p. 15]: for `m = 2M + 3` odd and `f` intrinsic
holomorphic on an open `D ⊆ ℂ`, `Δ^{(m−3)/2} 𝒟 [f(x₀ + x)] = γ_m HGCK[f^{(m−2)}, 0]` near every
real point `t₀ ∈ D`, `γ_m = fueterSceConst (M + 1)`. -/
theorem eqOn_smoothCKLaplacian_iterate_smoothCKDirac_harmonicGeneralizedCK (M : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f))))
      (harmonicGeneralizedCK (2 * M + 3) (fun t => (fueterSceConst (M + 1) *
          (iteratedDeriv (2 * M + 1) f t).re) • euclideanCliffordCoordinateEquiv _ 1) 0)
      (axialDomain (2 * M + 3) (Metric.ball (t₀, 0) ε)) := by
  set N := 2 * M + 3
  have hU := isOpen_holDomain hD
  obtain ⟨-, hb⟩ := contDiffOn_holA_holB hD hf
  set K : ℝ := (1 - (N : ℝ)) * ∏ t ∈ Finset.range M, 2 * ((N : ℝ) - 3 - 2 * t)
  set A : ℝ × ℝ → ℝ := fun q => K * axialRadialDeriv^[M] (holB f) q
  have hA : ContDiffOn ℝ ∞ A (holDomain D) :=
    contDiffOn_const.mul (contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU M)
  have hH := (axiallyHarmonic_smoothCKLaplacian_iterate_smoothCKDirac_holomorphic M hD hf hint).1
  have hEqA : EqOn (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial N (holA f) (holB f))))
      (smoothAxial N A fun _ => 0) (axialDomain N (holDomain D)) := fun p hp => by
    rw [smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn hD hf hint M hp]
  obtain ⟨ε, hε, hEq⟩ := eqOn_harmonicGeneralizedCK_of_smoothAxial (by omega) hU hA
    contDiffOn_const hH hEqA (mem_holDomain_axis.2 ht₀)
  have hT : IsOpen {t : ℝ | (t : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 hT t₀ ht₀
  refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
  rw [hEq (Metric.ball_subset_ball (min_le_left _ _) hp)]
  have hq : dist ((p.1, euclideanNormSq p.2) : ℝ × ℝ) (t₀, 0) < min ε δ := hp
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hq
  have hp1 : p.1 ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact ((le_max_left _ _).trans_lt hq).trans_le (min_le_right _ _)
  refine harmonicGeneralizedCK_congr ?_ (Eventually.of_forall fun t => by simp)
  filter_upwards [Metric.isOpen_ball.mem_nhds hp1] with t ht
  have htD : (t : ℂ) ∈ D := hδD ht
  simp only [A, K]
  rw [axialRadialDeriv_iterate_holB_axis hD hf hint M htD, fueterSceConst_succ_eq]
  congr 1
  ring

/-- `HGCK[c A₀, 0] = c HGCK[A₀, 0]`. -/
theorem harmonicGeneralizedCK_smul_zero (c : ℝ) (A₀ : ℝ → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) :
    harmonicGeneralizedCK n (fun t => c • A₀ t) 0 p = c • harmonicGeneralizedCK n A₀ 0 p := by
  apply (𝔈).injective
  have h1 : ∀ r t, generalizedCKBesselOddOp n r (0 : ℝ → EuclideanCliffordCoordinates n) t = 0 :=
    fun r t => by simp [generalizedCKBesselOddOp]
  rw [map_smul, euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK,
    euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK, h1]
  simp only [map_zero, mul_zero, smul_zero, add_zero, generalizedCKBesselEvenOp]
  rw [← tsum_const_smul'']
  refine tsum_congr fun k => ?_
  rw [iteratedDeriv_fun_const_smul_field, smul_comm]

/-- **[DG26, Corollary 5.7, p. 16]**: for `m = 3`, `𝒟 [f(x₀ + x)] = −2 HGCK[f′, 0]`, near every real
point of `D`. -/
theorem eqOn_smoothCKDirac_harmonicGeneralizedCK {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ}
    (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn (smoothCKDirac (smoothAxial 3 (holA f) (holB f)))
      (fun p => (-2 : ℝ) • harmonicGeneralizedCK 3
        (fun t => (deriv f t).re • euclideanCliffordCoordinateEquiv 3 1) 0 p)
      (axialDomain 3 (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKLaplacian_iterate_smoothCKDirac_harmonicGeneralizedCK 0 hD hf
    hint ht₀
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h' := h hp
  simp only [Function.iterate_zero, id] at h'
  rw [h']
  show harmonicGeneralizedCK 3 _ 0 p = (-2 : ℝ) • harmonicGeneralizedCK 3 _ 0 p
  rw [← harmonicGeneralizedCK_smul_zero]
  congr 1
  funext t
  rw [smul_smul, iteratedDeriv_one]
  congr 1
  simp [fueterSceConst, fueterAxisConst]
  ring

/-- **[DG26, Corollary 5.7, (5.9), p. 16], as printed, fails**: (5.9) reads
`𝒟 [f(x₀ + x)] = (√π/2)(|x|∂₀/2)^{−1/2} J_{1/2}(|x|∂₀) ∂₀f = HGCK[f′, 0]` for `m = 3`, without the
factor `−2`; for `f(z) = z²` at `(1, 0)` the left side is `−4` and the right side `2`. -/
theorem smoothCKDirac_sq_ne_printed :
    smoothCKDirac (smoothAxial 3 (holA fun z => z ^ 2) (holB fun z => z ^ 2)) (1, 0) ≠
      harmonicGeneralizedCK 3
        (fun t => (deriv (fun z : ℂ => z ^ 2) t).re • euclideanCliffordCoordinateEquiv 3 1) 0
        (1, 0) := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ 2) Set.univ := (differentiable_pow 2).differentiableOn
  have hint : ∀ z ∈ (Set.univ : Set ℂ), (fun z : ℂ => z ^ 2) (conj z) = conj ((fun z => z ^ 2) z) :=
    fun z _ => by simp [map_pow]
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKDirac_harmonicGeneralizedCK isOpen_univ hf hint
    (t₀ := 1) (Set.mem_univ _)
  rw [h (by simp [mem_axialDomain, euclideanNormSq, hε])]
  intro heq
  have h2 := congrArg (fun v => euclideanCliffordCoordinateEquiv 3 v ∅) heq
  simp only [map_smul, harmonicGeneralizedCK_axis] at h2
  have h1 : euclideanCliffordCoordinateEquiv 3 1 ∅ = 1 := by
    rw [← euclideanCliffordBasis_empty, euclideanCliffordCoordinateEquiv_basis_apply]; simp
  simp [h1] at h2
  norm_num at h2

/-- `[a + x b]₀ = a`. -/
theorem gradeProj_zero_smoothAxial (a b : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    gradeProj n 0 (smoothAxial n a b p) = smoothAxial n a (fun _ => 0) p := by
  have h1 : (1 : EuclideanCliffordAlgebra n) ∈ euclideanGrade n 0 := by
    rw [euclideanGrade_zero]; exact Submodule.subset_span rfl
  have h2 : CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ∈ euclideanGrade n 1 := by
    rw [← range_ι_eq_euclideanGrade_one]; exact ⟨p.2, rfl⟩
  simp only [smoothAxial, map_add, map_smul, gradeProj_of_mem h1,
    gradeProj_of_mem_of_ne h2 one_ne_zero, smul_zero, zero_smul, add_zero]

/-- `[a + x b]₁ = x b`. -/
theorem gradeProj_one_smoothAxial (a b : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    gradeProj n 1 (smoothAxial n a b p) = smoothAxial n (fun _ => 0) b p := by
  have h1 : (1 : EuclideanCliffordAlgebra n) ∈ euclideanGrade n 0 := by
    rw [euclideanGrade_zero]; exact Submodule.subset_span rfl
  have h2 : CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ∈ euclideanGrade n 1 := by
    rw [← range_ι_eq_euclideanGrade_one]; exact ⟨p.2, rfl⟩
  simp only [smoothAxial, map_add, map_smul, gradeProj_of_mem h2,
    gradeProj_of_mem_of_ne h1 zero_ne_one, smul_zero, zero_smul, zero_add]

/-- **[DG26, Proposition 5.9, (5.13), p. 17]**: for `m = 2M + 1` and `f` intrinsic holomorphic,
`[Δ^{(m−1)/2} f]₀ = γ_m HGCK[f^{(m−1)}, 0]` near every real point of `D`. -/
theorem eqOn_gradeProj_zero_smoothCKLaplacian_iterate_harmonicGeneralizedCK (M : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn
      (fun p => gradeProj (2 * M + 1) 0
        (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
      (harmonicGeneralizedCK (2 * M + 1) (fun t => (fueterSceConst M *
          (iteratedDeriv (2 * M) f t).re) • euclideanCliffordCoordinateEquiv _ 1) 0)
      (axialDomain (2 * M + 1) (Metric.ball (t₀, 0) ε)) := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, -⟩ := contDiffOn_holA_holB hD hf
  set A : ℝ × ℝ → ℝ := fun q => 4 ^ M * M.factorial * axialRadialDeriv^[M] (holA f) q
  have hA : ContDiffOn ℝ ∞ A (holDomain D) :=
    contDiffOn_const.mul (contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU M)
  have hH := (axiallyHarmonic_gradeProj_zero_smoothCKLaplacian_iterate_holomorphic M hD hf hint).1
  have hEqA : EqOn (fun p => gradeProj (2 * M + 1) 0
      (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
      (smoothAxial (2 * M + 1) A fun _ => 0) (axialDomain (2 * M + 1) (holDomain D)) :=
    fun p hp => by
      simp only
      rw [eqOn_smoothCKLaplacian_iterate_holomorphic M hD hf hint hp, gradeProj_zero_smoothAxial]
  obtain ⟨ε, hε, hEq⟩ := eqOn_harmonicGeneralizedCK_of_smoothAxial (by omega) hU hA
    contDiffOn_const hH hEqA (mem_holDomain_axis.2 ht₀)
  have hT : IsOpen {t : ℝ | (t : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 hT t₀ ht₀
  refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
  rw [hEq (Metric.ball_subset_ball (min_le_left _ _) hp)]
  have hq : dist ((p.1, euclideanNormSq p.2) : ℝ × ℝ) (t₀, 0) < min ε δ := hp
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hq
  have hp1 : p.1 ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact ((le_max_left _ _).trans_lt hq).trans_le (min_le_right _ _)
  refine harmonicGeneralizedCK_congr ?_ (Eventually.of_forall fun t => by simp)
  filter_upwards [Metric.isOpen_ball.mem_nhds hp1] with t ht
  simp only [A]
  rw [axialRadialDeriv_iterate_holA_axis hD hf hint M (hδD ht), fueterSceConst]
  congr 1
  ring

/-- **[DG26, Proposition 5.9, (5.12), p. 17]**: for `m = 2M + 1` and `f` intrinsic holomorphic,
`[Δ^{(m−1)/2} f]₁ = (γ_m/m) HGCK[0, f^{(m)}]` near every real point of `D`. -/
theorem eqOn_gradeProj_one_smoothCKLaplacian_iterate_harmonicGeneralizedCK (M : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn
      (fun p => gradeProj (2 * M + 1) 1
        (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
      (harmonicGeneralizedCK (2 * M + 1) 0 (fun t => (fueterSceConst M / (2 * M + 1) *
          (iteratedDeriv (2 * M + 1) f t).re) • euclideanCliffordCoordinateEquiv _ 1))
      (axialDomain (2 * M + 1) (Metric.ball (t₀, 0) ε)) := by
  have hU := isOpen_holDomain hD
  obtain ⟨-, hb⟩ := contDiffOn_holA_holB hD hf
  set B : ℝ × ℝ → ℝ := fun q => 4 ^ M * M.factorial * axialRadialDeriv^[M] (holB f) q
  have hB : ContDiffOn ℝ ∞ B (holDomain D) :=
    contDiffOn_const.mul (contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU M)
  have hH := (axiallyHarmonic_gradeProj_one_smoothCKLaplacian_iterate_holomorphic M hD hf hint).1
  have hEqB : EqOn (fun p => gradeProj (2 * M + 1) 1
      (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
      (smoothAxial (2 * M + 1) (fun _ => 0) B) (axialDomain (2 * M + 1) (holDomain D)) :=
    fun p hp => by
      simp only
      rw [eqOn_smoothCKLaplacian_iterate_holomorphic M hD hf hint hp, gradeProj_one_smoothAxial]
  obtain ⟨ε, hε, hEq⟩ := eqOn_harmonicGeneralizedCK_of_smoothAxial (by omega) hU contDiffOn_const
    hB hH hEqB (mem_holDomain_axis.2 ht₀)
  have hT : IsOpen {t : ℝ | (t : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 hT t₀ ht₀
  refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
  rw [hEq (Metric.ball_subset_ball (min_le_left _ _) hp)]
  have hq : dist ((p.1, euclideanNormSq p.2) : ℝ × ℝ) (t₀, 0) < min ε δ := hp
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hq
  have hp1 : p.1 ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact ((le_max_left _ _).trans_lt hq).trans_le (min_le_right _ _)
  refine harmonicGeneralizedCK_congr (Eventually.of_forall fun t => by simp) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hp1] with t ht
  simp only [B]
  rw [axialRadialDeriv_iterate_holB_axis hD hf hint M (hδD ht), fueterSceConst]
  congr 1
  ring

/-- **[DG26, Theorem 6.8, (6.12), p. 22]**: for `m = 2M + 3` odd and `k ≥ m − 2`,
`Δ^{(m−3)/2} 𝒟 xᵏ = γ_m k!/(k − m + 2)! HGCK[x₀^{k−m+2}, 0]` near every axis point, `xᵏ` the slice
function of `zᵏ`. -/
theorem eqOn_smoothCKLaplacian_iterate_smoothCKDirac_pow (M : ℕ) {k : ℕ} (hk : 2 * M + 1 ≤ k)
    (t₀ : ℝ) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA fun z => z ^ k)
        (holB fun z => z ^ k))))
      (fun p => (fueterSceConst (M + 1) * (k.factorial / (k - (2 * M + 1)).factorial : ℝ)) •
        harmonicGeneralizedCK (2 * M + 3)
          (fun t => t ^ (k - (2 * M + 1)) • euclideanCliffordCoordinateEquiv _ 1) 0 p)
      (axialDomain (2 * M + 3) (Metric.ball (t₀, 0) ε)) := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ k) Set.univ := (differentiable_pow k).differentiableOn
  have hint : ∀ z ∈ (Set.univ : Set ℂ), (fun z : ℂ => z ^ k) (conj z) = conj ((fun z => z ^ k) z) :=
    fun z _ => by simp [map_pow]
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKLaplacian_iterate_smoothCKDirac_harmonicGeneralizedCK M
    isOpen_univ hf hint (t₀ := t₀) (Set.mem_univ _)
  refine ⟨ε, hε, fun p hp => ?_⟩
  rw [h hp]
  beta_reduce
  rw [← harmonicGeneralizedCK_smul_zero]
  congr 1
  funext t
  rw [smul_smul]
  congr 1
  rw [iteratedDeriv_pow, Nat.descFactorial_eq_div (by omega)]
  have hd : (k - (2 * M + 1)).factorial ∣ k.factorial := Nat.factorial_dvd_factorial (by omega)
  rw [show ((k.factorial / (k - (2 * M + 1)).factorial : ℕ) : ℂ) * (t : ℂ) ^ (k - (2 * M + 1)) =
      ((((k.factorial / (k - (2 * M + 1)).factorial : ℕ) : ℝ) * t ^ (k - (2 * M + 1)) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re,
    Nat.cast_div hd (by positivity : ((k - (2 * M + 1)).factorial : ℝ) ≠ 0)]
  ring

/-- **The plane wave decomposition of the factorized Fueter–Sce map** [DG26, Proposition 5.10,
p. 18]: for `m = 2M + 3` odd and `f` intrinsic holomorphic, near every real point `t₀ ∈ D`,
`σ_m Δ^{(m−3)/2} 𝒟 [f(x₀ + x)] = ∫_{S^{m−1}} cosh(⟨x, ω⟩ω∂₀)[γ_m f^{(m−2)}](x₀) dσ(ω)`,
`σ_m = |S^{m−1}| = 2π^{m/2}/Γ(m/2)`, the cosh through its series. -/
theorem smul_smoothCKLaplacian_iterate_smoothCKDirac_eq_integral_cosh (M : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, ∀ p ∈ axialDomain (2 * M + 3) (Metric.ball (t₀, 0) ε),
      (sphereMeasure (2 * M + 3)).real univ • euclideanCliffordCoordinateEquiv _
          (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f))) p) =
        ∫ η, ∑' j : ℕ, (((2 * j).factorial : ℝ)⁻¹) • euclideanCliffordCoordinateEquiv _
          (((p.2 ⬝ᵥ spherePoint η) •
            CliffordAlgebra.ι (euclideanQuadraticForm _) (spherePoint η)) ^ (2 * j) *
          (euclideanCliffordCoordinateEquiv _).symm (iteratedDeriv (2 * j) (fun t : ℝ =>
            (fueterSceConst (M + 1) * (iteratedDeriv (2 * M + 1) f t).re) •
              euclideanCliffordCoordinateEquiv (2 * M + 3) 1) p.1)) ∂sphereMeasure _ := by
  set N := 2 * M + 3
  set g : ℝ → EuclideanCliffordCoordinates N := fun t =>
    (fueterSceConst (M + 1) * (iteratedDeriv (2 * M + 1) f t).re) • euclideanCliffordCoordinateEquiv N 1
  have han : AnalyticOnNhd ℂ f D := hf.analyticOnNhd hD
  have hgan : AnalyticAt ℝ g t₀ := by
    have h1 : AnalyticAt ℂ (iteratedDeriv (2 * M + 1) f) (t₀ : ℂ) := by
      rw [iteratedDeriv_eq_iterate]; exact (han.iterated_deriv (2 * M + 1)) _ ht₀
    have h2 : AnalyticAt ℝ (fun t : ℝ => (iteratedDeriv (2 * M + 1) f t).re) t₀ := by
      have h3 : AnalyticAt ℝ (fun t : ℝ => iteratedDeriv (2 * M + 1) f (t : ℂ)) t₀ :=
        h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt t₀)
      exact Complex.reCLM.analyticAt _ |>.comp h3
    exact (analyticAt_const.mul h2).smul analyticAt_const
  obtain ⟨ε₁, hε₁, h1⟩ := eqOn_smoothCKLaplacian_iterate_smoothCKDirac_harmonicGeneralizedCK M hD
    hf hint ht₀
  obtain ⟨ε₂, hε₂, h2⟩ := smul_harmonicGeneralizedCK_eq_integral_cosh_sinh (n := N) (by omega)
    hgan (show AnalyticAt ℝ (0 : ℝ → EuclideanCliffordCoordinates N) t₀ from analyticAt_const)
  set ε := min ε₁ (generalizedCKRadius ε₂)
  refine ⟨ε, lt_min hε₁ (generalizedCKRadius_pos hε₂), fun p hp => ?_⟩
  rw [h1 (Metric.ball_subset_ball (min_le_left _ _) hp),
    h2 p (abs_add_euclideanNorm_lt_of_mem hε₂ (min_le_right _ _) hp)]
  congr 1
  funext η
  have hz : ∀ j, iteratedDeriv (2 * j) (0 : ℝ → EuclideanCliffordCoordinates N) p.1 = 0 :=
    fun j => by simp
  simp [hz]

/-- **[DG26, (5.6), p. 15, and (5.14), p. 17], the lower squares as printed fail**: they read
`D̄ ∘ HGCK = GCK ∘ ∂₀P₁` (resp. `GCK ∘ mP₂`) on all couples; on `(0, 1)` the first gives
`D̄ HGCK[0, 1] = GCK[0] = 0`, but `D̄ HGCK[0, 1] = D̄ x = m`. -/
theorem smoothCKConjugateDirac_harmonicGeneralizedCK_ne_printed (hn : n ≠ 0) (t : ℝ) :
    smoothCKConjugateDirac (harmonicGeneralizedCK n 0 fun _ => 𝔈 1) (t, 0) ≠
      generalizedCKAnalytic (deriv (0 : ℝ → EuclideanCliffordCoordinates n)) (t, 0) := by
  intro h
  have h1 := smoothCKConjugateDirac_harmonicGeneralizedCK_zero_one hn t
  rw [h, generalizedCKAnalytic_axis] at h1
  have h2 := congrFun h1 ∅
  have he : 𝔈 1 ∅ = 1 := by
    rw [← euclideanCliffordBasis_empty, euclideanCliffordCoordinateEquiv_basis_apply]; simp
  simp [he] at h2
  exact hn (by exact_mod_cast h2.symm)

end CliffordAnalysis
