/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.AxialHarmonic
public import CliffordAnalysis.GeneralizedPower.FueterSceAppellSeries
public import CliffordAnalysis.CKSmooth.FueterSceSlice

/-!
# Axially harmonic functions from the Fueter–Sce construction

[DG26, §5, pp. 14–17, and Corollary 2.19, p. 8]. For `f = α + iβ` intrinsic holomorphic on an
open `D ⊆ ℂ` the slice function `f(x₀ + x) = α(x₀, r) + ω β(x₀, r)`, `r = |x|`, `ω = x/r`, is
`a(x₀, |x|²) + x b(x₀, |x|²)` on `axialDomain n (holDomain D)` (`holA`, `holB`), the pair `(a, b)`
solving the axial Cauchy–Riemann system of weight `1`; `Δ(a + x b) = L_n a + x L_{n+2} b` with
`L_ν = axialRadialLaplacian ν` (`smoothCKLaplacian_iterate_smoothAxial_eqOn`), and an axial function
with `L_n a = 0`, `L_{n+2} b = 0` on `U` is harmonic on `axialDomain n U`
(`smoothCKHarmonicOnNhd_smoothAxial`). The source's odd `m` is the library's `n = 2M + 1`.

* **Lemma 5.1** (`smoothCKLaplacian_iterate_radial_of_harmonic`): for `h(x₀, r)` with
  `∂₀²h + ∂_r²h = 0`, `a(x₀, s) = h(x₀, √s)` and `b = a/√s` solve `L_1 a = 0` and `L_3 b = 0`;
  `L_ν = L_μ + 2(ν − μ)∂_s` and `∂_s L_μ = L_{μ+2} ∂_s`
  (`axialRadialDeriv_axialRadialLaplacian_eqOn`) give `L_νʲ g = ∏_{t<j} 2(ν − μ − 2t) ∂_sʲ g`
  when `L_μ g = 0` (`axialRadialLaplacian_iterate_eqOn_of_eq_zero`), and `(1/r)∂_r = 2∂_s`.
* **Lemma 5.2** (`holRe_holIm_sliceCauchyRiemann_iterate`): `αⱼ = 2ʲ ∂_sʲ a(x₀, r²)`,
  `βⱼ = r 2ʲ ∂_sʲ b(x₀, r²)`, and `(∂_sʲ a, ∂_sʲ b)` has weight `2j + 1`.
* **Lemma 5.4**: `𝒟 [f(x₀ + x)] = (1 − n) b` (`smoothCKDirac_holomorphic_eqOn`) and
  `Δʲ 𝒟 [f(x₀ + x)] = (1 − n) ∏_{t<j} 2(n − 3 − 2t) ∂_sʲ b`
  (`smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn`), axis included, every `n`; in
  `(x₀, r)` off the axis, (5.1) (`smoothCKLaplacian_iterate_holomorphic_slice`) and (5.2) for
  `1 ≤ ℓ ≤ M` (`smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_slice`). The source states
  (5.2) for `ℓ ≥ 0`, but `(ℓ − 1)!` is undefined at `ℓ = 0`; there `Δᴹ 𝒟 [f(x₀ + x)] = 0`, the
  Fueter–Sce theorem (`smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eq_zero`). On the axis
  `∂_sʲ b(t, 0) = (−1)ʲ Re f⁽²ʲ⁺¹⁾(t)/((2j + 1) ∏_{i<j}(4i + 2))`
  (`axialRadialDeriv_iterate_holB_axis`), from `∂ₜ ∂_sʲ a = (2j + 1) ∂_sʲ b + 2s ∂_s^{j+1} b`.
* **Corollary 2.19**, `n = 2M + 3`
  (`axiallyHarmonic_smoothCKLaplacian_iterate_smoothCKDirac_holomorphic`): `Δᴹ 𝒟 [f(x₀ + x)]` is
  axially harmonic, as `L_n ∂_sᴹ b = 2(n − 2M − 3) ∂_s^{M+1} b = 0`, and `𝒟̄` takes it to
  `Δ^{M+1} [f(x₀ + x)]`, in every dimension
  (`smoothCKConjugateDirac_smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn`).
* **Proposition 5.8**, `n = 2M + 1`
  (`axiallyHarmonic_gradeProj_zero_smoothCKLaplacian_iterate_holomorphic`,
  `axiallyHarmonic_gradeProj_one_smoothCKLaplacian_iterate_holomorphic`): the scalar and vector
  parts `4ᴹ M! ∂_sᴹ a` and `x 4ᴹ M! ∂_sᴹ b` of `Δᴹ [f(x₀ + x)]` are axially harmonic, the pair
  `(∂_sᴹ a, ∂_sᴹ b)` having weight `n`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Complex ComplexConjugate
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The radial Laplacians on a solution of `L_μ g = 0` -/

section Radial

variable {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}

private theorem dAt (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) {q : ℝ × ℝ} (hq : q ∈ U) :
    DifferentiableAt ℝ g q :=
  (hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)

/-- **`∂_s L_μ g = L_{μ+2} ∂_s g`** on an open set where `g` is smooth. -/
theorem axialRadialDeriv_axialRadialLaplacian_eqOn (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (μ : ℝ) :
    EqOn (axialRadialDeriv (axialRadialLaplacian μ g))
      (axialRadialLaplacian (μ + 2) (axialRadialDeriv g)) U := by
  intro q hq
  have hT := contDiffOn_axialTimeDeriv_of_isOpen hg hU
  have hTT := contDiffOn_axialTimeDeriv_of_isOpen hT hU
  have hR := contDiffOn_axialRadialDeriv_of_isOpen hg hU
  have hRR := contDiffOn_axialRadialDeriv_of_isOpen hR hU
  have e : axialRadialLaplacian μ g = fun q => axialTimeDeriv (axialTimeDeriv g) q +
      ((2 * μ) * axialRadialDeriv g q + 4 * (q.2 * axialRadialDeriv (axialRadialDeriv g) q)) := by
    funext q; simp only [axialRadialLaplacian]; ring
  have hd2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => (2 * μ) * axialRadialDeriv g q +
      4 * (q.2 * axialRadialDeriv (axialRadialDeriv g) q)) q :=
    ((dAt hR hU hq).const_mul _).add ((differentiableAt_snd.mul (dAt hRR hU hq)).const_mul _)
  rw [e, axialRadialDeriv_add_apply (f := fun q => axialTimeDeriv (axialTimeDeriv g) q)
    (dAt hTT hU hq) hd2, axialRadialDeriv_comb_apply (dAt hR hU hq) (dAt hRR hU hq)]
  have h1 : EqOn (axialRadialDeriv (axialTimeDeriv g)) (axialTimeDeriv (axialRadialDeriv g)) U :=
    fun q hq => (axialTimeDeriv_axialRadialDeriv_iterate hU hg 1 hq).symm
  have h2 : axialTimeDeriv (axialRadialDeriv (axialTimeDeriv g)) q =
      axialRadialDeriv (axialTimeDeriv (axialTimeDeriv g)) q :=
    axialTimeDeriv_axialRadialDeriv_iterate hU hT 1 hq
  rw [← h2, axialTimeDeriv_eqOn hU h1 hq]
  simp only [axialRadialLaplacian]
  ring

private theorem axialRadialLaplacian_axialRadialDeriv_iterate_eq_zero (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {μ : ℝ} (h0 : ∀ q ∈ U, axialRadialLaplacian μ g q = 0) (k : ℕ) :
    ∀ q ∈ U, axialRadialLaplacian (μ + 2 * k) (axialRadialDeriv^[k] g) q = 0 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro q hq
    have hk := contDiffOn_axialRadialDeriv_iterate_of_isOpen hg hU k
    have e := axialRadialDeriv_axialRadialLaplacian_eqOn hU hk (μ + 2 * k) hq
    rw [Function.iterate_succ_apply', show μ + 2 * ((k + 1 : ℕ) : ℝ) = μ + 2 * k + 2 by
      push_cast; ring, ← e,
      axialRadialDeriv_eqOn hU (g := fun _ => (0 : ℝ)) (fun q hq => ih q hq) hq,
      axialRadialDeriv_zero]

/-- **The radial Laplacians on a solution of `L_μ g = 0`**: on an open set where `g` is smooth
and `L_μ g = 0`, `L_νʲ g = ∏_{t<j} 2(ν − μ − 2t) · ∂_sʲ g`, since `L_ν = L_μ + 2(ν − μ) ∂_s`
and `∂_s L_μ = L_{μ+2} ∂_s`. -/
theorem axialRadialLaplacian_iterate_eqOn_of_eq_zero (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {μ : ℝ} (h0 : ∀ q ∈ U, axialRadialLaplacian μ g q = 0) (ν : ℝ) (j : ℕ) :
    EqOn ((axialRadialLaplacian ν)^[j] g)
      (fun q => (∏ t ∈ Finset.range j, 2 * (ν - μ - 2 * t)) * axialRadialDeriv^[j] g q) U := by
  induction j with
  | zero => intro q _; simp
  | succ j ih =>
    have hA := contDiffOn_axialRadialDeriv_iterate_of_isOpen hg hU j
    intro q hq
    rw [Function.iterate_succ_apply', axialRadialLaplacian_eqOn ν hU ih hq,
      axialRadialLaplacian_const_mul_eqOn hA hU ν _ hq]
    have h1 := axialRadialLaplacian_axialRadialDeriv_iterate_eq_zero hU hg h0 j q hq
    simp only [axialRadialLaplacian] at h1 ⊢
    rw [Function.iterate_succ_apply', Finset.prod_range_succ]
    linear_combination (∏ t ∈ Finset.range j, 2 * (ν - μ - 2 * (t : ℝ))) * h1

/-- `L_νʲ 0 = 0`. -/
theorem axialRadialLaplacian_iterate_zero (ν : ℝ) (j : ℕ) :
    (axialRadialLaplacian ν)^[j] (fun _ => (0 : ℝ)) = fun _ => 0 := by
  have h : axialRadialLaplacian ν (fun _ => (0 : ℝ)) = fun _ => 0 := by
    funext q
    simp [axialRadialLaplacian, axialTimeDeriv_zero, axialRadialDeriv_zero]
  exact Function.iterate_fixed h j

end Radial

/-! ## Axial functions on `axialDomain n U` -/

section Axial

variable {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}

private theorem smoothCKConjugateDirac_congr_of_eventuallyEq
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (h : F =ᶠ[𝓝 p] G) : smoothCKConjugateDirac F p = smoothCKConjugateDirac G p := by
  simp only [smoothCKConjugateDirac]
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq h, smoothCKSpatialDirac_congr_of_eventuallyEq h]

/-- **`Δʲ (a + x b) = L_nʲ a + x L_{n+2}ʲ b` on `axialDomain n U`** for coefficients smooth on the
open set `U`. -/
theorem smoothCKLaplacian_iterate_smoothAxial_eqOn (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] (smoothAxial n a b))
      (smoothAxial n ((axialRadialLaplacian n)^[j] a) ((axialRadialLaplacian (n + 2))^[j] b))
      (axialDomain n U) := by
  have h := smoothCKLaplacian_iterate_smoothAxialMul_eqOn (n := n) hU ha hb smoothMonogenic_one
    smoothEuler_one j
  simpa only [smoothAxialMul_one, Nat.cast_zero, mul_zero, add_zero] using h

/-- **An axial function `a + x b` with `L_n a = 0` and `L_{n+2} b = 0` on `U` is harmonic on
`axialDomain n U`.** -/
theorem smoothCKHarmonicOnNhd_smoothAxial (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hLa : ∀ q ∈ U, axialRadialLaplacian n a q = 0)
    (hLb : ∀ q ∈ U, axialRadialLaplacian (n + 2) b q = 0) :
    SmoothCKHarmonicOnNhd (smoothAxial n a b) (axialDomain n U) := by
  intro p hp
  refine ⟨?_, ?_⟩
  · have h := contDiffOn_ckCoordinates_smoothAxialMul (n := n) ha hb
      (cliffordSmooth_const (1 : EuclideanCliffordAlgebra n))
    rw [smoothAxialMul_one] at h
    exact h.contDiffAt ((isOpen_axialDomain hU).mem_nhds hp)
  · have h := smoothCKLaplacian_iterate_smoothAxial_eqOn hU ha hb 1 hp
    simp only [Function.iterate_one] at h
    rw [h]
    simp [smoothAxial, hLa _ hp, hLb _ hp]

/-- **`(∂₀ − D)(a + x b) = (∂₀a + n b + 2s ∂_s b) + x (∂₀b − 2 ∂_s a)` on `axialDomain n U`**
for coefficients smooth on the open set `U`: `smoothCKConjugateDirac_smoothAxial`, localized. -/
theorem smoothCKConjugateDirac_smoothAxial_eqOn (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) :
    EqOn (smoothCKConjugateDirac (smoothAxial n a b))
      (smoothAxial n
        (fun q => axialTimeDeriv a q + (n : ℝ) * b q + 2 * q.2 * axialRadialDeriv b q)
        (fun q => axialTimeDeriv b q - 2 * axialRadialDeriv a q)) (axialDomain n U) := by
  intro p hp
  obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn ha hU hp
  obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hb hU hp
  have hev := smoothAxial_eventuallyEq (n := n) haa' hbb'
  rw [smoothCKConjugateDirac_congr_of_eventuallyEq hev,
    smoothCKConjugateDirac_smoothAxial (ha'.differentiable (by simp))
    (hb'.differentiable (by simp))]
  simp only [smoothAxial]
  rw [← (axialTimeDeriv_eventuallyEq haa').eq_of_nhds, ← hbb'.eq_of_nhds,
    ← (axialRadialDeriv_eventuallyEq hbb').eq_of_nhds,
    ← (axialTimeDeriv_eventuallyEq hbb').eq_of_nhds,
    ← (axialRadialDeriv_eventuallyEq haa').eq_of_nhds]

end Axial

/-! ## The slice function of an intrinsic holomorphic function -/

section Holomorphic

variable {f : ℂ → ℂ} {D : Set ℂ}

private theorem holCR (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    AxialCauchyRiemannOn 1 (holA f) (holB f) (holDomain D) :=
  ⟨fun _ hq => by rw [one_mul]; exact (holA_holB_cauchyRiemann hD hf hint hq).1,
    fun _ hq => (holA_holB_cauchyRiemann hD hf hint hq).2⟩

/-- **`𝒟 [f(x₀ + x)] = (1 − n) b(x₀, |x|²)`** on `axialDomain n (holDomain D)`, axis included,
for the slice function `a + x b` of an intrinsic holomorphic `f`: the pair `(a, b)` has weight
`1`. -/
theorem smoothCKDirac_holomorphic_eqOn (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    EqOn (smoothCKDirac (smoothAxial n (holA f) (holB f)))
      (smoothAxial n (fun q => (1 - n) * holB f q) (fun _ => 0))
      (axialDomain n (holDomain D)) := by
  have h := smoothCKDirac_smoothAxialMul_eqOn (n := n) (holCR hD hf hint) (isOpen_holDomain hD)
    (contDiffOn_holA_holB hD hf).1 (contDiffOn_holA_holB hD hf).2 smoothMonogenic_one
    smoothEuler_one
  simpa only [smoothAxialMul_one, Nat.cast_zero, mul_zero, add_zero] using h

/-- **`Δʲ 𝒟 [f(x₀ + x)] = (1 − n) ∏_{t<j} 2(n − 3 − 2t) · ∂_sʲ b(x₀, |x|²)`** on
`axialDomain n (holDomain D)`, axis included, any `n`, `j`. -/
theorem smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] (smoothCKDirac (smoothAxial n (holA f) (holB f))))
      (smoothAxial n (fun q => (1 - n) * (∏ t ∈ Finset.range j, 2 * ((n : ℝ) - 3 - 2 * t)) *
        axialRadialDeriv^[j] (holB f) q) (fun _ => 0))
      (axialDomain n (holDomain D)) := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  have hKa : ContDiffOn ℝ ∞ (fun q => (1 - (n : ℝ)) * holA f q) (holDomain D) :=
    contDiffOn_const.mul ha
  have hKb : ContDiffOn ℝ ∞ (fun q => (1 - (n : ℝ)) * holB f q) (holDomain D) :=
    contDiffOn_const.mul hb
  have hK := (holCR hD hf hint).const_mul hU ha hb (1 - n)
  intro p hp
  have hq : (p.1, euclideanNormSq p.2) ∈ holDomain D := hp
  rw [smoothCKLaplacian_iterate_eqOn (isOpen_axialDomain hU)
      (smoothCKDirac_holomorphic_eqOn hD hf hint) j hp,
    smoothCKLaplacian_iterate_smoothAxial_eqOn hU hKb contDiffOn_const j hp,
    axialRadialLaplacian_iterate_zero]
  simp only [smoothAxial]
  rw [axialRadialLaplacian_iterate_snd_eqOn hK hU hKa hKb n j hq]
  beta_reduce
  rw [axialRadialDeriv_iterate_const_mul hU hb _ j hq]
  congr 2
  have hprod : ∏ t ∈ Finset.range j, 2 * ((n : ℝ) - 1 - 2 - 2 * t) =
      ∏ t ∈ Finset.range j, 2 * ((n : ℝ) - 3 - 2 * t) :=
    Finset.prod_congr rfl fun t _ => by ring
  rw [hprod]
  ring

/-- **The Fueter–Sce theorem through `𝒟`** [DG26, Lemma 5.4, (5.2), p. 14, the case `ℓ = 0`]:
for `n = 2M + 1`, `Δᴹ 𝒟 [f(x₀ + x)] = 0` on `axialDomain n (holDomain D)`. The printed (5.2)
has `(ℓ − 1)!` at `ℓ = 0`; the vanishing is the factor `t = M − 1` of the product
(or `1 − n = 0` when `M = 0`). -/
theorem smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eq_zero (M : ℕ) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    EqOn (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 1) (holA f) (holB f))))
      0 (axialDomain (2 * M + 1) (holDomain D)) := by
  intro p hp
  rw [smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn hD hf hint M hp]
  have h0 : (1 - ((2 * M + 1 : ℕ) : ℝ)) *
      ∏ t ∈ Finset.range M, 2 * (((2 * M + 1 : ℕ) : ℝ) - 3 - 2 * t) = 0 := by
    rcases M with _ | M
    · simp
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self M))
        ?_)
      push_cast
      ring
  simp only [smoothAxial, Pi.zero_apply]
  rw [h0]
  simp

/-- **The second coefficient on the axis** [DG26, Lemma 5.4, p. 14]: for the slice function
`a + x b` of an intrinsic holomorphic `f`,
`∂_sʲ b(t, 0) = (−1)ʲ Re f⁽²ʲ⁺¹⁾(t) / ((2j + 1) ∏_{i<j}(4i + 2))`, from `∂ₜ ∂_sʲ a =
(2j + 1) ∂_sʲ b + 2s ∂_s^{j+1} b` at `s = 0` and `axialRadialDeriv_iterate_holA_axis`. -/
theorem axialRadialDeriv_iterate_holB_axis (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) (j : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ D) :
    axialRadialDeriv^[j] (holB f) (t, 0) =
      fueterAxisConst j * (iteratedDeriv (2 * j + 1) f t).re / (2 * j + 1) := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  have hmem : (t, (0 : ℝ)) ∈ holDomain D := mem_holDomain_axis.2 ht
  have hCR := ((holCR hD hf hint).radialShift_iterate hU ha hb j).1 _ hmem
  have hT : IsOpen {t : ℝ | (t : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  have hdk : DifferentiableAt ℂ (iteratedDeriv (2 * j) f) t := by
    rw [iteratedDeriv_eq_iterate]
    exact (((hf.analyticOnNhd hD).iterated_deriv _) _ ht).differentiableAt
  have hev : (fun t' => axialRadialDeriv^[j] (holA f) (t', 0)) =ᶠ[𝓝 t]
      fun t' : ℝ => fueterAxisConst j * (iteratedDeriv (2 * j) f t').re := by
    filter_upwards [hT.mem_nhds ht] with t' ht'
    exact axialRadialDeriv_iterate_holA_axis hD hf hint j ht'
  have hder : HasDerivAt (fun t' => axialRadialDeriv^[j] (holA f) (t', 0))
      (fueterAxisConst j * (iteratedDeriv (2 * j + 1) f t).re) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h := (hasDerivAt_re_comp hdk).const_mul (fueterAxisConst j)
    rwa [← iteratedDeriv_succ] at h
  have hA : DifferentiableAt ℝ (axialRadialDeriv^[j] (holA f)) (t, 0) :=
    dAt (contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU j) hU hmem
  rw [axialTimeDeriv_eq_of_hasDerivAt hA hder] at hCR
  have hpos : (1 : ℝ) + 2 * j ≠ 0 := by positivity
  field_simp
  simp only [mul_zero, zero_mul, add_zero] at hCR
  linear_combination -hCR

/-- **`𝒟̄ Δᴹ 𝒟 [f(x₀ + x)] = Δ^{M+1} [f(x₀ + x)]`** on `axialDomain n (holDomain D)`, any `n`:
the factorization `Δ = 𝒟̄ 𝒟` read on the coefficients. -/
theorem smoothCKConjugateDirac_smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn (M : ℕ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    EqOn (smoothCKConjugateDirac
        (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial n (holA f) (holB f)))))
      (smoothCKLaplacian^[M + 1] (smoothAxial n (holA f) (holB f)))
      (axialDomain n (holDomain D)) := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  have hΩ := isOpen_axialDomain (n := n) hU
  set K : ℝ := (1 - n) * ∏ t ∈ Finset.range M, 2 * ((n : ℝ) - 3 - 2 * t)
  have hbM := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU M
  have haM := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU M
  have hA : ContDiffOn ℝ ∞ (fun q => K * axialRadialDeriv^[M] (holB f) q) (holDomain D) :=
    contDiffOn_const.mul hbM
  have hshift := (holCR hD hf hint).radialShift_iterate hU ha hb M
  intro p hp
  have hq : (p.1, euclideanNormSq p.2) ∈ holDomain D := hp
  have hev := (smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn (n := n) hD hf hint
    M).eventuallyEq_of_mem (hΩ.mem_nhds hp)
  rw [smoothCKConjugateDirac_congr_of_eventuallyEq hev,
    smoothCKConjugateDirac_smoothAxial_eqOn hU hA contDiffOn_const hp]
  have hL := smoothCKLaplacian_iterate_smoothAxialMul_eqOn_of_axialCauchyRiemannOn (n := n)
    (holCR hD hf hint) hU ha hb smoothMonogenic_one smoothEuler_one (M + 1) hp
  simp only [smoothAxialMul_one, Nat.cast_zero, mul_zero, add_zero] at hL
  rw [hL]
  simp only [smoothAxial, axialRadialDeriv_zero, axialTimeDeriv_zero, mul_zero, add_zero,
    zero_sub]
  rw [axialTimeDeriv_const_mul_apply (dAt hbM hU hq), axialRadialDeriv_const_mul_apply
    (dAt hbM hU hq), hshift.2 _ hq, Function.iterate_succ_apply', Function.iterate_succ_apply',
    Finset.prod_range_succ']
  have hprod : ∏ t ∈ Finset.range M, 2 * ((n : ℝ) - 1 - 2 * ((t + 1 : ℕ) : ℝ)) =
      ∏ t ∈ Finset.range M, 2 * ((n : ℝ) - 3 - 2 * t) :=
    Finset.prod_congr rfl fun t _ => by push_cast; ring
  rw [hprod]
  simp only [K]
  congr 2 <;> ring

/-- **[DG26, Corollary 2.19, p. 8]**, `n = 2M + 3` (the source's `m ≥ 3` odd): for `f`
intrinsic holomorphic on `D`, `g = Δᴹ 𝒟 [f(x₀ + x)]` is axially harmonic on
`axialDomain n (holDomain D)` — harmonic, and `g = A(x₀, |x|²)` with `A` smooth on `holDomain D` —
and `𝒟̄ g = Δ^{M+1} [f(x₀ + x)]` there, which is monogenic there (the Fueter–Sce theorem). -/
theorem axiallyHarmonic_smoothCKLaplacian_iterate_smoothCKDirac_holomorphic (M : ℕ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKHarmonicOnNhd
        (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f))))
        (axialDomain (2 * M + 3) (holDomain D)) ∧
      (∃ A : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ A (holDomain D) ∧
        EqOn (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f))))
          (smoothAxial (2 * M + 3) A fun _ => 0) (axialDomain (2 * M + 3) (holDomain D))) ∧
      EqOn (smoothCKConjugateDirac
          (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f)))))
        (smoothCKLaplacian^[M + 1] (smoothAxial (2 * M + 3) (holA f) (holB f)))
        (axialDomain (2 * M + 3) (holDomain D)) ∧
      SmoothCKMonogenicOnNhd (smoothCKLaplacian^[M + 1] (smoothAxial (2 * M + 3) (holA f) (holB f)))
        (axialDomain (2 * M + 3) (holDomain D)) := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  set K : ℝ := (1 - ((2 * M + 3 : ℕ) : ℝ)) *
    ∏ t ∈ Finset.range M, 2 * (((2 * M + 3 : ℕ) : ℝ) - 3 - 2 * t)
  have hbM := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU M
  have haM := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU M
  have hA : ContDiffOn ℝ ∞ (fun q => K * axialRadialDeriv^[M] (holB f) q) (holDomain D) :=
    contDiffOn_const.mul hbM
  have heq := smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn (n := 2 * M + 3) hD hf
    hint M
  have hshift := (holCR hD hf hint).radialShift_iterate hU ha hb M
  have hLA : ∀ q ∈ holDomain D, axialRadialLaplacian ((2 * M + 3 : ℕ) : ℝ)
      (fun q => K * axialRadialDeriv^[M] (holB f) q) q = 0 := by
    intro q hq
    rw [axialRadialLaplacian_const_mul_eqOn hbM hU _ K hq]
    beta_reduce
    rw [axialRadialLaplacian_snd_eqOn hshift hU haM hbM _ hq]
    push_cast
    ring
  have hL0 : ∀ q ∈ holDomain D, axialRadialLaplacian (((2 * M + 3 : ℕ) : ℝ) + 2)
      (fun _ => (0 : ℝ)) q = 0 := fun q _ => by
    simpa using congrFun (axialRadialLaplacian_iterate_zero (((2 * M + 3 : ℕ) : ℝ) + 2) 1) q
  have hH := smoothCKHarmonicOnNhd_smoothAxial hU hA contDiffOn_const hLA hL0
  refine ⟨hH.congr (isOpen_axialDomain hU) heq.symm, ⟨_, hA, heq⟩,
    smoothCKConjugateDirac_smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn M hD hf hint,
    ?_⟩
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic (M + 1) hD hf hint

private theorem one_mem_euclideanGrade_zero :
    (1 : EuclideanCliffordAlgebra n) ∈ euclideanGrade n 0 :=
  euclideanGrade_zero (n := n) ▸ Submodule.mem_span_singleton_self 1

private theorem ι_mem_euclideanGrade_one (x : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x ∈ euclideanGrade n 1 :=
  range_ι_eq_euclideanGrade_one (n := n) ▸ LinearMap.mem_range_self _ x

private theorem gradeProj_zero_smoothAxial (a b : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    gradeProj n 0 (smoothAxial n a b p) = smoothAxial n a (fun _ => 0) p := by
  simp only [smoothAxial, map_add, map_smul, gradeProj_of_mem one_mem_euclideanGrade_zero,
    gradeProj_of_mem_of_ne (ι_mem_euclideanGrade_one p.2) one_ne_zero, smul_zero, zero_smul]

private theorem gradeProj_one_smoothAxial (a b : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    gradeProj n 1 (smoothAxial n a b p) = smoothAxial n (fun _ => 0) b p := by
  simp only [smoothAxial, map_add, map_smul, gradeProj_of_mem (ι_mem_euclideanGrade_one p.2),
    gradeProj_of_mem_of_ne one_mem_euclideanGrade_zero zero_ne_one, smul_zero, zero_smul]

/-- **[DG26, Proposition 5.8, p. 17], the scalar part**, `n = 2M + 1`: for `f` intrinsic
holomorphic on `D`, `[Δᴹ f(x₀ + x)]₀` is axially harmonic on `axialDomain n (holDomain D)`:
harmonic, and `A(x₀, |x|²)` there with `A = 4ᴹ M! ∂_sᴹ a` smooth on `holDomain D`. -/
theorem axiallyHarmonic_gradeProj_zero_smoothCKLaplacian_iterate_holomorphic (M : ℕ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKHarmonicOnNhd (fun p => gradeProj (2 * M + 1) 0
        (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
        (axialDomain (2 * M + 1) (holDomain D)) ∧
      ∃ A : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ A (holDomain D) ∧
        EqOn (fun p => gradeProj (2 * M + 1) 0
          (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
          (smoothAxial (2 * M + 1) A fun _ => 0) (axialDomain (2 * M + 1) (holDomain D)) := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  set K : ℝ := 4 ^ M * M.factorial
  have haM := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU M
  have hbM := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU M
  have hA : ContDiffOn ℝ ∞ (fun q => K * axialRadialDeriv^[M] (holA f) q) (holDomain D) :=
    contDiffOn_const.mul haM
  have heq : EqOn (fun p => gradeProj (2 * M + 1) 0
      (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
      (smoothAxial (2 * M + 1) (fun q => K * axialRadialDeriv^[M] (holA f) q) fun _ => 0)
      (axialDomain (2 * M + 1) (holDomain D)) := fun p hp => by
    simp only
    rw [eqOn_smoothCKLaplacian_iterate_holomorphic M hD hf hint hp, gradeProj_zero_smoothAxial]
  have hshift := (holCR hD hf hint).radialShift_iterate hU ha hb M
  have hLA : ∀ q ∈ holDomain D, axialRadialLaplacian ((2 * M + 1 : ℕ) : ℝ)
      (fun q => K * axialRadialDeriv^[M] (holA f) q) q = 0 := by
    intro q hq
    rw [axialRadialLaplacian_const_mul_eqOn haM hU _ K hq]
    beta_reduce
    rw [axialRadialLaplacian_fst_eqOn hshift hU haM hbM _ hq]
    push_cast
    ring
  have hL0 : ∀ q ∈ holDomain D, axialRadialLaplacian (((2 * M + 1 : ℕ) : ℝ) + 2)
      (fun _ => (0 : ℝ)) q = 0 := fun q _ => by
    simpa using congrFun (axialRadialLaplacian_iterate_zero (((2 * M + 1 : ℕ) : ℝ) + 2) 1) q
  exact ⟨(smoothCKHarmonicOnNhd_smoothAxial hU hA contDiffOn_const hLA hL0).congr
    (isOpen_axialDomain hU) heq.symm, _, hA, heq⟩

/-- **[DG26, Proposition 5.8, p. 17], the vector part**, `n = 2M + 1`: for `f` intrinsic
holomorphic on `D`, `[Δᴹ f(x₀ + x)]₁` is axially harmonic on `axialDomain n (holDomain D)`:
harmonic, and `x B(x₀, |x|²)` there with `B = 4ᴹ M! ∂_sᴹ b` smooth on `holDomain D`. -/
theorem axiallyHarmonic_gradeProj_one_smoothCKLaplacian_iterate_holomorphic (M : ℕ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKHarmonicOnNhd (fun p => gradeProj (2 * M + 1) 1
        (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
        (axialDomain (2 * M + 1) (holDomain D)) ∧
      ∃ B : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ B (holDomain D) ∧
        EqOn (fun p => gradeProj (2 * M + 1) 1
          (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
          (smoothAxial (2 * M + 1) (fun _ => 0) B) (axialDomain (2 * M + 1) (holDomain D)) := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  set K : ℝ := 4 ^ M * M.factorial
  have haM := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU M
  have hbM := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU M
  have hB : ContDiffOn ℝ ∞ (fun q => K * axialRadialDeriv^[M] (holB f) q) (holDomain D) :=
    contDiffOn_const.mul hbM
  have heq : EqOn (fun p => gradeProj (2 * M + 1) 1
      (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
      (smoothAxial (2 * M + 1) (fun _ => 0) fun q => K * axialRadialDeriv^[M] (holB f) q)
      (axialDomain (2 * M + 1) (holDomain D)) := fun p hp => by
    simp only
    rw [eqOn_smoothCKLaplacian_iterate_holomorphic M hD hf hint hp, gradeProj_one_smoothAxial]
  have hshift := (holCR hD hf hint).radialShift_iterate hU ha hb M
  have hLB : ∀ q ∈ holDomain D, axialRadialLaplacian (((2 * M + 1 : ℕ) : ℝ) + 2)
      (fun q => K * axialRadialDeriv^[M] (holB f) q) q = 0 := by
    intro q hq
    rw [axialRadialLaplacian_const_mul_eqOn hbM hU _ K hq]
    beta_reduce
    rw [axialRadialLaplacian_snd_eqOn hshift hU haM hbM _ hq]
    push_cast
    ring
  have hL0 : ∀ q ∈ holDomain D, axialRadialLaplacian ((2 * M + 1 : ℕ) : ℝ)
      (fun _ => (0 : ℝ)) q = 0 := fun q _ => by
    simpa using congrFun (axialRadialLaplacian_iterate_zero ((2 * M + 1 : ℕ) : ℝ) 1) q
  exact ⟨(smoothCKHarmonicOnNhd_smoothAxial hU contDiffOn_const hB hL0 hLB).congr
    (isOpen_axialDomain hU) heq.symm, _, hB, heq⟩

end Holomorphic

/-! ## The slice forms, in `(x₀, r)` -/

section SliceForm

variable {f : ℂ → ℂ} {D : Set ℂ}

private theorem sliceInvMulRadialDeriv_iterate_eqOn {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {g h : ℝ × ℝ → ℝ} (hgh : EqOn g h W) (k : ℕ) :
    EqOn (sliceInvMulRadialDeriv^[k] g) (sliceInvMulRadialDeriv^[k] h) W := by
  induction k with
  | zero => exact hgh
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [sliceInvMulRadialDeriv]
    rw [axialRadialDeriv_eqOn hW ih hq]

private theorem sliceRadialDerivInvMul_iterate_eqOn {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {g h : ℝ × ℝ → ℝ} (hgh : EqOn g h W) (k : ℕ) :
    EqOn (sliceRadialDerivInvMul^[k] g) (sliceRadialDerivInvMul^[k] h) W := by
  induction k with
  | zero => exact hgh
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [sliceRadialDerivInvMul]
    exact axialRadialDeriv_eqOn hW (fun q hq => congrArg (q.2⁻¹ * ·) (ih hq)) hq

/-- The points `(x₀, r)`, `r > 0`, with `x₀ ± ir ∈ D`. -/
private def holSlice (D : Set ℂ) : Set (ℝ × ℝ) := {q | 0 < q.2} ∩ sliceDomain (holDomain D)

private theorem isOpen_holSlice (hD : IsOpen D) : IsOpen (holSlice D) :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_sliceDomain (isOpen_holDomain hD))

private theorem mem_holSlice {q : ℝ × ℝ} (hq0 : 0 < q.2) (hq : (q.1, q.2 ^ 2) ∈ holDomain D) :
    q ∈ holSlice D :=
  ⟨hq0, hq0.ne', hq⟩

private theorem mem_of_mem_holSlice {q : ℝ × ℝ} (hq : q ∈ holSlice D) :
    (q.1 : ℂ) + q.2 * I ∈ D := by
  have hW : holW (q.2 ^ 2) = |q.2| * I := by
    simp [holW, sq_nonneg q.2, Real.sqrt_sq_eq_abs]
  have h : ((q.1 : ℝ) : ℂ) + holW (q.2 ^ 2) ∈ D := hq.2.2.1
  rwa [hW, abs_of_pos hq.1] at h

private theorem holRe_eqOn (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    EqOn (holRe f) (fun q => holA f (q.1, q.2 ^ 2)) (holSlice D) := by
  intro q hq
  have h0 : 0 < q.2 := hq.1
  have h := mem_of_mem_holSlice hq
  rw [show ((q.2 : ℝ) : ℂ) = ((|q.2| : ℝ) : ℂ) by rw [abs_of_pos h0]] at h
  exact holRe_eq_holA_sq hint h

private theorem holIm_eqOn (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    EqOn (holIm f) (fun q => q.2 * holB f (q.1, q.2 ^ 2)) (holSlice D) := by
  intro q hq
  have h0 : 0 < q.2 := hq.1
  have hz := mem_of_mem_holSlice hq
  have hs : Real.sqrt (q.2 ^ 2) = q.2 := Real.sqrt_sq h0.le
  have hB := holB_eq_sliceB (f := f) (q := (q.1, q.2 ^ 2)) (pow_pos h0 2)
    (by simp only [hs]; exact hint _ hz)
  simp only [hB, sliceB, hs]
  rw [mul_div_cancel₀ _ h0.ne']

private theorem sliceInvMulRadialDeriv_iterate_holRe (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) (k : ℕ) :
    EqOn (sliceInvMulRadialDeriv^[k] (holRe f))
      (fun q => 2 ^ k * axialRadialDeriv^[k] (holA f) (q.1, q.2 ^ 2)) (holSlice D) := fun _ hq =>
  (sliceInvMulRadialDeriv_iterate_eqOn (isOpen_holSlice hD) (holRe_eqOn hint) k hq).trans
    (sliceInvMulRadialDeriv_iterate_comp_sq (isOpen_holDomain hD) (contDiffOn_holA_holB hD hf).1
      k hq.2)

private theorem sliceRadialDerivInvMul_iterate_holIm (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) (k : ℕ) :
    EqOn (sliceRadialDerivInvMul^[k] (holIm f))
      (fun q => q.2 * (2 ^ k * axialRadialDeriv^[k] (holB f) (q.1, q.2 ^ 2))) (holSlice D) :=
  fun _ hq =>
  (sliceRadialDerivInvMul_iterate_eqOn (isOpen_holSlice hD) (holIm_eqOn hint) k hq).trans
    (sliceRadialDerivInvMul_iterate_comp_sq (isOpen_holDomain hD) (contDiffOn_holA_holB hD hf).2
      k hq.2)

/-- `∂₀ (r g) = r ∂₀ g`. -/
private theorem axialTimeDeriv_snd_mul_apply {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g q) :
    axialTimeDeriv (fun q => q.2 * g q) q = q.2 * axialTimeDeriv g q := by
  simp only [axialTimeDeriv]
  rw [fderiv_fun_mul differentiableAt_snd hg]
  simp [fderiv_snd]

/-- **[DG26, Lemma 5.2, p. 14]**: for `f = α + iβ` intrinsic holomorphic,
`αⱼ = ((1/r)∂_r)ʲ α` and `βⱼ = (∂_r(1/r))ʲ β` satisfy `∂₀αⱼ = ∂_rβⱼ + (2j/r)βⱼ` and
`∂_rαⱼ = −∂₀βⱼ` at `(x₀, r)`, `r > 0`, `x₀ ± ir ∈ D`; `j = 0` is the Cauchy–Riemann system
[DG26, Remark 5.3, p. 14]. -/
theorem holRe_holIm_sliceCauchyRiemann_iterate (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) (j : ℕ) {q : ℝ × ℝ} (hq0 : 0 < q.2)
    (hq : (q.1, q.2 ^ 2) ∈ holDomain D) :
    axialTimeDeriv (sliceInvMulRadialDeriv^[j] (holRe f)) q =
        axialRadialDeriv (sliceRadialDerivInvMul^[j] (holIm f)) q +
          2 * j / q.2 * (sliceRadialDerivInvMul^[j] (holIm f)) q ∧
      axialRadialDeriv (sliceInvMulRadialDeriv^[j] (holRe f)) q =
        -axialTimeDeriv (sliceRadialDerivInvMul^[j] (holIm f)) q := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  have hqW := mem_holSlice hq0 hq
  have hW := (isOpen_holSlice hD).mem_nhds hqW
  have evA := Filter.eventuallyEq_of_mem hW (sliceInvMulRadialDeriv_iterate_holRe hD hf hint j)
  have evB := Filter.eventuallyEq_of_mem hW (sliceRadialDerivInvMul_iterate_holIm hD hf hint j)
  set A := axialRadialDeriv^[j] (holA f)
  set B := axialRadialDeriv^[j] (holB f)
  have hAs := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU j
  have hBs := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU j
  have hdA : DifferentiableAt ℝ A (q.1, q.2 ^ 2) := dAt hAs hU hq
  have hdB : DifferentiableAt ℝ B (q.1, q.2 ^ 2) := dAt hBs hU hq
  have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ)) q :=
    differentiableAt_fst.prodMk (differentiableAt_snd.pow 2)
  have hcA : DifferentiableAt ℝ (fun q : ℝ × ℝ => A (q.1, q.2 ^ 2)) q := hdA.comp q hsq
  have hcB : DifferentiableAt ℝ (fun q : ℝ × ℝ => B (q.1, q.2 ^ 2)) q := hdB.comp q hsq
  have hCR := (holCR hD hf hint).radialShift_iterate hU ha hb j
  rw [(axialTimeDeriv_eventuallyEq evA).eq_of_nhds, (axialRadialDeriv_eventuallyEq evB).eq_of_nhds,
    evB.eq_of_nhds, (axialRadialDeriv_eventuallyEq evA).eq_of_nhds,
    (axialTimeDeriv_eventuallyEq evB).eq_of_nhds, axialTimeDeriv_const_mul_apply hcA,
    axialTimeDeriv_comp_sq hdA, axialRadialDeriv_const_mul_apply hcA, axialRadialDeriv_comp_sq hdA,
    axialRadialDeriv_snd_mul_apply (hcB.const_mul _), axialTimeDeriv_snd_mul_apply
      (hcB.const_mul _), axialRadialDeriv_const_mul_apply hcB, axialRadialDeriv_comp_sq hdB,
    axialTimeDeriv_const_mul_apply hcB, axialTimeDeriv_comp_sq hdB, hCR.1 _ hq, hCR.2 _ hq]
  constructor
  · field_simp
    ring
  · ring

/-- `∏_{t<k} 4(ℓ + k − t) · ℓ! = 4ᵏ (ℓ + k)!`. -/
private theorem prod_four_mul_sub_mul_factorial (ℓ k : ℕ) :
    (∏ t ∈ Finset.range k, 4 * (((ℓ + k : ℕ) : ℝ) - t)) * ℓ ! = 4 ^ k * (ℓ + k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    have e : ∏ t ∈ Finset.range k, 4 * (((ℓ + (k + 1) : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ)) =
        ∏ t ∈ Finset.range k, 4 * (((ℓ + k : ℕ) : ℝ) - t) :=
      Finset.prod_congr rfl fun t _ => by push_cast; ring
    rw [e, show ℓ + (k + 1) = (ℓ + k) + 1 by ring, Nat.factorial_succ]
    push_cast at ih ⊢
    linear_combination (4 * ((ℓ : ℝ) + k + 1)) * ih

private theorem sqrt_facts {p : ℝ × EuclideanPoint n} (hp2 : p.2 ≠ 0) :
    0 < Real.sqrt (euclideanNormSq p.2) ∧
      Real.sqrt (euclideanNormSq p.2) ^ 2 = euclideanNormSq p.2 := by
  have hs : 0 < euclideanNormSq p.2 :=
    (euclideanNormSq_nonneg _).lt_of_ne' fun h => hp2 (euclideanNormSq_eq_zero_iff.1 h)
  exact ⟨Real.sqrt_pos.2 hs, Real.sq_sqrt hs.le⟩

/-- **[DG26, Lemma 5.4, (5.1), p. 14]**, `n = 2M + 1`, `0 ≤ ℓ ≤ M`: for `f = α + iβ` intrinsic
holomorphic, off the axis in `axialDomain n (holDomain D)`,
`Δ^{M−ℓ} [f(x₀ + x)] = 2^{M−ℓ} M!/ℓ! [((1/r)∂_r)^{M−ℓ} α + ω (∂_r(1/r))^{M−ℓ} β]`,
`r = |x|`, `ω = x/r`; `ℓ = 0` is [DDG23, Lemma 4.1] (`smoothCKLaplacian_iterate_slice`). -/
theorem smoothCKLaplacian_iterate_holomorphic_slice (M ℓ : ℕ) (hℓ : ℓ ≤ M) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {p : ℝ × EuclideanPoint (2 * M + 1)} (hp : p ∈ axialDomain (2 * M + 1) (holDomain D))
    (hp2 : p.2 ≠ 0) :
    smoothCKLaplacian^[M - ℓ] (smoothAxial (2 * M + 1) (holA f) (holB f)) p =
      (2 ^ (M - ℓ) * M ! / ℓ ! * sliceInvMulRadialDeriv^[M - ℓ] (holRe f)
          (p.1, Real.sqrt (euclideanNormSq p.2))) • (1 : EuclideanCliffordAlgebra (2 * M + 1)) +
        (2 ^ (M - ℓ) * M ! / ℓ ! * sliceRadialDerivInvMul^[M - ℓ] (holIm f)
          (p.1, Real.sqrt (euclideanNormSq p.2))) •
          CliffordAlgebra.ι (euclideanQuadraticForm (2 * M + 1))
            ((Real.sqrt (euclideanNormSq p.2))⁻¹ • p.2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [Nat.add_sub_cancel_left]
  obtain ⟨hr, hr2⟩ := sqrt_facts hp2
  set r := Real.sqrt (euclideanNormSq p.2)
  have hqW : ((p.1, r) : ℝ × ℝ) ∈ holSlice D := mem_holSlice hr (by
    show (p.1, r ^ 2) ∈ holDomain D
    rw [hr2]
    exact hp)
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  have hL := smoothCKLaplacian_iterate_smoothAxialMul_eqOn_of_axialCauchyRiemannOn
    (n := 2 * (ℓ + k) + 1) (holCR hD hf hint) (isOpen_holDomain hD) ha hb smoothMonogenic_one
    smoothEuler_one k hp
  simp only [smoothAxialMul_one, Nat.cast_zero, mul_zero, add_zero] at hL
  rw [hL, sliceInvMulRadialDeriv_iterate_holRe hD hf hint k hqW,
    sliceRadialDerivInvMul_iterate_holIm hD hf hint k hqW]
  simp only [smoothAxial, hr2, map_smul, smul_smul]
  have hP : ∏ t ∈ Finset.range k, 2 * (((2 * (ℓ + k) + 1 : ℕ) : ℝ) - 1 - 2 * t) =
      4 ^ k * (ℓ + k)! / ℓ ! := by
    rw [eq_div_iff (by positivity), ← prod_four_mul_sub_mul_factorial]
    congr 1
    exact Finset.prod_congr rfl fun t _ => by push_cast; ring
  rw [hP]
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  congr 2
  · rw [h4]; ring
  · field_simp
    rw [h4]
    ring

/-- **[DG26, Lemma 5.4, (5.2), p. 14]**, `n = 2M + 1`, `1 ≤ ℓ ≤ M`: for `f = α + iβ` intrinsic
holomorphic, off the axis in `axialDomain n (holDomain D)`,
`Δ^{M−ℓ} 𝒟 [f(x₀ + x)] = −2^{M−ℓ+1} M!/(ℓ − 1)! (1/r) (∂_r(1/r))^{M−ℓ} β`. The printed range
`ℓ ≥ 0` includes `ℓ = 0`, where `(ℓ − 1)!` is undefined; there `Δᴹ 𝒟 [f(x₀ + x)] = 0`
(`smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eq_zero`). -/
theorem smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_slice (M ℓ : ℕ) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ M) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {p : ℝ × EuclideanPoint (2 * M + 1)}
    (hp : p ∈ axialDomain (2 * M + 1) (holDomain D)) (hp2 : p.2 ≠ 0) :
    smoothCKLaplacian^[M - ℓ] (smoothCKDirac (smoothAxial (2 * M + 1) (holA f) (holB f))) p =
      (-(2 ^ (M - ℓ + 1) * M ! / (ℓ - 1)!) * ((Real.sqrt (euclideanNormSq p.2))⁻¹ *
        sliceRadialDerivInvMul^[M - ℓ] (holIm f) (p.1, Real.sqrt (euclideanNormSq p.2)))) •
        (1 : EuclideanCliffordAlgebra (2 * M + 1)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hℓ1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [show 1 + l + k - (1 + l) = k by omega, show 1 + l - 1 = l by omega]
  obtain ⟨hr, hr2⟩ := sqrt_facts hp2
  set r := Real.sqrt (euclideanNormSq p.2)
  have hqW : ((p.1, r) : ℝ × ℝ) ∈ holSlice D := mem_holSlice hr (by
    show (p.1, r ^ 2) ∈ holDomain D
    rw [hr2]
    exact hp)
  rw [smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eqOn hD hf hint k hp,
    sliceRadialDerivInvMul_iterate_holIm hD hf hint k hqW]
  simp only [smoothAxial, hr2, zero_smul, add_zero]
  have hP : ∏ t ∈ Finset.range k, 2 * (((2 * (1 + l + k) + 1 : ℕ) : ℝ) - 3 - 2 * t) =
      4 ^ k * (l + k)! / l ! := by
    rw [eq_div_iff (by positivity), ← prod_four_mul_sub_mul_factorial]
    congr 1
    exact Finset.prod_congr rfl fun t _ => by push_cast; ring
  have hF : (((1 + l + k)! : ℕ) : ℝ) = ((l : ℝ) + k + 1) * (l + k)! := by
    rw [show 1 + l + k = (l + k) + 1 by ring, Nat.factorial_succ]
    push_cast
    ring
  rw [hP, hF]
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  congr 1
  field_simp
  rw [h4]
  push_cast
  ring

end SliceForm

/-! ## Powers of the Laplacian on harmonic functions of `(x₀, r)` -/

section RadialHarmonic

private theorem differentiableAt_comp_sq {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hd : DifferentiableAt ℝ g (q.1, q.2 ^ 2)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => g (q.1, q.2 ^ 2)) q :=
  hd.comp q (differentiableAt_fst.prodMk (differentiableAt_snd.pow 2))

/-- `(∂₀² + ∂_r²)[g(x₀, r²)] = (L_1 g)(x₀, r²)`. -/
private theorem comp_sq_harmonic {g : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) {q : ℝ × ℝ} (hq : (q.1, q.2 ^ 2) ∈ W) :
    axialTimeDeriv (axialTimeDeriv fun q => g (q.1, q.2 ^ 2)) q +
        axialRadialDeriv (axialRadialDeriv fun q => g (q.1, q.2 ^ 2)) q =
      axialRadialLaplacian 1 g (q.1, q.2 ^ 2) := by
  have hW' : IsOpen ((fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ)) ⁻¹' W) :=
    hW.preimage (continuous_fst.prodMk (continuous_snd.pow 2))
  have hT := contDiffOn_axialTimeDeriv_of_isOpen hg hW
  have hR := contDiffOn_axialRadialDeriv_of_isOpen hg hW
  have e1 : axialTimeDeriv (fun q => g (q.1, q.2 ^ 2)) =ᶠ[𝓝 q]
      fun q => axialTimeDeriv g (q.1, q.2 ^ 2) := by
    filter_upwards [hW'.mem_nhds hq] with q' hq'
    exact axialTimeDeriv_comp_sq (dAt hg hW hq')
  have e2 : axialRadialDeriv (fun q => g (q.1, q.2 ^ 2)) =ᶠ[𝓝 q]
      fun q => 2 * (q.2 * axialRadialDeriv g (q.1, q.2 ^ 2)) := by
    filter_upwards [hW'.mem_nhds hq] with q' hq'
    rw [axialRadialDeriv_comp_sq (dAt hg hW hq')]
    ring
  have hcR : DifferentiableAt ℝ (fun q : ℝ × ℝ => axialRadialDeriv g (q.1, q.2 ^ 2)) q :=
    differentiableAt_comp_sq (dAt hR hW hq)
  have hcR1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.2 * axialRadialDeriv g (q.1, q.2 ^ 2)) q :=
    differentiableAt_snd.mul hcR
  rw [(axialTimeDeriv_eventuallyEq e1).eq_of_nhds, (axialRadialDeriv_eventuallyEq e2).eq_of_nhds,
    axialTimeDeriv_comp_sq (dAt hT hW hq), axialRadialDeriv_const_mul_apply hcR1,
    axialRadialDeriv_snd_mul_apply hcR, axialRadialDeriv_comp_sq (dAt hR hW hq)]
  simp only [axialRadialLaplacian]
  ring

/-- `(∂₀² + ∂_r²)[r g(x₀, r²)] = r (L_3 g)(x₀, r²)`. -/
private theorem snd_mul_comp_sq_harmonic {g : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) {q : ℝ × ℝ} (hq : (q.1, q.2 ^ 2) ∈ W) :
    axialTimeDeriv (axialTimeDeriv fun q => q.2 * g (q.1, q.2 ^ 2)) q +
        axialRadialDeriv (axialRadialDeriv fun q => q.2 * g (q.1, q.2 ^ 2)) q =
      q.2 * axialRadialLaplacian 3 g (q.1, q.2 ^ 2) := by
  have hW' : IsOpen ((fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ)) ⁻¹' W) :=
    hW.preimage (continuous_fst.prodMk (continuous_snd.pow 2))
  have hT := contDiffOn_axialTimeDeriv_of_isOpen hg hW
  have hR := contDiffOn_axialRadialDeriv_of_isOpen hg hW
  have e1 : axialTimeDeriv (fun q => q.2 * g (q.1, q.2 ^ 2)) =ᶠ[𝓝 q]
      fun q => q.2 * axialTimeDeriv g (q.1, q.2 ^ 2) := by
    filter_upwards [hW'.mem_nhds hq] with q' hq'
    rw [axialTimeDeriv_snd_mul_apply (differentiableAt_comp_sq (dAt hg hW hq')),
      axialTimeDeriv_comp_sq (dAt hg hW hq')]
  have e2 : axialRadialDeriv (fun q => q.2 * g (q.1, q.2 ^ 2)) =ᶠ[𝓝 q]
      fun q => g (q.1, q.2 ^ 2) + 2 * (q.2 * (q.2 * axialRadialDeriv g (q.1, q.2 ^ 2))) := by
    filter_upwards [hW'.mem_nhds hq] with q' hq'
    rw [axialRadialDeriv_snd_mul_apply (differentiableAt_comp_sq (dAt hg hW hq')),
      axialRadialDeriv_comp_sq (dAt hg hW hq')]
    ring
  have hcg : DifferentiableAt ℝ (fun q : ℝ × ℝ => g (q.1, q.2 ^ 2)) q :=
    differentiableAt_comp_sq (dAt hg hW hq)
  have hcT : DifferentiableAt ℝ (fun q : ℝ × ℝ => axialTimeDeriv g (q.1, q.2 ^ 2)) q :=
    differentiableAt_comp_sq (dAt hT hW hq)
  have hcR : DifferentiableAt ℝ (fun q : ℝ × ℝ => axialRadialDeriv g (q.1, q.2 ^ 2)) q :=
    differentiableAt_comp_sq (dAt hR hW hq)
  have hcR1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.2 * axialRadialDeriv g (q.1, q.2 ^ 2)) q :=
    differentiableAt_snd.mul hcR
  have hcR2 : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => q.2 * (q.2 * axialRadialDeriv g (q.1, q.2 ^ 2))) q :=
    differentiableAt_snd.mul hcR1
  rw [(axialTimeDeriv_eventuallyEq e1).eq_of_nhds, (axialRadialDeriv_eventuallyEq e2).eq_of_nhds,
    axialTimeDeriv_snd_mul_apply hcT, axialTimeDeriv_comp_sq (dAt hT hW hq),
    axialRadialDeriv_add_apply hcg (hcR2.const_mul 2), axialRadialDeriv_comp_sq (dAt hg hW hq),
    axialRadialDeriv_const_mul_apply hcR2, axialRadialDeriv_snd_mul_apply hcR1,
    axialRadialDeriv_snd_mul_apply hcR, axialRadialDeriv_comp_sq (dAt hR hW hq)]
  simp only [axialRadialLaplacian]
  ring

/-- `∏_{t<j} 2(ν − 1 − 2t) = 2ʲ ∏_{ℓ=1}^{j} (ν − 2ℓ + 1)`. -/
private theorem prod_range_eq_prod_Icc (ν : ℝ) (j : ℕ) :
    ∏ t ∈ Finset.range j, 2 * (ν - 1 - 2 * t) =
      2 ^ j * ∏ ℓ ∈ Finset.Icc 1 j, (ν - 2 * ℓ + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- **[DG26, Lemma 5.1, p. 14]**: for `h(x₀, r)` smooth on an open `V ⊆ {r > 0}` with
`∂₀²h + ∂_r²h = 0` on `V`, at every `(x₀, x)` with `(x₀, |x|) ∈ V`,
`Δʲ [h(x₀, |x|)] = ∏_{ℓ=1}^{j} (n − 2ℓ + 1) · ((1/r)∂_r)ʲ h` and
`Δʲ [ω h(x₀, |x|)] = ∏_{ℓ=1}^{j} (n − 2ℓ + 1) · ω (∂_r(1/r))ʲ h`, `ω = x/|x|`, any `n`. In
`s = r²`: `a(x₀, s) = h(x₀, √s)` and `b = a/√s` solve `L_1 a = 0` and `L_3 b = 0`
(`axialRadialLaplacian_iterate_eqOn_of_eq_zero`). -/
theorem smoothCKLaplacian_iterate_radial_of_harmonic {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVpos : ∀ q ∈ V, 0 < q.2) {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h V)
    (hharm : ∀ q ∈ V,
      axialTimeDeriv (axialTimeDeriv h) q + axialRadialDeriv (axialRadialDeriv h) q = 0)
    (j : ℕ) {p : ℝ × EuclideanPoint n} (hpV : (p.1, Real.sqrt (euclideanNormSq p.2)) ∈ V) :
    smoothCKLaplacian^[j] (fun p => h (p.1, Real.sqrt (euclideanNormSq p.2)) •
        (1 : EuclideanCliffordAlgebra n)) p =
      ((∏ ℓ ∈ Finset.Icc 1 j, ((n : ℝ) - 2 * ℓ + 1)) *
        sliceInvMulRadialDeriv^[j] h (p.1, Real.sqrt (euclideanNormSq p.2))) •
        (1 : EuclideanCliffordAlgebra n) ∧
    smoothCKLaplacian^[j] (fun p => h (p.1, Real.sqrt (euclideanNormSq p.2)) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanNormSq p.2))⁻¹ • p.2))
        p =
      ((∏ ℓ ∈ Finset.Icc 1 j, ((n : ℝ) - 2 * ℓ + 1)) *
        sliceRadialDerivInvMul^[j] h (p.1, Real.sqrt (euclideanNormSq p.2))) •
        CliffordAlgebra.ι (euclideanQuadraticForm n)
          ((Real.sqrt (euclideanNormSq p.2))⁻¹ • p.2) := by
  set U : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ (q.1, Real.sqrt q.2) ∈ V}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (hV.preimage (continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd)))
  set a : ℝ × ℝ → ℝ := fun q => h (q.1, Real.sqrt q.2)
  set b : ℝ × ℝ → ℝ := fun q => h (q.1, Real.sqrt q.2) / Real.sqrt q.2
  have hsq : ∀ q ∈ U, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt q.2) q := fun q hq =>
    (Real.contDiffAt_sqrt hq.1.ne').comp q contDiffAt_snd
  have haA : ∀ q ∈ U, ContDiffAt ℝ ∞ a q := fun q hq =>
    (hh.contDiffAt (hV.mem_nhds hq.2)).comp q (contDiffAt_fst.prodMk (hsq q hq))
  have ha : ContDiffOn ℝ ∞ a U := fun q hq => (haA q hq).contDiffWithinAt
  have hb : ContDiffOn ℝ ∞ b U := fun q hq =>
    ((haA q hq).div (hsq q hq) (Real.sqrt_pos.2 hq.1).ne').contDiffWithinAt
  have hP : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hA : EqOn h (fun q => a (q.1, q.2 ^ 2)) {q : ℝ × ℝ | 0 < q.2} := fun q hq => by
    simp only [a, Real.sqrt_sq (le_of_lt hq)]
  have hB : EqOn h (fun q => q.2 * b (q.1, q.2 ^ 2)) {q : ℝ × ℝ | 0 < q.2} := fun q hq => by
    have hq' : (0 : ℝ) < q.2 := hq
    simp only [b, Real.sqrt_sq hq'.le]
    rw [mul_div_cancel₀ _ hq'.ne']
  -- the harmonicity in `s`
  have hmem : ∀ q ∈ U, ((q.1, Real.sqrt q.2) : ℝ × ℝ).2 ^ 2 = q.2 := fun q hq =>
    Real.sq_sqrt hq.1.le
  have hL1 : ∀ q ∈ U, axialRadialLaplacian 1 a q = 0 := by
    intro q hq
    set q' : ℝ × ℝ := (q.1, Real.sqrt q.2)
    have hq'0 : 0 < q'.2 := Real.sqrt_pos.2 hq.1
    have hev := Filter.eventuallyEq_of_mem (hP.mem_nhds hq'0) hA
    have hq'U : (q'.1, q'.2 ^ 2) ∈ U := by rw [hmem q hq]; exact hq
    have h1 := comp_sq_harmonic hU ha hq'U
    rw [← (axialTimeDeriv_eventuallyEq (axialTimeDeriv_eventuallyEq hev)).eq_of_nhds,
      ← (axialRadialDeriv_eventuallyEq (axialRadialDeriv_eventuallyEq hev)).eq_of_nhds,
      hharm _ hq.2, hmem q hq] at h1
    exact h1.symm
  have hL3 : ∀ q ∈ U, axialRadialLaplacian 3 b q = 0 := by
    intro q hq
    set q' : ℝ × ℝ := (q.1, Real.sqrt q.2)
    have hq'0 : 0 < q'.2 := Real.sqrt_pos.2 hq.1
    have hev := Filter.eventuallyEq_of_mem (hP.mem_nhds hq'0) hB
    have hq'U : (q'.1, q'.2 ^ 2) ∈ U := by rw [hmem q hq]; exact hq
    have h1 := snd_mul_comp_sq_harmonic hU hb hq'U
    rw [← (axialTimeDeriv_eventuallyEq (axialTimeDeriv_eventuallyEq hev)).eq_of_nhds,
      ← (axialRadialDeriv_eventuallyEq (axialRadialDeriv_eventuallyEq hev)).eq_of_nhds,
      hharm _ hq.2, hmem q hq] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hq'0.ne'
  -- the point
  set r := Real.sqrt (euclideanNormSq p.2)
  have hr : 0 < r := hVpos _ hpV
  have hs : 0 < euclideanNormSq p.2 := Real.sqrt_pos.1 hr
  have hr2 : r ^ 2 = euclideanNormSq p.2 := Real.sq_sqrt hs.le
  have hp : p ∈ axialDomain n U := ⟨hs, hpV⟩
  have hΩ := isOpen_axialDomain (n := n) hU
  have hrU : ((p.1, r) : ℝ × ℝ) ∈ sliceDomain U := ⟨hr.ne', by
    show (p.1, r ^ 2) ∈ U
    rw [hr2]
    exact hp⟩
  have hprod : ∀ ν : ℝ, ∏ t ∈ Finset.range j, 2 * (ν - 1 - 2 * t) =
      2 ^ j * ∏ ℓ ∈ Finset.Icc 1 j, (ν - 2 * ℓ + 1) := fun ν =>
    prod_range_eq_prod_Icc ν j
  constructor
  · have heq : EqOn (smoothAxial n a fun _ => 0)
        (fun p => h (p.1, Real.sqrt (euclideanNormSq p.2)) • (1 : EuclideanCliffordAlgebra n))
        (axialDomain n U) := fun p _ => by simp [smoothAxial, a]
    rw [← smoothCKLaplacian_iterate_eqOn hΩ heq j hp,
      smoothCKLaplacian_iterate_smoothAxial_eqOn hU ha contDiffOn_const j hp,
      axialRadialLaplacian_iterate_zero,
      sliceInvMulRadialDeriv_iterate_eqOn hP hA j hr,
      sliceInvMulRadialDeriv_iterate_comp_sq hU ha j hrU]
    simp only [smoothAxial, zero_smul, add_zero, hr2]
    rw [axialRadialLaplacian_iterate_eqOn_of_eq_zero hU ha hL1 n j hp, hprod]
    congr 1
    ring
  · have heq : EqOn (smoothAxial n (fun _ => 0) b)
        (fun p => h (p.1, Real.sqrt (euclideanNormSq p.2)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanNormSq p.2))⁻¹ • p.2))
        (axialDomain n U) := fun p _ => by
      simp only [smoothAxial, b, zero_smul, zero_add, map_smul, smul_smul, div_eq_mul_inv]
    rw [← smoothCKLaplacian_iterate_eqOn hΩ heq j hp,
      smoothCKLaplacian_iterate_smoothAxial_eqOn hU contDiffOn_const hb j hp,
      axialRadialLaplacian_iterate_zero,
      sliceRadialDerivInvMul_iterate_eqOn hP hB j hr,
      sliceRadialDerivInvMul_iterate_comp_sq hU hb j hrU]
    simp only [smoothAxial, zero_smul, zero_add, hr2, map_smul, smul_smul]
    rw [axialRadialLaplacian_iterate_eqOn_of_eq_zero hU hb hL3 _ j hp]
    have e : ∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 - 3 - 2 * t) =
        ∏ t ∈ Finset.range j, 2 * ((n : ℝ) - 1 - 2 * t) :=
      Finset.prod_congr rfl fun t _ => by ring
    rw [e, hprod]
    congr 1
    field_simp

end RadialHarmonic

end CliffordAnalysis
