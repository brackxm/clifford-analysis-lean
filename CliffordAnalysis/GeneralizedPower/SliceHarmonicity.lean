/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SliceSphericalValue
public import CliffordAnalysis.GeneralizedPower.HarmonicFueterSce

/-!
# Harmonicity of slice regular functions on paravectors

[ADW21, §4, pp. 15–17], for `f` slice regular on the circularization `Ω_D` of an open `D ⊆ ℂ`
symmetric under conjugation (`IsSliceRegularOn`, `GeneralizedPower/SliceSphericalValue.lean`). The
source's `D̄ = ∂_{x₀} + ∂_x` is the library's `smoothCKDirac`, `Δ = Δ_{x,n+1}` is
`smoothCKLaplacian`; with `f(x) = x`, `D̄x = 1 − n = (1 − n) x'_s`, as in (4.1).

* `smoothCKDirac_eqOn_smul_sphericalDerivative` — **(4.1)** (the source's [27, Corollary 3.3 (a)]):
  `D̄f = (1 − n) f'_s` on `Ω_D`, the axis included, every `n`.
* `smoothCKTimeDerivative_sphericalDerivative` — the display before (4.3):
  `∂_{x₀} f'_s = (∂f/∂x₀)'_s`, `∂_c f = ∂f/∂x₀` the slice derivative.
* `smoothCKLaplacian_sphericalValue` — **(4.3)** (the source's [27, Theorem 4.6 (c)]):
  `Δ f°_s = (1 − n) (∂_c f)'_s` on `Ω_D`, every `n`; and `∂_c xᵏ = k xᵏ⁻¹`
  (`smoothCKTimeDerivative_ckParavector_pow`).
* **Lemma 4.4** for odd `n = 2m + 1` (the source's proof for odd `n` cites its [27, Corollary 4.4];
  even `n` uses the fractional Laplacian and is not treated here):
  (1) `Δᵐ f` is monogenic (`IsSliceRegularOn.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate`);
  (2) `Δ^{m+1} f = 0` (`IsSliceRegularOn.smoothCKLaplacian_iterate_succ_eqOn_zero`);
  (3) `Δ^{m+1} f°_s = 0` (`IsSliceRegularOn.smoothCKLaplacian_iterate_succ_sphericalValue`);
  (4) for `n ≥ 2`, `Δᵐ f'_s = 0` (`IsSliceRegularOn.smoothCKLaplacian_iterate_sphericalDerivative`);
  and (4.2), `D̄ Δᵐ f = Δᵐ D̄ f = 0` (`IsSliceRegularOn.smoothCKDirac_smoothCKLaplacian_iterate`,
  `IsSliceRegularOn.smoothCKLaplacian_iterate_smoothCKDirac`).

The proofs read `f = ∑_A (a_A + x b_A) e_A` with the smooth axial pair `(a_A, b_A)` of the
intrinsic holomorphic `F_A`, of weight `1` (`holA_holB_cauchyRiemann`), and use Sce's recursion
`L_νʲ a = ∏_{t<j} 2(ν − 1 − 2t) ∂_sʲ a`, `L_νʲ b = ∏_{t<j} 2(ν − 3 − 2t) ∂_sʲ b`
(`axialRadialLaplacian_iterate_fst_eqOn`, `axialRadialLaplacian_iterate_snd_eqOn`) for
`Δʲ (a + x b) = L_nʲ a + x L_{n+2}ʲ b` (`smoothCKLaplacian_iterate_smoothAxial_eqOn`), in place of
the commutation `[Δᵐ, D̄] = 0` of the source.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Iterated Laplacians of axial sums -/

private theorem contDiffOn_smoothCKLaplacian_iterate_smoothAxial {U : Set (ℝ × ℝ)}
    {a b : ℝ × ℝ → ℝ} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (j : ℕ) :
    ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[j] (smoothAxial n a b)))
      (axialDomain n U) :=
  (contDiffOn_ckCoordinates_smoothAxial
    (contDiffOn_axialRadialLaplacian_iterate_of_isOpen ha hU _ j)
    (contDiffOn_axialRadialLaplacian_iterate_of_isOpen hb hU _ j)).congr fun q hq => by
      simp only [ckCoordinates]
      rw [smoothCKLaplacian_iterate_smoothAxial_eqOn hU ha hb j hq]

private theorem smoothCKLaplacian_iterate_sum_mul_const_eqOn {ι : Type*} [Fintype ι]
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (c : ι → EuclideanCliffordAlgebra n)
    {V : Set (ℝ × EuclideanPoint n)} (hV : IsOpen V)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[j] (G i))) V) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] fun q => ∑ i, G i q * c i)
      (fun q => ∑ i, smoothCKLaplacian^[j] (G i) q * c i) V := by
  induction j with
  | zero => intro q _; rfl
  | succ j ih =>
    intro q hq
    rw [Function.iterate_succ_apply',
      smoothCKLaplacian_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hV.mem_nhds hq)),
      smoothCKLaplacian_sum_mul_const Finset.univ c hV (fun i _ => hG i j) hq]
    exact Finset.sum_congr rfl fun i _ => by rw [Function.iterate_succ_apply']

/-- `Δʲ ∑ᵢ (aᵢ + x bᵢ) cᵢ = ∑ᵢ (L_nʲ aᵢ + x L_{n+2}ʲ bᵢ) cᵢ` on `axialDomain n U`. -/
private theorem smoothCKLaplacian_iterate_eqOn_sum {ι : Type*} [Fintype ι] {U : Set (ℝ × ℝ)}
    {a b : ι → ℝ × ℝ → ℝ} (c : ι → EuclideanCliffordAlgebra n) (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : EqOn g (fun p => ∑ i, smoothAxial n (a i) (b i) p * c i) (axialDomain n U)) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] g)
      (fun p => ∑ i, smoothAxial n ((axialRadialLaplacian (n : ℝ))^[j] (a i))
        ((axialRadialLaplacian ((n : ℝ) + 2))^[j] (b i)) p * c i) (axialDomain n U) := by
  have hV := isOpen_axialDomain (n := n) hU
  intro p hp
  rw [smoothCKLaplacian_iterate_eqOn hV hg j hp,
    smoothCKLaplacian_iterate_sum_mul_const_eqOn c hV
      (fun i j => contDiffOn_smoothCKLaplacian_iterate_smoothAxial hU (ha i) (hb i) j) j hp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smoothCKLaplacian_iterate_smoothAxial_eqOn hU (ha i) (hb i) j hp]

/-! ## The setting -/

section Setting

variable {D : Set ℂ} {F : Finset (Fin n) → ℂ → ℂ}
  {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- The axial pair `(holA F_A, holB F_A)` of a holomorphic stem has weight `1` on `holDomain D`. -/
theorem IsHolomorphicStem.axialCauchyRiemannOn (hD : IsOpen D) (hF : IsHolomorphicStem F D)
    (A : Finset (Fin n)) : AxialCauchyRiemannOn 1 (holA (F A)) (holB (F A)) (holDomain D) :=
  ⟨fun _ hq => by rw [one_mul]; exact (holA_holB_cauchyRiemann hD (hF A).1 (hF A).2 hq).1,
    fun _ hq => (holA_holB_cauchyRiemann hD (hF A).1 (hF A).2 hq).2⟩

private theorem mem_axialDomain_of_mem (hsymm : ∀ z ∈ D, conj z ∈ D) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) : p ∈ axialDomain n (holDomain D) := by
  rwa [← axialSliceDomain_eq_axialDomain hsymm]

private theorem eqOn_axialDomain (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) :
    EqOn f (fun p => ∑ A, smoothAxial n (holA (F A)) (holB (F A)) p * euclideanCliffordBasis n A)
      (axialDomain n (holDomain D)) := by
  rw [← axialSliceDomain_eq_axialDomain hsymm]
  exact eqOn_sum_smoothAxial hF hf

private theorem eqOn_sphericalValue (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) :
    EqOn (sphericalValue f)
      (fun p => ∑ A, smoothAxial n (holA (F A)) (fun _ => 0) p * euclideanCliffordBasis n A)
      (axialDomain n (holDomain D)) := fun p hp => by
  rw [← axialSliceDomain_eq_axialDomain hsymm] at hp
  rw [sphericalValue_eq_sum_holA hF hf hp, sum_smul_eq_sum_smoothAxial]

private theorem eqOn_sphericalDerivative (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hF : IsHolomorphicStem F D) (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) (c : ℝ) :
    EqOn (fun p => c • sphericalDerivative f p)
      (fun p => ∑ A, smoothAxial n (holB (F A)) (fun _ => 0) p * (c • euclideanCliffordBasis n A))
      (axialDomain n (holDomain D)) := fun p hp => by
  rw [← axialSliceDomain_eq_axialDomain hsymm] at hp
  simp only
  rw [sphericalDerivative_eq_sum_holB hD hsymm hF hf hp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [smoothAxial, zero_smul, add_zero, smul_mul_assoc, one_mul, smul_smul, mul_comm]

/-- **(4.1)** [ADW21, (4.1), p. 16], from the source's [27, Corollary 3.3 (a)]: for `f` slice
regular on `Ω_D`,
`D̄f = (1 − n) f'_s` on `Ω_D`, the axis included (with `f'_s` extended to it), every `n`. -/
theorem smoothCKDirac_eqOn_smul_sphericalDerivative (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKDirac f) (fun p => (1 - (n : ℝ)) • sphericalDerivative f p)
      (axialSliceDomain D) := by
  obtain ⟨F, hF, hfF⟩ := hf
  have hV := isOpen_axialSliceDomain (n := n) hD hsymm
  intro p hp
  simp only
  have hp' := mem_axialDomain_of_mem hsymm hp
  have hs : ∀ A, ContDiffOn ℝ ∞ (ckCoordinates (smoothAxial n (holA (F A)) (holB (F A))))
      (axialSliceDomain D) := fun A => by
    rw [axialSliceDomain_eq_axialDomain hsymm]
    exact contDiffOn_ckCoordinates_smoothAxial (contDiffOn_holA_holB hD (hF A).1).1
      (contDiffOn_holA_holB hD (hF A).1).2
  rw [smoothCKDirac_congr_of_eventuallyEq
      ((eqOn_sum_smoothAxial hF hfF).eventuallyEq_of_mem (hV.mem_nhds hp)),
    smoothCKDirac_sum_mul_const _ _ fun A _ =>
      ((hs A).contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp),
    sphericalDerivative_eq_sum_holB hD hsymm hF hfF hp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [smoothCKDirac_holomorphic_eqOn hD (hF A).1 (hF A).2 hp']
  simp only [smoothAxial, zero_smul, add_zero, smul_mul_assoc, one_mul, smul_smul]

private theorem smoothCKTimeDerivative_congr_line
    {g h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hgh : ∀ t, g (t, p.2) = h (t, p.2)) :
    smoothCKTimeDerivative g p = smoothCKTimeDerivative h p := by
  simp only [smoothCKTimeDerivative, hgh]

/-- `∂₀ f'_s = ∑_A ∂₀ b_A e_A` on `Ω_D`. -/
private theorem smoothCKTimeDerivative_sphericalDerivative_eq (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) :
    smoothCKTimeDerivative (sphericalDerivative f) p =
      ∑ A, smoothAxial n (axialTimeDeriv (holB (F A))) (axialTimeDeriv fun _ => 0) p *
        euclideanCliffordBasis n A := by
  have hd := eqOn_sphericalDerivative hD hsymm hF hf 1
  simp only [one_smul] at hd
  exact smoothCKTimeDerivative_eqOn_sum _ (isOpen_holDomain hD)
    (fun A => (contDiffOn_holA_holB hD (hF A).1).2) (fun _ => contDiffOn_const) hd
    (mem_axialDomain_of_mem hsymm hp)

/-- **`∂_{x₀} f'_s = (∂f/∂x₀)'_s`** [ADW21, the display before (4.3), p. 17] on `Ω_D`, for `f`
slice regular; `∂f/∂x₀ = ∂_c f` is the slice derivative. -/
theorem smoothCKTimeDerivative_sphericalDerivative (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKTimeDerivative (sphericalDerivative f))
      (sphericalDerivative (smoothCKTimeDerivative f)) (axialSliceDomain D) := by
  intro p hp
  by_cases hp2 : p.2 = 0
  · rw [sphericalDerivative_of_eq_zero _ hp2]
    exact smoothCKTimeDerivative_congr_line fun t => sphericalDerivative_of_eq_zero f hp2
  obtain ⟨F, hF, hfF⟩ := hf
  have hU := isOpen_holDomain hD
  have h₂ := smoothCKTimeDerivative_eqOn_sum _ hU (fun A => (contDiffOn_holA_holB hD (hF A).1).1)
    (fun A => (contDiffOn_holA_holB hD (hF A).1).2) (eqOn_axialDomain hsymm hF hfF)
  rw [smoothCKTimeDerivative_sphericalDerivative_eq hD hsymm hF hfF hp,
    sphericalDerivative_of_eq _ (fun A => axialTimeDeriv (holA (F A)) (p.1, euclideanNormSq p.2))
      (fun A => axialTimeDeriv (holB (F A)) (p.1, euclideanNormSq p.2)) _ hp2
      (by rw [h₂ (mem_axialDomain_of_mem hsymm hp)]; rfl)
      (by
        rw [h₂ (mem_axialDomain_of_mem hsymm (ckConjMap_mem_axialSliceDomain hp))]
        exact Finset.sum_congr rfl fun A _ => by rw [smoothAxial_ckConjMap])]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp [smoothAxial, axialTimeDeriv_zero]

/-- **(4.3)** [ADW21, (4.3), p. 17], from the source's [27, Theorem 4.6 (c)]: for `f` slice
regular on `Ω_D`,
`Δ f°_s = (1 − n) (∂_c f)'_s` on `Ω_D`, every `n`, with `∂_c f = ∂f/∂x₀`. -/
theorem smoothCKLaplacian_sphericalValue (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian (sphericalValue f))
      (fun p => (1 - (n : ℝ)) • sphericalDerivative (smoothCKTimeDerivative f) p)
      (axialSliceDomain D) := by
  intro p hp
  simp only
  rw [← smoothCKTimeDerivative_sphericalDerivative hD hsymm hf hp]
  obtain ⟨F, hF, hfF⟩ := hf
  have hU := isOpen_holDomain hD
  have hp' := mem_axialDomain_of_mem hsymm hp
  have hL := smoothCKLaplacian_iterate_eqOn_sum _ hU (fun A => (contDiffOn_holA_holB hD (hF A).1).1)
    (fun _ => contDiffOn_const) (eqOn_sphericalValue hsymm hF hfF) 1 hp'
  simp only [Function.iterate_one] at hL
  rw [hL, smoothCKTimeDerivative_sphericalDerivative_eq hD hsymm hF hfF hp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hCR := hF.axialCauchyRiemannOn hD A
  have h0 : axialRadialLaplacian ((n : ℝ) + 2) (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
    simpa using axialRadialLaplacian_iterate_zero ((n : ℝ) + 2) 1
  simp only [smoothAxial, h0, axialTimeDeriv_zero, zero_smul, add_zero]
  rw [axialRadialLaplacian_fst_eqOn hCR hU (contDiffOn_holA_holB hD (hF A).1).1
    (contDiffOn_holA_holB hD (hF A).1).2 _ hp', hCR.2 _ hp']
  simp only [smul_mul_assoc, one_mul, smul_smul]
  congr 1
  ring

end Setting

/-- **`∂_c xᵏ = k xᵏ⁻¹`** [ADW21, p. 17]: the slice derivative `∂/∂x₀` of the paravector power
`xᵏ`, the slice function of `zᵏ` (`smoothAxial_holA_holB_pow`). -/
theorem smoothCKTimeDerivative_ckParavector_pow (k : ℕ) :
    smoothCKTimeDerivative (fun p : ℝ × EuclideanPoint n => ckParavector p ^ k) =
      fun p => k • ckParavector p ^ (k - 1) := by
  have hT : ∀ k : ℕ, ckTimeDerivative (ckPosition n ^ k) = k • ckPosition n ^ (k - 1) := by
    intro k
    induction k with
    | zero =>
      have h := ckTimeDerivative_mul (1 : CKPolynomial n) 1
      simp only [one_mul, mul_one] at h
      simpa using h
    | succ k ih =>
      rw [pow_succ, ckTimeDerivative_mul, ih, ckTimeDerivative_ckPosition, mul_one]
      rcases k with _ | k
      · simp
      · rw [smul_mul_assoc, ← pow_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
        simp only [succ_nsmul]
  have hP : (fun p : ℝ × EuclideanPoint n => ckParavector p ^ k) =
      ckRealize n (ckPosition n ^ k) := by
    funext p
    rw [map_pow, Pi.pow_apply, ckRealize_ckPosition_eq_ckParavector]
  rw [hP, smoothCKTimeDerivative_ckRealize, hT]
  funext p
  rw [map_nsmul, Pi.smul_apply, map_pow, Pi.pow_apply, ckRealize_ckPosition_eq_ckParavector]


/-! ## Lemma 4.4 for odd `n` -/

section Odd

variable (m : ℕ) {D : Set ℂ}
  {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}

/-- Composing (4.1) with `Δʲ`: `Δʲ D̄f = Δʲ ((1 − n) f'_s)` on `Ω_D` [ADW21, (4.2), p. 16],
any `n`. -/
theorem IsSliceRegularOn.smoothCKLaplacian_iterate_smoothCKDirac_eqOn {n : ℕ} {D : Set ℂ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] (smoothCKDirac f))
      (smoothCKLaplacian^[j] fun p => (1 - (n : ℝ)) • sphericalDerivative f p)
      (axialSliceDomain D) :=
  smoothCKLaplacian_iterate_eqOn (isOpen_axialSliceDomain hD hsymm)
    (smoothCKDirac_eqOn_smul_sphericalDerivative hD hsymm hf) j

/-- **Lemma 4.4 (1)** [ADW21, p. 16], odd `n = 2m + 1`: for `f` slice regular on `Ω_D`,
`Δ^{(n−1)/2} f` is monogenic, `D̄ Δᵐ f = 0`, on `Ω_D`. -/
theorem IsSliceRegularOn.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] f) (axialSliceDomain D) := by
  obtain ⟨F, hF, hfF⟩ := hf
  have hV := isOpen_axialSliceDomain (n := 2 * m + 1) hD hsymm
  have hVeq := axialSliceDomain_eq_axialDomain (n := 2 * m + 1) hsymm
  have hU := isOpen_holDomain hD
  have hGs : ∀ A j, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[j]
      (smoothAxial (2 * m + 1) (holA (F A)) (holB (F A))))) (axialSliceDomain D) := fun A j => by
    rw [hVeq]
    exact contDiffOn_smoothCKLaplacian_iterate_smoothAxial hU (contDiffOn_holA_holB hD (hF A).1).1
      (contDiffOn_holA_holB hD (hF A).1).2 j
  have hmono : ∀ A, SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m]
      (smoothAxial (2 * m + 1) (holA (F A)) (holB (F A)))) (axialSliceDomain D) := fun A => by
    rw [hVeq]
    exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m hD (hF A).1 (hF A).2
  have heq := (smoothCKLaplacian_iterate_eqOn hV (eqOn_sum_smoothAxial hF hfF) m).trans
    (smoothCKLaplacian_iterate_sum_mul_const_eqOn (euclideanCliffordBasis (2 * m + 1)) hV hGs m)
  intro q hq
  have hev := heq.eventuallyEq_of_mem (hV.mem_nhds hq)
  refine ⟨((contDiffOn_ckCoordinates_sum_mul_const (euclideanCliffordBasis (2 * m + 1))
    fun A => hGs A m).contDiffAt
    (hV.mem_nhds hq)).congr_of_eventuallyEq (by
      filter_upwards [hev] with q' hq'
      simp only [ckCoordinates, hq']), ?_⟩
  rw [smoothCKDirac_congr_of_eventuallyEq hev, smoothCKDirac_sum_mul_const _ _ fun A _ =>
    ((hGs A m).contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)]
  exact Finset.sum_eq_zero fun A _ => by rw [(hmono A q hq).2, zero_mul]

private theorem prod_fst_eq_zero (m : ℕ) :
    ∏ t ∈ Finset.range (m + 1), 2 * (((2 * m + 1 : ℕ) : ℝ) - 1 - 2 * t) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self m)) (by push_cast; ring)

private theorem prod_snd_eq_zero (m : ℕ) :
    ∏ t ∈ Finset.range (m + 1), 2 * (((2 * m + 1 : ℕ) : ℝ) + 2 - 1 - 2 - 2 * t) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self m)) (by push_cast; ring)

private theorem prod_snd_eq_zero' (k : ℕ) :
    ∏ t ∈ Finset.range (k + 1), 2 * (((2 * (k + 1) + 1 : ℕ) : ℝ) - 1 - 2 - 2 * t) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self k)) (by push_cast; ring)

/-- **Lemma 4.4 (2)** [ADW21, p. 16], odd `n = 2m + 1`: for `f` slice regular on `Ω_D`,
`Δ^{(n−1)/2} f` is harmonic, `Δ^{m+1} f = 0` on `Ω_D`. -/
theorem IsSliceRegularOn.smoothCKLaplacian_iterate_succ_eqOn_zero (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian^[m + 1] f) 0 (axialSliceDomain D) := by
  obtain ⟨F, hF, hfF⟩ := hf
  have hU := isOpen_holDomain hD
  intro p hp
  have hp' := mem_axialDomain_of_mem hsymm hp
  rw [smoothCKLaplacian_iterate_eqOn_sum _ hU (fun A => (contDiffOn_holA_holB hD (hF A).1).1)
    (fun A => (contDiffOn_holA_holB hD (hF A).1).2) (eqOn_axialDomain hsymm hF hfF) (m + 1) hp',
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  have hCR := hF.axialCauchyRiemannOn hD A
  have ha := (contDiffOn_holA_holB hD (hF A).1).1
  have hb := (contDiffOn_holA_holB hD (hF A).1).2
  simp only [smoothAxial]
  rw [axialRadialLaplacian_iterate_fst_eqOn hCR hU ha hb _ _ hp',
    axialRadialLaplacian_iterate_snd_eqOn hCR hU ha hb _ _ hp', prod_fst_eq_zero,
    prod_snd_eq_zero]
  simp

/-- **Lemma 4.4 (3)** [ADW21, p. 16], odd `n = 2m + 1`: for `f` slice regular on `Ω_D`,
`Δ^{(n−1)/2} f°_s` is harmonic, `Δ^{m+1} f°_s = 0` on `Ω_D`. -/
theorem IsSliceRegularOn.smoothCKLaplacian_iterate_succ_sphericalValue (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian^[m + 1] (sphericalValue f)) 0 (axialSliceDomain D) := by
  obtain ⟨F, hF, hfF⟩ := hf
  have hU := isOpen_holDomain hD
  intro p hp
  have hp' := mem_axialDomain_of_mem hsymm hp
  rw [smoothCKLaplacian_iterate_eqOn_sum _ hU (fun A => (contDiffOn_holA_holB hD (hF A).1).1)
    (fun _ => contDiffOn_const) (eqOn_sphericalValue hsymm hF hfF) (m + 1) hp', Pi.zero_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  have hCR := hF.axialCauchyRiemannOn hD A
  simp only [smoothAxial, axialRadialLaplacian_iterate_zero]
  rw [axialRadialLaplacian_iterate_fst_eqOn hCR hU (contDiffOn_holA_holB hD (hF A).1).1
    (contDiffOn_holA_holB hD (hF A).1).2 _ _ hp', prod_fst_eq_zero]
  simp

/-- **Lemma 4.4 (4)** [ADW21, p. 16], odd `n = 2m + 1 ≥ 2`: for `f` slice regular on `Ω_D`,
`Δ^{(n−3)/2} f'_s` is harmonic, `Δᵐ f'_s = 0` on `Ω_D`, the axis included. -/
theorem IsSliceRegularOn.smoothCKLaplacian_iterate_sphericalDerivative (hn : 2 ≤ 2 * m + 1)
    (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian^[m] (sphericalDerivative f)) 0 (axialSliceDomain D) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨F, hF, hfF⟩ := hf
  have hU := isOpen_holDomain hD
  have hd := eqOn_sphericalDerivative hD hsymm hF hfF 1
  simp only [one_smul] at hd
  intro p hp
  have hp' := mem_axialDomain_of_mem hsymm hp
  rw [smoothCKLaplacian_iterate_eqOn_sum _ hU (fun A => (contDiffOn_holA_holB hD (hF A).1).2)
    (fun _ => contDiffOn_const) hd (k + 1) hp', Pi.zero_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  have hCR := hF.axialCauchyRiemannOn hD A
  simp only [smoothAxial, axialRadialLaplacian_iterate_zero]
  rw [axialRadialLaplacian_iterate_snd_eqOn hCR hU (contDiffOn_holA_holB hD (hF A).1).1
    (contDiffOn_holA_holB hD (hF A).1).2 _ _ hp', prod_snd_eq_zero']
  simp

/-- **(4.2)** [ADW21, p. 16], odd `n = 2m + 1`: for `f` slice regular on `Ω_D`,
`Δᵐ D̄f = Δᵐ ((1 − n) f'_s) = 0` on `Ω_D`. -/
theorem IsSliceRegularOn.smoothCKLaplacian_iterate_smoothCKDirac (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian^[m] (smoothCKDirac f)) 0 (axialSliceDomain D) := by
  have h41 := smoothCKDirac_eqOn_smul_sphericalDerivative hD hsymm hf
  obtain ⟨F, hF, hfF⟩ := hf
  have hU := isOpen_holDomain hD
  have hd : EqOn (smoothCKDirac f) (fun p => ∑ A, smoothAxial (2 * m + 1) (holB (F A))
      (fun _ => 0) p * ((1 - ((2 * m + 1 : ℕ) : ℝ)) • euclideanCliffordBasis (2 * m + 1) A))
      (axialDomain (2 * m + 1) (holDomain D)) := fun q hq =>
    (h41 (by rwa [axialSliceDomain_eq_axialDomain hsymm])).trans
      (eqOn_sphericalDerivative hD hsymm hF hfF _ hq)
  intro p hp
  have hp' := mem_axialDomain_of_mem hsymm hp
  rw [smoothCKLaplacian_iterate_eqOn_sum _ hU (fun A => (contDiffOn_holA_holB hD (hF A).1).2)
    (fun _ => contDiffOn_const) hd m hp', Pi.zero_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  rcases m with _ | k
  · simp
  have hCR := hF.axialCauchyRiemannOn hD A
  simp only [smoothAxial, axialRadialLaplacian_iterate_zero]
  rw [axialRadialLaplacian_iterate_snd_eqOn hCR hU (contDiffOn_holA_holB hD (hF A).1).1
    (contDiffOn_holA_holB hD (hF A).1).2 _ _ hp', prod_snd_eq_zero']
  simp

/-- **`[Δᵐ, D̄] f = 0`** [ADW21, (1.1) and (4.2), p. 16], odd `n = 2m + 1`: for `f` slice regular
on `Ω_D`, `D̄ Δᵐ f = Δᵐ D̄ f` on `Ω_D`, both sides vanishing. -/
theorem IsSliceRegularOn.smoothCKDirac_smoothCKLaplacian_iterate (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKDirac (smoothCKLaplacian^[m] f)) (smoothCKLaplacian^[m] (smoothCKDirac f))
      (axialSliceDomain D) := fun p hp => by
  rw [((IsSliceRegularOn.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate m hD hsymm hf) p hp).2,
    IsSliceRegularOn.smoothCKLaplacian_iterate_smoothCKDirac m hD hsymm hf hp, Pi.zero_apply]

end Odd

end CliffordAnalysis
