/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SliceRadon
public import CliffordAnalysis.Analysis.Gaussian.SegalBargmann
public import CliffordAnalysis.Analysis.Gaussian.SegalBargmannLp
public import CliffordAnalysis.Polynomial.CliffordModuleDuals
public import CliffordAnalysis.Polynomial.FischerScalarPart
public import CliffordAnalysis.GeneralizedPower.FueterSceQianLaurent
public import CliffordAnalysis.GeneralizedPower.SliceFueterSceGeneralizedCK
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The Fueter–Sce–Qian coherent state transform

[DDG23, §6.3, Theorem 6.7, p. 20; Lemma 6.6, p. 20], for real `f ∈ L²(ℝ)`; for odd `n = 2m + 1`
the coherent state transform `τₙ ∘ S ∘ e^{Δ/2}` is `Δᵐ` of the slice extension of the
Segal–Bargmann transform `U[f]` (`Analysis/Gaussian/SegalBargmann.lean`), which is entire and intrinsic.

* `isSliceMonogenicOn_sliceExtension_segalBargmann` — `S[e^{Δ/2} f] = S_C[U[f]]` is slice
  monogenic on `ℝ^{n+1}`, and restricts to `e^{Δ/2} f` on the axis;
* `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_segalBargmann` — `τₙ ∘ S ∘ e^{Δ/2} f` is
  monogenic on `ℝ^{n+1}`;
* `eqOn_smoothCKLaplacian_iterate_segalBargmann` — **Theorem 6.7, the first formula**:
  `τₙ ∘ S ∘ e^{Δ/2} = γ_m GCK ∘ ∂^{2m} ∘ e^{Δ/2}` near every axis point;
* `eqOn_smoothCKLaplacian_iterate_segalBargmann_of_contDiff` — **the second formula** through
  Lemma 6.6: for `f ∈ C^{2m}` with `f, …, f⁽²ᵐ⁾ ∈ L²`, `τₙ ∘ S ∘ e^{Δ/2} f = γ_m GCK[e^{Δ/2} f⁽²ᵐ⁾]`,
  and in the source's form `(γ_m/σ) Ř ∘ U_s f⁽²ᵐ⁾` (`eqOn_smoothCKLaplacian_iterate_segalBargmann_sliceRadon`);
  both on the Sobolev space `W^{2m,2}` of weak derivatives, as the source states them
  (`eqOn_smoothCKLaplacian_iterate_segalBargmann_of_isWeakDeriv`,
  `eqOn_smoothCKLaplacian_iterate_segalBargmann_sliceRadon_of_isWeakDeriv`);
* `hasSum_fueterSceQianPow_segalBargmann_of_isWeakDeriv`, `exists_hasSum_fueterSceQianPow_segalBargmann_sliceRadon`
  — **the second formula in every dimension**, `γₙ Uₐ ∘ ∂^{n−1}` near axis points off `0` and `Ř ∘ U_s` in
  every dimension**, `n ≥ 1`, on `W^{n−1,2}`: `τₙ[U[F₀]] = λₙ/((n−1)! σ) Ř[U_s F_{n−1}]` near the axis,
  through (5.3) (`GeneralizedPower/SliceFueterSceGeneralizedCK.lean`) and `U[F₀]⁽ⁿ⁻¹⁾ = U[F_{n−1}]`;
* `hasSum_fueterSceQianPow_segalBargmann` — **the first formula in every dimension**, `n ≥ 1`:
  `τₙ[U[f]] = ∑_ℓ a_ℓ τₙ[xˡ]`, `a_ℓ` the Taylor coefficients of `U[f]` at `0`, converges to
  `λₙ/(n−1)! GCK[∂^{n−1} e^{Δ/2} f]` near every axis point `t₀ ≠ 0`, by Theorem 4.7 on Laurent
  series (`GeneralizedPower/FueterSceQianLaurent.lean`);
* `sliceRadon_sliceExtension_segalBargmann`, `smoothCKMonogenicOnNhd_sliceRadon_segalBargmann` —
  **Theorem 6.5**, `Uₐ = GCK ∘ e^{Δ/2} = σ⁻¹ Ř ∘ U_s` on all of `ℝ^{n+1}`, monogenic there;
* `euclideanCliffordCoordinateEquiv_sliceExtension_segalBargmann_eq_integral` — **the explicit formula
  for `U_s`** of the source's [24], the slice extension under the Fourier integral of `U[f]`;
* `integral_integral_norm_sq_sliceExtension_segalBargmann` — **Theorem 6.3 (ii)**, `U_s` is an
  isometry: `∫∫ |U_s f|² e^{−|x|²} |x|^{1−n} dx dx₀ = (σ/2) √π ∫ f²`, by `|ψ_ω(w)| = |w|`
  (`norm_sq_cliffordCoeffVector_sliceHom`), polar coordinates and Bargmann's isometry
  (`Analysis/Gaussian/SegalBargmannIsometry.lean`);
* `integrable_norm_sq_sliceExtension_segalBargmann` — **Theorem 6.3 (i)**, `U_s f ∈ L²(dvₙ)`: the
  density `|U_s f|² e^{−|x|²} |x|^{1−n}` is integrable on `ℝ × ℝⁿ`;
* `sliceSegalBargmannLp`, `norm_sq_sliceSegalBargmannLp` — **Theorem 6.3 on `L²`**: the linear map
  `L²(ℝ) → L²(ℝ × ℝⁿ)`, `f ↦ e^{−|x|²/2} |x|^{(1−n)/2} U_s f` in coefficients, with
  `‖U_s f‖² = (σ/2) √π ‖f‖²`; injective, and its image `H_s` closed
  (`sliceSegalBargmannLp_injective`, `isClosed_range_sliceSegalBargmannLp`), through `U` on `L²`
  (`Analysis/Gaussian/SegalBargmannLp.lean`); for inner products, `⟨U_s f, U_s g⟩ = (σ/2) √π ⟨f, g⟩`
  (`inner_sliceSegalBargmannLp`), and in the source's form
  `∫∫ ⟨U_s f, U_s g⟩ e^{−|x|²} |x|^{1−n} = (σ/2) √π ∫ f g` (`integral_inner_sliceExtension_segalBargmann`);
* `exists_real_sliceExtension_segalBargmann_iff` — **`H_s` characterized**: `S_C[F]` lies in
  `H_s = U_s(L²(ℝ))` exactly when `F` is entire and intrinsic and `S_C[F] ∈ L²(dvₙ)`, through the
  image of `U` (`Analysis/Gaussian/SegalBargmannLp.lean`) and `integrable_sliceExtension_density_iff`; as a
  closed subspace of `L²(ℝ × ℝⁿ)` it is the range of `U_s` (`sliceBargmannSpace`,
  `range_sliceSegalBargmannLp`), and **`((σ/2) √π)^{−1/2} U_s : L²(ℝ) ≃ₗᵢ H_s`**, Theorem 6.3 (ii)'s
  unitary isomorphism (`sliceSegalBargmannLIE`);
* `complexSliceSegalBargmann`, `integrable_and_integral_norm_sq_complexSliceSegalBargmann` —
  **Theorem 6.3 for complex `f`**, the source's `L²(ℝ) ⊗ ℂ`: `U_s f = U_s[Re f] + i U_s[Im f]` in the complex
  coefficients, `∫∫ |U_s f|² e^{−|x|²} |x|^{1−n} = (σ/2) √π ∫ |f|²`;
* `cliffordSliceSegalBargmann`, `integrable_and_integral_norm_sq_cliffordSliceSegalBargmann` —
  **Theorem 6.3 for Clifford-valued `f`**, the source's right module `L²(ℝ) ⊗ ℝ_n`: for
  `f = ∑_A F_A e_A`, `U_s f = ∑_A S_C[U[F_A]] e_A = P + xQ` with
  `|P + xQ|² = ∑_A |U_s F_A|² + 2[P̄xQ]₀` (`norm_sq_cliffordCoeffVector_sum_mul_basis`), the cross term
  odd in `x` and bounded by Cauchy–Schwarz, so `∫∫ |U_s f|² e^{−|x|²} |x|^{1−n} = (σ/2) √π ∫ |f|²`;
  **Theorems 6.5 and 6.7 for Clifford-valued `f`**, `GCK` extended componentwise [DDG23, Remark 6.4]:
  `Ř[U_s f] = σ ∑_A GCK[e^{Δ/2} F_A] e_A` on `ℝ^{n+1}` (`sliceRadon_cliffordSliceSegalBargmann`), and for
  `n = 2m + 1`, `τₙ ∘ S ∘ e^{Δ/2} f = γ_m ∑_A GCK[∂^{2m} e^{Δ/2} F_A] e_A` near every axis point
  (`eqOn_smoothCKLaplacian_iterate_cliffordSliceSegalBargmann`);
* `ae_eq_of_sliceRadon_sliceExtension_segalBargmann_eq` — **Theorem 6.5**, `Ř` restricted to `H_s` is
  injective, so an isomorphism onto `H_a`; `sliceRadonSegalBargmannLp`, `sliceRadonSegalBargmannLp_injective`,
  `axialBargmannSpace`, `smoothCKMonogenicOnNhd_of_mem_axialBargmannSpace`, `sliceRadonBargmannEquiv`,
  `axialBargmannInner`, `axialBargmannInner_sliceRadonSegalBargmannEquiv` — `H_a = Ř(H_s)`, of monogenic
  functions, `Ř : H_s ≅ H_a` a linear isomorphism, and `Ř ∘ U_s` unitary onto `H_a` for the inner product
  `⟨F, G⟩ = ⟨Ř⁻¹F, Ř⁻¹G⟩` induced by `Ř`, up to the constant `(σ/2) √π` of Theorem 6.3.

The source works with `Cₘ`-valued `f ∈ L²` and Sobolev spaces `W^{m−1,2}`, its `m` this `n`; here
`f` is real, or complex for Theorem 6.3, or real-Clifford-valued `f = ∑_A F_A e_A` for Theorems 6.3, 6.5 and 6.7, and `W^{n−1,2}`
is given by chains of weak derivatives in `L²` (`IsWeakDeriv`). Of Theorems 6.3 and 6.5, cited by the
source from its [24], the square integrability and isometry of `U_s`, the space `H_s` as the slice
functions `S_C[F]` of intrinsic entire `F` in `L²(dvₙ)`, the identities of the transforms and the
injectivity of `Ř` on `H_s`, and `H_a` with the inner product induced by `Ř`, are formalized; a
description of `H_a` by a weight is not.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ} {f : ℝ → ℝ}

theorem axialSliceDomain_univ : axialSliceDomain (n := n) (univ : Set ℂ) = univ := by
  ext p; simp [axialSliceDomain]

/-- **`S[e^{Δ/2} f]` is slice monogenic on `ℝ^{n+1}`** for real `f ∈ L²`, being the slice
extension of the entire intrinsic function `U[f]`. -/
theorem isSliceMonogenicOn_sliceExtension_segalBargmann (hf : MemLp f 2 volume) :
    IsSliceMonogenicOn (sliceExtension (n := n) (segalBargmann f)) univ := by
  have h := isSliceMonogenicOn_sliceExtension_mul (n := n) isOpen_univ (fun z _ => mem_univ _)
    (fun z _ => segalBargmann_conj f z) (differentiable_segalBargmann hf).differentiableOn 1
  simpa only [mul_one, axialSliceDomain_univ] using h

/-- On the axis `S[e^{Δ/2} f]` is `e^{Δ/2} f`. -/
theorem sliceExtension_segalBargmann_ofReal (f : ℝ → ℝ) (x : ℝ) :
    sliceExtension (segalBargmann f) (x, (0 : EuclideanPoint n)) =
      algebraMap ℝ _ (heatSemigroup f x) := by
  rw [sliceExtension_ofReal, segalBargmann_ofReal, Complex.ofReal_re]

theorem sliceExtension_segalBargmann_eq_smoothAxial (f : ℝ → ℝ) :
    sliceExtension (n := n) (segalBargmann f) =
      smoothAxial n (holA (segalBargmann f)) (holB (segalBargmann f)) := by
  funext p
  exact sliceExtension_eq_smoothAxial (D := univ) (fun z _ => segalBargmann_conj f z)
    (by rw [axialSliceDomain_univ]; exact mem_univ p)

/-- **The coherent state transform `τₙ ∘ S ∘ e^{Δ/2} f` is monogenic on `ℝ^{n+1}`**, odd
`n = 2m + 1`, real `f ∈ L²`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_segalBargmann (m : ℕ)
    (hf : MemLp f 2 volume) :
    SmoothCKMonogenicOnNhd
      (smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann f))) univ := by
  rw [sliceExtension_segalBargmann_eq_smoothAxial]
  have h := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m isOpen_univ
    (differentiable_segalBargmann hf).differentiableOn (fun z _ => segalBargmann_conj f z)
  have hU : axialDomain (2 * m + 1) (holDomain (univ : Set ℂ)) = univ := by
    ext p; simp [axialDomain, holDomain]
  rwa [hU] at h

/-- **Theorem 6.7, the first formula** [DDG23, p. 20], odd `n = 2m + 1`, real `f ∈ L²`: near every
axis point `τₙ ∘ S ∘ e^{Δ/2} f = γ_m GCK[∂^{2m} e^{Δ/2} f]`. -/
theorem eqOn_smoothCKLaplacian_iterate_segalBargmann (m : ℕ) (hf : MemLp f 2 volume) (t₀ : ℝ) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann f)))
      (generalizedCKAnalytic fun t => (fueterSceConst m * iteratedDeriv (2 * m) (heatSemigroup f) t) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  rw [sliceExtension_segalBargmann_eq_smoothAxial, heatSemigroup_eq_re]
  have hd := (differentiable_segalBargmann hf).differentiableOn (s := univ)
  have hre : ∀ t : ℝ, iteratedDeriv (2 * m) (fun x : ℝ => (segalBargmann f x).re) t =
      (iteratedDeriv (2 * m) (segalBargmann f) t).re := fun t =>
    iteratedDeriv_re_ofReal isOpen_univ hd (2 * m) (mem_univ _)
  simp only [hre]
  exact eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m isOpen_univ hd
    (fun z _ => segalBargmann_conj f z) (mem_univ _)

/-- **Theorem 6.7, the second formula, through Lemma 6.6** [DDG23, p. 20], odd `n = 2m + 1`: for
`f ∈ C^{2m}` with `f, …, f⁽²ᵐ⁾ ∈ L²`, near every axis point
`τₙ ∘ S ∘ e^{Δ/2} f = γ_m GCK[e^{Δ/2} f⁽²ᵐ⁾]`. -/
theorem eqOn_smoothCKLaplacian_iterate_segalBargmann_of_contDiff (m : ℕ)
    (hf : ContDiff ℝ (2 * m) f) (hL : ∀ j ≤ 2 * m, MemLp (iteratedDeriv j f) 2 volume) (t₀ : ℝ) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann f)))
      (generalizedCKAnalytic fun t =>
        (fueterSceConst m * heatSemigroup (iteratedDeriv (2 * m) f) t) •
          euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  have h := eqOn_smoothCKLaplacian_iterate_segalBargmann m (by simpa using hL 0 (by omega)) t₀
  rwa [iteratedDeriv_heatSemigroup hf hL le_rfl] at h

/-! ## Every dimension -/

/-- The Taylor coefficients `U[f]⁽ˡ⁾(0)/ℓ!` of the Segal–Bargmann transform, indexed by `ℤ`, zero
for `ℓ < 0`. -/
def segalBargmannCoeff (f : ℝ → ℝ) (ℓ : ℤ) : ℝ :=
  if 0 ≤ ℓ then ((ℓ.toNat).factorial : ℝ)⁻¹ * (iteratedDeriv ℓ.toNat (segalBargmann f) 0).re else 0

theorem segalBargmannCoeff_natCast (f : ℝ → ℝ) (k : ℕ) :
    segalBargmannCoeff f k = ((k.factorial : ℝ))⁻¹ * (iteratedDeriv k (segalBargmann f) 0).re := by
  simp [segalBargmannCoeff]

/-- The Taylor series of `U[f]` at `0` converges absolutely on `ℝ`. -/
theorem summable_abs_segalBargmannCoeff (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s) :
    Summable fun ℓ : ℤ => |segalBargmannCoeff f ℓ| * s ^ ℓ := by
  have h1 : (euclideanCliffordCoordinateEquiv 1 1) ≠ 0 := by
    intro h; exact one_ne_zero ((euclideanCliffordCoordinateEquiv 1).injective (h.trans (map_zero _).symm))
  have hn1 : 0 < ‖euclideanCliffordCoordinateEquiv 1 1‖ := norm_pos_iff.2 h1
  have hsum := summable_holTaylorCoeff (n := 1) (t₀ := 0) (R := s + 1)
    (differentiable_segalBargmann hf).differentiableOn hs.le (by linarith)
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (hsum.div_const ‖euclideanCliffordCoordinateEquiv 1 1‖).congr fun k => ?_
    rw [segalBargmannCoeff_natCast, holTaylorCoeff, euclideanCliffordCoordinateEquiv_algebraMap,
      norm_smul, Real.norm_eq_abs, zpow_natCast]
    field_simp
    push_cast
    ring
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp only [segalBargmannCoeff]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
    simp

/-- On `ℝ`: `∑_ℓ a_ℓ sˡ = e^{Δ/2} f(s)`, in Clifford coordinates of the constant `1`. -/
theorem tsum_segalBargmannCoeff_zpow (hf : MemLp f 2 volume) (s : ℝ) :
    ∑' ℓ : ℤ, segalBargmannCoeff f ℓ • (s ^ ℓ • euclideanCliffordCoordinateEquiv n 1) =
      heatSemigroup f s • euclideanCliffordCoordinateEquiv n 1 := by
  have hsupp : Function.support (fun ℓ : ℤ =>
      segalBargmannCoeff f ℓ • (s ^ ℓ • euclideanCliffordCoordinateEquiv n 1)) ⊆
      Set.range (Nat.cast : ℕ → ℤ) := by
    intro ℓ hℓ
    by_contra h
    apply hℓ
    have : ¬ 0 ≤ ℓ := fun h0 => h ⟨ℓ.toNat, Int.toNat_of_nonneg h0⟩
    simp [segalBargmannCoeff, this]
  rw [← Nat.cast_injective.tsum_eq hsupp]
  have hd := (differentiable_segalBargmann hf).differentiableOn (s := Metric.ball (0 : ℂ) (|s| + 1))
  have hre : ∀ k, (iteratedDeriv k (segalBargmann f) (0 : ℝ)).im = 0 := fun k =>
    im_iteratedDeriv_eq_zero_of_intrinsic isOpen_univ
      (differentiable_segalBargmann hf).differentiableOn (fun z _ => segalBargmann_conj f z) k
      (mem_univ _)
  have h := re_smul_eq_tsum_holTaylorCoeff (n := n) (t₀ := 0) hd hre (s := s) (by simp)
  rw [heatSemigroup_eq_re]
  rw [h]
  refine tsum_congr fun k => ?_
  rw [segalBargmannCoeff_natCast, holTaylorCoeff, euclideanCliffordCoordinateEquiv_algebraMap,
    zpow_natCast, sub_zero, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **Theorem 6.7, the first formula, in every dimension** [DDG23, Theorem 6.7, p. 20; Theorem
4.7, p. 12], `n ≥ 1`, real `f ∈ L²`: near every axis point `t₀ ≠ 0`,
`τₙ[U[f]] = ∑_ℓ a_ℓ τₙ[xˡ]`, `a_ℓ` the Taylor coefficients of `U[f]` at `0`, converges to
`λₙ/(n−1)! GCK[∂^{n−1} e^{Δ/2} f]`, with `τₙ[xˡ]` the right-hand sides of Theorem 4.4. -/
theorem hasSum_fueterSceQianPow_segalBargmann (hn : n ≠ 0) (hf : MemLp f 2 volume) {t₀ : ℝ}
    (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (segalBargmannCoeff f ℓ • fueterSceQianPow n ℓ p))
        (euclideanCliffordCoordinateEquiv n ((qianLambda n / (n - 1).factorial) •
          generalizedCKAnalytic
            (deriv^[n - 1] fun s => heatSemigroup f s • euclideanCliffordCoordinateEquiv n 1) p)) := by
  have h := hasSum_fueterSceQianPow_laurent_iterate_deriv (n := n) hn (le_refl 0)
    (fun s hs _ => summable_abs_segalBargmannCoeff hf hs) ht₀ (abs_pos.2 ht₀)
    (lt_add_one |t₀|)
  have hfun : (fun s : ℝ => ∑' ℓ : ℤ, segalBargmannCoeff f ℓ •
      (s ^ ℓ • euclideanCliffordCoordinateEquiv n (1 : EuclideanCliffordAlgebra n))) =
      fun s => heatSemigroup f s • euclideanCliffordCoordinateEquiv n 1 :=
    funext fun s => tsum_segalBargmannCoeff_zpow hf s
  rw [hfun] at h
  exact h

/-! ## Theorem 6.5: `Uₐ = GCK ∘ e^{Δ/2} = Ř ∘ U_s` -/

/-- **`Ř ∘ U_s = σ(S^{n−1}) GCK ∘ e^{Δ/2}`** [DDG23, Theorem 6.5, p. 19], `n ≥ 1`, real `f ∈ L²`,
on all of `ℝ^{n+1}`: the dual Radon transform of the slice monogenic coherent state transform
`U_s f = S_C[U[f]]` is the generalized CK extension of `e^{Δ/2} f`, in coordinates. -/
theorem sliceRadon_sliceExtension_segalBargmann (hn : n ≠ 0) (hf : MemLp f 2 volume)
    (p : ℝ × EuclideanPoint n) :
    euclideanCliffordCoordinateEquiv n (sliceRadon (sliceExtension (segalBargmann f)) p) =
      (sphereMeasure n).real Set.univ • euclideanCliffordCoordinateEquiv n
        (generalizedCKAnalytic (fun s : ℝ => heatSemigroup f s • euclideanCliffordCoordinateEquiv n 1)
          p) := by
  have h := sliceRadon_sliceExtension_eq_generalizedCKAnalytic hn (t₀ := p.1)
    (R := euclideanNorm p.2 + 1) (differentiable_segalBargmann hf).differentiableOn
    (fun z _ => segalBargmann_conj f z) (p := p) (by simp)
  rw [h, heatSemigroup_eq_re]

/-- **`Uₐ f` is monogenic on `ℝ^{n+1}`** [DDG23, Theorem 6.5, p. 19]: `Ř ∘ U_s f` is monogenic on all
of `ℝ^{n+1}`, and it is `σ(S^{n−1}) GCK[e^{Δ/2} f]` there. -/
theorem smoothCKMonogenicOnNhd_sliceRadon_segalBargmann (hn : n ≠ 0) (hf : MemLp f 2 volume) :
    SmoothCKMonogenicOnNhd (sliceRadon (sliceExtension (n := n) (segalBargmann f))) univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hU := (isSliceMonogenicOn_sliceExtension_segalBargmann (n := k + 1) hf)
  rw [← axialSliceDomain_univ] at hU
  have η₀ : unitSphere (k + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact smoothCKMonogenicOnNhd_sliceRadon isOpen_univ isPreconnected_univ (fun z _ => mem_univ _)
    (x₀ := 0) (mem_univ _) hU η₀ isOpen_univ (fun p _ η => by rw [axialSliceDomain_univ]; trivial)

open FourierTransform in
/-- **The explicit formula for `U_s`** [DDG23, p. 18, from its [24]]: for real `f ∈ L²(ℝ)`,
`U_s f(x₀ + x) = ∫ (Re c_ξ + (Im c_ξ / |x|) x) dξ` with `c_ξ = e^{2πiξ(x₀ + i|x|) − 2π²ξ²} 𝓕f(ξ)`, the slice
extension taken under the Fourier integral: with `p = 2πξ`, the source's
`(2π)^{−1/2} ∫ e^{−p²/2} e^{ip(x₀ + x)} f̃(p) dp`, `e^{ip(x₀+x)} = e^{ipx₀}(cosh p|x| + (x/|x|) i sinh p|x|)`. -/
theorem euclideanCliffordCoordinateEquiv_sliceExtension_segalBargmann_eq_integral (hf : MemLp f 2 volume)
    (p : ℝ × EuclideanPoint n) :
    euclideanCliffordCoordinateEquiv n (sliceExtension (segalBargmann f) p) =
      ∫ ξ : ℝ, ((cexp (2 * (Real.pi : ℂ) * I * ξ * ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) - 2 * (Real.pi : ℂ) ^ 2 * ξ ^ 2) *
          ((𝓕 (hf.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ).re •
            euclideanCliffordCoordinateEquiv n 1 +
          ((cexp (2 * (Real.pi : ℂ) * I * ξ * ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) - 2 * (Real.pi : ℂ) ^ 2 * ξ ^ 2) *
            ((𝓕 (hf.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ).im *
              (euclideanNorm p.2)⁻¹) •
            euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2)) := by
  set z : ℂ := (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I
  set c : ℝ → ℂ := fun ξ => cexp (2 * (Real.pi : ℂ) * I * ξ * z - 2 * (Real.pi : ℂ) ^ 2 * ξ ^ 2) *
    ((𝓕 (hf.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ
  have hc : Integrable c := by
    set r := euclideanNorm p.2
    have h1 : MemLp (fun ξ : ℝ => cexp (2 * (Real.pi : ℂ) * I * ξ * z - 2 * (Real.pi : ℂ) ^ 2 * ξ ^ 2))
        2 volume := by
      refine ((memLp_gaussian_two (Real.pi ^ 2) (by positivity)).const_mul
        (Real.exp (r ^ 2) : ℂ)).of_le (by fun_prop : Continuous fun ξ : ℝ =>
          cexp (2 * (Real.pi : ℂ) * I * ξ * z - 2 * (Real.pi : ℂ) ^ 2 * ξ ^ 2)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
      simp only [z, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re]
      simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      norm_num
      have hr : r = euclideanNorm p.2 := rfl
      rw [hr] at *
      nlinarith [sq_nonneg (Real.pi * ξ + euclideanNorm p.2), Real.pi_pos]
    have h2 := Lp.memLp (𝓕 (hf.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure ℝ))
    exact h1.integrable_mul h2
  have hU : segalBargmann f z = ∫ ξ, c ξ := segalBargmann_eq_integral_fourier hf z
  set A := euclideanCliffordCoordinateEquiv n 1
  set B := euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2)
  show _ = ∫ ξ, ((c ξ).re • A + ((c ξ).im * (euclideanNorm p.2)⁻¹) • B)
  have i1 : Integrable fun ξ => (c ξ).re • A := hc.re.smul_const A
  have i2 : Integrable fun ξ => ((c ξ).im * (euclideanNorm p.2)⁻¹) • B :=
    (hc.im.mul_const _).smul_const B
  have hre : ∫ ξ, (c ξ).re = (∫ ξ, c ξ).re := integral_re hc
  have him : ∫ ξ, (c ξ).im = (∫ ξ, c ξ).im := integral_im hc
  rw [integral_add i1 i2, integral_smul_const, integral_smul_const, integral_mul_const, hre, him, ← hU]
  rw [sliceExtension, map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_smul]

/-! ## Theorem 6.3: `U_s` is an isometry -/

/-- `|a + bω|² = a² + b²` for the coefficient norm: `ψ_ω(w)` has the norm of `w`. -/
theorem norm_sq_cliffordCoeffVector_sliceHom (η : unitSphere n) (w : ℂ) :
    ‖cliffordCoeffVector (sliceHom η w)‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [cliffordCoeffVector, Real.norm_eq_abs, sq_abs]
  rw [← cliffordScalarCoord_cliffordConj_mul_self, sliceHom_apply, Algebra.algebraMap_eq_smul_one]
  set u := sliceUnit η
  have hu : u * u = -1 := sliceUnit_mul_self η
  have hconj : cliffordConj (w.re • (1 : EuclideanCliffordAlgebra n) + w.im • u) =
      w.re • 1 - w.im • u := by
    simp only [map_add, map_smul, cliffordConj_one, u, sliceUnit, cliffordConj_ι, smul_neg,
      sub_eq_add_neg]
  have key : (w.re • (1 : EuclideanCliffordAlgebra n) - w.im • u) * (w.re • 1 + w.im • u) =
      (w.re ^ 2 + w.im ^ 2) • (1 : EuclideanCliffordAlgebra n) := by
    simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hu]
    module
  rw [hconj, key, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one, Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- `|U_s f(x₀ + x)| = |U[f](x₀ + i|x|)|`. -/
theorem norm_sq_cliffordCoeffVector_sliceExtension_segalBargmann (f : ℝ → ℝ) (η₀ : unitSphere n)
    (p : ℝ × EuclideanPoint n) :
    ‖cliffordCoeffVector (sliceExtension (segalBargmann f) p)‖ ^ 2 =
      ‖segalBargmann f ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)‖ ^ 2 := by
  obtain ⟨η, hη⟩ := exists_slicePoint_eq_of_unitSphere η₀ p
  conv_lhs => rw [← hη]
  rw [sliceExtension_slicePoint (D := univ) (fun z _ => segalBargmann_conj f z) η (mem_univ _),
    norm_sq_cliffordCoeffVector_sliceHom]

/-- The Bargmann density of `U_s f` on the hyperplane `x₀ = const`, by polar coordinates:
`∫ |U_s f(x₀ + x)|² e^{−|x|²} |x|^{1−n} dx = (σ/2) ∫ |U[f](x₀ + iy)|² e^{−y²} dy`, `n ≥ 1`. -/
theorem integral_norm_sq_sliceExtension_segalBargmann_line (hn : n ≠ 0) (f : ℝ → ℝ) (x₀ : ℝ) :
    ∫ x : EuclideanPoint n,
        ‖cliffordCoeffVector (sliceExtension (segalBargmann f) (x₀, x))‖ ^ 2 *
          Real.exp (-(euclideanNorm x ^ 2)) / euclideanNorm x ^ (n - 1) =
      (sphereMeasure n).real univ / 2 *
        ∫ y : ℝ, ‖segalBargmann f ((x₀ : ℂ) + y * I)‖ ^ 2 * Real.exp (-(y ^ 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have η₀ : unitSphere (k + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  set g : ℝ → ℝ := fun r => ‖segalBargmann f ((x₀ : ℂ) + r * I)‖ ^ 2 * Real.exp (-(r ^ 2))
  have hfun : (fun x : EuclideanPoint (k + 1) =>
      ‖cliffordCoeffVector (sliceExtension (segalBargmann f) (x₀, x))‖ ^ 2 *
        Real.exp (-(euclideanNorm x ^ 2)) / euclideanNorm x ^ (k + 1 - 1)) =
      fun x => (fun r => g r / r ^ (k + 1 - 1)) (euclideanNorm x) := by
    funext x
    rw [norm_sq_cliffordCoeffVector_sliceExtension_segalBargmann f η₀ (x₀, x)]
  rw [hfun, integral_radial (n := k + 1) (Nat.succ_pos k) (fun r => g r / r ^ (k + 1 - 1)),
    smul_eq_mul]
  have hIoi : ∫ r in Set.Ioi (0 : ℝ), r ^ (k + 1 - 1) • (g r / r ^ (k + 1 - 1)) =
      ∫ r in Set.Ioi (0 : ℝ), g r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : (0 : ℝ) < r := hr
    simp only [smul_eq_mul]
    field_simp [pow_ne_zero _ hr'.ne']
  have heven : ∫ y : ℝ, g y = 2 * ∫ r in Set.Ioi (0 : ℝ), g r := by
    rw [← integral_comp_abs]
    congr 1
    funext y
    simp only [g]
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg hy]
      congr 2
      have : (x₀ : ℂ) + ((-y : ℝ) : ℂ) * I = conj ((x₀ : ℂ) + (y : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [this, segalBargmann_conj, Complex.norm_conj]
      ring
  rw [hIoi]
  simp only [g] at heven ⊢
  rw [heven]
  ring

/-- **Theorem 6.3 (ii), `U_s` is an isometry** [DDG23, Theorem 6.3, p. 18, cited from its [24]],
`n ≥ 1`, real `f ∈ L²(ℝ)`: for the measure `dvₙ = e^{−|x|²} |x|^{1−n} dx₀ dx`,
`∫∫ |U_s f(x₀ + x)|² dvₙ = (σ(S^{n−1})/2) Real.sqrt Real.pi ∫ f²`, `U_s f = S_C[U[f]]` and `|·|` the Euclidean norm of
the coefficients; equivalently `∫ f² = 2/(Real.sqrt Real.pi σ) ∫ |U_s f|² dvₙ`. -/
theorem integral_integral_norm_sq_sliceExtension_segalBargmann (hn : n ≠ 0) (hf : MemLp f 2 volume) :
    ∫ x₀ : ℝ, ∫ x : EuclideanPoint n,
        ‖cliffordCoeffVector (sliceExtension (segalBargmann f) (x₀, x))‖ ^ 2 *
          Real.exp (-(euclideanNorm x ^ 2)) / euclideanNorm x ^ (n - 1) =
      (sphereMeasure n).real univ / 2 * (Real.sqrt Real.pi * ∫ t, f t ^ 2) := by
  simp_rw [integral_norm_sq_sliceExtension_segalBargmann_line hn f]
  rw [integral_const_mul, integral_integral_norm_sq_segalBargmann hf]

/-- **Theorem 6.3 (i), `U_s f ∈ L²(dvₙ)`** [DDG23, Theorem 6.3, p. 18]: for real `f ∈ L²(ℝ)` and
`n ≥ 1` the density `|U_s f(x₀ + x)|² e^{−|x|²} |x|^{1−n}` is integrable on `ℝ × ℝⁿ`, by polar
coordinates on each hyperplane and the integrability of the Bargmann density on `ℝ²`. -/
theorem integrable_norm_sq_sliceExtension_segalBargmann (hn : n ≠ 0) (hf : MemLp f 2 volume) :
    Integrable (fun p : ℝ × EuclideanPoint n =>
        ‖cliffordCoeffVector (sliceExtension (segalBargmann f) p)‖ ^ 2 *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1))
      (volume.prod volume) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have η₀ : unitSphere (k + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  set G : ℝ → ℝ → ℝ := fun x₀ r =>
    ‖segalBargmann f ((x₀ : ℂ) + r * I)‖ ^ 2 * Real.exp (-(r ^ 2))
  have hfun : (fun p : ℝ × EuclideanPoint (k + 1) =>
      ‖cliffordCoeffVector (sliceExtension (segalBargmann f) p)‖ ^ 2 *
        Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (k + 1 - 1)) =
      fun p => G p.1 (euclideanNorm p.2) / euclideanNorm p.2 ^ (k + 1 - 1) := by
    funext p
    rw [norm_sq_cliffordCoeffVector_sliceExtension_segalBargmann f η₀ p]
  have hGc : Continuous fun q : ℝ × ℝ => G q.1 q.2 :=
    (((differentiable_segalBargmann hf).continuous.comp (by fun_prop)).norm.pow 2).mul
      (by fun_prop)
  have hnc : Continuous fun x : EuclideanPoint (k + 1) => euclideanNorm x := continuous_euclideanNorm
  have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanPoint (k + 1) =>
      G p.1 (euclideanNorm p.2) / euclideanNorm p.2 ^ (k + 1 - 1)) (volume.prod volume) :=
    ((hGc.comp (continuous_fst.prodMk (hnc.comp continuous_snd))).measurable.div
      ((hnc.comp continuous_snd).measurable.pow_const _)).aestronglyMeasurable
  rw [hfun]
  refine (integrable_prod_iff hmeas).2 ⟨Filter.Eventually.of_forall fun x₀ => ?_, ?_⟩
  · refine (integrable_radial_iff (n := k + 1) (Nat.succ_pos k)
      (g := fun r => G x₀ r / r ^ (k + 1 - 1))).2 ?_
    refine ((integrable_norm_sq_segalBargmann_line hf x₀).integrableOn (s := Set.Ioi 0)).congr_fun
      (fun r hr => ?_) measurableSet_Ioi
    have hr' : (0 : ℝ) < r := hr
    simp only [G, smul_eq_mul]
    field_simp [pow_ne_zero _ hr'.ne']
  · have hnn : ∀ x₀ x, ‖G x₀ (euclideanNorm x) / euclideanNorm (n := k + 1) x ^ (k + 1 - 1)‖ =
        G x₀ (euclideanNorm x) / euclideanNorm x ^ (k + 1 - 1) := fun x₀ x =>
      Real.norm_of_nonneg (div_nonneg (by simp only [G]; positivity)
        (pow_nonneg (euclideanNorm_nonneg _) _))
    simp only [hnn]
    have hline := fun x₀ => integral_norm_sq_sliceExtension_segalBargmann_line (Nat.succ_ne_zero k) f x₀
    simp only [norm_sq_cliffordCoeffVector_sliceExtension_segalBargmann f η₀] at hline
    simp only [G, hline]
    have hI := (integrable_norm_sq_segalBargmann hf).integral_prod_left
    exact hI.const_mul _

/-- **`Ř` is injective on `H_s`** [DDG23, Theorem 6.5, p. 19]: `Ř ∘ U_s f = Ř ∘ U_s g` on the axis gives
`f = g` a.e., for real `f, g ∈ L²(ℝ)`, `n ≥ 1`: on the axis `Ř[U_s f] = σ e^{Δ/2} f`, and `e^{Δ/2}` is
injective on `L²` by Bargmann's isometry. So `Ř` defines an isomorphism of `H_s` onto `H_a`. -/
theorem ae_eq_of_sliceRadon_sliceExtension_segalBargmann_eq (hn : n ≠ 0) {g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : ∀ x₀ : ℝ, sliceRadon (sliceExtension (n := n) (segalBargmann f)) (x₀, 0) =
      sliceRadon (sliceExtension (segalBargmann g)) (x₀, 0)) : f =ᵐ[volume] g := by
  have hσ : (sphereMeasure n).real Set.univ ≠ 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (sphereMeasure_real_univ_pos (Nat.succ_pos k)).ne'
  have haxis : ∀ (F : ℝ → ℝ), MemLp F 2 volume → ∀ x₀ : ℝ,
      euclideanCliffordCoordinateEquiv n (sliceRadon (sliceExtension (segalBargmann F)) (x₀, 0)) ∅ =
        (sphereMeasure n).real Set.univ * heatSemigroup F x₀ := by
    intro F hF x₀
    have h1 : euclideanCliffordCoordinateEquiv n 1 ∅ = 1 := cliffordScalarCoord_one n
    rw [sliceRadon_sliceExtension_segalBargmann hn hF, generalizedCKAnalytic_axis]
    simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one]
  have hheat : ∀ x₀, heatSemigroup (f - g) x₀ = 0 := by
    intro x₀
    have h1 := congrArg (fun c => euclideanCliffordCoordinateEquiv n c ∅) (h x₀)
    rw [haxis f hf, haxis g hg] at h1
    rw [heatSemigroup_sub hf hg, sub_eq_zero]
    exact mul_left_cancel₀ hσ h1
  have h0 := ae_eq_zero_of_heatSemigroup_eq_zero (hf.sub hg) hheat
  filter_upwards [h0] with t ht
  simpa [sub_eq_zero] using ht

/-- **Theorem 6.7, the second formula in the source's form** [DDG23, Theorem 6.7, p. 20], odd
`n = 2m + 1`: for `f ∈ C^{2m}` with `f, …, f⁽²ᵐ⁾ ∈ L²`, near every axis point
`τₙ ∘ S ∘ e^{Δ/2} f = (γ_m/σ) Ř ∘ U_s f⁽²ᵐ⁾`, `Ř` unnormalized, in coordinates. -/
theorem eqOn_smoothCKLaplacian_iterate_segalBargmann_sliceRadon (m : ℕ)
    (hf : ContDiff ℝ (2 * m) f) (hL : ∀ j ≤ 2 * m, MemLp (iteratedDeriv j f) 2 volume) (t₀ : ℝ) :
    ∃ ε > 0, ∀ p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε),
      euclideanCliffordCoordinateEquiv (2 * m + 1)
          ((smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann f))) p) =
        (fueterSceConst m / (sphereMeasure (2 * m + 1)).real Set.univ) •
          euclideanCliffordCoordinateEquiv (2 * m + 1)
            (sliceRadon (sliceExtension (segalBargmann (iteratedDeriv (2 * m) f))) p) := by
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKLaplacian_iterate_segalBargmann_of_contDiff m hf hL t₀
  have hσ : (sphereMeasure (2 * m + 1)).real Set.univ ≠ 0 :=
    (sphereMeasure_real_univ_pos (Nat.succ_pos _)).ne'
  refine ⟨ε, hε, fun p hp => ?_⟩
  rw [h hp, sliceRadon_sliceExtension_segalBargmann (by omega) (hL (2 * m) le_rfl), smul_smul,
    div_mul_cancel₀ _ hσ, ← map_smul, ← generalizedCKAnalytic_const_smul]
  refine congrArg (fun F => euclideanCliffordCoordinateEquiv (2 * m + 1) (generalizedCKAnalytic F p))
    (funext fun t => ?_)
  rw [smul_smul]

/-- **Theorem 6.7, the second formula, on `W^{2m,2}`** [DDG23, p. 20], odd `n = 2m + 1`, as the
source states it: for `F₀, …, F_{2m} ∈ L²` with `F_{j+1}` a weak derivative of `F_j`, near every axis
point `τₙ ∘ S ∘ e^{Δ/2} F₀ = γ_m GCK[e^{Δ/2} F_{2m}]`. -/
theorem eqOn_smoothCKLaplacian_iterate_segalBargmann_of_isWeakDeriv (m : ℕ) {F : ℕ → ℝ → ℝ}
    (hw : ∀ j < 2 * m, IsWeakDeriv (F j) (F (j + 1))) (hL : ∀ j ≤ 2 * m, MemLp (F j) 2 volume)
    (t₀ : ℝ) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann (F 0))))
      (generalizedCKAnalytic fun t =>
        (fueterSceConst m * heatSemigroup (F (2 * m)) t) •
          euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  have h := eqOn_smoothCKLaplacian_iterate_segalBargmann m (hL 0 (by omega)) t₀
  rwa [iteratedDeriv_heatSemigroup_of_isWeakDeriv hw hL le_rfl] at h

/-- **Theorem 6.7, the second formula with `Ř ∘ U_s`, on `W^{2m,2}`** [DDG23, p. 20]:
`τₙ ∘ S ∘ e^{Δ/2} F₀ = (γ_m/σ) Ř ∘ U_s F_{2m}` near every axis point, `n = 2m + 1`. -/
theorem eqOn_smoothCKLaplacian_iterate_segalBargmann_sliceRadon_of_isWeakDeriv (m : ℕ)
    {F : ℕ → ℝ → ℝ} (hw : ∀ j < 2 * m, IsWeakDeriv (F j) (F (j + 1)))
    (hL : ∀ j ≤ 2 * m, MemLp (F j) 2 volume) (t₀ : ℝ) :
    ∃ ε > 0, ∀ p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε),
      euclideanCliffordCoordinateEquiv (2 * m + 1)
          ((smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann (F 0)))) p) =
        (fueterSceConst m / (sphereMeasure (2 * m + 1)).real Set.univ) •
          euclideanCliffordCoordinateEquiv (2 * m + 1)
            (sliceRadon (sliceExtension (segalBargmann (F (2 * m)))) p) := by
  obtain ⟨ε, hε, h⟩ := eqOn_smoothCKLaplacian_iterate_segalBargmann_of_isWeakDeriv m hw hL t₀
  have hσ : (sphereMeasure (2 * m + 1)).real Set.univ ≠ 0 :=
    (sphereMeasure_real_univ_pos (Nat.succ_pos _)).ne'
  refine ⟨ε, hε, fun p hp => ?_⟩
  rw [h hp, sliceRadon_sliceExtension_segalBargmann (by omega) (hL (2 * m) le_rfl), smul_smul,
    div_mul_cancel₀ _ hσ, ← map_smul, ← generalizedCKAnalytic_const_smul]
  refine congrArg (fun F => euclideanCliffordCoordinateEquiv (2 * m + 1) (generalizedCKAnalytic F p))
    (funext fun t => ?_)
  rw [smul_smul]

/-- **Theorem 6.7, `γₙ Uₐ ∘ ∂^{n−1}`, in every dimension** [DDG23, Theorem 6.7, p. 20], `n ≥ 1`: for
`F₀, …, F_{n−1} ∈ L²` with `F_{j+1}` a weak derivative of `F_j`, near every axis point `t₀ ≠ 0` the
series `τₙ[U[F₀]]` converges to `λₙ/(n−1)! GCK[e^{Δ/2} F_{n−1}]`. -/
theorem hasSum_fueterSceQianPow_segalBargmann_of_isWeakDeriv (hn : n ≠ 0) {F : ℕ → ℝ → ℝ}
    (hw : ∀ j < n - 1, IsWeakDeriv (F j) (F (j + 1))) (hL : ∀ j ≤ n - 1, MemLp (F j) 2 volume)
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (segalBargmannCoeff (F 0) ℓ • fueterSceQianPow n ℓ p))
        (euclideanCliffordCoordinateEquiv n ((qianLambda n / (n - 1).factorial) •
          generalizedCKAnalytic
            (fun s => heatSemigroup (F (n - 1)) s • euclideanCliffordCoordinateEquiv n 1) p)) := by
  obtain ⟨ε, hε, h⟩ := hasSum_fueterSceQianPow_segalBargmann hn (hL 0 (Nat.zero_le _)) ht₀
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hit : ∀ j ≤ n - 1, deriv^[j] (fun s => heatSemigroup (F 0) s • euclideanCliffordCoordinateEquiv n 1) =
      fun s => heatSemigroup (F j) s • euclideanCliffordCoordinateEquiv n 1 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      funext s
      exact ((hasDerivAt_heatSemigroup_of_isWeakDeriv (hL j (by omega)) (hL (j + 1) hj)
        (hw j (by omega)) s).smul_const _).deriv
  have h' := h p hp
  rwa [hit (n - 1) le_rfl] at h'

/-- **Theorem 6.7, the second formula with `Ř ∘ U_s`, in every dimension** [DDG23, Theorem 6.7, p. 20],
`n ≥ 1`: for `F₀, …, F_{n−1} ∈ L²` with `F_{j+1}` a weak derivative of `F_j`, near every axis point
the series `τₙ[U[F₀]]` converges to `λₙ/((n − 1)! σ) Ř[U_s F_{n−1}]`: `τₙ ∘ S ∘ e^{Δ/2} = γₙ Ř ∘ U_s ∘ ∂^{n−1}`
on `W^{n−1,2}`, through (5.3). -/
theorem exists_hasSum_fueterSceQianPow_segalBargmann_sliceRadon (hn : n ≠ 0) {F : ℕ → ℝ → ℝ}
    (hw : ∀ j < n - 1, IsWeakDeriv (F j) (F (j + 1))) (hL : ∀ j ≤ n - 1, MemLp (F j) 2 volume)
    (t₀ : ℝ) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff (segalBargmann (F 0)) c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        ((qianLambda n / (n - 1).factorial / (sphereMeasure n).real Set.univ) •
          euclideanCliffordCoordinateEquiv n
            (sliceRadon (sliceExtension (segalBargmann (F (n - 1)))) p)) := by
  have h := exists_hasSum_fueterSceQianPow_sliceRadon hn isOpen_univ (fun z _ => mem_univ _)
    (differentiable_segalBargmann (hL 0 (Nat.zero_le _))).differentiableOn
    (fun z _ => segalBargmann_conj (F 0) z) (mem_univ (t₀ : ℂ))
  rwa [iteratedDeriv_segalBargmann_of_isWeakDeriv hw hL le_rfl] at h

/-! ## `U_s` on `L²` -/

/-- `v ↦ ι(v)` in coefficients, a linear map on a finite-dimensional space. -/
def cliffordCoeffVectorIota (n : ℕ) : EuclideanPoint n →ₗ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) where
  toFun v := cliffordCoeffVector (CliffordAlgebra.ι (euclideanQuadraticForm n) v)
  map_add' v w := by rw [map_add, cliffordCoeffVector_add]
  map_smul' c v := by rw [map_smul, cliffordCoeffVector_smul, RingHom.id_apply]

theorem cliffordCoeffVector_sliceExtension (F : ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    cliffordCoeffVector (sliceExtension F p) =
      (F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re • cliffordCoeffVector 1 +
        ((F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im * (euclideanNorm p.2)⁻¹) • cliffordCoeffVectorIota n p.2 := by
  rw [sliceExtension, cliffordCoeffVector_add, Algebra.algebraMap_eq_smul_one,
    cliffordCoeffVector_smul, cliffordCoeffVector_smul]
  rfl

theorem sliceExtension_add (F G : ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    sliceExtension (F + G) p = sliceExtension F p + sliceExtension G p := by
  simp only [sliceExtension, Pi.add_apply, Complex.add_re, Complex.add_im, map_add, add_mul,
    add_smul]
  abel

theorem sliceExtension_real_smul (c : ℝ) (F : ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    sliceExtension (fun z => (c : ℂ) * F z) p = c • sliceExtension F p := by
  simp only [sliceExtension, Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_add,
    Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc]

/-- `(x₀, x) ↦ e^{−|x|²/2} |x|^{(1−n)/2} U_s f(x₀ + x)`, in coefficients. -/
def sliceBargmannFunction (n : ℕ) (f : ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    EuclideanSpace ℝ (Finset (Fin n)) :=
  (Real.exp (-(euclideanNorm p.2 ^ 2) / 2) * (Real.sqrt (euclideanNorm p.2 ^ (n - 1)))⁻¹) •
    cliffordCoeffVector (sliceExtension (segalBargmann f) p)

theorem norm_sq_sliceBargmannFunction (f : ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    ‖sliceBargmannFunction n f p‖ ^ 2 =
      ‖cliffordCoeffVector (sliceExtension (segalBargmann f) p)‖ ^ 2 *
        Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) := by
  have h0 : 0 ≤ euclideanNorm p.2 ^ (n - 1) := pow_nonneg (euclideanNorm_nonneg _) _
  rw [sliceBargmannFunction, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt h0, ← Real.exp_nat_mul]
  have : ((2 : ℕ) : ℝ) * (-(euclideanNorm p.2 ^ 2) / 2) = -(euclideanNorm p.2 ^ 2) := by
    push_cast; ring
  rw [this]
  ring

theorem measurable_sliceBargmannFunction (hf : MemLp f 2 volume) :
    Measurable (sliceBargmannFunction n f) := by
  have hnc : Continuous fun x : EuclideanPoint n => euclideanNorm x := continuous_euclideanNorm
  have hz : Continuous fun p : ℝ × EuclideanPoint n => (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I := by
    fun_prop
  have hU : Continuous fun p : ℝ × EuclideanPoint n =>
      segalBargmann f ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) :=
    (differentiable_segalBargmann hf).continuous.comp hz
  have hι : Continuous fun p : ℝ × EuclideanPoint n => cliffordCoeffVectorIota n p.2 :=
    (LinearMap.continuous_of_finiteDimensional (cliffordCoeffVectorIota n)).comp continuous_snd
  have hv : Measurable fun p : ℝ × EuclideanPoint n =>
      cliffordCoeffVector (sliceExtension (segalBargmann f) p) := by
    simp only [cliffordCoeffVector_sliceExtension]
    refine ((Complex.continuous_re.comp hU).measurable.smul_const _).add ?_
    exact (((Complex.continuous_im.comp hU).measurable.mul
      (hnc.comp continuous_snd).measurable.inv).smul hι.measurable)
  have hs : Measurable fun p : ℝ × EuclideanPoint n =>
      Real.exp (-(euclideanNorm p.2 ^ 2) / 2) * (Real.sqrt (euclideanNorm p.2 ^ (n - 1)))⁻¹ := by
    have hc : Continuous fun p : ℝ × EuclideanPoint n => euclideanNorm p.2 := hnc.comp continuous_snd
    exact ((by fun_prop : Continuous fun p : ℝ × EuclideanPoint n =>
      Real.exp (-(euclideanNorm p.2 ^ 2) / 2)).measurable).mul
      ((hc.pow (n - 1)).sqrt.measurable.inv)
  exact hs.smul hv

theorem memLp_sliceBargmannFunction (hn : n ≠ 0) (hf : MemLp f 2 volume) :
    MemLp (sliceBargmannFunction n f) 2 (volume : Measure (ℝ × EuclideanPoint n)) := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_sliceBargmannFunction hf).aestronglyMeasurable]
  simp only [norm_sq_sliceBargmannFunction]
  rw [Measure.volume_eq_prod]
  exact integrable_norm_sq_sliceExtension_segalBargmann hn hf

theorem integral_norm_sq_sliceBargmannFunction (hn : n ≠ 0) (hf : MemLp f 2 volume) :
    ∫ p : ℝ × EuclideanPoint n, ‖sliceBargmannFunction n f p‖ ^ 2 =
      (sphereMeasure n).real univ / 2 * (Real.sqrt Real.pi * ∫ t, f t ^ 2) := by
  simp only [norm_sq_sliceBargmannFunction]
  rw [Measure.volume_eq_prod, integral_prod _ (integrable_norm_sq_sliceExtension_segalBargmann hn hf)]
  exact integral_integral_norm_sq_sliceExtension_segalBargmann hn hf

/-- **`U_s` on `L²`** [DDG23, Theorem 6.3]: `f ↦ e^{−|x|²/2} |x|^{(1−n)/2} U_s f`, in coefficients. -/
def sliceSegalBargmannLp (n : ℕ) [NeZero n] :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume : Measure (ℝ × EuclideanPoint n)) where
  toFun F := (memLp_sliceBargmannFunction (NeZero.ne n) (Lp.memLp F)).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun p => ?_)
    simp only [sliceBargmannFunction, Pi.add_apply]
    have h : segalBargmann (⇑(F + G)) = segalBargmann F + segalBargmann G := by
      funext z
      rw [segalBargmann_congr_ae (Lp.coeFn_add F G), Pi.add_apply,
        segalBargmann_add (Lp.memLp F) (Lp.memLp G)]
    rw [h, sliceExtension_add, cliffordCoeffVector_add, smul_add]
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun p => ?_)
    simp only [sliceBargmannFunction, Pi.smul_apply]
    have h : segalBargmann (⇑(c • F)) = fun z => (c : ℂ) * segalBargmann F z := by
      funext z
      rw [segalBargmann_congr_ae (Lp.coeFn_smul c F), segalBargmann_smul]
    rw [h, sliceExtension_real_smul, cliffordCoeffVector_smul, smul_comm]

/-- **Theorem 6.3, `U_s` an isometry on `L²`**: `‖U_s f‖² = (σ/2) √π ‖f‖²`. -/
theorem norm_sq_sliceSegalBargmannLp [NeZero n] (F : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖sliceSegalBargmannLp n F‖ ^ 2 =
      (sphereMeasure n).real univ / 2 * Real.sqrt Real.pi * ‖F‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral (𝕜 := ℝ), L2_norm_sq_eq_integral (𝕜 := ℝ)]
  have hae : (fun p => ‖(sliceSegalBargmannLp n F : ℝ × EuclideanPoint n → _) p‖ ^ 2) =ᵐ[volume]
      fun p => ‖sliceBargmannFunction n F p‖ ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp (memLp_sliceBargmannFunction (NeZero.ne n) (Lp.memLp F))]
      with p hp
    exact congrArg (‖·‖ ^ 2) hp
  rw [integral_congr_ae hae, integral_norm_sq_sliceBargmannFunction (NeZero.ne n) (Lp.memLp F)]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem sliceSegalBargmannLp_const_pos [NeZero n] :
    0 < (sphereMeasure n).real univ / 2 * Real.sqrt Real.pi :=
  mul_pos (div_pos (sphereMeasure_real_univ_pos (Nat.pos_of_ne_zero (NeZero.ne n))) two_pos)
    (Real.sqrt_pos.2 Real.pi_pos)

/-- `U_s` is injective on `L²`. -/
theorem sliceSegalBargmannLp_injective [NeZero n] :
    Function.Injective (sliceSegalBargmannLp n) := by
  refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
  have h := norm_sq_sliceSegalBargmannLp (n := n) F
  rw [hF, norm_zero, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (h.resolve_left sliceSegalBargmannLp_const_pos.ne'))

/-- **`H_s = U_s(L²)` is closed** in `L²(ℝ × ℝⁿ)` [DDG23, Theorem 6.3]. -/
theorem isClosed_range_sliceSegalBargmannLp [NeZero n] :
    IsClosed (Set.range (sliceSegalBargmannLp n)) :=
  isClosed_range_of_norm_sq_map_eq _ sliceSegalBargmannLp_const_pos norm_sq_sliceSegalBargmannLp

/-- **Theorem 6.3 (ii) for inner products**: `⟨U_s f, U_s g⟩ = (σ/2) √π ⟨f, g⟩` on `L²`. -/
theorem inner_sliceSegalBargmannLp [NeZero n] (F G : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (sliceSegalBargmannLp n F) (sliceSegalBargmannLp n G) =
      (sphereMeasure n).real univ / 2 * Real.sqrt Real.pi * inner ℝ F G :=
  inner_map_map_of_norm_sq_map_eq _ norm_sq_sliceSegalBargmannLp F G

/-- **Theorem 6.3 (ii)** [DDG23, Theorem 6.3, p. 18], in the source's form, for real `f, g ∈ L²(ℝ)`
and `n ≥ 1`: `∫∫ ⟨U_s f, U_s g⟩ e^{−|x|²} |x|^{1−n} dx₀ dx = (σ/2) √π ∫ f g`, `⟨·, ·⟩` the
Euclidean inner product of the coefficients. -/
theorem integral_inner_sliceExtension_segalBargmann (hn : n ≠ 0) {g : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ∫ p : ℝ × EuclideanPoint n,
        inner ℝ (cliffordCoeffVector (sliceExtension (segalBargmann f) p))
            (cliffordCoeffVector (sliceExtension (segalBargmann g) p)) *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) =
      (sphereMeasure n).real univ / 2 * Real.sqrt Real.pi * ∫ t, f t * g t := by
  have : NeZero n := ⟨hn⟩
  have h := inner_sliceSegalBargmannLp (n := n) (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def, L2.inner_def] at h
  have hl : ∫ p : ℝ × EuclideanPoint n, inner ℝ ((sliceSegalBargmannLp n (hf.toLp f) :
        ℝ × EuclideanPoint n → _) p) ((sliceSegalBargmannLp n (hg.toLp g) : ℝ × EuclideanPoint n → _) p) =
      ∫ p : ℝ × EuclideanPoint n,
        inner ℝ (cliffordCoeffVector (sliceExtension (segalBargmann f) p))
            (cliffordCoeffVector (sliceExtension (segalBargmann g) p)) *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_sliceBargmannFunction hn (Lp.memLp (hf.toLp f))),
      MemLp.coeFn_toLp (memLp_sliceBargmannFunction hn (Lp.memLp (hg.toLp g)))] with p h1 h2
    have e1 : segalBargmann (hf.toLp f : ℝ → ℝ) = segalBargmann f :=
      funext (segalBargmann_congr_ae hf.coeFn_toLp)
    have e2 : segalBargmann (hg.toLp g : ℝ → ℝ) = segalBargmann g :=
      funext (segalBargmann_congr_ae hg.coeFn_toLp)
    change inner ℝ ((memLp_sliceBargmannFunction hn (Lp.memLp (hf.toLp f))).toLp _ p)
      ((memLp_sliceBargmannFunction hn (Lp.memLp (hg.toLp g))).toLp _ p) = _
    rw [h1, h2, sliceBargmannFunction, sliceBargmannFunction, e1, e2, real_inner_smul_left,
      real_inner_smul_right]
    have h0 : 0 ≤ euclideanNorm p.2 ^ (n - 1) := pow_nonneg (euclideanNorm_nonneg _) _
    have hsq : Real.exp (-(euclideanNorm p.2 ^ 2) / 2) * Real.exp (-(euclideanNorm p.2 ^ 2) / 2) =
        Real.exp (-(euclideanNorm p.2 ^ 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hs : (Real.sqrt (euclideanNorm p.2 ^ (n - 1)))⁻¹ * (Real.sqrt (euclideanNorm p.2 ^ (n - 1)))⁻¹ =
        (euclideanNorm p.2 ^ (n - 1))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h0]
    calc _ = (Real.exp (-(euclideanNorm p.2 ^ 2) / 2) * Real.exp (-(euclideanNorm p.2 ^ 2) / 2)) *
          ((Real.sqrt (euclideanNorm p.2 ^ (n - 1)))⁻¹ * (Real.sqrt (euclideanNorm p.2 ^ (n - 1)))⁻¹) *
          inner ℝ (cliffordCoeffVector (sliceExtension (segalBargmann f) p))
            (cliffordCoeffVector (sliceExtension (segalBargmann g) p)) := by ring
      _ = _ := by rw [hsq, hs, div_eq_mul_inv]; ring
  have hr : ∫ t, inner ℝ ((hf.toLp f : ℝ → ℝ) t) ((hg.toLp g : ℝ → ℝ) t) = ∫ t, f t * g t := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  rw [← hl, h, hr]

/-! ## The space `H_s` -/

/-- `|S_C[F](x₀ + x)| = |F(x₀ + i|x|)|` for intrinsic entire `F`. -/
theorem norm_sq_cliffordCoeffVector_sliceExtension_of_intrinsic {F : ℂ → ℂ}
    (hc : ∀ z, F (conj z) = conj (F z)) (η₀ : unitSphere n) (p : ℝ × EuclideanPoint n) :
    ‖cliffordCoeffVector (sliceExtension F p)‖ ^ 2 =
      ‖F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)‖ ^ 2 := by
  obtain ⟨η, hη⟩ := exists_slicePoint_eq_of_unitSphere η₀ p
  conv_lhs => rw [← hη]
  rw [sliceExtension_slicePoint (D := univ) (fun z _ => hc z) η (mem_univ _),
    norm_sq_cliffordCoeffVector_sliceHom]

/-- **`S_C[F] ∈ L²(dvₙ)` exactly when `F` is in the Bargmann space**, for `F` continuous and intrinsic,
`n ≥ 1`: by Tonelli's criterion and polar coordinates on each hyperplane `x₀ = const`. -/
theorem integrable_sliceExtension_density_iff (hn : n ≠ 0) {F : ℂ → ℂ} (hFc : Continuous F)
    (hc : ∀ z, F (conj z) = conj (F z)) :
    Integrable (fun p : ℝ × EuclideanPoint n => ‖cliffordCoeffVector (sliceExtension F p)‖ ^ 2 *
        Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)) (volume.prod volume) ↔
      Integrable (fun p : ℝ × ℝ => ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * Real.exp (-(p.2 ^ 2)))
        (volume.prod volume) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have η₀ : unitSphere (k + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  set G : ℝ → ℝ → ℝ := fun x₀ r => ‖F ((x₀ : ℂ) + r * I)‖ ^ 2 * Real.exp (-(r ^ 2))
  have hG0 : ∀ x₀ r, 0 ≤ G x₀ r := fun x₀ r => by simp only [G]; positivity
  have heven : ∀ x₀ r, G x₀ (-r) = G x₀ r := fun x₀ r => by
    simp only [G, neg_sq]
    have : (x₀ : ℂ) + ((-r : ℝ) : ℂ) * I = conj ((x₀ : ℂ) + (r : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [this, hc, Complex.norm_conj]
  have hfun : (fun p : ℝ × EuclideanPoint (k + 1) => ‖cliffordCoeffVector (sliceExtension F p)‖ ^ 2 *
      Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (k + 1 - 1)) =
      fun p => G p.1 (euclideanNorm p.2) / euclideanNorm p.2 ^ (k + 1 - 1) := by
    funext p
    rw [norm_sq_cliffordCoeffVector_sliceExtension_of_intrinsic hc η₀ p]
  have hGc : Continuous fun q : ℝ × ℝ => G q.1 q.2 :=
    ((hFc.comp (by fun_prop)).norm.pow 2).mul (by fun_prop)
  have hnc : Continuous fun x : EuclideanPoint (k + 1) => euclideanNorm x := continuous_euclideanNorm
  have hmL : AEStronglyMeasurable (fun p : ℝ × EuclideanPoint (k + 1) =>
      G p.1 (euclideanNorm p.2) / euclideanNorm p.2 ^ (k + 1 - 1)) (volume.prod volume) :=
    ((hGc.comp (continuous_fst.prodMk (hnc.comp continuous_snd))).measurable.div
      ((hnc.comp continuous_snd).measurable.pow_const _)).aestronglyMeasurable
  rw [hfun, integrable_prod_iff hmL, integrable_prod_iff hGc.aestronglyMeasurable]
  have hσ : 0 < (sphereMeasure (k + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos k)
  -- each hyperplane
  have hA : ∀ x₀, Integrable (fun x : EuclideanPoint (k + 1) =>
      G x₀ (euclideanNorm x) / euclideanNorm x ^ (k + 1 - 1)) ↔ Integrable (G x₀) := fun x₀ => by
    rw [integrable_radial_iff (n := k + 1) (Nat.succ_pos k) (g := fun r => G x₀ r / r ^ (k + 1 - 1))]
    have hcongr : IntegrableOn (fun r : ℝ => r ^ (k + 1 - 1) • (G x₀ r / r ^ (k + 1 - 1))) (Ioi 0) ↔
        IntegrableOn (G x₀) (Ioi 0) := by
      refine integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr' : (0 : ℝ) < r := hr
      simp only [smul_eq_mul]
      field_simp [pow_ne_zero _ hr'.ne']
    rw [hcongr]
    exact ⟨integrable_of_even (heven x₀), fun h => h.integrableOn⟩
  have hI : (fun x₀ => ∫ x : EuclideanPoint (k + 1),
      ‖G x₀ (euclideanNorm x) / euclideanNorm x ^ (k + 1 - 1)‖) =
      fun x₀ => (sphereMeasure (k + 1)).real univ / 2 * ∫ y, ‖G x₀ y‖ := by
    funext x₀
    have hnn : ∀ x : EuclideanPoint (k + 1), ‖G x₀ (euclideanNorm x) / euclideanNorm x ^ (k + 1 - 1)‖ =
        (fun r => G x₀ r / r ^ (k + 1 - 1)) (euclideanNorm x) := fun x =>
      Real.norm_of_nonneg (div_nonneg (hG0 _ _) (pow_nonneg (euclideanNorm_nonneg _) _))
    simp_rw [hnn]
    rw [integral_radial (n := k + 1) (Nat.succ_pos k) (fun r => G x₀ r / r ^ (k + 1 - 1)),
      smul_eq_mul]
    have hIoi : ∫ r in Ioi (0 : ℝ), r ^ (k + 1 - 1) • (G x₀ r / r ^ (k + 1 - 1)) =
        ∫ r in Ioi (0 : ℝ), G x₀ r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr' : (0 : ℝ) < r := hr
      simp only [smul_eq_mul]
      field_simp [pow_ne_zero _ hr'.ne']
    have hev : ∫ y, ‖G x₀ y‖ = 2 * ∫ r in Ioi (0 : ℝ), G x₀ r := by
      rw [← integral_comp_abs]
      congr 1; funext y
      rw [Real.norm_of_nonneg (hG0 _ _)]
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_neg hy, heven]
    rw [hIoi, hev]
    ring
  rw [hI]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.mono fun x₀ hx => (hA x₀).1 hx, ?_⟩
    have := h2.const_mul (2 / (sphereMeasure (k + 1)).real univ)
    refine this.congr (Eventually.of_forall fun x₀ => ?_)
    simp only
    field_simp
  · rintro ⟨h1, h2⟩
    exact ⟨h1.mono fun x₀ hx => (hA x₀).2 hx, h2.const_mul _⟩


/-- **`H_s` is the space of slice functions of intrinsic entire functions in `L²(dvₙ)`**
[DDG23, Theorem 6.3, p. 18], `n ≥ 1`: `S_C[F] = U_s f` for a real `f ∈ L²(ℝ)`, `F = U[f]`, exactly when
`F` is entire and intrinsic and `|S_C[F]|² e^{−|x|²} |x|^{1−n}` is integrable on `ℝ × ℝⁿ`. -/
theorem exists_real_sliceExtension_segalBargmann_iff (hn : n ≠ 0) (F : ℂ → ℂ) :
    (∃ f : ℝ → ℝ, MemLp f 2 volume ∧ F = segalBargmann f) ↔ Differentiable ℂ F ∧
      (∀ z, F (conj z) = conj (F z)) ∧
      Integrable (fun p : ℝ × EuclideanPoint n => ‖cliffordCoeffVector (sliceExtension F p)‖ ^ 2 *
        Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)) (volume.prod volume) := by
  rw [exists_real_segalBargmann_eq_iff]
  constructor
  · rintro ⟨hF, hc, hi⟩
    refine ⟨hF, hc, (integrable_sliceExtension_density_iff hn hF.continuous hc).2 ?_⟩
    rwa [← Measure.volume_eq_prod]
  · rintro ⟨hF, hc, hi⟩
    refine ⟨hF, hc, ?_⟩
    rw [Measure.volume_eq_prod]
    exact (integrable_sliceExtension_density_iff hn hF.continuous hc).1 hi

/-- The weight `e^{−|x|²/2} |x|^{(1−n)/2}`. -/
def sliceBargmannWeight (n : ℕ) (x : EuclideanPoint n) : ℝ :=
  Real.exp (-(euclideanNorm x ^ 2) / 2) * (Real.sqrt (euclideanNorm x ^ (n - 1)))⁻¹

theorem norm_sq_sliceBargmannWeight_smul (x : EuclideanPoint n) (v : EuclideanSpace ℝ (Finset (Fin n))) :
    ‖sliceBargmannWeight n x • v‖ ^ 2 =
      ‖v‖ ^ 2 * Real.exp (-(euclideanNorm x ^ 2)) / euclideanNorm x ^ (n - 1) := by
  have h0 : 0 ≤ euclideanNorm x ^ (n - 1) := pow_nonneg (euclideanNorm_nonneg _) _
  rw [sliceBargmannWeight, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt h0, ← Real.exp_nat_mul]
  have : ((2 : ℕ) : ℝ) * (-(euclideanNorm x ^ 2) / 2) = -(euclideanNorm x ^ 2) := by push_cast; ring
  rw [this]
  ring

/-- **The space `H_s`** inside `L²(ℝ × ℝⁿ)`: the classes of `e^{−|x|²/2} |x|^{(1−n)/2} S_C[F]`, in
coefficients, `F` entire and intrinsic. -/
def sliceBargmannSpace (n : ℕ) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume : Measure (ℝ × EuclideanPoint n))) where
  carrier := {G | ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z, F (conj z) = conj (F z)) ∧
    (G : ℝ × EuclideanPoint n → _) =ᵐ[volume]
      fun p => sliceBargmannWeight n p.2 • cliffordCoeffVector (sliceExtension F p)}
  add_mem' := by
    rintro G H ⟨F, hF, hc, hG⟩ ⟨F', hF', hc', hH⟩
    refine ⟨F + F', hF.add hF', fun z => by simp [hc, hc'], ?_⟩
    filter_upwards [Lp.coeFn_add G H, hG, hH] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, sliceExtension_add, cliffordCoeffVector_add, smul_add]
  zero_mem' := ⟨0, differentiable_const 0, fun z => by simp, by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Finset (Fin n))) 2
      (volume : Measure (ℝ × EuclideanPoint n))] with p h
    rw [h]
    simp [sliceExtension, cliffordCoeffVector]⟩
  smul_mem' := by
    rintro c G ⟨F, hF, hcF, hG⟩
    refine ⟨fun z => (c : ℂ) * F z, (differentiable_const _).mul hF, fun z => by
      simp [hcF], ?_⟩
    filter_upwards [Lp.coeFn_smul c G, hG] with p h1 h2
    rw [h1, Pi.smul_apply, h2, sliceExtension_real_smul, cliffordCoeffVector_smul, smul_comm]

theorem sliceBargmannFunction_eq (n : ℕ) (f : ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    sliceBargmannFunction n f p =
      sliceBargmannWeight n p.2 • cliffordCoeffVector (sliceExtension (segalBargmann f) p) :=
  rfl

/-- **`H_s` is the range of `U_s`** [DDG23, Theorem 6.3, p. 18]. -/
theorem range_sliceSegalBargmannLp [NeZero n] :
    LinearMap.range (sliceSegalBargmannLp n) = sliceBargmannSpace n := by
  have hn : n ≠ 0 := NeZero.ne n
  ext G
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨segalBargmann f, differentiable_segalBargmann (Lp.memLp f), segalBargmann_conj f, ?_⟩
    exact MemLp.coeFn_toLp (memLp_sliceBargmannFunction hn (Lp.memLp f))
  · rintro ⟨F, hF, hc, hG⟩
    have hmem : MemLp (fun p : ℝ × EuclideanPoint n =>
        sliceBargmannWeight n p.2 • cliffordCoeffVector (sliceExtension F p)) 2 volume :=
      MemLp.ae_eq hG (Lp.memLp G)
    have hi : Integrable (fun p : ℝ × EuclideanPoint n => ‖cliffordCoeffVector (sliceExtension F p)‖ ^ 2 *
        Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)) (volume.prod volume) := by
      have h2 := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
      rw [← Measure.volume_eq_prod]
      exact h2.congr (Eventually.of_forall fun p => norm_sq_sliceBargmannWeight_smul _ _)
    obtain ⟨f, hf, rfl⟩ := (exists_real_sliceExtension_segalBargmann_iff hn F).2 ⟨hF, hc, hi⟩
    refine ⟨hf.toLp f, Lp.ext ?_⟩
    refine (MemLp.coeFn_toLp (memLp_sliceBargmannFunction hn (Lp.memLp (hf.toLp f)))).trans ?_
    refine Filter.EventuallyEq.trans ?_ hG.symm
    refine Eventually.of_forall fun p => ?_
    rw [sliceBargmannFunction_eq]
    congr 3
    exact funext (segalBargmann_congr_ae hf.coeFn_toLp)

/-- **Theorem 6.3 (ii), `U_s` a unitary isomorphism onto `H_s`** [DDG23, Theorem 6.3, p. 18], normalized:
`((σ/2) √π)^{−1/2} U_s : L²(ℝ) ≃ₗᵢ H_s`, `n ≥ 1`. -/
def sliceSegalBargmannLIE (n : ℕ) [NeZero n] :
    Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] sliceBargmannSpace n :=
  let k : ℝ := (sphereMeasure n).real univ / 2 * Real.sqrt Real.pi
  have hk : 0 < k := sliceSegalBargmannLp_const_pos
  let c : ℝ := (Real.sqrt k)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hk).ne'
  let L : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume : Measure (ℝ × EuclideanPoint n)) :=
    { toLinearMap := c • sliceSegalBargmannLp n,
      norm_map' := fun x => by
        have h : ‖sliceSegalBargmannLp n x‖ ^ 2 = k * ‖x‖ ^ 2 := norm_sq_sliceSegalBargmannLp (n := n) x
        have hx : ‖sliceSegalBargmannLp n x‖ = Real.sqrt k * ‖x‖ := by
          rw [← Real.sq_sqrt hk.le, ← mul_pow] at h
          exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
        rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), hx, ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_pos.2 hk).ne', one_mul] }
  L.equivRange.trans (LinearIsometryEquiv.ofEq _ _ (by
    change LinearMap.range (c • sliceSegalBargmannLp n) = sliceBargmannSpace n
    rw [LinearMap.range_smul _ _ hc, range_sliceSegalBargmannLp]))

/-! ## `H_a` and the dual Radon transform on `H_s` -/

/-- The integrand of `Ř[U_s f](p)` is integrable on the sphere, being continuous. -/
theorem integrable_sliceExtension_segalBargmann_sphere (hf : MemLp f 2 volume)
    (p : ℝ × EuclideanPoint n) :
    Integrable (fun η : unitSphere n => euclideanCliffordCoordinateEquiv n
      (sliceExtension (segalBargmann f) (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η)))
      (sphereMeasure n) := by
  have hs := contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic (n := n) isOpen_univ
    (differentiable_segalBargmann hf).differentiableOn 0
  simp only [Function.iterate_zero, id] at hs
  have hmap : Continuous fun η : unitSphere n =>
      ((p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η) : ℝ × EuclideanPoint n) :=
    continuous_const.prodMk ((continuous_const.dotProduct continuous_spherePoint).smul
      continuous_spherePoint)
  have h1 := hs.continuousOn.comp_continuous hmap (fun η => by
    rw [← axialSliceDomain_eq_axialDomain (fun z _ => mem_univ _), axialSliceDomain_univ]
    trivial)
  have hc : Continuous fun η : unitSphere n => euclideanCliffordCoordinateEquiv n
      (sliceExtension (segalBargmann f) (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η)) := by
    refine h1.congr fun η => ?_
    simp only [Function.comp_apply, ckCoordinates]
    rw [sliceExtension_eq_smoothAxial (fun z _ => segalBargmann_conj f z)
      (by rw [axialSliceDomain_univ]; trivial)]
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **`Ř ∘ U_s` on `L²`** [DDG23, Theorem 6.5, p. 19]: `f ↦ Ř[U_s f]`, a linear map from `L²(ℝ)`
to the functions on `ℝ^{n+1}`; it is `σ U_a`, `Ř` unnormalized. -/
def sliceRadonSegalBargmannLp (n : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) where
  toFun F := sliceRadon (sliceExtension (segalBargmann F))
  map_add' F G := by
    funext p
    have h : segalBargmann (⇑(F + G)) = segalBargmann F + segalBargmann G := by
      funext z
      rw [segalBargmann_congr_ae (Lp.coeFn_add F G), Pi.add_apply,
        segalBargmann_add (Lp.memLp F) (Lp.memLp G)]
    simp only [Pi.add_apply, sliceRadon, h, sliceExtension_add, map_add]
    rw [integral_add (integrable_sliceExtension_segalBargmann_sphere (Lp.memLp F) p)
      (integrable_sliceExtension_segalBargmann_sphere (Lp.memLp G) p), map_add]
  map_smul' c F := by
    funext p
    have h : segalBargmann (⇑(c • F)) = fun z => (c : ℂ) * segalBargmann F z := by
      funext z
      rw [segalBargmann_congr_ae (Lp.coeFn_smul c F), segalBargmann_smul]
    simp only [RingHom.id_apply, Pi.smul_apply, sliceRadon, h, sliceExtension_real_smul, map_smul]
    rw [integral_smul, map_smul]

/-- `Ř ∘ U_s` is injective on `L²` [DDG23, Theorem 6.5, p. 19]. -/
theorem sliceRadonSegalBargmannLp_injective [NeZero n] :
    Function.Injective (sliceRadonSegalBargmannLp n) := by
  intro F G h
  refine Lp.ext ?_
  exact ae_eq_of_sliceRadon_sliceExtension_segalBargmann_eq (NeZero.ne n) (Lp.memLp F)
    (Lp.memLp G) fun x₀ => congrFun h (x₀, 0)

/-- **The space `H_a`** [DDG23, Theorem 6.5, p. 19]: the image of `L²(ℝ)` under `Ř ∘ U_s`, axial
monogenic functions on `ℝ^{n+1}`. -/
def axialBargmannSpace (n : ℕ) : Submodule ℝ (ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  LinearMap.range (sliceRadonSegalBargmannLp n)

/-- **`H_a` consists of monogenic functions** [DDG23, Theorem 6.5, p. 19], `H_a ⊂ AM(ℝ^{n+1})`:
each `Ř[U_s f]` is monogenic on all of `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_of_mem_axialBargmannSpace [NeZero n]
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : F ∈ axialBargmannSpace n) :
    SmoothCKMonogenicOnNhd F univ := by
  obtain ⟨G, rfl⟩ := hF
  exact smoothCKMonogenicOnNhd_sliceRadon_segalBargmann (NeZero.ne n) (Lp.memLp G)

/-- `U_s` as a linear isomorphism of `L²(ℝ)` onto `H_s`. -/
def sliceSegalBargmannEquiv (n : ℕ) [NeZero n] :
    Lp ℝ 2 (volume : Measure ℝ) ≃ₗ[ℝ] sliceBargmannSpace n :=
  (LinearEquiv.ofInjective _ sliceSegalBargmannLp_injective).trans
    (LinearEquiv.ofEq _ _ range_sliceSegalBargmannLp)

/-- `Ř ∘ U_s` as a linear isomorphism of `L²(ℝ)` onto `H_a`. -/
def sliceRadonSegalBargmannEquiv (n : ℕ) [NeZero n] :
    Lp ℝ 2 (volume : Measure ℝ) ≃ₗ[ℝ] axialBargmannSpace n :=
  LinearEquiv.ofInjective _ sliceRadonSegalBargmannLp_injective

/-- **`Ř` restricted to `H_s` is an isomorphism onto `H_a`** [DDG23, Theorem 6.5, p. 19]. -/
def sliceRadonBargmannEquiv (n : ℕ) [NeZero n] : sliceBargmannSpace n ≃ₗ[ℝ] axialBargmannSpace n :=
  (sliceSegalBargmannEquiv n).symm.trans (sliceRadonSegalBargmannEquiv n)

/-- The isomorphism `H_s ≅ H_a` is `Ř`: it sends `U_s f` to `Ř[U_s f]`. -/
theorem sliceRadonBargmannEquiv_apply [NeZero n] (F : Lp ℝ 2 (volume : Measure ℝ)) :
    ((sliceRadonBargmannEquiv n (sliceSegalBargmannEquiv n F) : axialBargmannSpace n) :
      ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) =
        sliceRadon (sliceExtension (segalBargmann F)) := by
  rw [sliceRadonBargmannEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- **The inner product of `H_a`** induced by `Ř` [DDG23, Theorem 6.5, p. 19]:
`⟨F, G⟩_{H_a} = ⟨Ř⁻¹F, Ř⁻¹G⟩_{H_s}`. -/
def axialBargmannInner (n : ℕ) [NeZero n] (F G : axialBargmannSpace n) : ℝ :=
  inner ℝ ((sliceRadonBargmannEquiv n).symm F : Lp (EuclideanSpace ℝ (Finset (Fin n))) 2
    (volume : Measure (ℝ × EuclideanPoint n))) ((sliceRadonBargmannEquiv n).symm G)

/-- **Theorem 6.5, the unitarity of `U_a`** [DDG23, Theorem 6.5, p. 19], `n ≥ 1`: `Ř ∘ U_s` maps
`L²(ℝ)` onto `H_a` bijectively, with `⟨Ř U_s f, Ř U_s g⟩_{H_a} = (σ/2) √π ⟨f, g⟩` for the inner
product induced by `Ř`, the constant of Theorem 6.3. -/
theorem axialBargmannInner_sliceRadonSegalBargmannEquiv [NeZero n]
    (F G : Lp ℝ 2 (volume : Measure ℝ)) :
    axialBargmannInner n (sliceRadonSegalBargmannEquiv n F) (sliceRadonSegalBargmannEquiv n G) =
      (sphereMeasure n).real univ / 2 * Real.sqrt Real.pi * inner ℝ F G := by
  have h : ∀ H : Lp ℝ 2 (volume : Measure ℝ), (sliceRadonBargmannEquiv n).symm
      (sliceRadonSegalBargmannEquiv n H) = sliceSegalBargmannEquiv n H := fun H => by
    simp [sliceRadonBargmannEquiv]
  rw [axialBargmannInner, h, h]
  exact inner_sliceSegalBargmannLp F G

/-! ## Complex functions -/

/-- **`U_s` on complex functions** [DDG23, Theorem 6.3, p. 18], `L²(ℝ) ⊗ ℂ`: in the complex coefficients
of `ℂ ⊗ ℝ_n`, `U_s f = U_s[Re f] + i U_s[Im f]`. -/
def complexSliceSegalBargmann (f : ℝ → ℂ) (p : ℝ × EuclideanPoint n) :
    EuclideanSpace ℂ (Finset (Fin n)) :=
  WithLp.toLp 2 fun A =>
    ((cliffordCoeffVector (sliceExtension (segalBargmann fun t => (f t).re) p) A : ℝ) : ℂ) +
      I * ((cliffordCoeffVector (sliceExtension (segalBargmann fun t => (f t).im) p) A : ℝ) : ℂ)

theorem norm_sq_complexSliceSegalBargmann (f : ℝ → ℂ) (p : ℝ × EuclideanPoint n) :
    ‖complexSliceSegalBargmann f p‖ ^ 2 =
      ‖cliffordCoeffVector (sliceExtension (segalBargmann fun t => (f t).re) p)‖ ^ 2 +
        ‖cliffordCoeffVector (sliceExtension (segalBargmann fun t => (f t).im) p)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [complexSliceSegalBargmann, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Theorem 6.3 for complex `f`** [DDG23, Theorem 6.3, p. 18], `n ≥ 1`: for `f ∈ L²(ℝ, ℂ)` the density
`|U_s f|² e^{−|x|²} |x|^{1−n}` is integrable on `ℝ × ℝⁿ` with integral `(σ/2) √π ∫ |f|²`. -/
theorem integrable_and_integral_norm_sq_complexSliceSegalBargmann (hn : n ≠ 0) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    Integrable (fun p : ℝ × EuclideanPoint n => ‖complexSliceSegalBargmann f p‖ ^ 2 *
        Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)) (volume.prod volume) ∧
      ∫ p : ℝ × EuclideanPoint n, ‖complexSliceSegalBargmann f p‖ ^ 2 *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) ∂(volume.prod volume) =
        (sphereMeasure n).real univ / 2 * (Real.sqrt Real.pi * ∫ t, ‖f t‖ ^ 2) := by
  have hre : MemLp (fun t => (f t).re) 2 volume := hf.re
  have him : MemLp (fun t => (f t).im) 2 volume := hf.im
  have h1 := integrable_norm_sq_sliceExtension_segalBargmann hn hre
  have h2 := integrable_norm_sq_sliceExtension_segalBargmann hn him
  have hsplit : (fun p : ℝ × EuclideanPoint n => ‖complexSliceSegalBargmann f p‖ ^ 2 *
      Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)) =
      fun p => ‖cliffordCoeffVector (sliceExtension (segalBargmann fun t => (f t).re) p)‖ ^ 2 *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) +
        ‖cliffordCoeffVector (sliceExtension (segalBargmann fun t => (f t).im) p)‖ ^ 2 *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) := by
    funext p; rw [norm_sq_complexSliceSegalBargmann]; ring
  rw [hsplit]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_prod _ h1, integral_prod _ h2,
    integral_integral_norm_sq_sliceExtension_segalBargmann hn hre,
    integral_integral_norm_sq_sliceExtension_segalBargmann hn him, ← mul_add, ← mul_add,
    ← integral_add hre.integrable_sq him.integrable_sq]
  congr 3; funext t
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ## Clifford-valued functions -/

theorem norm_sq_cliffordCoeffVector (a : EuclideanCliffordAlgebra n) :
    ‖cliffordCoeffVector a‖ ^ 2 = cliffordScalarCoord n (cliffordConj a * a) := by
  rw [EuclideanSpace.norm_sq_eq, cliffordScalarCoord_cliffordConj_mul_self]
  simp only [cliffordCoeffVector, Real.norm_eq_abs, sq_abs]

theorem inner_cliffordCoeffVector (a b : EuclideanCliffordAlgebra n) :
    inner ℝ (cliffordCoeffVector a) (cliffordCoeffVector b) = cliffordScalarCoord n (cliffordConj a * b) := by
  rw [cliffordScalarCoord_cliffordConj_mul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [cliffordCoeffVector, dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun S _ => mul_comm _ _

/-- `|a + bx|² = a² + b²|x|²` in the coefficient norm. -/
theorem norm_sq_cliffordCoeffVector_add_smul_ι (a b : ℝ) (x : EuclideanPoint n) :
    ‖cliffordCoeffVector (algebraMap ℝ _ a + b • CliffordAlgebra.ι (euclideanQuadraticForm n) x)‖ ^ 2 =
      a ^ 2 + b ^ 2 * euclideanSqNorm x := by
  rw [norm_sq_cliffordCoeffVector]
  have hc : cliffordConj (algebraMap ℝ _ a + b • CliffordAlgebra.ι (euclideanQuadraticForm n) x) =
      algebraMap ℝ _ a - b • CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
    rw [map_add, map_smul, cliffordConj_ι, Algebra.algebraMap_eq_smul_one, map_smul, cliffordConj_one,
      smul_neg, sub_eq_add_neg]
  have key : (algebraMap ℝ (EuclideanCliffordAlgebra n) a - b • CliffordAlgebra.ι (euclideanQuadraticForm n) x) *
      (algebraMap ℝ _ a + b • CliffordAlgebra.ι (euclideanQuadraticForm n) x) =
      (a ^ 2 + b ^ 2 * euclideanSqNorm x) • (1 : EuclideanCliffordAlgebra n) := by
    simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one,
      ι_mul_ι_self]
    module
  rw [hc, key, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one]

/-- **The coefficient norm of `∑_A (a_A + b_A x) e_A`**: with `P = ∑ a_A e_A`, `Q = ∑ b_A e_A`, the
element is `P + xQ` and `‖P + xQ‖² = ∑ a_A² + |x|² ∑ b_A² + 2 [P̄ x Q]₀`. -/
theorem norm_sq_cliffordCoeffVector_sum_mul_basis (a b : Finset (Fin n) → ℝ) (x : EuclideanPoint n) :
    ‖cliffordCoeffVector (∑ A, (algebraMap ℝ _ (a A) + b A • CliffordAlgebra.ι (euclideanQuadraticForm n) x) *
        euclideanCliffordBasis n A)‖ ^ 2 =
      ∑ A, (a A ^ 2 + b A ^ 2 * euclideanSqNorm x) +
        2 * cliffordScalarCoord n (cliffordConj (∑ A, a A • euclideanCliffordBasis n A) *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * ∑ A, b A • euclideanCliffordBasis n A)) := by
  set P := ∑ A, a A • euclideanCliffordBasis n A
  set Q := ∑ A, b A • euclideanCliffordBasis n A
  set v := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  have hY : (∑ A, (algebraMap ℝ _ (a A) + b A • v) * euclideanCliffordBasis n A) = P + v * Q := by
    simp only [P, Q, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm]
  have hP : cliffordScalarCoord n (cliffordConj P * P) = ∑ A, a A ^ 2 := by
    rw [cliffordScalarCoord_cliffordConj_mul_self]
    simp [P, map_sum, Finsupp.single_apply]
  have hQ : cliffordScalarCoord n (cliffordConj Q * Q) = ∑ A, b A ^ 2 := by
    rw [cliffordScalarCoord_cliffordConj_mul_self]
    simp [Q, map_sum, Finsupp.single_apply]
  have hvv : cliffordConj v * v = euclideanSqNorm x • (1 : EuclideanCliffordAlgebra n) := by
    rw [cliffordConj_ι, neg_mul, ι_mul_ι_self, neg_smul, neg_neg]
  have hvQ : cliffordScalarCoord n (cliffordConj (v * Q) * (v * Q)) =
      euclideanSqNorm x * ∑ A, b A ^ 2 := by
    rw [cliffordConj_mul, show cliffordConj Q * cliffordConj v * (v * Q) =
      cliffordConj Q * (cliffordConj v * v) * Q by noncomm_ring, hvv, mul_smul_comm, mul_one,
      smul_mul_assoc, map_smul, hQ, smul_eq_mul]
  rw [hY, norm_sq_cliffordCoeffVector, map_add, add_mul, mul_add, mul_add, map_add, map_add, map_add,
    hP, hvQ, cliffordScalarCoord_cliffordConj_mul_comm (v * Q) P, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem euclideanNorm_neg (x : EuclideanPoint n) : euclideanNorm (-x) = euclideanNorm x := by
  simp [euclideanNorm, euclideanNormSq]

/-- **`U_s` on Clifford-valued functions** [DDG23, (6.4), p. 18], `f = ∑_A F_A e_A`:
`U_s f = ∑_A S_C[U[F_A]] e_A`. -/
def cliffordSliceSegalBargmann (F : Finset (Fin n) → ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  ∑ A, sliceExtension (segalBargmann (F A)) p * euclideanCliffordBasis n A

/-- The cross term `[P̄ x Q]₀` of `U_s f = P + xQ`. -/
def cliffordSliceSegalBargmannCross (F : Finset (Fin n) → ℝ → ℝ) (p : ℝ × EuclideanPoint n) : ℝ :=
  cliffordScalarCoord n (cliffordConj (∑ A, (segalBargmann (F A)
      ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re • euclideanCliffordBasis n A) *
    (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * ∑ A, ((segalBargmann (F A)
      ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im * (euclideanNorm p.2)⁻¹) • euclideanCliffordBasis n A))

theorem norm_sq_cliffordSliceSegalBargmann (F : Finset (Fin n) → ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    ‖cliffordCoeffVector (cliffordSliceSegalBargmann F p)‖ ^ 2 =
      ∑ A, ‖cliffordCoeffVector (sliceExtension (segalBargmann (F A)) p)‖ ^ 2 +
        2 * cliffordSliceSegalBargmannCross F p := by
  rw [cliffordSliceSegalBargmann]
  simp only [sliceExtension]
  rw [norm_sq_cliffordCoeffVector_sum_mul_basis]
  simp only [norm_sq_cliffordCoeffVector_add_smul_ι]
  rfl

/-- The cross term is odd in `x`. -/
theorem cliffordSliceSegalBargmannCross_neg (F : Finset (Fin n) → ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    cliffordSliceSegalBargmannCross F (p.1, -p.2) = -cliffordSliceSegalBargmannCross F p := by
  simp only [cliffordSliceSegalBargmannCross, euclideanNorm_neg, map_neg, neg_mul, mul_neg]

theorem norm_sq_cliffordCoeffVector_sum_smul_basis (c : Finset (Fin n) → ℝ) :
    ‖cliffordCoeffVector (∑ A, c A • euclideanCliffordBasis n A)‖ ^ 2 = ∑ A, c A ^ 2 := by
  rw [norm_sq_cliffordCoeffVector, cliffordScalarCoord_cliffordConj_mul_self]
  simp [map_sum, Finsupp.single_apply]

theorem norm_sq_cliffordCoeffVector_ι_mul (x : EuclideanPoint n) (Q : EuclideanCliffordAlgebra n) :
    ‖cliffordCoeffVector (CliffordAlgebra.ι (euclideanQuadraticForm n) x * Q)‖ ^ 2 =
      euclideanSqNorm x * ‖cliffordCoeffVector Q‖ ^ 2 := by
  set v := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  have hvv : cliffordConj v * v = euclideanSqNorm x • (1 : EuclideanCliffordAlgebra n) := by
    rw [cliffordConj_ι, neg_mul, ι_mul_ι_self, neg_smul, neg_neg]
  rw [norm_sq_cliffordCoeffVector, norm_sq_cliffordCoeffVector, cliffordConj_mul,
    show cliffordConj Q * cliffordConj v * (v * Q) = cliffordConj Q * (cliffordConj v * v) * Q by
      noncomm_ring, hvv, mul_smul_comm, mul_one, smul_mul_assoc, map_smul, smul_eq_mul]

/-- The coefficient vector as a linear map. -/
def cliffordCoeffVectorₗ (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) where
  toFun := cliffordCoeffVector
  map_add' := cliffordCoeffVector_add
  map_smul' := cliffordCoeffVector_smul

theorem abs_cliffordSliceSegalBargmannCross_le (F : Finset (Fin n) → ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    |cliffordSliceSegalBargmannCross F p| ≤
      (∑ A, ‖cliffordCoeffVector (sliceExtension (segalBargmann (F A)) p)‖ ^ 2) / 2 := by
  set a : Finset (Fin n) → ℝ := fun A =>
    (segalBargmann (F A) ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re
  set b : Finset (Fin n) → ℝ := fun A =>
    (segalBargmann (F A) ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im * (euclideanNorm p.2)⁻¹
  set u := cliffordCoeffVector (∑ A, a A • euclideanCliffordBasis n A)
  set v := cliffordCoeffVector (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 *
    ∑ A, b A • euclideanCliffordBasis n A)
  have hc : cliffordSliceSegalBargmannCross F p = inner ℝ u v := by
    rw [inner_cliffordCoeffVector]; rfl
  have hu : ‖u‖ ^ 2 = ∑ A, a A ^ 2 := norm_sq_cliffordCoeffVector_sum_smul_basis a
  have hv : ‖v‖ ^ 2 = euclideanSqNorm p.2 * ∑ A, b A ^ 2 := by
    simp only [v]; rw [norm_sq_cliffordCoeffVector_ι_mul, norm_sq_cliffordCoeffVector_sum_smul_basis]
  have hs : ∑ A, ‖cliffordCoeffVector (sliceExtension (segalBargmann (F A)) p)‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hu, hv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [sliceExtension]
    rw [norm_sq_cliffordCoeffVector_add_smul_ι]
    ring
  rw [hc, hs]
  refine (abs_real_inner_le_norm u v).trans ?_
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

theorem measurable_cliffordSliceSegalBargmannCross {F : Finset (Fin n) → ℝ → ℝ}
    (hF : ∀ A, MemLp (F A) 2 volume) : Measurable (cliffordSliceSegalBargmannCross F) := by
  have hnc : Continuous fun x : EuclideanPoint n => euclideanNorm x := continuous_euclideanNorm
  have hz : Continuous fun p : ℝ × EuclideanPoint n => (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I := by
    fun_prop
  have hU : ∀ A, Continuous fun p : ℝ × EuclideanPoint n =>
      segalBargmann (F A) ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) := fun A =>
    (differentiable_segalBargmann (hF A)).continuous.comp hz
  have hu : Measurable fun p : ℝ × EuclideanPoint n => cliffordCoeffVector (∑ A, (segalBargmann (F A)
      ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re • euclideanCliffordBasis n A) := by
    have : (fun p : ℝ × EuclideanPoint n => cliffordCoeffVector (∑ A, (segalBargmann (F A)
        ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re • euclideanCliffordBasis n A)) =
        fun p => ∑ A, (segalBargmann (F A) ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re •
          cliffordCoeffVector (euclideanCliffordBasis n A) := by
      funext p
      exact (map_sum (cliffordCoeffVectorₗ n) _ _).trans
        (Finset.sum_congr rfl fun A _ => map_smul (cliffordCoeffVectorₗ n) _ _)
    rw [this]
    exact Finset.measurable_sum _ fun A _ =>
      (Complex.continuous_re.comp (hU A)).measurable.smul_const _
  have hv : Measurable fun p : ℝ × EuclideanPoint n =>
      cliffordCoeffVector (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * ∑ A, ((segalBargmann (F A)
        ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im * (euclideanNorm p.2)⁻¹) • euclideanCliffordBasis n A) := by
    set L : Finset (Fin n) → EuclideanPoint n →ₗ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) := fun A =>
      cliffordCoeffVectorₗ n ∘ₗ LinearMap.mulRight ℝ (euclideanCliffordBasis n A) ∘ₗ
        CliffordAlgebra.ι (euclideanQuadraticForm n)
    have : (fun p : ℝ × EuclideanPoint n =>
        cliffordCoeffVector (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * ∑ A, ((segalBargmann (F A)
          ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im * (euclideanNorm p.2)⁻¹) • euclideanCliffordBasis n A)) =
        fun p => ∑ A, ((segalBargmann (F A) ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im *
          (euclideanNorm p.2)⁻¹) • L A p.2 := by
      funext p
      rw [Finset.mul_sum]
      refine (map_sum (cliffordCoeffVectorₗ n) _ _).trans (Finset.sum_congr rfl fun A _ => ?_)
      rw [mul_smul_comm, map_smul]
      rfl
    rw [this]
    refine Finset.measurable_sum _ fun A _ => ?_
    exact ((Complex.continuous_im.comp (hU A)).measurable.mul
      (hnc.comp continuous_snd).measurable.inv).smul
      ((LinearMap.continuous_of_finiteDimensional (L A)).comp continuous_snd).measurable
  have h := Measurable.inner (𝕜 := ℝ) hu hv
  have he : cliffordSliceSegalBargmannCross F = fun p => inner ℝ
      (cliffordCoeffVector (∑ A, (segalBargmann (F A)
        ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re • euclideanCliffordBasis n A))
      (cliffordCoeffVector (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * ∑ A, ((segalBargmann (F A)
        ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im * (euclideanNorm p.2)⁻¹) • euclideanCliffordBasis n A)) := by
    funext p
    exact (inner_cliffordCoeffVector _ _).symm
  rw [he]
  exact h

/-- **Theorem 6.3 for Clifford-valued `f`** [DDG23, Theorem 6.3, p. 18], `f = ∑_A F_A e_A` with
`F_A ∈ L²(ℝ)` real, `n ≥ 1`: the density `|U_s f|² e^{−|x|²} |x|^{1−n}` is integrable on `ℝ × ℝⁿ` with
integral `(σ/2) √π ∫ |f|²`, `|f|² = ∑_A F_A²`; the cross terms of `U_s f = P + xQ` are odd in `x`. -/
theorem integrable_and_integral_norm_sq_cliffordSliceSegalBargmann (hn : n ≠ 0)
    {F : Finset (Fin n) → ℝ → ℝ} (hF : ∀ A, MemLp (F A) 2 volume) :
    Integrable (fun p : ℝ × EuclideanPoint n =>
        ‖cliffordCoeffVector (cliffordSliceSegalBargmann F p)‖ ^ 2 *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)) (volume.prod volume) ∧
      ∫ p : ℝ × EuclideanPoint n, ‖cliffordCoeffVector (cliffordSliceSegalBargmann F p)‖ ^ 2 *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) ∂(volume.prod volume) =
        (sphereMeasure n).real univ / 2 * (Real.sqrt Real.pi * ∫ t, ∑ A, F A t ^ 2) := by
  set w : ℝ × EuclideanPoint n → ℝ := fun p =>
    Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)
  have hw0 : ∀ p, 0 ≤ w p := fun p =>
    div_nonneg (Real.exp_pos _).le (pow_nonneg (euclideanNorm_nonneg _) _)
  set G : Finset (Fin n) → ℝ × EuclideanPoint n → ℝ := fun A p =>
    ‖cliffordCoeffVector (sliceExtension (segalBargmann (F A)) p)‖ ^ 2 *
      Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)
  have hG : ∀ A, Integrable (G A) (volume.prod volume) := fun A =>
    integrable_norm_sq_sliceExtension_segalBargmann hn (hF A)
  have hGs : Integrable (fun p => ∑ A, G A p) (volume.prod volume) := integrable_finsetSum _ fun A _ => hG A
  set X : ℝ × EuclideanPoint n → ℝ := fun p => cliffordSliceSegalBargmannCross F p * w p
  have hwm : Measurable w := by
    have hnc : Continuous fun x : EuclideanPoint n => euclideanNorm x := continuous_euclideanNorm
    exact ((by fun_prop : Continuous fun p : ℝ × EuclideanPoint n =>
      Real.exp (-(euclideanNorm p.2 ^ 2))).measurable).div
      ((hnc.comp continuous_snd).measurable.pow_const _)
  have hX : Integrable X (volume.prod volume) := by
    refine (hGs.div_const 2).mono' ((measurable_cliffordSliceSegalBargmannCross hF).mul hwm).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    simp only [X, G, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 p)]
    calc |cliffordSliceSegalBargmannCross F p| * w p
        ≤ (∑ A, ‖cliffordCoeffVector (sliceExtension (segalBargmann (F A)) p)‖ ^ 2) / 2 * w p :=
          mul_le_mul_of_nonneg_right (abs_cliffordSliceSegalBargmannCross_le F p) (hw0 p)
      _ = _ := by
          simp only [w, Finset.sum_div, Finset.sum_mul, mul_div_assoc]
          refine Finset.sum_congr rfl fun A _ => ?_
          ring
  have hsplit : (fun p : ℝ × EuclideanPoint n =>
      ‖cliffordCoeffVector (cliffordSliceSegalBargmann F p)‖ ^ 2 *
        Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)) =
      fun p => ∑ A, G A p + 2 * X p := by
    funext p
    simp only [norm_sq_cliffordSliceSegalBargmann, G, X, w, Finset.sum_div, Finset.sum_mul, add_mul,
      add_div]
    ring
  have hX0 : ∫ p, X p ∂(volume.prod volume) = 0 := by
    have hσ : MeasurePreserving (fun p : ℝ × EuclideanPoint n => (p.1, -p.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    have he : MeasurableEmbedding (fun p : ℝ × EuclideanPoint n => (p.1, -p.2)) :=
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg (EuclideanPoint n))).measurableEmbedding
    have hodd : ∀ p : ℝ × EuclideanPoint n, X (p.1, -p.2) = -X p := fun p => by
      simp only [X, w, cliffordSliceSegalBargmannCross_neg, euclideanNorm_neg, neg_mul]
    have h := hσ.integral_comp he X
    simp only [hodd, integral_neg] at h
    linarith
  rw [hsplit]
  refine ⟨hGs.add (hX.const_mul 2), ?_⟩
  rw [integral_add hGs (hX.const_mul 2), integral_const_mul, hX0, mul_zero, add_zero,
    integral_finsetSum _ fun A _ => hG A]
  have hA : ∀ A, ∫ p, G A p ∂(volume.prod volume) =
      (sphereMeasure n).real univ / 2 * (Real.sqrt Real.pi * ∫ t, F A t ^ 2) := fun A => by
    rw [integral_prod _ (hG A)]
    exact integral_integral_norm_sq_sliceExtension_segalBargmann hn (hF A)
  simp only [hA]
  rw [← Finset.mul_sum, ← Finset.mul_sum, integral_finsetSum _ fun A _ => (hF A).integrable_sq]

/-- **Theorem 6.5 for Clifford-valued `f`** [DDG23, Theorem 6.5, p. 19; Remark 6.4, p. 18]: for
`f = ∑_A F_A e_A`, `F_A ∈ L²(ℝ)` real, `n ≥ 1`, on all of `ℝ^{n+1}`
`Ř[U_s f] = σ(S^{n−1}) ∑_A GCK[e^{Δ/2} F_A] e_A`, `GCK` extended to `ℝ_n`-valued functions
componentwise. -/
theorem sliceRadon_cliffordSliceSegalBargmann (hn : n ≠ 0) {F : Finset (Fin n) → ℝ → ℝ}
    (hF : ∀ A, MemLp (F A) 2 volume) (p : ℝ × EuclideanPoint n) :
    sliceRadon (cliffordSliceSegalBargmann F) p = (sphereMeasure n).real Set.univ •
      ∑ A, generalizedCKAnalytic (fun s : ℝ => heatSemigroup (F A) s • euclideanCliffordCoordinateEquiv n 1) p *
        euclideanCliffordBasis n A := by
  set E : Finset (Fin n) → EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
    fun A => coordMulRightEquiv (basisUnit A)
  have hE : ∀ A v, E A v = euclideanCliffordCoordinateEquiv n ((euclideanCliffordCoordinateEquiv n).symm v * euclideanCliffordBasis n A) := fun A v => by
    simp [E, coordMulRightEquiv_apply, coe_basisUnit]
  have hcont : ∀ A, Continuous fun η : unitSphere n =>
      euclideanCliffordCoordinateEquiv n (sliceExtension (segalBargmann (F A)) (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η)) := by
    intro A
    have hs := contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic (n := n) isOpen_univ
      (differentiable_segalBargmann (hF A)).differentiableOn 0
    simp only [Function.iterate_zero, id] at hs
    have hmap : Continuous fun η : unitSphere n =>
        ((p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η) : ℝ × EuclideanPoint n) :=
      continuous_const.prodMk ((continuous_const.dotProduct continuous_spherePoint).smul
        continuous_spherePoint)
    have h1 := hs.continuousOn.comp_continuous hmap (fun η => by
      rw [← axialSliceDomain_eq_axialDomain (fun z _ => mem_univ _), axialSliceDomain_univ]
      trivial)
    refine h1.congr fun η => ?_
    simp only [Function.comp_apply, ckCoordinates]
    rw [sliceExtension_eq_smoothAxial (fun z _ => segalBargmann_conj (F A) z)
      (by rw [axialSliceDomain_univ]; trivial)]
  have hint : ∀ A, Integrable (fun η : unitSphere n =>
      E A (euclideanCliffordCoordinateEquiv n (sliceExtension (segalBargmann (F A)) (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η))))
      (sphereMeasure n) := fun A =>
    (((E A).continuous.comp (hcont A)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hsplit : euclideanCliffordCoordinateEquiv n (sliceRadon (cliffordSliceSegalBargmann F) p) =
      ∑ A, E A (euclideanCliffordCoordinateEquiv n (sliceRadon (sliceExtension (segalBargmann (F A))) p)) := by
    rw [sliceRadon, LinearEquiv.apply_symm_apply]
    have : (fun η : unitSphere n => euclideanCliffordCoordinateEquiv n (cliffordSliceSegalBargmann F
        (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η))) = fun η => ∑ A, E A (euclideanCliffordCoordinateEquiv n (sliceExtension
          (segalBargmann (F A)) (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η))) := by
      funext η
      rw [cliffordSliceSegalBargmann, map_sum]
      exact Finset.sum_congr rfl fun A _ => by rw [hE, LinearEquiv.symm_apply_apply]
    rw [this, integral_finsetSum _ fun A _ => hint A]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [sliceRadon, LinearEquiv.apply_symm_apply, (E A).integral_comp_comm]
  rw [hsplit, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [sliceRadon_sliceExtension_segalBargmann hn (hF A), map_smul, hE, LinearEquiv.symm_apply_apply]

/-- `Δʲ` of `U_s f` is the sum of `Δʲ` of the components, on all of `ℝ^{n+1}`. -/
theorem eqOn_smoothCKLaplacian_iterate_cliffordSliceSegalBargmann_sum {F : Finset (Fin n) → ℝ → ℝ}
    (hF : ∀ A, MemLp (F A) 2 volume) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] (cliffordSliceSegalBargmann F))
      (fun q => ∑ A, smoothCKLaplacian^[j] (sliceExtension (segalBargmann (F A))) q *
        euclideanCliffordBasis n A) univ := by
  have hU : axialDomain n (holDomain (univ : Set ℂ)) = univ := by
    ext p; simp [axialDomain, holDomain]
  have hs : ∀ A, sliceExtension (n := n) (segalBargmann (F A)) =
      smoothAxial n (holA (segalBargmann (F A))) (holB (segalBargmann (F A))) := fun A =>
    sliceExtension_segalBargmann_eq_smoothAxial (F A)
  induction j with
  | zero => intro q _; rfl
  | succ j ih =>
    intro q hq
    rw [Function.iterate_succ_apply',
      smoothCKLaplacian_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (isOpen_univ.mem_nhds hq)),
      smoothCKLaplacian_sum_mul_const Finset.univ _ isOpen_univ (fun A _ => by
        rw [hs A, ← hU]
        exact contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic isOpen_univ
          (differentiable_segalBargmann (hF A)).differentiableOn j) hq]
    exact Finset.sum_congr rfl fun A _ => by rw [Function.iterate_succ_apply']

/-- **Theorem 6.7 for Clifford-valued `f`** [DDG23, Theorem 6.7, p. 20], odd `n = 2m + 1`: for
`f = ∑_A F_A e_A`, `F_A ∈ L²(ℝ)` real, near every axis point
`τₙ ∘ S ∘ e^{Δ/2} f = γ_m ∑_A GCK[∂^{2m} e^{Δ/2} F_A] e_A`. -/
theorem eqOn_smoothCKLaplacian_iterate_cliffordSliceSegalBargmann (m : ℕ)
    {F : Finset (Fin (2 * m + 1)) → ℝ → ℝ} (hF : ∀ A, MemLp (F A) 2 volume) (t₀ : ℝ) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (cliffordSliceSegalBargmann F))
      (fun q => ∑ A, generalizedCKAnalytic (fun t =>
        (fueterSceConst m * iteratedDeriv (2 * m) (heatSemigroup (F A)) t) •
          euclideanCliffordCoordinateEquiv (2 * m + 1) 1) q * euclideanCliffordBasis (2 * m + 1) A)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  choose ε hε h using fun A => eqOn_smoothCKLaplacian_iterate_segalBargmann m (hF A) t₀
  set δ := Finset.univ.inf' Finset.univ_nonempty ε
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun A _ => hε A
  refine ⟨δ, hδ, fun q hq => ?_⟩
  rw [eqOn_smoothCKLaplacian_iterate_cliffordSliceSegalBargmann_sum hF m (mem_univ q)]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hqA : q ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) (ε A)) :=
    Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ A)) hq
  rw [h A hqA]

end CliffordAnalysis
