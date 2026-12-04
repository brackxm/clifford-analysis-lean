/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentOrder

/-!
# Theorem 5.4.5 for finite sums of Cauchy transforms of order `k`

[DSS92, II.5.4, Theorem 5.4.5, pp. 279–280; Theorem 5.4.4, p. 279; Theorem 5.4.2, p. 276], for a
one-dimensional axis, in the `(x₀, x)` model, read with continuous densities. The source proves
5.4.5 by writing `L_k(f) = ∑_α c_α P_{k,α}` in a basis `(P_{k,α})` of `M⁺(p, k)`, so that
`f = ∑_α C_k^{P_{k,α}}(c_α)`, and by the weak limits computed for each `C_k(c_α)` (Example (3),
Theorem 5.4.4). With continuous densities `F_α` on `[a, b]` in place of the analytic functionals
`c_α`, for `f = ∑_{α ∈ S} C_k^{P_α}(F_α)`, `P_α ∈ M⁺(n, k)`:

* `isGeneralizedLaurentOrder_sum_generalizedCauchyTransform` — `f` is of order `k`, monogenic off
  `[a, b] × {0}` and vanishing at infinity: `f ∈ L_{l,k}` in the sphere-wise reading.
* `generalizedCauchyTransformSumFirstPart`, `generalizedCauchyTransformSumSecondPart`,
  `generalizedCauchyTransform_sum_smul_unit` — on `S_ρ × ℝ`, `f(t, ρξ) = f¹_ρ(t) − ξ f²_ρ(t)` with
  `f^i_ρ = ∑_α C^i_{α,ρ}`, integrable on `(−R, R)`
  (`integrableOn_generalizedCauchyTransformSumFirstPart`,
  `integrableOn_generalizedCauchyTransformSumSecondPart`).
* `generalizedLaurentPairing_finset_sum` — the pairing of Theorem 5.4.2 is additive in the function.
* `tendsto_generalizedLaurentPairing_generalizedCauchyTransformSumFirstPart`,
  `tendsto_generalizedLaurentPairing_generalizedCauchyTransformSumSecondPart` — **the weak limits
  exist**: along every `ρⱼ → 0+` and for every test function `θ`, `ρⱼ^{k+n−1} ⟨θ, f¹_{ρⱼ}⟩ → 0`
  (`n + 2k ≥ 2`) and `ρⱼ^{k+n−1} ⟨θ, f²_{ρⱼ}⟩ → c_{n,k} ∑_α ∫_a^b F_α(s) θ(s) P_α(ξ) ds`.
* `generalizedLaurentCoefficient_sum_generalizedCauchyTransform` — **Theorem 5.4.5, density
  reading**: the three statements together; the limit `f²_0 = c_{n,k} ∑_α F_α ⊗ P_α` is the value of
  `L_k(f)` given by Theorem 5.4.4 and 5.4.2 (`eq_of_eventually_eq_generalizedLaurentPairing`).

## Deviations from the source

As in `GeneralizedTaylor/CauchyTransformParts.lean`: `q = 1`, `K = [a, b]`, continuous real
densities in place of the analytic functionals `c_α ∈ A'(K)`, continuous Clifford-valued test
functions on `(−R, R)`, limits pointwise in `ξ`, and the kernel without `−1/A_m`. The source's step
"every `f ∈ L_{l,k}` is `∑_α C_k(c_α)`" goes through the isomorphism `L_k` of Theorem 5.3.2 and
analytic functionals; here `f` is such a sum by hypothesis.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The pairing of Theorem 5.4.2 is additive in the function**. -/
theorem generalizedLaurentPairing_finset_sum {R : ℝ} (hR : -R ≤ R) {ι : Type*} (S : Finset ι)
    {g : ι → ℝ → EuclideanCliffordCoordinates n} (hg : ∀ α, IntegrableOn (g α) (Ioo (-R) R))
    (hsum : IntegrableOn (fun t => ∑ α ∈ S, g α t) (Ioo (-R) R))
    (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) :
    generalizedLaurentPairing hR hsum θ = ∑ α ∈ S, generalizedLaurentPairing hR (hg α) θ := by
  simp only [generalizedLaurentPairing_apply, map_sum]
  exact integral_finsetSum S fun α _ => integrableOn_generalizedLaurentPairing hR (hg α) θ

section Sum

variable {ι : Type*} (S : Finset ι) (k : ℕ) (P : ι → CliffordPolynomial n) (F : ι → ℝ → ℝ)

/-- The first part of `∑_α C_k^{P_α}(F_α)` on `S_ρ × ℝ`. -/
def generalizedCauchyTransformSumFirstPart (a b : ℝ) (ξ : EuclideanPoint n) (ρ t : ℝ) :
    EuclideanCliffordCoordinates n :=
  ∑ α ∈ S, generalizedCauchyTransformFirstPart k (P α) (F α) a b ξ ρ t

/-- The second part of `∑_α C_k^{P_α}(F_α)` on `S_ρ × ℝ`. -/
def generalizedCauchyTransformSumSecondPart (a b : ℝ) (ξ : EuclideanPoint n) (ρ t : ℝ) :
    EuclideanCliffordCoordinates n :=
  ∑ α ∈ S, generalizedCauchyTransformSecondPart k (P α) (F α) a b ξ ρ t

variable {S k P F}

/-- **`∑_α C_k^{P_α}(F_α)` is of order `k`**, monogenic off `[a, b] × {0}` and vanishing at
infinity, for `P_α ∈ M⁺(n, k)` and `F_α` continuous. -/
theorem isGeneralizedLaurentOrder_sum_generalizedCauchyTransform
    (hP : ∀ α, P α ∈ homogeneousMonogenicSubmodule n k)
    (hF : ∀ α, Continuous (F α)) {a b : ℝ} (hab : a ≤ b) (hnk : 1 ≤ n + k) :
    IsGeneralizedLaurentOrder k (∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b) ∧
      SmoothCKMonogenicOnNhd (∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b)
        ((fun s => (s, (0 : EuclideanPoint n))) '' Icc a b)ᶜ ∧
      Tendsto (ckCoordinates (∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b)) (cocompact _)
        (𝓝 0) := by
  refine ⟨isGeneralizedLaurentOrder_sum S fun α _ =>
    isGeneralizedLaurentOrder_generalizedCauchyTransform (hP α) (hF α) a b, ?_, ?_⟩
  · have h := fun α => smoothCKMonogenicOnNhd_generalizedCauchyTransform (hP α) hab
      (hF α).continuousOn
    have hO : IsOpen (((fun s => (s, (0 : EuclideanPoint n))) '' Icc a b)ᶜ) :=
      (isCompact_Icc.image (by fun_prop)).isClosed.isOpen_compl
    have h' := smoothCKMonogenicOnNhd_finset_sum S hO fun α _ => h α
    convert h' using 1
    funext p
    simp [Finset.sum_apply]
  · have hc : ckCoordinates (∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b) =
        fun p => ∑ α ∈ S, ckCoordinates (generalizedCauchyTransform k (P α) (F α) a b) p := by
      funext p; simp [ckCoordinates, Finset.sum_apply]
    rw [hc]
    simpa using tendsto_finsetSum S fun α _ =>
      tendsto_generalizedCauchyTransform_cocompact hnk (hP α) hab (hF α).continuousOn

/-- **The splitting on `S_ρ × ℝ`**: `f(t, ρξ) = f¹_ρ(t) − ξ f²_ρ(t)`, in coordinates. -/
theorem generalizedCauchyTransform_sum_smul_unit (hP : ∀ α, P α ∈ homogeneousMonogenicSubmodule n k)
    (hF : ∀ α, Continuous (F α)) {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1) {ρ : ℝ}
    (hρ : ρ ≠ 0) (a b t : ℝ) :
    𝔈 ((∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b) (t, ρ • ξ)) =
      generalizedCauchyTransformSumFirstPart S k P F a b ξ ρ t -
        cliffordMulCoord n (𝔈 (ιₙ ξ)) (generalizedCauchyTransformSumSecondPart S k P F a b ξ ρ
            t) := by
  simp only [Finset.sum_apply, map_sum, generalizedCauchyTransformSumFirstPart,
      generalizedCauchyTransformSumSecondPart,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact generalizedCauchyTransform_smul_unit ((mem_homogeneousMonogenicSubmodule _).1
      (hP α)).1 hξ hρ
    (hF α) a b t

theorem integrableOn_generalizedCauchyTransformSumFirstPart (ξ : EuclideanPoint n)
    (hF : ∀ α, Continuous (F α))
    (a b : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) :
    IntegrableOn (generalizedCauchyTransformSumFirstPart S k P F a b ξ ρ) (Ioo (-R) R) :=
  integrable_finsetSum S fun α _ => integrableOn_generalizedCauchyTransformFirstPart (P α) ξ (hF α)
      a b hρ R

theorem integrableOn_generalizedCauchyTransformSumSecondPart (ξ : EuclideanPoint n)
    (hF : ∀ α, Continuous (F α))
    (a b : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) :
    IntegrableOn (generalizedCauchyTransformSumSecondPart S k P F a b ξ ρ) (Ioo (-R) R) :=
  integrable_finsetSum S fun α _ => integrableOn_generalizedCauchyTransformSecondPart (P α) ξ (hF α)
      a b hρ R

/-- **The weak limit of the first part is `0`** [DSS92, II.5.4, Theorem 5.4.5, p. 279], `q = 1`,
`n + 2k ≥ 2`. -/
theorem tendsto_generalizedLaurentPairing_generalizedCauchyTransformSumFirstPart
    (hnk : 2 ≤ n + 2 * k) (ξ : EuclideanPoint n)
    (hF : ∀ α, Continuous (F α)) {a b R : ℝ} (hab : a ≤ b) (haR : -R < a) (hbR : b < R)
    (hR : -R ≤ R) {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j) (hρ0 : Tendsto ρ atTop (𝓝[>] 0))
    (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) :
    Tendsto (fun j => ρ j ^ ((k : ℝ) + n - 1) • generalizedLaurentPairing hR
        (integrableOn_generalizedCauchyTransformSumFirstPart (S := S) (k := k) (P := P) ξ hF a b
            (hρ j).ne' R) θ)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum S fun α _ =>
    tendsto_generalizedLaurentPairing_generalizedCauchyTransformFirstPart hnk (P α) ξ (hF α) hab haR
        hbR hR hρ hρ0 θ
  rw [Finset.sum_const_zero] at h
  refine h.congr fun j => ?_
  rw [← Finset.smul_sum]
  congr 1
  exact (generalizedLaurentPairing_finset_sum hR S
    (fun α => integrableOn_generalizedCauchyTransformFirstPart (k := k) (P α) ξ (hF α) a b
        (hρ j).ne' R)
    (integrableOn_generalizedCauchyTransformSumFirstPart ξ hF a b (hρ j).ne' R) θ).symm

/-- **The weak limit of the second part is `c_{n,k} ∑_α F_α ⊗ P_α`** [DSS92, II.5.4,
Theorem 5.4.5, p. 279], `q = 1`, `n + 2k ≥ 1`. -/
theorem tendsto_generalizedLaurentPairing_generalizedCauchyTransformSumSecondPart
    (hnk : 1 ≤ n + 2 * k) (ξ : EuclideanPoint n)
    (hF : ∀ α, Continuous (F α)) {a b R : ℝ} (hab : a ≤ b) (haR : -R < a) (hbR : b < R)
    (hR : -R ≤ R) {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j) (hρ0 : Tendsto ρ atTop (𝓝[>] 0))
    (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) :
    Tendsto (fun j => ρ j ^ ((k : ℝ) + n - 1) • generalizedLaurentPairing hR
        (integrableOn_generalizedCauchyTransformSumSecondPart (S := S) (k := k) (P := P) ξ hF a b
            (hρ j).ne' R) θ)
      atTop (𝓝 (generalizedLaurentConstant n k • ∑ α ∈ S, ∫ s in a..b,
        F α s • cliffordMulCoord n (IccExtend hR θ s)
          (𝔈 (cliffordPolynomialRealize n (P α) ξ)))) := by
  have h := tendsto_finsetSum S fun α _ =>
    tendsto_generalizedLaurentPairing_generalizedCauchyTransformSecondPart hnk (P α) ξ (hF α) hab
        haR hbR hR hρ hρ0 θ
  rw [← Finset.smul_sum] at h
  refine h.congr fun j => ?_
  rw [← Finset.smul_sum]
  congr 1
  exact (generalizedLaurentPairing_finset_sum hR S
    (fun α => integrableOn_generalizedCauchyTransformSecondPart (k := k) (P α) ξ (hF α) a b
        (hρ j).ne' R)
    (integrableOn_generalizedCauchyTransformSumSecondPart ξ hF a b (hρ j).ne' R) θ).symm

/-- **Theorem 5.4.5, density reading** [DSS92, II.5.4, Theorem 5.4.5, pp. 279–280], `q = 1`,
`n + 2k ≥ 2`: for `f = ∑_{α ∈ S} C_k^{P_α}(F_α)`, `P_α ∈ M⁺(n, k)`, `F_α` continuous,
`[a, b] ⊂ (−R, R)` and `|ξ| = 1`, `f` is of order `k`, monogenic off `[a, b] × {0}` and
vanishing at infinity; on `S_ρ × ℝ`, `f = f¹_ρ − ξ f²_ρ`; and along every `ρⱼ → 0+`, for every
test function `θ`, `ρⱼ^{k+n−1} ⟨θ, f¹_{ρⱼ}⟩ → 0` and
`ρⱼ^{k+n−1} ⟨θ, f²_{ρⱼ}⟩ → c_{n,k} ∑_α ∫_a^b F_α(s) θ(s) P_α(ξ) ds`: the weak limits exist and
`f²_0 = c_{n,k} ∑_α F_α ⊗ P_α`. -/
theorem generalizedLaurentCoefficient_sum_generalizedCauchyTransform (hnk : 2 ≤ n + 2 * k)
    (hP : ∀ α, P α ∈ homogeneousMonogenicSubmodule n k) (hF : ∀ α, Continuous (F α))
    {a b R : ℝ} (hab : a ≤ b) (haR : -R < a) (hbR : b < R) (hR : -R ≤ R)
    {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1) {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j)
    (hρ0 : Tendsto ρ atTop (𝓝[>] 0)) :
    IsGeneralizedLaurentOrder k (∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b) ∧
    SmoothCKMonogenicOnNhd (∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b)
      ((fun s => (s, (0 : EuclideanPoint n))) '' Icc a b)ᶜ ∧
    Tendsto (ckCoordinates (∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b)) (cocompact _)
      (𝓝 0) ∧
    (∀ j t, 𝔈 ((∑ α ∈ S, generalizedCauchyTransform k (P α) (F α) a b) (t, ρ j • ξ)) =
      generalizedCauchyTransformSumFirstPart S k P F a b ξ (ρ j) t -
        cliffordMulCoord n (𝔈 (ιₙ ξ)) (generalizedCauchyTransformSumSecondPart S k P F a b ξ
            (ρ j) t)) ∧
    (∀ θ, Tendsto (fun j => ρ j ^ ((k : ℝ) + n - 1) • generalizedLaurentPairing hR
        (integrableOn_generalizedCauchyTransformSumFirstPart (S := S) (k := k) (P := P) ξ hF a b
            (hρ j).ne' R) θ)
      atTop (𝓝 0)) ∧
    ∀ θ, Tendsto (fun j => ρ j ^ ((k : ℝ) + n - 1) • generalizedLaurentPairing hR
        (integrableOn_generalizedCauchyTransformSumSecondPart (S := S) (k := k) (P := P) ξ hF a b
            (hρ j).ne' R) θ)
      atTop (𝓝 (generalizedLaurentConstant n k • ∑ α ∈ S, ∫ s in a..b,
        F α s • cliffordMulCoord n (IccExtend hR θ s)
          (𝔈 (cliffordPolynomialRealize n (P α) ξ)))) := by
  obtain ⟨h1, h2, h3⟩ := isGeneralizedLaurentOrder_sum_generalizedCauchyTransform (S := S) hP hF hab
      (by omega)
  exact ⟨h1, h2, h3, fun j t => generalizedCauchyTransform_sum_smul_unit hP hF hξ (hρ j).ne' a b t,
    tendsto_generalizedLaurentPairing_generalizedCauchyTransformSumFirstPart hnk ξ hF hab haR hbR
        hR hρ hρ0,
    tendsto_generalizedLaurentPairing_generalizedCauchyTransformSumSecondPart (by omega) ξ hF hab
        haR hbR hR hρ hρ0⟩

end Sum

end CliffordAnalysis
