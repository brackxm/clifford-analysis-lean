/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenBessel

/-!
# The Helmholtz operator `Δ + λ²` in the unit ball in Bessel functions

[BDSVA, §5 (ii), pp. 8–10], for real `λ` and Clifford-valued functions on `ℝ^m`, `m = n + 1 ≥ 2`,
with `α_k(s) = Λ_{ν_k}(λ² s)`, `ν_k = k + m/2 − 1` (`eigenRadialA`), so that
`r^k α_k(r²) = 2^{m/2−1} (λ/2)^{−k} (λr)^{1−m/2} J_{ν_k}(λr)` for `λ, r > 0`
(`Hardy/DiracEigenBessel.lean`).

## Main results

* `smoothLaplacian_helmholtzMode` — **the Helmholtz modes**: for `S` homogeneous harmonic of degree
  `k`, `g = α_k(|x|²) S(x)` (`helmholtzMode`) satisfies `Δ g + λ² g = 0` on `ℝ^m`.  Fischer's
  decomposition `S = A + x B` writes `g` through the modes of `∂ₓ` with eigenvalues `±λ`
  (`helmholtzMode_eq_diracEigenMode`, `helmholtzMode_polynomialPosition`, using
  `β_k = (λ/2) α_{k+1}`), on which `Δ = −∂ₓ² = −λ²` (`smoothLaplacian_diracEigenMode`).
* `exists_helmholtzMode_expansion` — **the expansion** [BDSVA, p. 8]: every `C²` solution of
  `Δ g + λ² g = 0` in the open unit ball, `λ ≠ 0`, is `∑_k α_k(|x|²) S_k(x)`, `S_k` homogeneous
  harmonic of degree `k`, normally convergent in the ball: `f_± = ∂ₓ g ± λ g` are eigenfunctions
  of `∂ₓ` (`diracEigen_smoothDirac_add_smul`), expanded by `exists_diracEigenMode_expansion`, and
  `g = (f₊ − f₋)/(2λ)` regroups degree by degree.
* `helmholtz_of_normalOnUnitBall` — **the converse**: a normally convergent series
  `∑_k α_k(|x|²) S_k(x)` has a smooth sum with `Δ g + λ² g = 0` in the ball; the normal bound gives
  `‖S_k‖_{L²(S)} ≤ C_ρ Γ(ν_k + 1)/ρ^k` for every `ρ < 1`, under which `helmholtz_helmholtzModeSum`
  splits the series into eigen-series (through `diracEigen_of_normalOnUnitBall`).
* `IsHelmholtzHardy` — **`h²_λ(B_m(1))`** [BDSVA, p. 9]: `C²`, `Δ g + λ² g = 0` in the ball and
  `lim_{r→1} ‖g_r‖²` exists, as `IsDiracEigenHardy`; `IsHelmholtzHardy.exists_expansion`,
  `IsHelmholtzHardy.exists_tendsto_hardySlice`: **the traces converge in `L²(S^{m−1})`** to
  `F = ∑_k α_k(1) S_k|_S`, with no hypothesis on the zeros of `J_{ν_k}(λ)`: the degree-`k` pieces
  of `g_r − F` are `(u_k(r) − u_k(1)) S_k|_S`, `u_k(r) = r^k α_k(r²)`, dominated by
  `u_k(r)² ≤ 9 u_k(1)²` for large `k` (`exists_modeRadialU_sq_le`,
  `exists_tendsto_hardySlice_helmholtzModeSum`).
* `helmholtzPoissonKernel` — **the kernel** `P_{λ²}(rω′, η) = ∑_k (u_k(r)/u_k(1)) Z_k(ω′, η)`,
  `Z_k` the zonal kernel for `dσ`; it converges for `0 ≤ r < 1` (`hasSum_helmholtzPoissonKernel`,
  `|Z_k| ≤ dim H_k/σ`, `|u_k(r)/u_k(1)| ≤ 3 r^k` for large `k`).
* `IsHelmholtzHardy.eq_sphereIntegral_helmholtzPoissonKernel` — **the reproducing property**
  [BDSVA, pp. 9–10]: for `α_k(1) ≠ 0` for all `k` (for `λ > 0`: `J_{ν_k}(λ) ≠ 0`,
  `eigenRadialA_one_ne_zero_iff`), `g(rω′) = ∫ P_{λ²}(rω′, η) F(η) dσ(η)`, `F` the boundary value;
  `η ↦ ∫ Z_k(ω′, η) F(η)` is continuous on `L²` (`zonalEvalL2`) and picks `α_k(1) S_k(ω′)`.
* `exists_isHelmholtzHardy_tendsto_helmholtzPoissonKernel` — **`P_{λ²}` belongs to `h²_λ`**, read
  as: for fixed `x = rω′` in the ball, `η ↦ P_{λ²}(rω′, η)` is the boundary value of an element of
  `h²_λ`, namely `y ↦ ∑_k α_k(|y|²) (u_k(r)/u_k(1)²) Z_k(y, ω′)`; with the reproducing property it
  is the reproducing element of `x` for the sphere pairing.  (As a function of the first variable
  for fixed `η ∈ S`, the kernel is not in `h²_λ`, as for the Poisson kernel.)
* `helmholtzPoissonKernel_zero` — **the formal limit `λ → 0`**: at `λ = 0` the kernel is the
  Poisson kernel `(1 − r²)/(σ |rω′ − η|^m)` (`hasSum_pow_mul_zonalKernel`).
* `exists_isHelmholtzHardy_tendsto_zero` — **the hypothesis `J_{ν_k}(λ) ≠ 0` is necessary**: if
  `α_k(1) = 0`, `α_k(|x|²) P(x)` with `0 ≠ P ∈ M_k` is a nonzero element of `h²_λ` with boundary
  value `0`, so `∫ ḡ g dσ` is not an inner product on `h²_λ`.

## Departures from the paper

The paper takes `λ ∈ ℂ₀` with `ℝ_m`-valued functions; here `λ` is real, and nonzero for the
expansion and `h²_λ` (the paper's `ℂ₀`).  The kernel is normalized for `dσ`:
`P_{λ²}^{paper} = σ(S^{m−1}) · helmholtzPoissonKernel`, and written with `u_k(r)/u_k(1)`, equal to
`r^{1−m/2} J_{ν_k}(λr)/J_{ν_k}(λ)` for `λ > 0`.  The paper's hypothesis "Im λ sufficiently large"
is not needed.  The completeness of `h²_λ` with the sphere pairing
(the paper's "clearly a Hilbert module") is not proved here.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The radial factors under `λ ↦ −λ` -/

theorem eigenRadialA_neg (μ : ℝ) (k : ℕ) (s : ℝ) :
    eigenRadialA n (-μ) k s = eigenRadialA n μ k s := by
  simp [eigenRadialA]

theorem eigenRadialB_neg (μ : ℝ) (k : ℕ) (s : ℝ) :
    eigenRadialB n (-μ) k s = -eigenRadialB n μ k s := by
  simp [eigenRadialB]; ring

theorem modeRadialU_neg (μ : ℝ) (k : ℕ) (R : ℝ) :
    modeRadialU n (-μ) k R = modeRadialU n μ k R := by
  simp [modeRadialU, eigenRadialA_neg]

/-- `β_k = (λ/2) α_{k+1}`: `ν_k + 1 = ν_{k+1}`. -/
theorem eigenRadialB_eq (μ : ℝ) (k : ℕ) (s : ℝ) :
    eigenRadialB n μ k s = μ / 2 * eigenRadialA n μ (k + 1) s := by
  simp [eigenRadialB, eigenRadialA, besselOrder_succ]

/-- `α_k P = (mode^λ_k(P) + mode^{−λ}_k(P))/2`. -/
theorem diracEigenMode_add_neg (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    diracEigenMode μ k P x + diracEigenMode (-μ) k P x =
      (2 * eigenRadialA n μ k (euclideanNormSq x)) • cliffordPolynomialRealize (n + 1) P x := by
  simp only [diracEigenMode, eigenRadialA_neg, eigenRadialB_neg, neg_smul, sub_neg_eq_add]
  module

/-- `α_{k+1} x P = (mode^{−λ}_k(P) − mode^λ_k(P))/λ`. -/
theorem diracEigenMode_neg_sub (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    diracEigenMode (-μ) k P x - diracEigenMode μ k P x =
      (μ * eigenRadialA n μ (k + 1) (euclideanNormSq x)) •
        cliffordPolynomialRealize (n + 1) (polynomialPosition P) x := by
  simp only [diracEigenMode, eigenRadialA_neg, eigenRadialB_eq]
  module

/-! ## The Laplacian on smooth functions -/

theorem smoothLaplacian_add_smul_apply {m : ℕ} {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hg : CliffordSmooth g) (a b : ℝ) (x : EuclideanPoint m) :
    smoothLaplacian (fun y => a • f y + b • g y) x =
      a • smoothLaplacian f x + b • smoothLaplacian g x := by
  have hf2 : ContDiffAt ℝ 2 (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv m).symm x) :=
    (hf.contDiff_cliffordCoordinatesL2.of_le (by norm_cast)).contDiffAt
  have hg2 : ContDiffAt ℝ 2 (cliffordCoordinatesL2 g) ((euclideanSpaceEquiv m).symm x) :=
    (hg.contDiff_cliffordCoordinatesL2.of_le (by norm_cast)).contDiffAt
  have e : cliffordCoordinatesL2 (fun y => a • f y + b • g y) =
      a • cliffordCoordinatesL2 f + b • cliffordCoordinatesL2 g := by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_add, map_smul]
  simp only [smoothLaplacian, e]
  have hfa : ContDiffAt ℝ 2 (a • cliffordCoordinatesL2 f) ((euclideanSpaceEquiv m).symm x) :=
    hf2.const_smul a
  have hgb : ContDiffAt ℝ 2 (b • cliffordCoordinatesL2 g) ((euclideanSpaceEquiv m).symm x) :=
    hg2.const_smul b
  rw [hfa.laplacian_add hgb, InnerProductSpace.laplacian_smul a hf2,
    InnerProductSpace.laplacian_smul b hg2]
  simp [map_add, map_smul]

/-- **`Δ = −λ²` on the modes**: `∂ₓ² = −Δ` and `∂ₓ` acts by `λ`. -/
theorem smoothLaplacian_diracEigenMode (μ : ℝ) {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) (x : EuclideanPoint (n + 1)) :
    smoothLaplacian (diracEigenMode μ k P) x = -(μ ^ 2 • diracEigenMode μ k P x) := by
  have hs : CliffordSmooth (diracEigenMode μ k P) := contDiff_diracEigenMode μ k P
  have h := congrFun (smoothDirac_sq hs) x
  have e : smoothDirac (diracEigenMode μ k P) = fun y => μ • diracEigenMode μ k P y :=
    funext fun y => smoothDirac_diracEigenMode μ hP y
  rw [e, smoothDirac_const_smul_apply ((hs.differentiable (by simp)) x),
    smoothDirac_diracEigenMode μ hP, smul_smul, ← sq, Pi.neg_apply] at h
  rw [h, neg_neg]

/-- Linear combinations of smooth solutions of `Δ f = −λ² f` are ones. -/
theorem helmholtz_add_smul {m : ℕ} {μ : ℝ} {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hg : CliffordSmooth g)
    (hΔf : ∀ x, smoothLaplacian f x = -(μ ^ 2 • f x))
    (hΔg : ∀ x, smoothLaplacian g x = -(μ ^ 2 • g x)) (a b : ℝ) :
    CliffordSmooth (fun y => a • f y + b • g y) ∧
      ∀ x, smoothLaplacian (fun y => a • f y + b • g y) x =
        -(μ ^ 2 • (a • f x + b • g x)) := by
  refine ⟨?_, fun x => ?_⟩
  · have : (fun x => euclideanCliffordCoordinateEquiv m (a • f x + b • g x)) =
        fun x => a • euclideanCliffordCoordinateEquiv m (f x) +
          b • euclideanCliffordCoordinateEquiv m (g x) := by
      funext x; simp [map_add, map_smul]
    show ContDiff ℝ ∞ _
    rw [this]
    exact (hf.const_smul a).add (hg.const_smul b)
  · rw [smoothLaplacian_add_smul_apply hf hg, hΔf, hΔg]
    module

/-! ## The Helmholtz modes -/

/-- **The Helmholtz mode** `α_k(|x|²) S(x)` of degree `k` [BDSVA, §5 (ii), p. 8]. -/
def helmholtzMode (μ : ℝ) (k : ℕ) (S : CliffordPolynomial (n + 1)) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  eigenRadialA n μ k (euclideanNormSq x) • cliffordPolynomialRealize (n + 1) S x

theorem cliffordSmooth_diracEigenMode (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1)) :
    CliffordSmooth (diracEigenMode μ k P) :=
  contDiff_diracEigenMode μ k P

theorem cliffordSmooth_helmholtzMode (μ : ℝ) (k : ℕ) (S : CliffordPolynomial (n + 1)) :
    CliffordSmooth (helmholtzMode μ k S) := by
  have h1 : ContDiff ℝ ∞ (cliffordCoordinates (cliffordPolynomialRealize (n + 1) S)) :=
    cliffordPolynomialRealize_smooth S
  have : (fun x => 𝔈 (helmholtzMode μ k S x)) = fun x => eigenRadialA n μ k (euclideanNormSq x) •
      cliffordCoordinates (cliffordPolynomialRealize (n + 1) S) x := by
    funext x; simp [helmholtzMode, cliffordCoordinates_apply, map_smul]
  show ContDiff ℝ ∞ _
  rw [this]
  exact (((contDiff_eigenRadialA μ k).of_le le_top).comp contDiff_euclideanNormSq).smul h1

/-- **The Helmholtz modes solve `Δ g + λ² g = 0`** on `ℝ^m` [BDSVA, §5 (ii), p. 8]: for `S`
homogeneous harmonic of degree `k`, `g = α_k(|x|²) S(x)`.  For `λ = 0`, `α_k` is constant; for
`λ ≠ 0`, Fischer's decomposition `S = A + x B`, `A ∈ M_k`, `B ∈ M_{k−1}`, writes `g` through the
modes of the Dirac operator with eigenvalues `±λ` (`diracEigenMode_add_neg`,
`diracEigenMode_neg_sub`), on which `Δ = −∂ₓ² = −λ²`. -/
theorem smoothLaplacian_helmholtzMode (μ : ℝ) {k : ℕ} {S : CliffordPolynomial (n + 1)}
    (hS : S ∈ homogeneousHarmonicSubmodule (n + 1) k) (x : EuclideanPoint (n + 1)) :
    smoothLaplacian (helmholtzMode μ k S) x = -(μ ^ 2 • helmholtzMode μ k S x) := by
  obtain ⟨hSh, hSΔ⟩ := (mem_homogeneousHarmonicSubmodule S).1 hS
  have hmode : ∀ (ν : ℝ) (j : ℕ) (P : CliffordPolynomial (n + 1)),
      P ∈ homogeneousMonogenicSubmodule (n + 1) j → ν ^ 2 = μ ^ 2 →
      ∀ y, smoothLaplacian (diracEigenMode ν j P) y = -(μ ^ 2 • diracEigenMode ν j P y) :=
    fun ν j P hP hν y => by rw [smoothLaplacian_diracEigenMode ν hP, hν]
  by_cases hμ : μ = 0
  · subst hμ
    have hc : ∀ y, helmholtzMode 0 k S y =
        eigenRadialA n 0 k 0 • cliffordPolynomialRealize (n + 1) S y := fun y => by
      simp [helmholtzMode, eigenRadialA]
    have he : helmholtzMode 0 k S = fun y => eigenRadialA n 0 k 0 •
        cliffordPolynomialRealize (n + 1) S y + (0 : ℝ) • cliffordPolynomialRealize (n + 1) S y :=
      funext fun y => by rw [hc, zero_smul, add_zero]
    have hR := cliffordPolynomialRealize_smooth S
    have h := smoothLaplacian_add_smul_apply hR hR (eigenRadialA n 0 k 0) 0 x
    rw [he, h, smoothLaplacian_cliffordPolynomialRealize, hSΔ]
    simp
  -- `μ ≠ 0`: Fischer's decomposition
  have key : ∃ (a b : ℝ) (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)),
      CliffordSmooth f ∧ CliffordSmooth g ∧ (∀ y, smoothLaplacian f y = -(μ ^ 2 • f y)) ∧
      (∀ y, smoothLaplacian g y = -(μ ^ 2 • g y)) ∧
      helmholtzMode μ k S = fun y => a • f y + b • g y := by
    rcases k with _ | k
    · have hA := mem_homogeneousMonogenicSubmodule_zero hSh
      refine ⟨1 / 2, 1 / 2, diracEigenMode μ 0 S, diracEigenMode (-μ) 0 S,
        cliffordSmooth_diracEigenMode _ _ _, cliffordSmooth_diracEigenMode _ _ _,
        hmode μ 0 S hA rfl, hmode (-μ) 0 S hA (by ring), funext fun y => ?_⟩
      rw [← smul_add, diracEigenMode_add_neg, smul_smul, helmholtzMode]
      congr 1; ring
    · rw [homogeneousHarmonicSubmodule_eq_sup_monogenic_position (by omega)] at hS
      obtain ⟨A, hA, z, ⟨B, hB, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hS
      have h1 := helmholtz_add_smul (cliffordSmooth_diracEigenMode μ (k + 1) A)
        (cliffordSmooth_diracEigenMode (-μ) (k + 1) A) (hmode μ _ A hA rfl)
        (hmode (-μ) _ A hA (by ring)) (1 / 2) (1 / 2)
      have h2 := helmholtz_add_smul (cliffordSmooth_diracEigenMode (-μ) k B)
        (cliffordSmooth_diracEigenMode μ k B) (hmode (-μ) _ B hB (by ring))
        (hmode μ _ B hB rfl) (1 / μ) (-(1 / μ))
      refine ⟨1, 1, _, _, h1.1, h2.1, h1.2, h2.2, funext fun y => ?_⟩
      have e1 := diracEigenMode_add_neg μ (k + 1) A y
      have e2 := diracEigenMode_neg_sub μ k B y
      calc helmholtzMode μ (k + 1) (A + polynomialPositionLinearMap B) y
          = (1 / 2 : ℝ) • (diracEigenMode μ (k + 1) A y + diracEigenMode (-μ) (k + 1) A y) +
              (1 / μ) • (diracEigenMode (-μ) k B y - diracEigenMode μ k B y) := by
            rw [e1, e2, helmholtzMode, map_add, smul_smul, smul_smul]
            change _ • (_ + cliffordPolynomialRealize (n + 1) (polynomialPosition B) y) = _
            rw [smul_add]
            congr 1
            · congr 1; ring
            · congr 1; field_simp
        _ = _ := by module
  obtain ⟨a, b, f, g, hf, hg, hΔf, hΔg, he⟩ := key
  rw [he, (helmholtz_add_smul hf hg hΔf hΔg a b).2]

/-! ## The expansion of solutions of `Δ g + λ² g = 0` -/

/-- A sequence shifted by one, `0` first: `(0, b₀, b₁, …)`. -/
def shiftNat {α : Type*} [Zero α] (b : ℕ → α) : ℕ → α
  | 0 => 0
  | j + 1 => b j

theorem hasSum_shiftNat {α : Type*} [AddCommGroup α] [TopologicalSpace α] [IsTopologicalAddGroup α]
    {b : ℕ → α} {B : α} (h : HasSum b B) : HasSum (shiftNat b) B := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [shiftNat] using h

theorem summable_shiftNat {b : ℕ → ℝ} (h : Summable b) : Summable (shiftNat b) :=
  (hasSum_shiftNat h.hasSum).summable

theorem helmholtzMode_add_smul (μ : ℝ) (k : ℕ) (a b : ℝ) (P Q : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    helmholtzMode μ k (a • P + b • Q) x =
      a • helmholtzMode μ k P x + b • helmholtzMode μ k Q x := by
  simp only [helmholtzMode, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add]
  module

theorem diracEigenMode_add (μ : ℝ) (k : ℕ) (P Q : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    diracEigenMode μ k (P + Q) x = diracEigenMode μ k P x + diracEigenMode μ k Q x := by
  simp only [diracEigenMode, polynomialPosition, map_add, Pi.add_apply, smul_add]
  abel

/-- `α_k P = (mode^λ_k(P) + mode^{−λ}_k(P))/2`. -/
theorem helmholtzMode_eq_diracEigenMode (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    helmholtzMode μ k P x = (1 / 2 : ℝ) • (diracEigenMode μ k P x + diracEigenMode (-μ) k P x) := by
  rw [diracEigenMode_add_neg, smul_smul, helmholtzMode]
  congr 1; ring

/-- `α_{k+1} x P = (mode^{−λ}_k(P) − mode^λ_k(P))/λ`, `λ ≠ 0`. -/
theorem helmholtzMode_polynomialPosition {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ)
    (P : CliffordPolynomial (n + 1)) (x : EuclideanPoint (n + 1)) :
    helmholtzMode μ (k + 1) (polynomialPosition P) x =
      (1 / μ) • (diracEigenMode (-μ) k P x - diracEigenMode μ k P x) := by
  rw [diracEigenMode_neg_sub, smul_smul, helmholtzMode, one_div, inv_mul_cancel_left₀ hμ]

/-- `∂ₓ g + ν g` is an eigenfunction for `ν`, `ν² = λ²`, when `Δ g + λ² g = 0`:
`(∂ₓ − ν)(∂ₓ + ν) g = ∂ₓ² g − λ² g = −(Δ g + λ² g)`. -/
theorem diracEigen_smoothDirac_add_smul {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {μ ν : ℝ} (hν : ν ^ 2 = μ ^ 2) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 2 g Ω)
    (hΔ : EqOn (fun x => smoothLaplacian g x + μ ^ 2 • g x) 0 Ω) :
    CliffordContDiffOn 1 (fun x => smoothDirac g x + ν • g x) Ω ∧
      EqOn (smoothDirac fun x => smoothDirac g x + ν • g x)
        (fun x => ν • (smoothDirac g x + ν • g x)) Ω := by
  have hD1 : CliffordContDiffOn 1 (smoothDirac g) Ω := hg.smoothDirac_of_succ hΩ
  have hg1 : CliffordContDiffOn 1 g Ω := hg.of_le (by norm_cast)
  have hsum : CliffordContDiffOn 1 (fun x => smoothDirac g x + ν • g x) Ω := by
    have : cliffordCoordinates (fun x => smoothDirac g x + ν • g x) =
        fun x => cliffordCoordinates (smoothDirac g) x + ν • cliffordCoordinates g x := by
      funext x; simp [cliffordCoordinates_apply, map_add, map_smul]
    show ContDiffOn ℝ 1 _ Ω
    rw [this]
    exact hD1.add (hg1.const_smul ν)
  refine ⟨hsum, fun x hx => ?_⟩
  have hdD : DifferentiableAt ℝ (cliffordCoordinates (smoothDirac g)) x :=
    (hD1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hdg : DifferentiableAt ℝ (cliffordCoordinates g) x :=
    (hg1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hdνg : DifferentiableAt ℝ (cliffordCoordinates fun y => ν • g y) x := by
    have : cliffordCoordinates (fun y => ν • g y) = fun y => ν • cliffordCoordinates g y := by
      funext y; simp [cliffordCoordinates_apply, map_smul]
    rw [this]; exact hdg.const_smul ν
  rw [smoothDirac_add_apply hdD hdνg, smoothDirac_const_smul_apply hdg,
    hg.smoothDirac_smoothDirac_eqOn hΩ hx]
  have h := hΔ hx
  simp only [Pi.zero_apply] at h
  have h' : -smoothLaplacian g x = μ ^ 2 • g x := by
    rw [eq_neg_of_add_eq_zero_left h, neg_neg]
  rw [Pi.neg_apply, h', ← hν]
  module

theorem mem_homogeneousHarmonicSubmodule_of_monogenic {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) :
    P ∈ homogeneousHarmonicSubmodule (n + 1) k := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  exact (mem_homogeneousHarmonicSubmodule P).2 ⟨hPh, PolynomialMonogenic.polynomialHarmonic P hPm⟩

theorem mem_homogeneousHarmonicSubmodule_polynomialPosition {k : ℕ}
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) :
    polynomialPosition P ∈ homogeneousHarmonicSubmodule (n + 1) (k + 1) := by
  rw [homogeneousHarmonicSubmodule_eq_sup_monogenic_position (by omega)]
  exact Submodule.mem_sup_right ⟨P, hP, rfl⟩

/-- Coordinates bounded termwise by four normal bounds. -/
theorem norm_smul_four_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (a b d e : E) {A B D F : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ D) (he : ‖e‖ ≤ F) :
    ‖c • (a + b - d - e)‖ ≤ |c| * (A + B + D + F) := by
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  calc ‖a + b - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl
    _ ≤ A + B + D + F := by gcongr

/-- **The expansion of solutions of the Helmholtz equation in Bessel functions**
[BDSVA, §5 (ii), pp. 8–9]: for `n ≥ 1`, real `λ ≠ 0` and `g` of class `C²` in the open unit ball
with `Δ g + λ² g = 0` there, there are homogeneous harmonic `S_k` of degree `k` with
`g(x) = ∑_k α_k(|x|²) S_k(x)`, `α_k(s) = Λ_{ν_k}(λ² s)`, normally convergent in the open ball.
The eigenfunctions `f_± = ∂ₓ g ± λ g` of `∂ₓ` (eigenvalues `±λ`,
`diracEigen_smoothDirac_add_smul`) are expanded in modes (`exists_diracEigenMode_expansion`),
`g = (f₊ − f₋)/(2λ)`, and the terms regroup degree by degree, with `β_k = (λ/2) α_{k+1}`:
`S_k = (P_k − Q_k)/(2λ) − x(P_{k−1} + Q_{k−1})/4`. -/
theorem exists_helmholtzMode_expansion (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 2 g {x | euclideanNormSq x < 1})
    (hΔ : EqOn (fun x => smoothLaplacian g x + μ ^ 2 • g x) 0 {x | euclideanNormSq x < 1}) :
    ∃ S : ℕ → CliffordPolynomial (n + 1), (∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k) ∧
      NormalOnUnitBall (fun k => helmholtzMode μ k (S k)) ∧
      ∀ x, euclideanNormSq x < 1 → HasSum (fun k => 𝔈 (helmholtzMode μ k (S k) x)) (𝔈 (g x)) := by
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1}
  have hB : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  obtain ⟨hf1, hD1⟩ := diracEigen_smoothDirac_add_smul hB (ν := μ) rfl hg hΔ
  obtain ⟨hf2, hD2⟩ := diracEigen_smoothDirac_add_smul hB (ν := -μ) (by ring) hg hΔ
  obtain ⟨P, hP, hprojP, hNP, hsP⟩ := exists_diracEigenMode_expansion hn hf1 hD1
  obtain ⟨Q, hQ, hprojQ, hNQ, hsQ⟩ := exists_diracEigenMode_expansion hn hf2 hD2
  have hNP' : NormalOnUnitBall fun k => diracEigenMode (-μ) k (P k) :=
    normalOnUnitBall_diracEigenMode hP fun k R hR => by
      rw [modeRadialU_neg]; exact (hprojP k R hR).1
  have hNQ' : NormalOnUnitBall fun k => diracEigenMode μ k (Q k) :=
    normalOnUnitBall_diracEigenMode (μ := μ) hQ fun k R hR => by
      rw [← modeRadialU_neg]; exact (hprojQ k R hR).1
  set A : ℕ → CliffordPolynomial (n + 1) := fun k => (1 / (2 * μ)) • P k + (-(1 / (2 * μ))) • Q k
  set Bp : ℕ → CliffordPolynomial (n + 1) := fun j =>
    (1 / 4 : ℝ) • polynomialPosition (P j) + (1 / 4 : ℝ) • polynomialPosition (Q j)
  set S : ℕ → CliffordPolynomial (n + 1) := fun k => (1 : ℝ) • A k + (-1 : ℝ) • shiftNat Bp k
  set T1 := fun k x => 𝔈 (diracEigenMode μ k (P k) x)
  set T2 := fun k x => 𝔈 (diracEigenMode (-μ) k (P k) x)
  set T3 := fun k x => 𝔈 (diracEigenMode μ k (Q k) x)
  set T4 := fun k x => 𝔈 (diracEigenMode (-μ) k (Q k) x)
  set c := 1 / (4 * μ)
  set aC := fun k x => c • (T1 k x + T2 k x - T3 k x - T4 k x)
  set bC := fun k x => c • (T2 k x + T4 k x - T1 k x - T3 k x)
  have hA : ∀ k x, 𝔈 (helmholtzMode μ k (A k) x) = aC k x := fun k x => by
    simp only [A, aC, T1, T2, T3, T4, c]
    rw [helmholtzMode_add_smul, helmholtzMode_eq_diracEigenMode μ k (P k),
      helmholtzMode_eq_diracEigenMode μ k (Q k)]
    simp only [map_add, map_smul]
    module
  have hBp : ∀ j x, 𝔈 (helmholtzMode μ (j + 1) (Bp j) x) = bC j x := fun j x => by
    simp only [Bp, bC, T1, T2, T3, T4, c]
    rw [helmholtzMode_add_smul, helmholtzMode_polynomialPosition hμ,
      helmholtzMode_polynomialPosition hμ]
    simp only [map_add, map_sub, map_smul]
    module
  have key : ∀ k x, 𝔈 (helmholtzMode μ k (S k) x) = aC k x - shiftNat (fun j => bC j x) k :=
    fun k x => by
      have e : helmholtzMode μ k (S k) x =
          helmholtzMode μ k (A k) x - helmholtzMode μ k (shiftNat Bp k) x := by
        simp only [S]; rw [helmholtzMode_add_smul]; module
      rw [e, map_sub, hA]
      rcases k with _ | j
      · simp [shiftNat, helmholtzMode]
      · simp only [shiftNat, hBp]
  refine ⟨S, fun k => ?_, fun r hr => ?_, fun x hx => ?_⟩
  · -- harmonicity
    have h1 : A k ∈ homogeneousHarmonicSubmodule (n + 1) k :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_homogeneousHarmonicSubmodule_of_monogenic
        (hP k))) (Submodule.smul_mem _ _ (mem_homogeneousHarmonicSubmodule_of_monogenic (hQ k)))
    have h2 : shiftNat Bp k ∈ homogeneousHarmonicSubmodule (n + 1) k := by
      rcases k with _ | j
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (mem_homogeneousHarmonicSubmodule_polynomialPosition (hP j)))
          (Submodule.smul_mem _ _ (mem_homogeneousHarmonicSubmodule_polynomialPosition (hQ j)))
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  · -- normal convergence
    obtain ⟨M1, hM1s, hM1⟩ := hNP r hr
    obtain ⟨M2, hM2s, hM2⟩ := hNP' r hr
    obtain ⟨M3, hM3s, hM3⟩ := hNQ' r hr
    obtain ⟨M4, hM4s, hM4⟩ := hNQ r hr
    set M := fun k => M1 k + M2 k + M3 k + M4 k
    have hMs : Summable M := ((hM1s.add hM2s).add hM3s).add hM4s
    refine ⟨fun k => |c| * M k + shiftNat (fun j => |c| * M j) k,
      (hMs.mul_left _).add (summable_shiftNat (hMs.mul_left _)), fun k x hx => ?_⟩
    rw [key]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_smul_four_le c _ _ _ _ (hM1 k x hx) (hM2 k x hx) (hM3 k x hx) (hM4 k x hx)
    · rcases k with _ | j
      · simp [shiftNat]
      · simp only [shiftNat, bC, M]
        have := norm_smul_four_le c _ _ _ _ (hM2 j x hx) (hM4 j x hx) (hM1 j x hx) (hM3 j x hx)
        linarith
  · -- the pointwise sum
    have hxr : euclideanNorm x < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hx)
    have hsum : ∀ {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
        NormalOnUnitBall F → Summable fun k => 𝔈 (F k x) := fun hN => by
      obtain ⟨M, hMs, hM⟩ := hN _ hxr
      exact Summable.of_norm_bounded hMs fun k => hM k x le_rfl
    have h1 := hsP x hx
    have h2 := (hsum hNP').hasSum
    have h3 := (hsum hNQ').hasSum
    have h4 := hsQ x hx
    have ha : HasSum (fun k => aC k x) _ := ((((h1.add h2).sub h3).sub h4).const_smul c)
    have hb : HasSum (fun k => bC k x) _ := ((((h2.add h4).sub h1).sub h3).const_smul c)
    have hab := ha.sub (hasSum_shiftNat hb)
    simp only [← key] at hab
    convert hab using 1
    simp only [c, map_add, map_smul, ← smul_sub]
    have e : g x = (1 / (2 * μ)) • ((smoothDirac g x + μ • g x) -
        (smoothDirac g x + (-μ) • g x)) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul,
        show 1 / (2 * μ) * (μ - -μ) = 1 by field_simp; ring, one_smul]
    rw [e, map_smul, map_sub]
    match_scalars <;> field_simp <;> ring

/-! ## Traces of sums of Helmholtz modes -/

/-- The sum `∑_k α_k(|x|²) S_k(x)`, in coordinates. -/
def helmholtzModeSum (μ : ℝ) (S : ℕ → CliffordPolynomial (n + 1)) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (𝔈).symm (∑' k, 𝔈 (helmholtzMode μ k (S k) x))

/-- The Helmholtz mode on `|x| = R`: `R^k α_k(R²) S(ω) = u_k(R) S(ω)`. -/
theorem helmholtzMode_smul_apply (μ : ℝ) {k : ℕ} {S : CliffordPolynomial (n + 1)}
    (hS : S ∈ homogeneousCliffordSubmodule (n + 1) k) (R : ℝ) (u : unitSphere (n + 1)) :
    helmholtzMode μ k S (R • 𝔢 u) = modeRadialU n μ k R • sphereRestrict (n + 1) S u := by
  rw [helmholtzMode, euclideanNormSq_smul_euclideanSpaceEquiv,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hS, sphereRestrict_apply, smul_smul,
    modeRadialU, mul_comm]

theorem continuous_trace_helmholtzMode (μ : ℝ) (k : ℕ) (S : CliffordPolynomial (n + 1)) (R : ℝ) :
    Continuous fun u : unitSphere (n + 1) => cliffordCoordinates (helmholtzMode μ k S) (R • 𝔢 u) :=
  (cliffordSmooth_helmholtzMode μ k S).continuous.comp
    (((𝔢).continuous.comp continuous_subtype_val).const_smul R)

/-- The trace of a Helmholtz mode in `L²(S^n)`: `u_k(R) S|_S`. -/
theorem hardySlice_helmholtzMode (μ : ℝ) {k : ℕ} {S : CliffordPolynomial (n + 1)}
    (hS : S ∈ homogeneousCliffordSubmodule (n + 1) k) (R : ℝ) :
    hardySlice (helmholtzMode μ k S) R = modeRadialU n μ k R • sphereRestrictL2 (n + 1) S := by
  rw [hardySlice_of_continuous (continuous_trace_helmholtzMode μ k S R), sphereDataL2,
    sphereRestrictL2, LinearMap.comp_apply]
  simp only [ContinuousLinearMap.coe_coe]
  rw [← (sphereContinuousL2 (n + 1)).map_smul]
  congr 1
  ext u T
  simp [helmholtzMode_smul_apply μ hS, cliffordCoordinates_apply, sphereRestrictCoord, map_smul]

/-- Traces only see the sphere. -/
theorem hardySlice_congr {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ}
    (h : ∀ u : unitSphere (n + 1), f (R • 𝔢 u) = g (R • 𝔢 u)) :
    hardySlice f R = hardySlice g R := by
  have e : ∀ u : unitSphere (n + 1), cliffordCoordinates f (R • 𝔢 u) =
      cliffordCoordinates g (R • 𝔢 u) := fun u => by
    simp only [cliffordCoordinates_apply, h u]
  by_cases hc : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u)
  · have hc' : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (R • 𝔢 u) :=
      hc.congr e
    rw [hardySlice_of_continuous hc, hardySlice_of_continuous hc', sphereDataL2, sphereDataL2]
    congr 1
    exact ContinuousMap.ext e
  · have hc' : ¬ Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (R • 𝔢 u) :=
      fun h' => hc (h'.congr fun u => (e u).symm)
    simp only [hardySlice, hc, hc', dite_false]

/-- **The traces of a normally convergent sum of Helmholtz modes** are the `L²` sums of the
traces of the modes. -/
theorem hasSum_hardySlice_helmholtzModeSum {μ : ℝ} {S : ℕ → CliffordPolynomial (n + 1)}
    (hN : NormalOnUnitBall fun k => helmholtzMode μ k (S k)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) :
    HasSum (fun k => hardySlice (helmholtzMode μ k (S k)) R)
      (hardySlice (helmholtzModeSum μ S) R) := by
  obtain ⟨M, hMs, hM⟩ := hN R hR1
  have hnorm : ∀ w : unitSphere (n + 1), euclideanNorm (R • 𝔢 w) ≤ R := fun w => by
    rw [euclideanNorm_smul_euclideanSpaceEquiv hR0]
  have hM0 : ∀ k, 0 ≤ M k := fun k =>
    (norm_nonneg _).trans (hM k _ (hnorm ⟨EuclideanSpace.single 0 1, by simp⟩))
  set G : ℕ → C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)) := fun k =>
    ⟨_, continuous_trace_helmholtzMode μ k (S k) R⟩
  have hGb : ∀ k, ‖G k‖ ≤ M k := fun k =>
    (ContinuousMap.norm_le _ (hM0 k)).2 fun w => hM k _ (hnorm w)
  have hGs : Summable G := Summable.of_norm_bounded hMs hGb
  have hT : ∀ w, (∑' k, G k) w = cliffordCoordinates (helmholtzModeSum μ S) (R • 𝔢 w) :=
    fun w => by
      rw [(ContinuousMap.hasSum_apply hGs.hasSum w).tsum_eq.symm, cliffordCoordinates_apply,
        helmholtzModeSum, LinearEquiv.apply_symm_apply]
      rfl
  have hTc : Continuous fun w : unitSphere (n + 1) =>
      cliffordCoordinates (helmholtzModeSum μ S) (R • 𝔢 w) :=
    (∑' k, G k).continuous.congr hT
  have h1 := (sphereContinuousL2 (n + 1)).hasSum hGs.hasSum
  rw [hardySlice_of_continuous hTc, sphereDataL2]
  have e : (⟨_, hTc⟩ : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1))) =
      ∑' k, G k := ContinuousMap.ext fun w => (hT w).symm
  rw [e]
  refine h1.congr_fun fun k => ?_
  rw [hardySlice_of_continuous (continuous_trace_helmholtzMode μ k (S k) R), sphereDataL2]

/-- The projection onto the Clifford-valued spherical harmonics of degree `k`. -/
abbrev harmonicProjection (n k : ℕ) : CliffordSphereL2 (n + 1) →L[ℝ] CliffordSphereL2 (n + 1) :=
  (cliffordSphericalHarmonicL2 (n + 1) k).starProjection

theorem harmonicProjection_sphereRestrictL2 {j k : ℕ} {S : CliffordPolynomial (n + 1)}
    (hS : S ∈ homogeneousHarmonicSubmodule (n + 1) j) :
    harmonicProjection n k (sphereRestrictL2 (n + 1) S) =
      if j = k then sphereRestrictL2 (n + 1) S else 0 := by
  have hm : sphereRestrictL2 (n + 1) S ∈ cliffordSphericalHarmonicL2 (n + 1) j :=
    Submodule.mem_map_of_mem hS
  split_ifs with hjk
  · subst hjk
    exact Submodule.starProjection_eq_self_iff.2 hm
  · exact (Submodule.starProjection_apply_eq_zero_iff _).2
      ((cliffordSphericalHarmonicL2_isOrtho hjk).le hm)

/-- The degree-`k` part of the traces of a normally convergent sum of Helmholtz modes. -/
theorem harmonicProjection_hardySlice_helmholtzModeSum {μ : ℝ}
    {S : ℕ → CliffordPolynomial (n + 1)} (hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => helmholtzMode μ k (S k)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) (k : ℕ) :
    harmonicProjection n k (hardySlice (helmholtzModeSum μ S) R) =
      modeRadialU n μ k R • sphereRestrictL2 (n + 1) (S k) := by
  have h := (harmonicProjection n k).hasSum (hasSum_hardySlice_helmholtzModeSum hN hR0 hR1)
  have h2 : HasSum (fun j => harmonicProjection n k (hardySlice (helmholtzMode μ j (S j)) R))
      (harmonicProjection n k (hardySlice (helmholtzMode μ k (S k)) R)) :=
    hasSum_single k fun j hj => by
      rw [hardySlice_helmholtzMode μ ((mem_homogeneousHarmonicSubmodule _).1 (hS j)).1, map_smul,
        harmonicProjection_sphereRestrictL2 (hS j)]
      simp [hj]
  rw [h.unique h2, hardySlice_helmholtzMode μ ((mem_homogeneousHarmonicSubmodule _).1 (hS k)).1,
    map_smul, harmonicProjection_sphereRestrictL2 (hS k)]
  simp

/-- **The energy of the traces**: `‖g_R‖² = ∑_k u_k(R)² ‖S_k‖²_{L²(S)}`. -/
theorem hasSum_norm_sq_hardySlice_helmholtzModeSum {μ : ℝ} {S : ℕ → CliffordPolynomial (n + 1)}
    (hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => helmholtzMode μ k (S k)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) :
    HasSum (fun k => modeRadialU n μ k R ^ 2 * ‖sphereRestrictL2 (n + 1) (S k)‖ ^ 2)
      (‖hardySlice (helmholtzModeSum μ S) R‖ ^ 2) := by
  refine (hasSum_norm_sq_starProjection_of_isHilbertSum cliffordSphericalHarmonicL2_isHilbertSum
    _).congr_fun fun k => ?_
  change _ = ‖harmonicProjection n k _‖ ^ 2
  rw [harmonicProjection_hardySlice_helmholtzModeSum hS hN hR0 hR1, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

theorem modeRadialU_one (μ : ℝ) (k : ℕ) : modeRadialU n μ k 1 = eigenRadialA n μ k 1 := by
  simp [modeRadialU]

/-- **A bound for `u_k` on `[0, 1]`**, `9 u_k(1)²` for `k` large. -/
theorem exists_modeRadialU_sq_le (μ : ℝ) : ∃ (k₀ : ℕ) (K : ℕ → ℝ),
    (∀ k, ∀ R ∈ Icc (0 : ℝ) 1, modeRadialU n μ k R ^ 2 ≤ K k) ∧
      ∀ k ≥ k₀, K k = 9 * modeRadialU n μ k 1 ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  have hB : ∀ k, ∃ B, ∀ R ∈ Icc (0 : ℝ) 1, ‖modeRadialU n μ k R‖ ≤ B := fun k =>
    isCompact_Icc.exists_bound_of_continuousOn (continuous_modeRadialU μ k).continuousOn
  choose B hB using hB
  refine ⟨k₀, fun k => if k < k₀ then B k ^ 2 else 9 * modeRadialU n μ k 1 ^ 2,
    fun k R hR => ?_, fun k hk => by simp [not_lt.2 hk]⟩
  by_cases hk : k < k₀
  · simp only [hk, ite_true]
    have h := hB k R hR
    rw [Real.norm_eq_abs] at h
    have := abs_nonneg (modeRadialU n μ k R)
    nlinarith [sq_abs (modeRadialU n μ k R)]
  · simp only [hk, ite_false]
    push Not at hk
    obtain ⟨hR2, hR3, -⟩ := hk₀ k hk (R ^ 2) ⟨by positivity, by nlinarith [hR.1, hR.2]⟩
    obtain ⟨h1, -, -⟩ := hk₀ k hk 1 ⟨zero_le_one, le_rfl⟩
    have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by
      linarith [neg_one_lt_besselOrder n k])
    set G := Real.Gamma (besselOrder n k + 1)
    have hu : |modeRadialU n μ k R| ≤ 3 * eigenRadialA n μ k 1 := by
      rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hR.1]
      have hRk : R ^ k ≤ 1 := pow_le_one₀ hR.1 hR.2
      have h3 : |eigenRadialA n μ k (R ^ 2)| ≤ 3 * eigenRadialA n μ k 1 := by
        rw [← mul_le_mul_iff_of_pos_left hG]; nlinarith
      calc R ^ k * |eigenRadialA n μ k (R ^ 2)| ≤ 1 * |eigenRadialA n μ k (R ^ 2)| :=
            mul_le_mul_of_nonneg_right hRk (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h3
    rw [modeRadialU_one]
    have := abs_nonneg (modeRadialU n μ k R)
    nlinarith [sq_abs (modeRadialU n μ k R)]

/-- **The traces of a sum of Helmholtz modes with bounded energy converge in `L²(S^n)`**, to
`F = ∑_k α_k(1) S_k|_S`: the degree-`k` pieces of `g_R − F` are `(u_k(R) − u_k(1)) S_k|_S`, and
`u_k(R)² ≤ 9 u_k(1)²` for `k` large (`exists_modeRadialU_sq_le`) dominates
`∑_k (u_k(R) − u_k(1))² ‖S_k‖²`. -/
theorem exists_tendsto_hardySlice_helmholtzModeSum {μ : ℝ} {S : ℕ → CliffordPolynomial (n + 1)}
    (hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => helmholtzMode μ k (S k)) {C : ℝ}
    (hC : ∀ᶠ R in 𝓝[<] (1 : ℝ), ‖hardySlice (helmholtzModeSum μ S) R‖ ^ 2 ≤ C) :
    ∃ F : CliffordSphereL2 (n + 1),
      HasSum (fun k => modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (S k)) F ∧
      Tendsto (hardySlice (helmholtzModeSum μ S)) (𝓝[<] 1) (𝓝 F) ∧
      Summable fun k => modeRadialU n μ k 1 ^ 2 * ‖sphereRestrictL2 (n + 1) (S k)‖ ^ 2 := by
  set s := fun k => ‖sphereRestrictL2 (n + 1) (S k)‖
  set c := fun k R => modeRadialU n μ k R
  have hIoo : ∀ᶠ R in 𝓝[<] (1 : ℝ), R ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hE := fun R (hR : R ∈ Ioo (0 : ℝ) 1) =>
    hasSum_norm_sq_hardySlice_helmholtzModeSum hS hN hR.1.le hR.2
  -- the energy at the boundary is finite
  have ha : Summable fun k => c k 1 ^ 2 * s k ^ 2 := by
    refine summable_of_sum_le (c := C) (fun k => by positivity) fun t => ?_
    have hlim : Tendsto (fun R => ∑ k ∈ t, c k R ^ 2 * s k ^ 2) (𝓝[<] 1)
        (𝓝 (∑ k ∈ t, c k 1 ^ 2 * s k ^ 2)) :=
      tendsto_finsetSum _ fun k _ =>
        ((((continuous_modeRadialU μ k).tendsto 1).mono_left nhdsWithin_le_nhds).pow 2).mul_const _
    refine le_of_tendsto hlim ?_
    filter_upwards [hIoo, hC] with R hR hCR
    exact (sum_le_hasSum t (fun k _ => by positivity) (hE R hR)).trans hCR
  -- the boundary value
  set v : ∀ k, cliffordSphericalHarmonicL2 (n + 1) k := fun k =>
    ⟨c k 1 • sphereRestrictL2 (n + 1) (S k),
      Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hS k))⟩
  have hvs : Summable fun k => (cliffordSphericalHarmonicL2 (n + 1) k).subtypeₗᵢ (v k) := by
    rw [cliffordSphericalHarmonicL2_orthogonalFamily.summable_iff_norm_sq_summable]
    refine ha.congr fun k => ?_
    change _ = ‖c k 1 • sphereRestrictL2 (n + 1) (S k)‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  set F := ∑' k, (cliffordSphericalHarmonicL2 (n + 1) k).subtypeₗᵢ (v k)
  have hF : HasSum (fun k => c k 1 • sphereRestrictL2 (n + 1) (S k)) F := hvs.hasSum
  have hπF : ∀ k, harmonicProjection n k F = c k 1 • sphereRestrictL2 (n + 1) (S k) := fun k => by
    have h := (harmonicProjection n k).hasSum hF
    have h2 : HasSum (fun j => harmonicProjection n k (c j 1 • sphereRestrictL2 (n + 1) (S j)))
        (harmonicProjection n k (c k 1 • sphereRestrictL2 (n + 1) (S k))) :=
      hasSum_single k fun j hj => by
        rw [map_smul, harmonicProjection_sphereRestrictL2 (hS j)]; simp [hj]
    rw [h.unique h2, map_smul, harmonicProjection_sphereRestrictL2 (hS k)]
    simp
  -- the distance to the boundary value
  have hD : ∀ R ∈ Ioo (0 : ℝ) 1, HasSum (fun k => (c k R - c k 1) ^ 2 * s k ^ 2)
      (‖hardySlice (helmholtzModeSum μ S) R - F‖ ^ 2) := fun R hR => by
    refine (hasSum_norm_sq_starProjection_of_isHilbertSum
      cliffordSphericalHarmonicL2_isHilbertSum _).congr_fun fun k => ?_
    change _ = ‖harmonicProjection n k _‖ ^ 2
    rw [map_sub, harmonicProjection_hardySlice_helmholtzModeSum hS hN hR.1.le hR.2, hπF, ← sub_smul,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  obtain ⟨k₀, K, hK, hKk⟩ := exists_modeRadialU_sq_le (n := n) μ
  set bound := fun k => 2 * (K k + c k 1 ^ 2) * s k ^ 2
  have hbs : Summable bound := by
    rw [← summable_nat_add_iff k₀]
    refine (ha.comp_injective (add_left_injective k₀)).mul_left 20 |>.congr fun k => ?_
    simp only [bound, Function.comp_apply, hKk (k + k₀) (by omega)]
    ring
  have hlim : Tendsto (fun R => ∑' k, (c k R - c k 1) ^ 2 * s k ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
      (f := fun R k => (c k R - c k 1) ^ 2 * s k ^ 2) (g := fun _ => 0) hbs
      (fun k => by
        have : Tendsto (fun R => (c k R - c k 1) ^ 2 * s k ^ 2) (𝓝 1)
            (𝓝 ((c k 1 - c k 1) ^ 2 * s k ^ 2)) :=
          ((((continuous_modeRadialU μ k).sub continuous_const).pow 2).mul
            continuous_const).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [hIoo] with R hR k
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 := hK k R ⟨hR.1.le, hR.2.le⟩
        have h2 := sq_nonneg (c k R + c k 1)
        have h3 := sq_nonneg (s k)
        simp only [bound]
        nlinarith)
    simpa using h
  refine ⟨F, hF, ?_, ha⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp (hlim.congr' (by
      filter_upwards [hIoo] with R hR using (hD R hR).tsum_eq))
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun R => ?_
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

/-! ## The module `h²_λ(B_m(1))` -/

/-- **`h²_λ(B_m(1))`** [BDSVA, §5 (ii), p. 9]: `g` is `C²` in the unit ball, `Δ g + λ² g = 0`
there, and `lim_{r→1} ‖g_r‖²` exists, modelled on `IsDiracEigenHardy`. -/
def IsHelmholtzHardy (μ : ℝ) (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    Prop :=
  CliffordContDiffOn 2 g {x | euclideanNormSq x < 1} ∧
    EqOn (fun x => smoothLaplacian g x + μ ^ 2 • g x) 0 {x | euclideanNormSq x < 1} ∧
    ∃ L, Tendsto (ballSphereNormSq g) (𝓝[<] 1) (𝓝 L)

/-- On the ball, a function equals the sum of its expansion. -/
theorem eq_helmholtzModeSum {μ : ℝ} {S : ℕ → CliffordPolynomial (n + 1)}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint (n + 1)}
    (h : HasSum (fun k => 𝔈 (helmholtzMode μ k (S k) x)) (𝔈 (g x))) :
    g x = helmholtzModeSum μ S x := by
  rw [helmholtzModeSum, h.tsum_eq, LinearEquiv.symm_apply_apply]

/-- **The boundary values of `h²_λ`** [BDSVA, §5 (ii), p. 9], `n ≥ 1`, `λ ≠ 0`: for
`g ∈ h²_λ` with expansion `∑_k α_k(|x|²) S_k(x)` (`exists_helmholtzMode_expansion`), the traces
`g_r` converge in `L²(S^n)` to `F = ∑_k α_k(1) S_k|_S`, with `∑_k α_k(1)² ‖S_k‖² < ∞`.  No
hypothesis on the zeros of `J_{ν_k}(λ)`. -/
theorem IsHelmholtzHardy.exists_expansion (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : IsHelmholtzHardy μ g) :
    ∃ S : ℕ → CliffordPolynomial (n + 1), (∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k) ∧
      NormalOnUnitBall (fun k => helmholtzMode μ k (S k)) ∧
      (∀ x, euclideanNormSq x < 1 → HasSum (fun k => 𝔈 (helmholtzMode μ k (S k) x)) (𝔈 (g x))) ∧
      ∃ F : CliffordSphereL2 (n + 1),
        HasSum (fun k => modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (S k)) F ∧
        Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) := by
  obtain ⟨hg2, hΔ, L, hL⟩ := hg
  obtain ⟨S, hS, hN, hsum⟩ := exists_helmholtzMode_expansion hn hμ hg2 hΔ
  have hslice : ∀ R ∈ Ioo (0 : ℝ) 1, hardySlice g R = hardySlice (helmholtzModeSum μ S) R :=
    fun R hR => hardySlice_congr fun u => eq_helmholtzModeSum (hsum _ (by
      rw [euclideanNormSq_smul_euclideanSpaceEquiv]; nlinarith [hR.1, hR.2]))
  have hIoo : ∀ᶠ R in 𝓝[<] (1 : ℝ), R ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hgc : ContinuousOn (cliffordCoordinates g) {x | euclideanNormSq x < 1} :=
    hg2.continuousOn
  have hC : ∀ᶠ R in 𝓝[<] (1 : ℝ),
      ‖hardySlice (helmholtzModeSum μ S) R‖ ^ 2 ≤ (L + 1) / 2 ^ (n + 1) := by
    filter_upwards [hIoo, hL.eventually (gt_mem_nhds (lt_add_one L))] with R hR hLR
    rw [← hslice R hR, le_div_iff₀ (by positivity), mul_comm,
      ← ballSphereNormSq_eq (continuous_trace_of_continuousOn hgc hR.1.le hR.2)]
    exact hLR.le
  obtain ⟨F, hF, hT, -⟩ := exists_tendsto_hardySlice_helmholtzModeSum hS hN hC
  exact ⟨S, hS, hN, hsum, F, hF, hT.congr' (by
    filter_upwards [hIoo] with R hR using (hslice R hR).symm)⟩

/-- **The traces of `g ∈ h²_λ` converge in `L²(S^n)`**, `n ≥ 1`, `λ ≠ 0`. -/
theorem IsHelmholtzHardy.exists_tendsto_hardySlice (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : IsHelmholtzHardy μ g) :
    ∃ F, Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) := by
  obtain ⟨-, -, -, -, F, -, hF⟩ := hg.exists_expansion hn hμ
  exact ⟨F, hF⟩

/-! ## The zonal kernel as a functional on `L²(S^n)` -/

/-- `|Z_k(w, η)| ≤ Z_k(w, w) = dim H_k/σ`. -/
theorem abs_zonalKernel_le_supConst {N : ℕ} (k : ℕ) (w η : unitSphere N) :
    |zonalKernel N k w η| ≤ sphericalHarmonicSupConst N k ^ 2 := by
  rw [zonalKernel_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  have h : ∀ ξ, ‖zonalHarmonic N k ξ‖ = sphericalHarmonicSupConst N k := fun ξ => by
    rw [sphericalHarmonicSupConst, ← zonalKernel_self k ξ, zonalKernel_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [h, h, sq]

/-- `G ↦ ∫ Z_k(w, η) G(η) dσ(η)` on `L²(S^{N−1})`, in coordinates, a continuous linear map:
`Z_k(w, η) = ∑ᵢ Yᵢ(w) Yᵢ(η)` (`zonalKernel_eq_sum`) and the zonal coefficients `zonalCoeffL2`. -/
def zonalEvalL2 (N k : ℕ) (w : unitSphere N) :
    CliffordSphereL2 N →L[ℝ] EuclideanCliffordCoordinates N :=
  ∑ i, sphericalHarmonicEval N k w (zonalBasis N k i) • zonalCoeffL2 N k i

theorem zonalEvalL2_apply {N : ℕ} (k : ℕ) (w : unitSphere N) (G : CliffordSphereL2 N) :
    zonalEvalL2 N k w G = euclideanCliffordCoordinateEquiv N
      (sphereIntegral fun η => zonalKernel N k w η • sphereL2Clifford G η) := by
  have hG := integrable_sphereCoordinates_sphereL2Clifford G
  have hint : ∀ i, Integrable (fun η => sphericalHarmonicEval N k η (zonalBasis N k i) •
      sphereCoordinates (sphereL2Clifford G) η) (sphereMeasure N) := fun i => by
    have h := integrable_sphereCoordinates_smul (continuous_sphericalHarmonicEval k
      (zonalBasis N k i)) hG
    rwa [sphereCoordinates_smul] at h
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, sphereCoordinates_smul]
  simp only [zonalEvalL2, FunLike.coe_sum, Finset.sum_apply, smul_apply, zonalCoeffL2_apply]
  have e : ∀ a, zonalKernel N k w a • sphereCoordinates (sphereL2Clifford G) a =
      ∑ i, sphericalHarmonicEval N k w (zonalBasis N k i) •
        (sphericalHarmonicEval N k a (zonalBasis N k i) •
          sphereCoordinates (sphereL2Clifford G) a) :=
    fun a => by
      rw [zonalKernel_eq_sum (zonalBasis N k) w a, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  simp_rw [e]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => (integral_smul _ _).symm
  · intro i _
    exact (hint i).smul (sphericalHarmonicEval N k w (zonalBasis N k i))

/-- The class of a restricted polynomial is the restriction, almost everywhere. -/
theorem sphereL2Clifford_sphereRestrictL2_ae_eq {N : ℕ} (P : CliffordPolynomial N) :
    sphereL2Clifford (sphereRestrictL2 N P) =ᵐ[sphereMeasure N] sphereRestrict N P := by
  filter_upwards [sphereRestrictL2_ae_eq P] with u h
  rw [sphereL2Clifford, h]
  simp [cliffordEuclideanCoord]

/-- **`Z_k` reproduces `H_k` and annihilates `H_j`, `j ≠ k`**, on `L²` classes. -/
theorem zonalEvalL2_sphereRestrictL2 {N j k : ℕ} {S : CliffordPolynomial N}
    (hS : S ∈ homogeneousHarmonicSubmodule N j) (w : unitSphere N) :
    zonalEvalL2 N k w (sphereRestrictL2 N S) =
      if j = k then euclideanCliffordCoordinateEquiv N (sphereRestrict N S w) else 0 := by
  have hc : sphereIntegral
      (fun η => zonalKernel N k w η • sphereL2Clifford (sphereRestrictL2 N S) η)
      = sphereIntegral (fun η => zonalKernel N k w η • sphereRestrict N S η) :=
    sphereIntegral_congr_ae ((sphereL2Clifford_sphereRestrictL2_ae_eq S).mono fun η h => by
      simp only [h])
  rw [zonalEvalL2_apply, hc]
  split_ifs with hjk
  · subst hjk
    rw [sphereIntegral_zonalKernel_smul_sphereRestrict hS]
  · rw [sphereIntegral_zonalKernel_smul_sphereRestrict_eq_zero hjk hS, map_zero]

/-! ## The kernel `P_{λ²}` -/

/-- **The kernel `P_{λ²}`** [BDSVA, §5 (ii), p. 9], normalized for `dσ`:
`P_{λ²}(rω′, η) = ∑_k (u_k(r)/u_k(1)) Z_k(ω′, η)`, `u_k(r) = r^k α_k(r²)`; for `λ > 0` this is
`σ⁻¹ r^{1−m/2} ∑_k J_{ν_k}(λr)/J_{ν_k}(λ) Ñ(m, k) P_k(m; t)`, the paper's kernel divided by
`A_{m−1} = σ`. -/
def helmholtzPoissonKernel (μ r : ℝ) (ω' η : unitSphere (n + 1)) : ℝ :=
  ∑' k, modeRadialU n μ k r / modeRadialU n μ k 1 * zonalKernel (n + 1) k ω' η

/-- **A summable bound for the terms of `P_{λ²}`**, uniform on `S × S`, `0 ≤ r < 1`. -/
theorem exists_summable_bound_helmholtzPoissonKernel (μ : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : ∃ b : ℕ → ℝ, Summable b ∧ ∀ k (ω' η : unitSphere (n + 1)),
      |modeRadialU n μ k r / modeRadialU n μ k 1 * zonalKernel (n + 1) k ω' η| ≤ b k := by
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  set Sc := fun k => sphericalHarmonicSupConst (n + 1) k
  refine ⟨fun k => |modeRadialU n μ k r / modeRadialU n μ k 1| * Sc k ^ 2, ?_, fun k ω' η => ?_⟩
  · rw [← summable_nat_add_iff k₀]
    have hsum : Summable fun k => 3 * (r ^ k * Sc k ^ 2) := by
      refine Summable.mul_left _ ?_
      have h := summable_succ_pow_mul_pow (n + 1) hr0 hr1
      refine (h.mul_left ((sphereMeasure (n + 1)).real Set.univ)⁻¹).of_nonneg_of_le
        (fun k => by positivity) fun k => ?_
      have hd : (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ) ≤
          ((k : ℝ) + 1) ^ (n + 1) := by
        exact_mod_cast finrank_sphericalHarmonicLp_le (by omega) k
      have hσ : 0 ≤ (sphereMeasure (n + 1)).real Set.univ := ENNReal.toReal_nonneg
      simp only [Sc, sphericalHarmonicSupConst]
      rw [Real.sq_sqrt (by positivity), div_eq_inv_mul]
      calc r ^ k * (((sphereMeasure (n + 1)).real univ)⁻¹ *
            (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ))
          ≤ r ^ k * (((sphereMeasure (n + 1)).real univ)⁻¹ * ((k : ℝ) + 1) ^ (n + 1)) := by
            gcongr
        _ = _ := by ring
    refine (hsum.comp_injective (add_left_injective k₀)).of_nonneg_of_le
      (fun k => by positivity) fun k => ?_
    simp only [Function.comp_apply]
    have hk : k + k₀ ≥ k₀ := by omega
    obtain ⟨-, hr2, -⟩ := hk₀ _ hk (r ^ 2) ⟨by positivity, by nlinarith⟩
    obtain ⟨h1, -, -⟩ := hk₀ _ hk 1 ⟨zero_le_one, le_rfl⟩
    have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n (k + k₀) + 1 by
      linarith [neg_one_lt_besselOrder n (k + k₀)])
    have ha1 : 0 < eigenRadialA n μ (k + k₀) 1 := by
      by_contra h; push Not at h; nlinarith
    rw [modeRadialU_one, abs_div, abs_of_pos ha1, modeRadialU, abs_mul, abs_pow, abs_of_nonneg hr0]
    have hq : |eigenRadialA n μ (k + k₀) (r ^ 2)| / eigenRadialA n μ (k + k₀) 1 ≤ 3 := by
      rw [div_le_iff₀ ha1, ← mul_le_mul_iff_of_pos_left hG]; nlinarith
    calc r ^ (k + k₀) * |eigenRadialA n μ (k + k₀) (r ^ 2)| / eigenRadialA n μ (k + k₀) 1 *
          Sc (k + k₀) ^ 2
        = r ^ (k + k₀) * (|eigenRadialA n μ (k + k₀) (r ^ 2)| / eigenRadialA n μ (k + k₀) 1) *
          Sc (k + k₀) ^ 2 := by ring
      _ ≤ r ^ (k + k₀) * 3 * Sc (k + k₀) ^ 2 := by gcongr
      _ = 3 * (r ^ (k + k₀) * Sc (k + k₀) ^ 2) := by ring
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_zonalKernel_le_supConst k ω' η) (abs_nonneg _)

/-- **`P_{λ²}` converges** for `0 ≤ r < 1`. -/
theorem hasSum_helmholtzPoissonKernel (μ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ω' η : unitSphere (n + 1)) :
    HasSum (fun k => modeRadialU n μ k r / modeRadialU n μ k 1 * zonalKernel (n + 1) k ω' η)
      (helmholtzPoissonKernel μ r ω' η) := by
  obtain ⟨b, hb, hbd⟩ := exists_summable_bound_helmholtzPoissonKernel (n := n) μ hr0 hr1
  exact (Summable.of_norm_bounded hb fun k => by
    rw [Real.norm_eq_abs]; exact hbd k ω' η).hasSum

/-- `Z_k(w, ·)` applied to the boundary value: `∫ Z_k(w, η) F(η) dσ(η) = α_k(1) S_k(w)`. -/
theorem zonalEvalL2_of_hasSum {μ : ℝ} {S : ℕ → CliffordPolynomial (n + 1)}
    (hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k) {F : CliffordSphereL2 (n + 1)}
    (hF : HasSum (fun k => modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (S k)) F) (k : ℕ)
    (w : unitSphere (n + 1)) :
    zonalEvalL2 (n + 1) k w F = modeRadialU n μ k 1 • 𝔈 (sphereRestrict (n + 1) (S k) w) := by
  have h := (zonalEvalL2 (n + 1) k w).hasSum hF
  have h2 : HasSum (fun j => zonalEvalL2 (n + 1) k w
      (modeRadialU n μ j 1 • sphereRestrictL2 (n + 1) (S j)))
      (modeRadialU n μ k 1 • 𝔈 (sphereRestrict (n + 1) (S k) w)) := by
    convert hasSum_single (f := fun j => zonalEvalL2 (n + 1) k w
      (modeRadialU n μ j 1 • sphereRestrictL2 (n + 1) (S j))) k (fun j hj => by
        rw [map_smul, zonalEvalL2_sphereRestrictL2 (hS j)]; simp [hj]) using 1
    rw [map_smul, zonalEvalL2_sphereRestrictL2 (hS k)]
    simp
  exact h.unique h2

/-- **The reproducing property of `P_{λ²}`** [BDSVA, §5 (ii), pp. 9–10]: for `n ≥ 1`, real
`λ ≠ 0` with `α_k(1) ≠ 0` for all `k` (for `λ > 0`: `J_{ν_k}(λ) ≠ 0`,
`besselJ_eq_rpow_mul_normalizedBessel`), `g ∈ h²_λ` with boundary value `F` (the `L²` limit of
the traces), `0 ≤ r < 1` and `ω′ ∈ S^n`: `g(rω′) = ∫ P_{λ²}(rω′, η) F(η) dσ(η)`. -/
theorem IsHelmholtzHardy.eq_sphereIntegral_helmholtzPoissonKernel (hn : 1 ≤ n) {μ : ℝ}
    (hμ : μ ≠ 0) (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : IsHelmholtzHardy μ g)
    {F : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    g (r • 𝔢 w) = sphereIntegral fun η =>
      helmholtzPoissonKernel μ r w η • sphereL2Clifford F η := by
  obtain ⟨S, hS, -, hsum, F₀, hF₀, hT⟩ := hg.exists_expansion hn hμ
  obtain rfl : F = F₀ := tendsto_nhds_unique hF hT
  have hx : euclideanNormSq (r • 𝔢 w) < 1 := by
    rw [euclideanNormSq_smul_euclideanSpaceEquiv]; nlinarith
  have hL := hsum _ hx
  simp only [helmholtzMode_smul_apply μ ((mem_homogeneousHarmonicSubmodule _).1 (hS _)).1,
    map_smul] at hL
  obtain ⟨b, hb, hbd⟩ := exists_summable_bound_helmholtzPoissonKernel (n := n) μ hr0 hr1
  set c := fun k => modeRadialU n μ k r / modeRadialU n μ k 1
  have hR := hasSum_sphereIntegral_mul_of_hasSum (n := n + 1)
    (a := fun k η => (c k * zonalKernel (n + 1) k w η) • (1 : EuclideanCliffordAlgebra (n + 1)))
    (A := fun η => helmholtzPoissonKernel μ r w η • (1 : EuclideanCliffordAlgebra (n + 1)))
    (b := fun k => b k * ‖𝔈 1‖)
    (fun k => by
      simp only [map_smul]
      exact ((continuous_const.mul (continuous_zonalKernel_right k w)).smul continuous_const))
    (hb.mul_right _)
    (fun k η => by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbd k w η) (norm_nonneg _))
    (fun η => by
      simp only [map_smul]
      exact (hasSum_helmholtzPoissonKernel μ hr0 hr1 w η).smul_const _)
    (integrable_sphereCoordinates_sphereL2Clifford F)
  simp only [smul_one_mul] at hR
  apply (𝔈).injective
  refine hL.unique (hR.congr_fun fun k => ?_)
  have e : (fun η => (c k * zonalKernel (n + 1) k w η) • sphereL2Clifford F η) =
      fun η => c k • (zonalKernel (n + 1) k w η • sphereL2Clifford F η) :=
    funext fun η => (smul_smul _ _ _).symm
  rw [e, sphereIntegral_smul, map_smul, ← zonalEvalL2_apply, zonalEvalL2_of_hasSum hS hF₀,
    smul_smul, div_mul_cancel₀ _ (by rw [modeRadialU_one]; exact hJ k)]

/-! ## The converse: sums of Helmholtz modes with controlled coefficients -/

/-- `√(dim H_k/σ) ≤ σ⁻¹ (k + 1)^m + 1`. -/
theorem sphericalHarmonicSupConst_le_inv_mul_add_one (k : ℕ) :
    sphericalHarmonicSupConst (n + 1) k ≤
      ((sphereMeasure (n + 1)).real Set.univ)⁻¹ * ((k : ℝ) + 1) ^ (n + 1) + 1 := by
  set σ := (sphereMeasure (n + 1)).real Set.univ
  have hσ : 0 ≤ σ := ENNReal.toReal_nonneg
  have hd : (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ) ≤ ((k : ℝ) + 1) ^ (n + 1) := by
    exact_mod_cast finrank_sphericalHarmonicLp_le (by omega) k
  set x := (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ) / σ
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1) := by
    simp only [x, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hσ)
  calc sphericalHarmonicSupConst (n + 1) k = Real.sqrt x := rfl
    _ ≤ Real.sqrt ((x + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x + 1 := Real.sqrt_sq (by linarith)
    _ ≤ _ := by linarith

theorem summable_succ_mul_pow_mul_supConst {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable fun k : ℕ => ((k : ℝ) + 1) * (θ ^ k * sphericalHarmonicSupConst (n + 1) k) := by
  set σ := (sphereMeasure (n + 1)).real Set.univ
  refine (((summable_succ_pow_mul_pow (n + 2) hθ0 hθ1).mul_left σ⁻¹).add
    (summable_succ_pow_mul_pow 1 hθ0 hθ1)).of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hθ0 k) (Real.sqrt_nonneg _)))
    fun k => ?_
  have h := sphericalHarmonicSupConst_le_inv_mul_add_one (n := n) k
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  calc ((k : ℝ) + 1) * (θ ^ k * sphericalHarmonicSupConst (n + 1) k)
      ≤ ((k : ℝ) + 1) * (θ ^ k * (σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg hθ0 k)) hk
    _ = _ := by ring

/-- **Normal convergence of modes from a growth bound on the coefficients**: if for every
`ρ < 1`, `‖P_k‖_{L²(S)} ≤ C (k + 1) Γ(ν_k + 1)/ρ^k`, then `∑_k [α_k − x β_k] P_k` converges
normally in the open ball. -/
theorem normalOnUnitBall_diracEigenMode_of_bound {μ : ℝ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hb : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ k, ‖sphereRestrictL2 (n + 1) (P k)‖ ≤
      C * ((k : ℝ) + 1) * Real.Gamma (besselOrder n k + 1) / ρ ^ k) :
    NormalOnUnitBall fun k => diracEigenMode μ k (P k) := by
  intro r hr
  set r' := max r 0 with hr'
  have hr'0 : 0 ≤ r' := le_max_right _ _
  have hr'1 : r' < 1 := max_lt hr one_pos
  set ρ := (r' + 1) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hr'ρ : r' < ρ := by linarith
  set θ := r' / ρ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hρ0).2 hr'ρ
  obtain ⟨Cρ, hCρ⟩ := hb ρ ⟨hρ0, hρ1⟩
  have hCρ0 : 0 ≤ Cρ := by
    have h := (norm_nonneg _).trans (hCρ 0)
    have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n 0 + 1 by
      linarith [neg_one_lt_besselOrder n 0])
    simp only [pow_zero, div_one, CharP.cast_eq_zero, zero_add, mul_one] at h
    exact nonneg_of_mul_nonneg_left h hG
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  set S := fun k => sphericalHarmonicSupConst (n + 1) k
  set A := Cρ * (3 / 2 + C * |μ|)
  have hsmall : ∀ k, ∃ B : ℝ, ∀ x ∈ euclideanClosedBall (0 : EuclideanPoint (n + 1)) r',
      ‖𝔈 (diracEigenMode μ k (P k) x)‖ ≤ B := fun k => by
    obtain ⟨B, hB⟩ := (isCompact_euclideanClosedBall (0 : EuclideanPoint (n + 1))
      r').exists_bound_of_continuousOn
      ((contDiff_diracEigenMode μ k (P k)).continuous.continuousOn)
    exact ⟨B, fun x hx => hB x hx⟩
  choose B hB using hsmall
  refine ⟨fun k => (if k < k₀ then |B k| else 0) + A * (((k : ℝ) + 1) * (θ ^ k * S k)), ?_,
    fun k x hx => ?_⟩
  · refine (summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk => ?_).add
      ((summable_succ_mul_pow_mul_supConst hθ0 hθ1).mul_left A)
    rw [Finset.mem_range] at hk
    simp [hk]
  have hS0 : ∀ k, 0 ≤ S k := fun k => Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := by positivity
  have hxr : euclideanNorm x ≤ r' := hx.trans (le_max_left _ _)
  by_cases hk : k < k₀
  · have h1 := hB k x (by simpa [euclideanClosedBall] using hxr)
    simp only [hk, ite_true]
    have : 0 ≤ A * (((k : ℝ) + 1) * (θ ^ k * S k)) :=
      mul_nonneg hA0 (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hθ0 k) (hS0 k)))
    linarith [le_abs_self (B k)]
  · simp only [hk, ite_false, zero_add]
    push Not at hk
    obtain ⟨u, hu⟩ := exists_polar_unitSphere x
    set s := euclideanNorm x
    have hs0 : 0 ≤ s := euclideanNorm_nonneg x
    rw [hu]
    refine (norm_coord_diracEigenMode_le hC hC0 μ (hP k) s u).trans ?_
    obtain ⟨-, hsa, hsb⟩ := hk₀ k hk (s ^ 2) ⟨by positivity, by nlinarith⟩
    set G := Real.Gamma (besselOrder n k + 1)
    have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
    have hu' : G * |modeRadialU n μ k s| ≤ r' ^ k * (3 / 2) := by
      rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hs0, mul_left_comm]
      exact mul_le_mul (pow_le_pow_left₀ hs0 hxr k) hsa (by positivity) (by positivity)
    have hv' : G * |modeRadialV n μ k s| ≤ |μ| * r' ^ k := by
      rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hs0, mul_left_comm, pow_succ]
      have hs1 : s ≤ 1 := by linarith
      calc s ^ k * s * (G * |eigenRadialB n μ k (s ^ 2)|) ≤ r' ^ k * 1 * |μ| :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ hs0 hxr k) hs1 hs0 (by positivity)) hsb
              (by positivity) (by positivity)
        _ = |μ| * r' ^ k := by ring
    have hPn := hCρ k
    have hθk : θ ^ k = r' ^ k / ρ ^ k := by rw [hθ, div_pow]
    calc (|modeRadialU n μ k s| + C * |modeRadialV n μ k s|) *
          (S k * ‖sphereRestrictL2 (n + 1) (P k)‖)
        ≤ ((3 / 2 + C * |μ|) * r' ^ k / G) * (S k * (Cρ * ((k : ℝ) + 1) * G / ρ ^ k)) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hPn (hS0 k))
            (mul_nonneg (hS0 k) (norm_nonneg _)) (by positivity)
          rw [le_div_iff₀ hG]
          nlinarith
      _ = A * (((k : ℝ) + 1) * (θ ^ k * S k)) := by
          rw [hθk]
          field_simp
          ring

/-- The Laplacian is linear on functions `C²` near the point. -/
theorem smoothLaplacian_add_smul_apply_of_contDiffOn {m : ℕ} {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ContDiffOn ℝ 2 (cliffordCoordinates f) Ω) (hg : ContDiffOn ℝ 2 (cliffordCoordinates g) Ω)
    (a b : ℝ) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    smoothLaplacian (fun y => a • f y + b • g y) x =
      a • smoothLaplacian f x + b • smoothLaplacian g x := by
  set e : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanPoint m :=
    (euclideanSpaceEquiv m).toContinuousLinearMap
  have hx' : e ((euclideanSpaceEquiv m).symm x) ∈ Ω := by simpa [e] using hx
  have hf2 : ContDiffAt ℝ 2 (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv m).symm x) :=
    (hf.contDiffAt (hΩ.mem_nhds hx')).comp _ e.contDiff.contDiffAt
  have hg2 : ContDiffAt ℝ 2 (cliffordCoordinatesL2 g) ((euclideanSpaceEquiv m).symm x) :=
    (hg.contDiffAt (hΩ.mem_nhds hx')).comp _ e.contDiff.contDiffAt
  have e1 : cliffordCoordinatesL2 (fun y => a • f y + b • g y) =
      a • cliffordCoordinatesL2 f + b • cliffordCoordinatesL2 g := by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_add, map_smul]
  simp only [smoothLaplacian, e1]
  have hfa : ContDiffAt ℝ 2 (a • cliffordCoordinatesL2 f) ((euclideanSpaceEquiv m).symm x) :=
    hf2.const_smul a
  have hgb : ContDiffAt ℝ 2 (b • cliffordCoordinatesL2 g) ((euclideanSpaceEquiv m).symm x) :=
    hg2.const_smul b
  rw [hfa.laplacian_add hgb, InnerProductSpace.laplacian_smul a hf2,
    InnerProductSpace.laplacian_smul b hg2]
  simp [map_add, map_smul]

/-- **A smooth eigenfunction for `ν`, `ν² = λ²`, solves `Δ f = −λ² f`** on an open set. -/
theorem smoothLaplacian_eq_of_diracEigen {m : ℕ} {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {μ ν : ℝ} (hν : ν ^ 2 = μ ^ 2) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ContDiffOn ℝ ∞ (cliffordCoordinates f) Ω)
    (hD : EqOn (smoothDirac f) (fun x => ν • f x) Ω) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    smoothLaplacian f x = -(μ ^ 2 • f x) := by
  have h2 : CliffordContDiffOn 2 f Ω := hf.of_le (by norm_cast)
  have h := h2.smoothDirac_smoothDirac_eqOn hΩ hx
  have hev : smoothDirac f =ᶠ[𝓝 x] fun y => ν • f y :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hD
  have hd : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    ((hf.of_le (by norm_cast) : ContDiffOn ℝ 1 _ Ω).differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds hx)
  rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac_const_smul_apply hd, hD hx, smul_smul,
    ← sq, hν, Pi.neg_apply] at h
  rw [h, neg_neg]

/-- Linear combinations of `C^∞` functions are `C^∞`. -/
theorem contDiffOn_add_smul {m : ℕ} {Ω : Set (EuclideanPoint m)}
    {F G : EuclideanPoint m → EuclideanCliffordAlgebra m} (a b : ℝ)
    (hF : ContDiffOn ℝ ∞ (cliffordCoordinates F) Ω)
    (hG : ContDiffOn ℝ ∞ (cliffordCoordinates G) Ω) :
    ContDiffOn ℝ ∞ (cliffordCoordinates fun y => a • F y + b • G y) Ω := by
  have : cliffordCoordinates (fun y => a • F y + b • G y) =
      fun y => a • cliffordCoordinates F y + b • cliffordCoordinates G y := by
    funext y; simp [cliffordCoordinates_apply, map_add, map_smul]
  rw [this]; exact (hF.const_smul a).add (hG.const_smul b)

/-- Fischer's decomposition `S = A + x B` is orthogonal on the sphere:
`‖A‖² + ‖B‖² = ‖S‖²` in `L²(S^n)`, `A ∈ M_{j+1}`, `B ∈ M_j`. -/
theorem norm_sq_add_norm_sq_fischer {j : ℕ} {A B : CliffordPolynomial (n + 1)}
    (hA : A ∈ homogeneousMonogenicSubmodule (n + 1) (j + 1))
    (hB : B ∈ homogeneousMonogenicSubmodule (n + 1) j) :
    ‖sphereRestrictL2 (n + 1) A‖ ^ 2 + ‖sphereRestrictL2 (n + 1) B‖ ^ 2 =
      ‖sphereRestrictL2 (n + 1) (A + polynomialPosition B)‖ ^ 2 := by
  have hO := (Submodule.isOrtho_iff_inner_eq.1
    (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 (n := n + 1) (j + 1) j))
    _ (Submodule.mem_map_of_mem hA) _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  have hO' : inner ℝ (sphereRestrictL2 (n + 1) A)
      (sphereRestrictL2 (n + 1) (polynomialPosition B)) = 0 := hO
  rw [map_add, norm_add_sq_real, hO', mul_zero, add_zero, norm_sphereRestrictL2_polynomialPosition]

theorem gamma_besselOrder_succ (k : ℕ) :
    Real.Gamma (besselOrder n (k + 1) + 1) =
      (besselOrder n k + 1) * Real.Gamma (besselOrder n k + 1) := by
  rw [besselOrder_succ, Real.Gamma_add_one (by linarith [neg_one_lt_besselOrder n k])]

theorem besselOrder_add_one_le (k : ℕ) :
    besselOrder n k + 1 ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
  unfold besselOrder
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **A sum of Helmholtz modes with controlled coefficients is a smooth solution of
`Δ g + λ² g = 0`** in the open unit ball [BDSVA, §5 (ii), p. 8], `λ ≠ 0`: if `S_k` is homogeneous
harmonic of degree `k` and, for every `ρ < 1`, `‖S_k‖_{L²(S)} ≤ C Γ(ν_k + 1)/ρ^k`, then
`∑_k α_k(|x|²) S_k(x)` converges normally and its sum is smooth with `Δ g + λ² g = 0`.  Fischer's
decomposition `S_k = A_k + x B_{k−1}` turns the series into four series of modes of the Dirac
operator with eigenvalues `±λ` (`normalOnUnitBall_diracEigenMode_of_bound`,
`diracEigen_of_normalOnUnitBall`), on whose sums `Δ = −λ²` (`smoothLaplacian_eq_of_diracEigen`). -/
theorem helmholtz_helmholtzModeSum {μ : ℝ} (hμ : μ ≠ 0)
    {S : ℕ → CliffordPolynomial (n + 1)} (hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k)
    (hb : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ k, ‖sphereRestrictL2 (n + 1) (S k)‖ ≤
      C * Real.Gamma (besselOrder n k + 1) / ρ ^ k) :
    NormalOnUnitBall (fun k => helmholtzMode μ k (S k)) ∧
      ContDiffOn ℝ ∞ (cliffordCoordinates (helmholtzModeSum μ S)) {x | euclideanNormSq x < 1} ∧
      EqOn (fun x => smoothLaplacian (helmholtzModeSum μ S) x + μ ^ 2 • helmholtzModeSum μ S x)
        0 {x | euclideanNormSq x < 1} := by
  set Bl : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1}
  have hBl : IsOpen Bl := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  -- Fischer's decomposition
  have h0 : S 0 ∈ homogeneousMonogenicSubmodule (n + 1) 0 :=
    mem_homogeneousMonogenicSubmodule_zero ((mem_homogeneousHarmonicSubmodule _).1 (hS 0)).1
  have hsucc : ∀ j, ∃ A ∈ homogeneousMonogenicSubmodule (n + 1) (j + 1),
      ∃ B ∈ homogeneousMonogenicSubmodule (n + 1) j, S (j + 1) = A + polynomialPosition B := by
    intro j
    have h := hS (j + 1)
    rw [homogeneousHarmonicSubmodule_eq_sup_monogenic_position (by omega)] at h
    obtain ⟨A, hA, z, ⟨B, hB, rfl⟩, he⟩ := Submodule.mem_sup.1 h
    exact ⟨A, hA, B, hB, he.symm⟩
  choose A' hA' Bs hBs hSeq using hsucc
  set A : ℕ → CliffordPolynomial (n + 1) := fun k => Nat.casesOn k (S 0) A'
  have hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k => by
    rcases k with _ | j
    · exact h0
    · exact hA' j
  have hAn : ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ ‖sphereRestrictL2 (n + 1) (S k)‖ := by
    intro k
    rcases k with _ | j
    · exact le_rfl
    · have h := norm_sq_add_norm_sq_fischer (hA' j) (hBs j)
      rw [← hSeq j] at h
      change ‖sphereRestrictL2 (n + 1) (A' j)‖ ≤ _
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by nlinarith [sq_nonneg ‖sphereRestrictL2 (n + 1) (Bs j)‖])
  have hBn : ∀ j, ‖sphereRestrictL2 (n + 1) (Bs j)‖ ≤
      ‖sphereRestrictL2 (n + 1) (S (j + 1))‖ := by
    intro j
    have h := norm_sq_add_norm_sq_fischer (hA' j) (hBs j)
    rw [← hSeq j] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by nlinarith [sq_nonneg ‖sphereRestrictL2 (n + 1) (A' j)‖])
  -- growth bounds
  have hbA : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤
      C * ((k : ℝ) + 1) * Real.Gamma (besselOrder n k + 1) / ρ ^ k := fun ρ hρ => by
    obtain ⟨C, hC⟩ := hb ρ hρ
    refine ⟨|C|, fun k => (hAn k).trans ((hC k).trans ?_)⟩
    have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by
      linarith [neg_one_lt_besselOrder n k])
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hρk : 0 < ρ ^ k := pow_pos hρ.1 k
    have hC' : C ≤ |C| * ((k : ℝ) + 1) :=
      (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hk)
    gcongr
  have hbB : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ j, ‖sphereRestrictL2 (n + 1) (Bs j)‖ ≤
      C * ((j : ℝ) + 1) * Real.Gamma (besselOrder n j + 1) / ρ ^ j := fun ρ hρ => by
    obtain ⟨C, hC⟩ := hb ρ hρ
    refine ⟨|C| * ((n : ℝ) + 1) / ρ, fun j => (hBn j).trans ((hC (j + 1)).trans ?_)⟩
    have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n j + 1 by
      linarith [neg_one_lt_besselOrder n j])
    rw [gamma_besselOrder_succ, pow_succ]
    have h1 := besselOrder_add_one_le (n := n) j
    have hρj : 0 < ρ ^ j := pow_pos hρ.1 j
    have hC' : C ≤ |C| := le_abs_self C
    have hν : 0 < besselOrder n j + 1 := by linarith [neg_one_lt_besselOrder n j]
    have e : |C| * ((n : ℝ) + 1) / ρ * ((j : ℝ) + 1) * Real.Gamma (besselOrder n j + 1) / ρ ^ j
        = |C| * (((n : ℝ) + 1) * ((j : ℝ) + 1)) * Real.Gamma (besselOrder n j + 1) /
          (ρ ^ j * ρ) := by
      field_simp
    rw [e]
    have hρ0 := hρ.1
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc C * ((besselOrder n j + 1) * Real.Gamma (besselOrder n j + 1))
        ≤ |C| * ((besselOrder n j + 1) * Real.Gamma (besselOrder n j + 1)) := by gcongr
      _ ≤ |C| * (((n : ℝ) + 1) * ((j : ℝ) + 1) * Real.Gamma (besselOrder n j + 1)) := by
          gcongr
      _ = |C| * (((n : ℝ) + 1) * ((j : ℝ) + 1)) * Real.Gamma (besselOrder n j + 1) := by ring
  have hN1 := normalOnUnitBall_diracEigenMode_of_bound (μ := μ) hA hbA
  have hN2 := normalOnUnitBall_diracEigenMode_of_bound (μ := -μ) hA hbA
  have hN3 := normalOnUnitBall_diracEigenMode_of_bound (μ := -μ) hBs hbB
  have hN4 := normalOnUnitBall_diracEigenMode_of_bound (μ := μ) hBs hbB
  -- the terms through the modes
  set T1 := fun k x => 𝔈 (diracEigenMode μ k (A k) x)
  set T2 := fun k x => 𝔈 (diracEigenMode (-μ) k (A k) x)
  set T3 := fun k x => 𝔈 (diracEigenMode (-μ) k (Bs k) x)
  set T4 := fun k x => 𝔈 (diracEigenMode μ k (Bs k) x)
  have key : ∀ k x, 𝔈 (helmholtzMode μ k (S k) x) = (1 / 2 : ℝ) • (T1 k x + T2 k x) +
      shiftNat (fun j => (1 / μ) • (T3 j x - T4 j x)) k := fun k x => by
    rcases k with _ | j
    · simp only [shiftNat, add_zero, T1, T2]
      rw [show S 0 = A 0 from rfl, helmholtzMode_eq_diracEigenMode, map_smul, map_add]
    · simp only [shiftNat, T1, T2, T3, T4]
      have e : helmholtzMode μ (j + 1) (S (j + 1)) x = helmholtzMode μ (j + 1) (A (j + 1)) x +
          helmholtzMode μ (j + 1) (polynomialPosition (Bs j)) x := by
        rw [hSeq j]
        have := helmholtzMode_add_smul μ (j + 1) 1 1 (A' j) (polynomialPosition (Bs j)) x
        simpa using this
      rw [e, helmholtzMode_eq_diracEigenMode, helmholtzMode_polynomialPosition hμ, map_add,
        map_smul, map_smul, map_sub, map_add]
  -- normal convergence
  have hN : NormalOnUnitBall fun k => helmholtzMode μ k (S k) := by
    intro r hr
    obtain ⟨M1, hM1s, hM1⟩ := hN1 r hr
    obtain ⟨M2, hM2s, hM2⟩ := hN2 r hr
    obtain ⟨M3, hM3s, hM3⟩ := hN3 r hr
    obtain ⟨M4, hM4s, hM4⟩ := hN4 r hr
    refine ⟨fun k => (1 / 2) * (M1 k + M2 k) + shiftNat (fun j => |1 / μ| * (M3 j + M4 j)) k,
      ((hM1s.add hM2s).mul_left _).add (summable_shiftNat ((hM3s.add hM4s).mul_left _)),
      fun k x hx => ?_⟩
    rw [key]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (hM1 k x hx) (hM2 k x hx))) (by norm_num)
    · rcases k with _ | j
      · simp [shiftNat]
      · simp only [shiftNat]
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (hM3 j x hx) (hM4 j x hx))) (abs_nonneg _)
  -- the sums of the four series
  obtain ⟨hs1, hD1⟩ := diracEigen_of_normalOnUnitBall hA hN1
  obtain ⟨hs2, hD2⟩ := diracEigen_of_normalOnUnitBall hA hN2
  obtain ⟨hs3, hD3⟩ := diracEigen_of_normalOnUnitBall hBs hN3
  obtain ⟨hs4, hD4⟩ := diracEigen_of_normalOnUnitBall hBs hN4
  set f1 := diracEigenModeSum μ A
  set f2 := diracEigenModeSum (-μ) A
  set f3 := diracEigenModeSum (-μ) Bs
  set f4 := diracEigenModeSum μ Bs
  set u := fun y => (1 / 2 : ℝ) • f1 y + (1 / 2 : ℝ) • f2 y
  set v := fun y => (1 / μ) • f3 y + (-(1 / μ)) • f4 y
  have hsum : ∀ x ∈ Bl, helmholtzModeSum μ S x = (1 : ℝ) • u x + (1 : ℝ) • v x := by
    intro x hx
    have hx' : euclideanNormSq x < 1 := hx
    have hxr : euclideanNorm x < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hx')
    have hsm : ∀ {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
        NormalOnUnitBall F → Summable fun k => 𝔈 (F k x) := fun hN' => by
      obtain ⟨M, hMs, hM⟩ := hN' _ hxr
      exact Summable.of_norm_bounded hMs fun k => hM k x le_rfl
    have h0 := (((hsm hN1).hasSum.add (hsm hN2).hasSum).const_smul (1 / 2 : ℝ)).add
      (hasSum_shiftNat (((hsm hN3).hasSum.sub (hsm hN4).hasSum).const_smul (1 / μ)))
    have h : HasSum (fun k => 𝔈 (helmholtzMode μ k (S k) x))
        ((1 / 2 : ℝ) • (∑' k, T1 k x + ∑' k, T2 k x) +
          (1 / μ) • (∑' k, T3 k x - ∑' k, T4 k x)) := by
      convert h0 using 1
      funext k
      rw [key]
    apply (𝔈).injective
    rw [helmholtzModeSum, LinearEquiv.apply_symm_apply, h.tsum_eq]
    simp only [u, v, f1, f2, f3, f4, diracEigenModeSum, map_add, map_smul,
      LinearEquiv.apply_symm_apply, T1, T2, T3, T4]
    module
  have hev : ∀ x ∈ Bl, helmholtzModeSum μ S =ᶠ[𝓝 x] fun y => (1 : ℝ) • u y + (1 : ℝ) • v y :=
    fun x hx => Filter.eventuallyEq_of_mem (hBl.mem_nhds hx) hsum
  have hc1 : ContDiffOn ℝ ∞ (cliffordCoordinates f1) Bl := hs1
  have hc2 : ContDiffOn ℝ ∞ (cliffordCoordinates f2) Bl := hs2
  have hc3 : ContDiffOn ℝ ∞ (cliffordCoordinates f3) Bl := hs3
  have hc4 : ContDiffOn ℝ ∞ (cliffordCoordinates f4) Bl := hs4
  have hu := contDiffOn_add_smul (1 / 2) (1 / 2) hc1 hc2
  have hv := contDiffOn_add_smul (1 / μ) (-(1 / μ)) hc3 hc4
  have huv := contDiffOn_add_smul 1 1 hu hv
  have hΔ : ∀ {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (ν : ℝ),
      ν ^ 2 = μ ^ 2 → ContDiffOn ℝ ∞ (cliffordCoordinates F) Bl →
      EqOn (smoothDirac F) (fun x => ν • F x) Bl →
      ∀ x ∈ Bl, smoothLaplacian F x = -(μ ^ 2 • F x) := fun ν hν hF hD x hx =>
    smoothLaplacian_eq_of_diracEigen hBl hν hF hD hx
  have hΔlin : ∀ {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (a b : ℝ),
      ContDiffOn ℝ ∞ (cliffordCoordinates F) Bl → ContDiffOn ℝ ∞ (cliffordCoordinates G) Bl →
      (∀ x ∈ Bl, smoothLaplacian F x = -(μ ^ 2 • F x)) →
      (∀ x ∈ Bl, smoothLaplacian G x = -(μ ^ 2 • G x)) →
      ∀ x ∈ Bl, smoothLaplacian (fun y => a • F y + b • G y) x =
        -(μ ^ 2 • (a • F x + b • G x)) := fun a b hF hG hΔF hΔG x hx => by
    rw [smoothLaplacian_add_smul_apply_of_contDiffOn hBl (hF.of_le (by norm_cast))
      (hG.of_le (by norm_cast)) a b hx, hΔF x hx, hΔG x hx]
    module
  have hΔu := hΔlin (1 / 2) (1 / 2) hc1 hc2 (hΔ μ rfl hc1 hD1) (hΔ (-μ) (by ring) hc2 hD2)
  have hΔv := hΔlin (1 / μ) (-(1 / μ)) hc3 hc4 (hΔ (-μ) (by ring) hc3 hD3)
    (hΔ μ rfl hc4 hD4)
  have hΔuv := hΔlin 1 1 hu hv hΔu hΔv
  refine ⟨hN, huv.congr fun x hx => ?_, fun x hx => ?_⟩
  · rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hsum x hx]
  simp only [Pi.zero_apply]
  rw [smoothLaplacian_congr_of_eventuallyEq (hev x hx), hΔuv x hx, hsum x hx, neg_add_cancel]

/-- **The converse of the expansion** [BDSVA, §5 (ii), p. 8], `λ ≠ 0`: a series
`∑_k α_k(|x|²) S_k(x)`, `S_k` homogeneous harmonic of degree `k`, converging normally in the open
unit ball has a smooth sum with `Δ g + λ² g = 0` there.  On `|x| = ρ` the `k`-th term is
`u_k(ρ) S_k(ω)` with `|u_k(ρ)| ≥ ρ^k/(2Γ(ν_k + 1))` for large `k` (`exists_eigenRadial_bound`), so
the normal bound gives `‖S_k‖_{L²(S)} = O(Γ(ν_k + 1)/ρ^k)`, the hypothesis of
`helmholtz_helmholtzModeSum`. -/
theorem helmholtz_of_normalOnUnitBall {μ : ℝ} (hμ : μ ≠ 0)
    {S : ℕ → CliffordPolynomial (n + 1)} (hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => helmholtzMode μ k (S k)) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (helmholtzModeSum μ S)) {x | euclideanNormSq x < 1} ∧
      EqOn (fun x => smoothLaplacian (helmholtzModeSum μ S) x + μ ^ 2 • helmholtzModeSum μ S x)
        0 {x | euclideanNormSq x < 1} := by
  refine (helmholtz_helmholtzModeSum hμ hS fun ρ hρ => ?_).2
  obtain ⟨M, hMs, hM⟩ := hN ρ hρ.2
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  set L := ‖sphereContinuousL2 (n + 1)‖
  set G : ℕ → ℝ := fun k => Real.Gamma (besselOrder n k + 1)
  have hG : ∀ k, 0 < G k := fun k =>
    Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  have hnorm : ∀ u : unitSphere (n + 1), euclideanNorm (ρ • 𝔢 u) ≤ ρ := fun u => by
    rw [euclideanNorm_smul_euclideanSpaceEquiv hρ.1.le]
  have hM0 : ∀ k, 0 ≤ M k := fun k =>
    (norm_nonneg _).trans (hM k _ (hnorm ⟨EuclideanSpace.single 0 1, by simp⟩))
  set T := ∑' k, M k
  have hMT : ∀ k, M k ≤ T := fun k => hMs.le_tsum k fun j _ => hM0 j
  have hρk : ∀ k, 0 < ρ ^ k := fun k => pow_pos hρ.1 k
  refine ⟨2 * L * T + ∑ j ∈ Finset.range k₀, ‖sphereRestrictL2 (n + 1) (S j)‖ * ρ ^ j / G j,
    fun k => ?_⟩
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range k₀, ‖sphereRestrictL2 (n + 1) (S j)‖ * ρ ^ j / G j :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (norm_nonneg _) (hρk j).le) (hG j).le
  have hL0 : 0 ≤ L := norm_nonneg (sphereContinuousL2 (n + 1))
  have hT0 : 0 ≤ T := tsum_nonneg hM0
  set C := 2 * L * T + ∑ j ∈ Finset.range k₀, ‖sphereRestrictL2 (n + 1) (S j)‖ * ρ ^ j / G j
  have key : ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k / G k ≤ C := by
    by_cases hk : k < k₀
    · have h1 := Finset.single_le_sum
        (f := fun j => ‖sphereRestrictL2 (n + 1) (S j)‖ * ρ ^ j / G j)
        (fun j _ => div_nonneg (mul_nonneg (norm_nonneg _) (hρk j).le) (hG j).le)
        (Finset.mem_range.2 hk)
      have : 0 ≤ 2 * L * T := by positivity
      linarith
    · push Not at hk
      obtain ⟨ha, -, -⟩ := hk₀ k hk (ρ ^ 2) ⟨by positivity, by nlinarith [hρ.1, hρ.2]⟩
      have hSu : ∀ u, ‖𝔈 (sphereRestrict (n + 1) (S k) u)‖ ≤ 2 * G k * M k / ρ ^ k := fun u => by
        have h1 : ‖𝔈 (helmholtzMode μ k (S k) (ρ • 𝔢 u))‖ ≤ M k := hM k _ (hnorm u)
        rw [helmholtzMode_smul_apply μ ((mem_homogeneousHarmonicSubmodule _).1 (hS k)).1,
          map_smul, norm_smul, Real.norm_eq_abs, modeRadialU, abs_mul, abs_pow,
          abs_of_pos hρ.1] at h1
        rw [le_div_iff₀ (hρk k)]
        have h2 : 1 / 2 ≤ G k * |eigenRadialA n μ k (ρ ^ 2)| := ha.trans (le_abs_self _ |>.trans
          (by rw [abs_mul, abs_of_pos (hG k)]))
        have h3 := norm_nonneg (𝔈 (sphereRestrict (n + 1) (S k) u))
        have e1 := mul_le_mul_of_nonneg_left h1 (hG k).le
        have e2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (hρk k).le h3)
        nlinarith
      have h1 := norm_sphereRestrictL2_le (S k)
        (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hG k).le) (hM0 k)) (hρk k).le) hSu
      rw [div_le_iff₀ (hG k)]
      have h4 : L * (2 * G k * M k / ρ ^ k) * ρ ^ k = 2 * L * M k * G k := by
        have := (hρk k).ne'
        field_simp
      calc ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k ≤ L * (2 * G k * M k / ρ ^ k) * ρ ^ k :=
            mul_le_mul_of_nonneg_right h1 (hρk k).le
        _ = 2 * L * M k * G k := h4
        _ ≤ C * G k := by
            have := hG k
            have := mul_le_mul_of_nonneg_left (hMT k) (by positivity : (0 : ℝ) ≤ 2 * L)
            nlinarith
  have hGk := hG k
  have hρ0 := hρk k
  calc ‖sphereRestrictL2 (n + 1) (S k)‖
      = ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k / G k * (G k / ρ ^ k) := by field_simp
    _ ≤ C * (G k / ρ ^ k) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = C * Real.Gamma (besselOrder n k + 1) / ρ ^ k := by ring

/-! ## The formal limit `λ → 0` and the hypothesis `J_{ν_k}(λ) ≠ 0` -/

/-- **At `λ = 0` the kernel is the Poisson kernel** [BDSVA, §5 (ii), p. 10]:
`P_0(rω′, η) = ∑_k r^k Z_k(ω′, η) = (1 − r²)/(σ |rω′ − η|^m)` (`hasSum_pow_mul_zonalKernel`);
the paper's formal limit `λ → 0`. -/
theorem helmholtzPoissonKernel_zero (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    helmholtzPoissonKernel 0 r w η = poissonKernel (n + 1) r w η := by
  have hc : ∀ k s, eigenRadialA n 0 k s = (Real.Gamma (besselOrder n k + 1))⁻¹ := fun k s => by
    simp [eigenRadialA, normalizedBessel_zero (neg_one_lt_besselOrder n k)]
  have hG : ∀ k, (Real.Gamma (besselOrder n k + 1))⁻¹ ≠ 0 := fun k =>
    inv_ne_zero (Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])).ne'
  have h := hasSum_pow_mul_zonalKernel (n := n + 1) (by omega) w η
    (show |r| < 1 by rwa [abs_of_nonneg hr0])
  rw [helmholtzPoissonKernel, ← h.tsum_eq]
  congr 1
  funext k
  simp only [modeRadialU, hc, one_pow, one_mul]
  rw [mul_div_cancel_right₀ _ (hG k)]

/-- **The hypothesis `J_{ν_k}(λ) ≠ 0` is necessary** [BDSVA, §5 (ii), p. 8]: if `α_k(1) = 0`
for some `k`, then `g(x) = α_k(|x|²) P(x)`, `P ≠ 0` in `M_k ⊆ H_k`, is a nonzero element of
`h²_λ` whose traces tend to `0` in `L²(S^n)`, so the sphere pairing `∫ ḡ g` is not an inner
product on `h²_λ`. -/
theorem exists_isHelmholtzHardy_tendsto_zero (hn : 1 ≤ n) {μ : ℝ} {k : ℕ}
    (hk : eigenRadialA n μ k 1 = 0) :
    ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsHelmholtzHardy μ g ∧
      (∃ x, euclideanNormSq x < 1 ∧ g x ≠ 0) ∧ Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨P, hP, hP0⟩ := (Submodule.ne_bot_iff _).1
    (homogeneousMonogenicSubmodule_ne_bot (n := n + 1) (by omega) k)
  have hH := mem_homogeneousHarmonicSubmodule_of_monogenic hP
  have hPh := ((mem_homogeneousHarmonicSubmodule _).1 hH).1
  set g := helmholtzMode μ k P
  have hs := cliffordSmooth_helmholtzMode μ k P
  have hslice : ∀ R, hardySlice g R = modeRadialU n μ k R • sphereRestrictL2 (n + 1) P :=
    hardySlice_helmholtzMode μ hPh
  have hT : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun R => modeRadialU n μ k R • sphereRestrictL2 (n + 1) P) (𝓝 1)
        (𝓝 (modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) P)) :=
      ((continuous_modeRadialU μ k).smul continuous_const).tendsto 1
    rw [modeRadialU_one, hk, zero_smul] at h
    exact (h.mono_left nhdsWithin_le_nhds).congr fun R => (hslice R).symm
  refine ⟨g, ⟨(hs.of_le (by norm_cast)).contDiffOn, fun x _ => ?_, 0, ?_⟩, ?_, hT⟩
  · simp only [Pi.zero_apply]
    rw [smoothLaplacian_helmholtzMode μ hH, neg_add_cancel]
  · have h : Tendsto (fun R => 2 ^ (n + 1) * ‖hardySlice g R‖ ^ 2) (𝓝[<] 1)
        (𝓝 (2 ^ (n + 1) * ‖(0 : CliffordSphereL2 (n + 1))‖ ^ 2)) :=
      ((hT.norm).pow 2).const_mul _
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h
    refine h.congr fun R => ?_
    exact (ballSphereNormSq_eq (continuous_trace_helmholtzMode μ k P R)).symm
  · -- a point where `g ≠ 0`
    obtain ⟨w, hw⟩ : ∃ w, sphereRestrict (n + 1) P w ≠ 0 := by
      by_contra h
      push Not at h
      exact hP0 (eq_zero_of_sphereRestrict_eq_zero (by omega) hPh (funext h))
    have hα : Tendsto (fun R : ℝ => eigenRadialA n μ k (R ^ 2)) (𝓝 0)
        (𝓝 (eigenRadialA n μ k (0 ^ 2))) :=
      ((contDiff_eigenRadialA μ k).continuous.comp (continuous_pow 2)).tendsto 0
    have hα0 : 0 < eigenRadialA n μ k (0 ^ 2) := by
      simp only [eigenRadialA, zero_pow two_ne_zero, mul_zero,
        normalizedBessel_zero (neg_one_lt_besselOrder n k)]
      exact inv_pos.2 (Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k]))
    obtain ⟨ε, hε, hεα⟩ := Metric.eventually_nhds_iff.1 (hα.eventually (lt_mem_nhds hα0))
    set R := min (ε / 2) (1 / 2)
    have hR0 : 0 < R := by positivity
    have hR1 : R ≤ 1 / 2 := min_le_right _ _
    have hRε : dist R 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hR0]
      linarith [min_le_left (ε / 2) (1 / 2)]
    refine ⟨R • 𝔢 w, by rw [euclideanNormSq_smul_euclideanSpaceEquiv]; nlinarith, ?_⟩
    show helmholtzMode μ k P (R • 𝔢 w) ≠ 0
    rw [helmholtzMode_smul_apply μ hPh, modeRadialU]
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ hR0.ne') (hεα hRε).ne') hw

/-! ## The kernel `P_{λ²}(x, ·)` is a boundary value of `h²_λ` -/

/-- `|u_k(r)| ≤ 3 r^k u_k(1)` and `u_k(1) > 0` for `k` large and `0 ≤ r ≤ 1`. -/
theorem exists_abs_modeRadialU_le (μ : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < modeRadialU n μ k 1 ∧
    1 / 2 ≤ Real.Gamma (besselOrder n k + 1) * modeRadialU n μ k 1 ∧
    ∀ r ∈ Icc (0 : ℝ) 1, |modeRadialU n μ k r| ≤ 3 * r ^ k * modeRadialU n μ k 1 := by
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨h1, -, -⟩ := hk₀ k hk 1 ⟨zero_le_one, le_rfl⟩
  have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by
    linarith [neg_one_lt_besselOrder n k])
  have ha1 : 0 < eigenRadialA n μ k 1 := by
    by_contra h; push Not at h; nlinarith
  rw [modeRadialU_one]
  refine ⟨ha1, h1, fun r hr => ?_⟩
  obtain ⟨-, hr2, -⟩ := hk₀ k hk (r ^ 2) ⟨by positivity, by nlinarith [hr.1, hr.2]⟩
  rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hr.1]
  have hq : |eigenRadialA n μ k (r ^ 2)| ≤ 3 * eigenRadialA n μ k 1 := by
    rw [← mul_le_mul_iff_of_pos_left hG]; nlinarith
  calc r ^ k * |eigenRadialA n μ k (r ^ 2)| ≤ r ^ k * (3 * eigenRadialA n μ k 1) :=
        mul_le_mul_of_nonneg_left hq (pow_nonneg hr.1 k)
    _ = _ := by ring

/-- The zonal polynomial of degree `k` with pole `w`, as a Clifford polynomial. -/
def zonalCliffordPolynomial (k : ℕ) (w : unitSphere (n + 1)) : CliffordPolynomial (n + 1) :=
  CliffordPolynomial.ofMvPolynomial (zonalPolynomial (n + 1) k w)

theorem zonalCliffordPolynomial_mem (k : ℕ) (w : unitSphere (n + 1)) :
    zonalCliffordPolynomial k w ∈ homogeneousHarmonicSubmodule (n + 1) k := by
  obtain ⟨h₁, h₂⟩ := (mem_scalarHarmonicSubmodule _).1 (zonalPolynomial_mem k w)
  exact (mem_homogeneousHarmonicSubmodule _).2 ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous
    h₁, (polynomialHarmonic_ofMvPolynomial_iff _).2 h₂⟩

theorem sphereRestrict_zonalCliffordPolynomial (k : ℕ) (w η : unitSphere (n + 1)) :
    sphereRestrict (n + 1) (zonalCliffordPolynomial k w) η =
      zonalKernel (n + 1) k w η • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  rw [zonalCliffordPolynomial, sphereRestrict_ofMvPolynomial, scalarSphereRestrict_zonalPolynomial,
    zonalKernel_comm, Algebra.algebraMap_eq_smul_one]

/-- `‖Z_k(w, ·)‖_{L²(S)} ≤ K (dim H_k/σ)`, `K` independent of `k`. -/
theorem exists_norm_sphereRestrictL2_zonal_le : ∃ K, 0 ≤ K ∧ ∀ k (w : unitSphere (n + 1)),
    ‖sphereRestrictL2 (n + 1) (zonalCliffordPolynomial k w)‖ ≤
      K * sphericalHarmonicSupConst (n + 1) k ^ 2 := by
  refine ⟨‖sphereContinuousL2 (n + 1)‖ * ‖𝔈 1‖, by positivity, fun k w => ?_⟩
  rw [sphereRestrictL2, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, mul_assoc]
  refine ((sphereContinuousL2 (n + 1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
    (norm_nonneg _))
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun η => ?_
  rw [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_zonalCliffordPolynomial,
    map_smul, norm_smul,
    Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_zonalKernel_le_supConst k w η) (norm_nonneg _)

theorem sphericalHarmonicSupConst_sq_le (k : ℕ) :
    sphericalHarmonicSupConst (n + 1) k ^ 2 ≤
      ((sphereMeasure (n + 1)).real Set.univ)⁻¹ * ((k : ℝ) + 1) ^ (n + 1) := by
  have hσ : 0 ≤ (sphereMeasure (n + 1)).real Set.univ := ENNReal.toReal_nonneg
  have hd : (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ) ≤ ((k : ℝ) + 1) ^ (n + 1) := by
    exact_mod_cast finrank_sphericalHarmonicLp_le (by omega) k
  rw [sphericalHarmonicSupConst, Real.sq_sqrt (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hσ)

/-- **`P_{λ²}(rω′, ·)` is the boundary value of an element of `h²_λ`** [BDSVA, §5 (ii), p. 10,
"`P_{λ²}` belongs to `h²_λ`"], read for fixed `x = rω′` in the ball and the second variable on
the sphere: under `α_k(1) ≠ 0` for all `k`, `n ≥ 1`, `λ ≠ 0`, the function
`y ↦ ∑_k α_k(|y|²) (u_k(r)/u_k(1)²) Z_k(y, ω′)` (`Z_k(·, ω′)` extended homogeneously) is in
`h²_λ`, and its traces converge in `L²(S^n)` to `η ↦ P_{λ²}(rω′, η)`.  Together with
`IsHelmholtzHardy.eq_sphereIntegral_helmholtzPoissonKernel`, `P_{λ²}(x, ·)` is the reproducing
element of `x` for the sphere pairing. -/
theorem exists_isHelmholtzHardy_tendsto_helmholtzPoissonKernel {μ : ℝ}
    (hμ : μ ≠ 0) (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : unitSphere (n + 1)) :
    ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsHelmholtzHardy μ g ∧
      ∃ F : CliffordSphereL2 (n + 1), Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) ∧
        sphereL2Clifford F =ᵐ[sphereMeasure (n + 1)]
          fun η => helmholtzPoissonKernel μ r w η • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  set u := fun k R => modeRadialU n μ k R with hudef
  have hu1 : ∀ k, u k 1 ≠ 0 := fun k => by simp only [u]; rw [modeRadialU_one]; exact hJ k
  set S : ℕ → CliffordPolynomial (n + 1) := fun k =>
    (u k r / u k 1 ^ 2) • zonalCliffordPolynomial k w
  have hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k := fun k =>
    Submodule.smul_mem _ _ (zonalCliffordPolynomial_mem k w)
  obtain ⟨K, hK0, hK⟩ := exists_norm_sphereRestrictL2_zonal_le (n := n)
  obtain ⟨k₀, hk₀⟩ := exists_abs_modeRadialU_le (n := n) μ
  set σ := (sphereMeasure (n + 1)).real Set.univ
  have hσ : 0 ≤ σ := ENNReal.toReal_nonneg
  set Sc := fun k => sphericalHarmonicSupConst (n + 1) k
  have hSc : ∀ k, Sc k ^ 2 ≤ σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1) := fun k =>
    sphericalHarmonicSupConst_sq_le k
  have hSn : ∀ k, ‖sphereRestrictL2 (n + 1) (S k)‖ ≤ |u k r / u k 1 ^ 2| * (K * Sc k ^ 2) :=
    fun k => by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hK k w) (abs_nonneg _)
  have hratio : ∀ k ≥ k₀, |u k r / u k 1 ^ 2| ≤ 3 * r ^ k / u k 1 := fun k hk => by
    obtain ⟨h1, -, h2⟩ := hk₀ k hk
    rw [abs_div, abs_of_pos (pow_pos h1 2), div_le_div_iff₀ (pow_pos h1 2) h1]
    have := h2 r ⟨hr0, hr1.le⟩
    nlinarith
  have hSnk : ∀ k ≥ k₀, ‖sphereRestrictL2 (n + 1) (S k)‖ ≤
      3 * r ^ k / u k 1 * (K * (σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1))) := fun k hk => by
    obtain ⟨h1, -, -⟩ := hk₀ k hk
    refine (hSn k).trans (mul_le_mul (hratio k hk) (mul_le_mul_of_nonneg_left (hSc k) hK0)
      (by positivity) (by positivity))
  -- the growth bound
  have hb : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ k, ‖sphereRestrictL2 (n + 1) (S k)‖ ≤
      C * Real.Gamma (besselOrder n k + 1) / ρ ^ k := fun ρ hρ => by
    have hrρ0 : 0 ≤ r * ρ := mul_nonneg hr0 hρ.1.le
    have hrρ1 : r * ρ < 1 := by nlinarith [hρ.1, hρ.2]
    have hsum := summable_succ_pow_mul_pow (n + 1) hrρ0 hrρ1
    set T := 6 * K * σ⁻¹ * ∑' k : ℕ, ((k : ℝ) + 1) ^ (n + 1) * (r * ρ) ^ k
    set C₀ := ∑ k ∈ Finset.range k₀,
      ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k / Real.Gamma (besselOrder n k + 1)
    have hGj : ∀ j, 0 < Real.Gamma (besselOrder n j + 1) := fun j =>
      Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n j])
    have hterm : ∀ j, 0 ≤ ‖sphereRestrictL2 (n + 1) (S j)‖ * ρ ^ j /
        Real.Gamma (besselOrder n j + 1) := fun j =>
      div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.1.le j)) (hGj j).le
    refine ⟨C₀ + T, fun k => ?_⟩
    have hG := hGj k
    have hρk := pow_pos hρ.1 k
    rw [le_div_iff₀ hρk, ← div_le_iff₀ hG]
    have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ => hterm j
    have hT : 0 ≤ T := by
      have : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ (n + 1) * (r * ρ) ^ k :=
        tsum_nonneg fun k => mul_nonneg (by positivity) (pow_nonneg hrρ0 k)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (inv_nonneg.2 hσ)) this
    by_cases hk : k < k₀
    · have := Finset.single_le_sum (f := fun k => ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k /
        Real.Gamma (besselOrder n k + 1)) (fun j _ => hterm j) (Finset.mem_range.2 hk)
      linarith
    · push Not at hk
      obtain ⟨h1, hhalf, -⟩ := hk₀ k hk
      have hle := hsum.le_tsum k (fun j _ => mul_nonneg (by positivity) (pow_nonneg hrρ0 j))
      have h2 : 1 / u k 1 ≤ 2 * Real.Gamma (besselOrder n k + 1) := by
        rw [div_le_iff₀ h1]
        linarith
      calc ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k / Real.Gamma (besselOrder n k + 1)
          ≤ 3 * r ^ k / u k 1 * (K * (σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1))) * ρ ^ k /
              Real.Gamma (besselOrder n k + 1) := by
            gcongr; exact hSnk k hk
        _ = 3 * (1 / u k 1) / Real.Gamma (besselOrder n k + 1) * K * σ⁻¹ *
              (((k : ℝ) + 1) ^ (n + 1) * (r * ρ) ^ k) := by
            rw [mul_pow]; ring
        _ ≤ 3 * (2 * Real.Gamma (besselOrder n k + 1)) / Real.Gamma (besselOrder n k + 1) * K *
              σ⁻¹ * (∑' j : ℕ, ((j : ℝ) + 1) ^ (n + 1) * (r * ρ) ^ j) := by
            gcongr
        _ = T := by field_simp; ring
        _ ≤ C₀ + T := le_add_of_nonneg_left hC₀
  obtain ⟨hN, hsm, hΔ⟩ := helmholtz_helmholtzModeSum hμ hS hb
  -- the energy is bounded
  obtain ⟨k₁, K', hK', hK'k⟩ := exists_modeRadialU_sq_le (n := n) μ
  set k₂ := max k₀ k₁
  have hbs : Summable fun k => K' k * ‖sphereRestrictL2 (n + 1) (S k)‖ ^ 2 := by
    rw [← summable_nat_add_iff k₂]
    have hsum := summable_succ_pow_mul_pow (2 * (n + 1)) (sq_nonneg r)
      (by nlinarith : r ^ 2 < 1)
    refine ((hsum.comp_injective (add_left_injective k₂)).mul_left
      (81 * K ^ 2 * σ⁻¹ ^ 2)).of_nonneg_of_le (fun k => mul_nonneg (by
        have := hK' (k + k₂) 0 ⟨le_rfl, zero_le_one⟩; nlinarith [sq_nonneg
          (modeRadialU n μ (k + k₂) 0)]) (by positivity)) fun k => ?_
    simp only [Function.comp_apply]
    have hk0 : k + k₂ ≥ k₀ := by omega
    have hk1 : k + k₂ ≥ k₁ := by omega
    obtain ⟨h1, -, -⟩ := hk₀ _ hk0
    rw [hK'k _ hk1]
    have h3 := hSnk _ hk0
    have hn0 := norm_nonneg (sphereRestrictL2 (n + 1) (S (k + k₂)))
    set a := u (k + k₂) 1
    set N := ‖sphereRestrictL2 (n + 1) (S (k + k₂))‖
    set q := ((((k + k₂ : ℕ) : ℝ) + 1) ^ (n + 1))
    have hq : 0 ≤ q := by positivity
    have h4 : a * N ≤ 3 * r ^ (k + k₂) * (K * (σ⁻¹ * q)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1] at h3
      linarith
    have h5 : (a * N) ^ 2 ≤ (3 * r ^ (k + k₂) * (K * (σ⁻¹ * q))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    calc 9 * modeRadialU n μ (k + k₂) 1 ^ 2 * N ^ 2 = 9 * (a * N) ^ 2 := by simp only [a, u]; ring
      _ ≤ 9 * (3 * r ^ (k + k₂) * (K * (σ⁻¹ * q))) ^ 2 := by gcongr
      _ = 81 * K ^ 2 * σ⁻¹ ^ 2 * (q ^ 2 * (r ^ 2) ^ (k + k₂)) := by ring
      _ = _ := by
          simp only [q]
          rw [← pow_mul, mul_comm (n + 1) 2]
  have hIoo : ∀ᶠ R in 𝓝[<] (1 : ℝ), R ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hC : ∀ᶠ R in 𝓝[<] (1 : ℝ), ‖hardySlice (helmholtzModeSum μ S) R‖ ^ 2 ≤
      ∑' k, K' k * ‖sphereRestrictL2 (n + 1) (S k)‖ ^ 2 := by
    filter_upwards [hIoo] with R hR
    refine hasSum_le (fun k => mul_le_mul_of_nonneg_right (hK' k R ⟨hR.1.le, hR.2.le⟩)
      (by positivity)) (hasSum_norm_sq_hardySlice_helmholtzModeSum hS hN hR.1.le hR.2)
      hbs.hasSum
  obtain ⟨F, hF, hT, -⟩ := exists_tendsto_hardySlice_helmholtzModeSum hS hN hC
  have hgc : ContinuousOn (cliffordCoordinates (helmholtzModeSum μ S))
      {x | euclideanNormSq x < 1} := hsm.continuousOn
  refine ⟨helmholtzModeSum μ S, ⟨hsm.of_le (by norm_cast), hΔ, 2 ^ (n + 1) * ‖F‖ ^ 2, ?_⟩, F, hT,
    ?_⟩
  · refine ((hT.norm.pow 2).const_mul _).congr' ?_
    filter_upwards [hIoo] with R hR
    exact (ballSphereNormSq_eq (continuous_trace_of_continuousOn hgc hR.1.le hR.2)).symm
  · -- identification of the boundary value
    obtain ⟨b, hb', hbd⟩ := exists_summable_bound_helmholtzPoissonKernel (n := n) μ hr0 hr1
    have hGc : ∀ k, Continuous fun η : unitSphere (n + 1) =>
        𝔈 ((u k r / u k 1 * zonalKernel (n + 1) k w η) • (1 : EuclideanCliffordAlgebra (n + 1))) :=
      fun k => by
        simp only [map_smul]
        exact (continuous_const.mul (continuous_zonalKernel_right k w)).smul continuous_const
    set G : ℕ → C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)) := fun k => ⟨_, hGc k⟩
    have hGb : ∀ k, ‖G k‖ ≤ b k * ‖𝔈 1‖ := fun k =>
      (ContinuousMap.norm_le _ (mul_nonneg ((abs_nonneg _).trans (hbd k w w)) (norm_nonneg _))).2
        fun η => by
          change ‖𝔈 ((u k r / u k 1 * zonalKernel (n + 1) k w η) • _)‖ ≤ _
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hbd k w η) (norm_nonneg _)
    have hGs : Summable G := Summable.of_norm_bounded (hb'.mul_right _) hGb
    have hTη : ∀ η, (∑' k, G k) η = 𝔈 (helmholtzPoissonKernel μ r w η • 1) := fun η => by
      rw [(ContinuousMap.hasSum_apply hGs.hasSum η).tsum_eq.symm, map_smul,
        ← (hasSum_helmholtzPoissonKernel μ hr0 hr1 w η).tsum_eq,
        ← (hasSum_helmholtzPoissonKernel μ hr0 hr1 w η).summable.tsum_smul_const]
      refine tsum_congr fun k => ?_
      change 𝔈 ((u k r / u k 1 * zonalKernel (n + 1) k w η) • _) = _
      rw [map_smul]
    have hL := (sphereContinuousL2 (n + 1)).hasSum hGs.hasSum
    have hGk : ∀ k, sphereContinuousL2 (n + 1) (G k) =
        modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (S k) := fun k => by
      have hGk' : G k = modeRadialU n μ k 1 • sphereRestrictCoord (n + 1) (S k) := by
        refine ContinuousMap.ext fun η => ?_
        funext T
        change 𝔈 ((u k r / u k 1 * zonalKernel (n + 1) k w η) •
          (1 : EuclideanCliffordAlgebra (n + 1))) T = _
        simp only [ContinuousMap.smul_apply, Pi.smul_apply, sphereRestrictCoord_apply,
          sphereCoordinates_apply, S, map_smul, Pi.smul_apply,
          sphereRestrict_zonalCliffordPolynomial,
          smul_eq_mul]
        have h1 := hu1 k
        simp only [u] at h1 ⊢
        field_simp
      rw [hGk', map_smul]
      rfl
    simp only [hGk] at hL
    have hFeq := hF.unique hL
    rw [hFeq]
    filter_upwards [sphereContinuousL2_ae_eq (∑' k, G k)] with η hη
    rw [sphereL2Clifford, hη, hTη]
    simp [cliffordEuclideanCoord]

/-- **The hypothesis in the paper's form**: for `λ > 0`, `α_k(1) ≠ 0` iff `J_{ν_k}(λ) ≠ 0`
(`besselJ_eq_rpow_mul_normalizedBessel`). -/
theorem eigenRadialA_one_ne_zero_iff {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    eigenRadialA n μ k 1 ≠ 0 ↔ besselJ (besselOrder n k) μ ≠ 0 := by
  rw [besselJ_eq_rpow_mul_normalizedBessel _ hμ, eigenRadialA, mul_one]
  have h : (0 : ℝ) < (μ / 2) ^ besselOrder n k := Real.rpow_pos_of_pos (by positivity) _
  constructor
  · intro h1; exact mul_ne_zero h.ne' h1
  · intro h1 h2; exact h1 (by rw [h2, mul_zero])

end CliffordAnalysis
