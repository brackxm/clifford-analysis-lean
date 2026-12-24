/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.DiracEigenSobolevKernel

/-!
# The comparator challenge: [BVAbv]

Generated from `CliffordAnalysis/Literature/BrackxVanAcker1993BoundaryValues.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BVAbv

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **[BVAbv, §1], p. 2**: the Dirac operator factorizes the `m`-dimensional Laplacian,
`∂ₓ² = −Δₓ`. -/
theorem section_1 {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff 2 f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f := sorry

/-- **[BVAbv, Theorem 2.1], p. 3**: for each `t ∈ B_m(1)` there exists a constant `C(t) > 0` such
that `|f(t)| ≤ C(t) ‖f‖` for all `f ∈ H²_λ`. -/
theorem theorem_2_1 (hm : 2 ≤ m) (μ : ℝ) {t : EuclideanPoint m} (ht : euclideanNormSq t < 1) :
    ∃ C : ℝ, ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
      ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenHardyNorm f := sorry

/-- **[BVAbv, Corollary 2.1], p. 4**: the system of seminorms of `M^λ(B_m(1))` induced on
`H²_λ(B_m(1))` is weaker than its norm: `sup_K |f| ≤ C ‖f‖` on each compact `K ⊆ B_m(1)`. -/
theorem corollary_2_1 (hm : 2 ≤ m) (μ : ℝ) {K : Set (EuclideanPoint m)} (hK : IsCompact K)
    (hKB : K ⊆ {x | euclideanNormSq x < 1}) :
    ∃ C : ℝ, ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenHardyNorm f := sorry

/-- **[BVAbv, Theorem 2.2 (i)], p. 4**: `H²_λ(B_m(1))` is a right `ℝ_m`-module. -/
theorem theorem_2_2_i (μ : ℝ) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) (a : EuclideanCliffordAlgebra m) :
    IsDiracEigenHardy μ (fun x => f x + g x) ∧ IsDiracEigenHardy μ (fun x => f x * a) := sorry

/-- **[BVAbv, Theorem 2.2 (ii)], p. 4**: for all `f, g ∈ H²_λ` the expression
`(f, g) = lim_{r→1} ∫_{S^{m−1}} \overline{f(rω)} g(rω) dS(ω)` exists. -/
theorem theorem_2_2_ii (μ : ℝ) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) :
    ∃ c, Tendsto (fun r => 𝔈 m (ballSphereInner f g r)) (𝓝[<] 1) (𝓝 c) := sorry

/-- **[BVAbv, Theorem 2.3 (i)], p. 5**: `H²_λ(B_m(1))` is a Hilbert module with reproducing
kernel. -/
theorem theorem_2_3_i (hm : 2 ≤ m) (μ : ℝ) :
    ∃ K : EuclideanPoint m → EuclideanPoint m → EuclideanCliffordAlgebra m,
      (∀ t, euclideanNormSq t < 1 → IsDiracEigenHardy μ (fun x => K x t)) ∧
      ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
        ∀ t, euclideanNormSq t < 1 →
          Tendsto (fun r => 𝔈 m (ballSphereInner (fun x => K x t) f r)) (𝓝[<] 1)
            (𝓝 (𝔈 m (f t))) := sorry

/-- **[BVAbv, Theorem 2.3 (ii)], p. 5**: the reproducing kernel of `H²_λ(B_m(1))` is explicitly
given by `K_λ(rω′, ω) = (r^{1−m/2}/A_{m−1}) ∑_k [J_{k+m/2−1}(λ) − ω J_{k+m/2}(λ)]
[C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)] [J_{k+m/2−1}(λr) + ω′ J_{k+m/2}(λr)] /
(|J_{k+m/2−1}(λ)|² + |J_{k+m/2}(λ)|²)`, `t = ⟨ω, ω′⟩`; here `m = n + 1`. -/
theorem theorem_2_3_ii {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ K : ℝ → unitSphere (n + 1) → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w ω : unitSphere (n + 1), HasSum (fun k =>
        𝔈 (n + 1) ((r ^ ((1 - (n : ℝ)) / 2) / ((sphereMeasure (n + 1)).real Set.univ *
          (besselJ (besselOrder n k) μ ^ 2 + besselJ (besselOrder n k + 1) μ ^ 2))) •
          ((besselJ (besselOrder n k) μ • (1 : EuclideanCliffordAlgebra (n + 1)) -
              besselJ (besselOrder n k + 1) μ •
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) ω)) *
            ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
                (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
                (1 : EuclideanCliffordAlgebra (n + 1)) +
              (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
                (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
                (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) ω) *
                  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                    (euclideanSpaceEquiv (n + 1) w))) *
            (besselJ (besselOrder n k) (μ * r) • (1 : EuclideanCliffordAlgebra (n + 1)) +
              besselJ (besselOrder n k + 1) (μ * r) •
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) w)))))
        (𝔈 (n + 1) (K r w ω))) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsDiracEigenHardy μ f →
        ∀ F : CliffordSphereL2 (n + 1), Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F) →
          ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w : unitSphere (n + 1),
            f (r • euclideanSpaceEquiv (n + 1) w) =
              sphereIntegral fun ω => cliffordConj (K r w ω) * sphereL2Clifford F ω := sorry

/-- **[BVAbv, Remark after Theorem 2.3], p. 6**: taking the limit `λ → 0` in `K_λ` one recovers the
classical Szegő kernel `(1/A_{m−1}) ∑_k r^k (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))`; here
`m = n + 1`. -/
theorem remark_2_3 {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w ω : unitSphere (n + 1)) :
    Tendsto (fun μ => 𝔈 (n + 1) (diracEigenSzegoKernel μ r w ω)) (𝓝 0)
      (𝓝 (∑' k, 𝔈 (n + 1) ((r ^ k * ((sphereMeasure (n + 1)).real Set.univ)⁻¹) •
        ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
            (1 : EuclideanCliffordAlgebra (n + 1)) +
          (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
            (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
            (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                (euclideanSpaceEquiv (n + 1) w)))))) := sorry

/-! ## §3: the Sobolev–Hardy modules -/

/-- **[BVAbv, Definition 3.1], p. 6**: "Note that `W_0^λ(B_m(1)) = H_2^λ(B_m(1))`"; here
`m = n + 1` and `W_p^λ(B_m(1)) = {g ∈ M^λ(B_m(1)) : lim_{r→1} ‖((m − 1)/2 − Γ)^p g_r‖_{L₂} < ∞}` is
`IsDiracEigenSobolevHardy p λ`. -/
theorem definition_3_1 {n : ℕ} (hn : 1 ≤ n) (μ : ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    IsDiracEigenSobolevHardy 0 μ f ↔ IsDiracEigenHardy μ f := sorry

/-- **[BVAbv, §3], p. 6**: `‖f‖²_{W_n} = ∑_k (k + (m − 1)/2)^{2n} [|J_{k+m/2−1}(λ)|² +
|J_{k+m/2}(λ)|²] ‖P_k f‖²_{L₂}`, in the coefficients `P_k` of the expansion of `f` and their weights
`D_k` (`diracEigenSzegoDenom`); here `m = n + 1` and the paper's `n` is `p`. -/
theorem section_3_norm {n p : ℕ} (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) {P : ℕ → CliffordPolynomial (n + 1)}
    (hproj : ∀ k, ∀ R ∈ Set.Ioo (0 : ℝ) 1,
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
          modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k) ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
          modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (P k))) :
    HasSum (fun k : ℕ => 2 ^ (n + 1) * (((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p) *
      diracEigenSzegoDenom n μ k * ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2))
      (diracEigenSobolevNorm p f ^ 2) := sorry

/-- **[BVAbv, §3], p. 6**: point evaluation in `W_n^λ` is continuous: for each `t ∈ B_m(1)` there
is `C(t) > 0` with `|f(t)| ≤ C(t) ‖f‖_{W_n}` for all `f ∈ W_n^λ`; here `m = n + 1`. -/
theorem section_3_point_evaluation {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (μ : ℝ)
    {t : EuclideanPoint (n + 1)} (ht : euclideanNormSq t < 1) :
    ∃ C : ℝ, ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      IsDiracEigenSobolevHardy p μ f → ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenSobolevNorm p f := sorry

/-- **[BVAbv, §3], p. 6**: `W_n^λ(B_m(1))` is a right `ℝ_m`-module; here `m = n + 1`. -/
theorem section_3_module {n p : ℕ} (hn : 1 ≤ n) {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) (hg : IsDiracEigenSobolevHardy p μ g)
    (a : EuclideanCliffordAlgebra (n + 1)) :
    IsDiracEigenSobolevHardy p μ (fun x => f x + g x) ∧
      IsDiracEigenSobolevHardy p μ (fun x => f x * a) := sorry

/-- **[BVAbv, §3], p. 6**: `W_n^λ` can be provided with the inner product
`(f, g) = lim_{r→1} ∫_{∂B(r)} \overline{((m − 1)/2 − Γ)^n f} ((m − 1)/2 − Γ)^n g dS`; here
`m = n + 1`. -/
theorem section_3_inner_product {n p : ℕ} (hn : 1 ≤ n) {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) (hg : IsDiracEigenSobolevHardy p μ g) :
    ∃ c, Tendsto (fun r => 𝔈 (n + 1) (cliffordSphereInnerL2 (diracEigenSobolevSlice p f r)
      (diracEigenSobolevSlice p g r))) (𝓝[<] 1) (𝓝 c) := sorry

/-- **[BVAbv, §3], p. 7**: the system of seminorms of `M^λ(B_m(1))` induced on `W_n^λ` is weaker
than its norm, and so is the norm of `H_2^λ`; here `m = n + 1`. -/
theorem section_3_seminorms {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (μ : ℝ) :
    (∀ K : Set (EuclideanPoint (n + 1)), IsCompact K → K ⊆ {x | euclideanNormSq x < 1} →
      ∃ C : ℝ, ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenSobolevHardy p μ f →
          ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenSobolevNorm p f) ∧
    ∃ C : ℝ, ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      IsDiracEigenSobolevHardy p μ f → diracEigenHardyNorm f ≤ C * diracEigenSobolevNorm p f := sorry

/-- **[BVAbv, Theorem 3.1 (i)], p. 7**: `W_n^λ` is a Hilbert module with reproducing kernel; here
`m = n + 1`. -/
theorem theorem_3_1_i {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (μ : ℝ) :
    (∀ F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ i, IsDiracEigenSobolevHardy p μ (F i)) →
      (∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, diracEigenSobolevNorm p (fun x => F r x - F s x) < ε) →
      ∃ f, IsDiracEigenSobolevHardy p μ f ∧
        Tendsto (fun i => diracEigenSobolevNorm p (fun x => f x - F i x)) atTop (𝓝 0)) ∧
    ∃ K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ t, euclideanNormSq t < 1 → IsDiracEigenSobolevHardy p μ (fun x => K x t)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenSobolevHardy p μ f → ∀ t, euclideanNormSq t < 1 →
          Tendsto (fun s => 𝔈 (n + 1) (cliffordSphereInnerL2
            (diracEigenSobolevSlice p (fun x => K x t) s) (diracEigenSobolevSlice p f s)))
            (𝓝[<] 1) (𝓝 (𝔈 (n + 1) (f t))) := sorry

/-- **[BVAbv, Theorem 3.1 (ii)], p. 7**: the reproducing kernel of `W_n^λ` is explicitly given by
`K_n^λ(rω′, ω) = (r^{1−m/2}/A_{m−1}) ∑_k [J_{k+m/2−1}(λ) − ω J_{k+m/2}(λ)]
[C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)] [J_{k+m/2−1}(λr) + ω′ J_{k+m/2}(λr)] /
((k + (m − 1)/2)^{2n} (|J_{k+m/2−1}(λ)|² + |J_{k+m/2}(λ)|²))`, `t = ⟨ω, ω′⟩`; here `m = n + 1` and
the paper's `n` is `p`. -/
theorem theorem_3_1_ii {n : ℕ} (hn : 2 ≤ n) (p : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ K : ℝ → unitSphere (n + 1) → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w ω : unitSphere (n + 1), HasSum (fun k : ℕ =>
        𝔈 (n + 1) ((r ^ ((1 - (n : ℝ)) / 2) / ((sphereMeasure (n + 1)).real Set.univ *
          ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p) *
          (besselJ (besselOrder n k) μ ^ 2 + besselJ (besselOrder n k + 1) μ ^ 2))) •
          ((besselJ (besselOrder n k) μ • (1 : EuclideanCliffordAlgebra (n + 1)) -
              besselJ (besselOrder n k + 1) μ •
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) ω)) *
            ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
                (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
                (1 : EuclideanCliffordAlgebra (n + 1)) +
              (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
                (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
                (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) ω) *
                  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                    (euclideanSpaceEquiv (n + 1) w))) *
            (besselJ (besselOrder n k) (μ * r) • (1 : EuclideanCliffordAlgebra (n + 1)) +
              besselJ (besselOrder n k + 1) (μ * r) •
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) w)))))
        (𝔈 (n + 1) (K r w ω))) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w : unitSphere (n + 1),
        ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          IsDiracEigenSobolevHardy p μ g ∧
          (∃ T : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
            (∀ ω, T ω = 𝔈 (n + 1) (K r w ω)) ∧
            Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 (sphereContinuousL2 (n + 1) T))) ∧
          ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
            IsDiracEigenSobolevHardy p μ f →
              Tendsto (fun s => 𝔈 (n + 1) (cliffordSphereInnerL2 (diracEigenSobolevSlice p g s)
                (diracEigenSobolevSlice p f s))) (𝓝[<] 1)
                (𝓝 (𝔈 (n + 1) (f (r • euclideanSpaceEquiv (n + 1) w)))) := sorry

/-- **[BVAbv, Remark after Theorem 3.1], p. 8**: formally taking the limit `λ → 0` yields an
expression for the reproducing kernel of `W_n^0(B_m(1))`,
`lim_{λ→0} K_n^λ(rω′, ω) = (1/A_{m−1}) ∑_k r^k (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)) /
(k + (m − 1)/2)^{2n}`; here `m = n + 1` and the paper's `n` is `p`. -/
theorem remark_3_1 {n : ℕ} (hn : 2 ≤ n) (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : unitSphere (n + 1)) :
    (∀ ω, Tendsto (fun μ => 𝔈 (n + 1) (diracEigenSobolevKernel p μ r w ω)) (𝓝 0)
      (𝓝 (∑' k : ℕ, 𝔈 (n + 1) ((r ^ k * ((sphereMeasure (n + 1)).real Set.univ)⁻¹ /
        ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p)) •
        ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
            (1 : EuclideanCliffordAlgebra (n + 1)) +
          (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
            (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
            (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                (euclideanSpaceEquiv (n + 1) w))))))) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenSobolevHardy p 0 g ∧
        (∃ T : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
          (∀ ω, T ω = ∑' k : ℕ, 𝔈 (n + 1) ((r ^ k * ((sphereMeasure (n + 1)).real Set.univ)⁻¹ /
            ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p)) •
            ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
                (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
                (1 : EuclideanCliffordAlgebra (n + 1)) +
              (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
                (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
                (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) ω) *
                  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                    (euclideanSpaceEquiv (n + 1) w))))) ∧
          Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 (sphereContinuousL2 (n + 1) T))) ∧
        ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          IsDiracEigenSobolevHardy p 0 f →
            Tendsto (fun s => 𝔈 (n + 1) (cliffordSphereInnerL2 (diracEigenSobolevSlice p g s)
              (diracEigenSobolevSlice p f s))) (𝓝[<] 1)
              (𝓝 (𝔈 (n + 1) (f (r • euclideanSpaceEquiv (n + 1) w)))) := sorry

end CliffordAnalysis.Comparator.BVAbv
