/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenSzego

/-!
# [BVAbv]: Boundary value theory for eigenfunctions of the Dirac operator

F. Brackx and N. Van Acker, "Boundary value theory for eigenfunctions of the Dirac operator,"
*Bulletin de la Société Mathématique de Belgique, Série B* 45(2), 113–123, 1993
(Zbl 0808.47035); read from the typescript, 9 pp.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝ_m = Cl_{0,m}` (`EuclideanCliffordAlgebra m`), the
Dirac operator `∂ₓ = ∑ eⱼ∂ⱼ` (`smoothDirac`) and the Laplacian `Δₓ` (`smoothLaplacian`); the Hardy
module `H²_λ(B_m(1))` is `IsDiracEigenHardy λ` with the norm `diracEigenHardyNorm`.

Where the formal statement departs from the paper:

* the factorization `∂ₓ² = −Δₓ` of §1 is stated for `C²` functions;
* in Theorem 2.1 and Corollary 2.1, `λ` is real (the paper's `λ ∈ ℂ₀`), `m ≥ 2`, the unit ball is
  `{x : |x|² < 1}` and `|f(t)|` is the Euclidean norm of `CliffordSelf`;
* in Theorem 2.2, `λ` is real; (i) is stated as closure under sums and under right multiplication
  by `ℝ_m`, and (ii) as the existence of the limit `(f, g)` in the coordinates of `ℝ_m`, the
  inner-product laws being those of the Hilbert module of Theorem 2.3 (i);
* in Theorem 2.3 (i), `λ` is real and `m ≥ 2`; "Hilbert module with reproducing kernel" is stated as
  the existence of `K(x, t)` with `K(·, t) ∈ H²_λ` and `f(t) = (K(·, t), f)`, the completeness and
  the Clifford inner product being `DiracEigenHardySpace`'s;
* in Theorem 2.3 (ii), `λ > 0` (for the paper's `J_ν(λ)` with real arguments) and `m = n + 1 ≥ 3`
  (for the Gegenbauer form; the kernel itself exists for `m ≥ 2`, `Hardy/DiracEigenSzego.lean`),
  `0 < r < 1`, `A_{m−1} = σ(S^{m−1})` and `C_{−1} = 0`; "the reproducing kernel is explicitly given
  by" is stated as a kernel whose values are the sums of the printed series and which reproduces
  `H²_λ` through the boundary values, `f(rω′) = ∫ \overline{K_λ(rω′, ω)} F(ω) dσ(ω)`;
* the Remark after Theorem 2.3, `lim_{λ → 0} K_λ` = the Szegő kernel, "formally" in the paper, is
  stated as a limit in the coordinates of `ℝ_m`, for `m ≥ 3`;
* the eigenfunction expansion in Bessel functions that the paper cites from [10] is not a numbered
  statement of the paper; the library proves it (`exists_diracEigenMode_expansion`,
  `Hardy/DiracEigenBessel.lean`, from [BDSVA]);
* not stated: the Sobolev–Hardy modules of §3 (Definition 3.1, Theorem 3.1), whose defining
  operator the scan does not show legibly.

Each declaration's docstring gives the page. This file is [BVAbv]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis.BVAbv

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **[BVAbv, §1], p. 2**: the Dirac operator factorizes the `m`-dimensional Laplacian,
`∂ₓ² = −Δₓ`. -/
theorem section_1 {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff 2 f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq_of_cliffordContDiff hf

/-- **[BVAbv, Theorem 2.1], p. 3**: for each `t ∈ B_m(1)` there exists a constant `C(t) > 0` such
that `|f(t)| ≤ C(t) ‖f‖` for all `f ∈ H²_λ`. -/
theorem theorem_2_1 (hm : 2 ≤ m) (μ : ℝ) {t : EuclideanPoint m} (ht : euclideanNormSq t < 1) :
    ∃ C : ℝ, ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
      ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenHardyNorm f :=
  exists_norm_le_diracEigenHardyNorm_of_mem_ball hm μ ht

/-- **[BVAbv, Corollary 2.1], p. 4**: the system of seminorms of `M^λ(B_m(1))` induced on
`H²_λ(B_m(1))` is weaker than its norm: `sup_K |f| ≤ C ‖f‖` on each compact `K ⊆ B_m(1)`. -/
theorem corollary_2_1 (hm : 2 ≤ m) (μ : ℝ) {K : Set (EuclideanPoint m)} (hK : IsCompact K)
    (hKB : K ⊆ {x | euclideanNormSq x < 1}) :
    ∃ C : ℝ, ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenHardyNorm f :=
  exists_norm_le_diracEigenHardyNorm_of_isCompact hm μ hK hKB

/-- **[BVAbv, Theorem 2.2 (i)], p. 4**: `H²_λ(B_m(1))` is a right `ℝ_m`-module. -/
theorem theorem_2_2_i (μ : ℝ) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) (a : EuclideanCliffordAlgebra m) :
    IsDiracEigenHardy μ (fun x => f x + g x) ∧ IsDiracEigenHardy μ (fun x => f x * a) :=
  ⟨hf.add hg, hf.mul_const a⟩

/-- **[BVAbv, Theorem 2.2 (ii)], p. 4**: for all `f, g ∈ H²_λ` the expression
`(f, g) = lim_{r→1} ∫_{S^{m−1}} \overline{f(rω)} g(rω) dS(ω)` exists. -/
theorem theorem_2_2_ii (μ : ℝ) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) :
    ∃ c, Tendsto (fun r => 𝔈 m (ballSphereInner f g r)) (𝓝[<] 1) (𝓝 c) :=
  hf.exists_tendsto_ballSphereInner hg

/-- **[BVAbv, Theorem 2.3 (i)], p. 5**: `H²_λ(B_m(1))` is a Hilbert module with reproducing
kernel. -/
theorem theorem_2_3_i (hm : 2 ≤ m) (μ : ℝ) :
    ∃ K : EuclideanPoint m → EuclideanPoint m → EuclideanCliffordAlgebra m,
      (∀ t, euclideanNormSq t < 1 → IsDiracEigenHardy μ (fun x => K x t)) ∧
      ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
        ∀ t, euclideanNormSq t < 1 →
          Tendsto (fun r => 𝔈 m (ballSphereInner (fun x => K x t) f r)) (𝓝[<] 1)
            (𝓝 (𝔈 m (f t))) :=
  exists_diracEigenHardyKernel hm μ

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
              sphereIntegral fun ω => cliffordConj (K r w ω) * sphereL2Clifford F ω :=
  exists_diracEigenSzegoKernel_besselJ hn hμ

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
                (euclideanSpaceEquiv (n + 1) w)))))) :=
  tendsto_diracEigenSzegoKernel_series hn hr0 hr1 w ω

end CliffordAnalysis.BVAbv
