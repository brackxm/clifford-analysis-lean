/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.PolymonogenicBergmanGauss

/-!
# [BSVA]: Reproducing Bergman kernels in Clifford analysis

F. Brackx, F. Sommen and N. Van Acker, "Reproducing Bergman kernels in Clifford analysis,"
*Complex Variables: Theory and Application* 24(3–4), 191–204, 1994 (Zbl 0827.30029,
doi:10.1080/17476939408814711); read from the typescript, 17 pp.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting: `ℝ_m = Cl_{0,n}` (`EuclideanCliffordAlgebra n`),
`m = n`, `|a|² = [ā a]₀` (the norm of `CliffordSelf`), the Dirac operator `∂ₓ = ∑ eⱼ∂ⱼ`
(`smoothDirac`); for `λ ∈ ℝ` and an open `Ω`, `WL₂(Ω)` is `IsDiracEigenL2 λ Ω` with the norm
`diracEigenNorm Ω`, and `WL₂(ℝ^m, e^{−r²/2})` is `IsDiracEigenGaussL2 λ` with the norm
`diracEigenGaussNorm`.

Where the formal statement departs from the paper:

* the eigenfunctions are `C¹` in `Ω` (the paper's `C₁(Ω)`), and `n ≥ 1`; the eigenvalue `λ` is
  any real number;
* in Theorem 1.2 the seminorms `p_K(f) = sup_K |f|` are bounded by a multiple of `‖f‖` on each
  compact `K ⊆ Ω`, which is the statement "weaker than the norm";
* in Theorem 1.3 the right Hilbert module is `WL₂(Ω)` with `(f, g) = ∫_Ω \overline{f} g`
  (`diracEigenInner`), and the reproducing kernel a function `B(x, t)` with `B(·, t) ∈ WL₂(Ω)` and
  `f(t) = (B(·, t), f)`; the completeness its proof establishes is
  `exists_tendsto_diracEigenNorm`;
* in Theorem 2.1 the Hilbert module is `WL₂(ℝ^m, e^{−r²/2})` with
  `(f, g) = ∫ e^{−r²/2} \overline{f} g` (`diracEigenGaussInner`), the kernel as in Theorem 1.3;
* Theorem 3.1 is stated as the bound `|f(x)| ≤ C(x) ‖f‖` that its proof verifies, and from which it
  concludes, with `m ≥ 2` and `f ∈ C^p(ℝ^m)`;
* in Theorems 1.4 and 2.2, `λ > 0` (for the paper's Bessel functions of positive arguments) and
  `m = n + 1 ≥ 3` (for the Gegenbauer form of the kernels of `M_k`; the kernels exist and reproduce
  for every real `λ` and `m ≥ 2`, `FunctionTheory/DiracEigenBergmanBall.lean`,
  `FunctionTheory/DiracEigenBergmanGauss.lean`); the kernel is a function `B(ρ, ω′, x)` of the point
  `ρω′` and of `x`, its values at `x = rω` the sums of the printed series, `B(ρ, ω′, ·)` in the
  module, and `f(ρω′) = (B(ρ, ω′, ·), f)`; in Theorem 1.4, `0 < ρ, r < 1`; `A_{m−1} = σ(S^{m−1})`,
  `C_{−1} = 0`, and the bars over the real `J_ν(λρ)` are dropped;
* the notice after Theorem 1.4, the limit `λ → 0` "formally", is stated as a limit in the
  coordinates of `ℝ_m`, for `0 ≤ ρ < 1`, `0 ≤ r ≤ 1`;
* in Theorem 2.2 the paper's hypothesis `|λ| < √2/2`, the radius of convergence of the series
  `₃F₃(…; −2λ²)` through which it evaluates the normalizing integral, is not needed: the integral
  is Kummer's form for every `λ` (`ClassicalAnalysis/SpecialFunctions/BesselGaussianSquare.lean`);
  `Φ(a; c; z)` is `kummerM a c z`;
* in Theorem 3.2 the module `ML_p2(ℝ^m, e^{−r²/2})` is read as in Theorem 3.1 (`f` of class `C^p`,
  `∂ₓ^p f = 0`, `∫ e^{−|x|²/2} |f|² < ∞`, `(f, g) = diracEigenGaussInner f g`), `m = n + 1 ≥ 3`,
  `H_{ℓ,m,k}` is `cliffordHermiteRadial (n + 1) k ℓ` (`H_{ℓ,m,k} P_k = e^{|x|²/2} (−∂)^ℓ
  (e^{−|x|²/2} P_k)`), `ℓ = 2j` and `ℓ = 2j + 1` in the two sums, `A_{m−1} = σ(S^{m−1})`,
  `C_{−1} = 0`, the bar `cliffordConj`; the kernel is a function `K(ρ, ω′, x)`, its values at
  `x = rω` the sums of the printed series.  The paper starts from Sommen's decomposition of a
  square-integrable polymonogenic function into `H_{ℓ,m,k} P_{k,ℓ}`, `ℓ < p`, which it cites from its
  [8] (F. Sommen, 1988); the library proves what is used of it
  (`FunctionTheory/PolymonogenicBergmanGauss.lean`): by Almansi's decomposition and the expansion
  of monogenic functions in `ℝ^m`, `f = ∑_k F_k` with `F_k = ∑_{ℓ<p} xˡ M_{ℓ,k}`, and on every sphere
  the degree-`k` projections of `f` are those of `F_k`;
* the Bergman kernel of the unit ball for monogenic functions (§1, p. 2) is the kernel of
  Theorem 1.4 at `λ = 0`, `m ≥ 3`, for `0 ≤ ρ < 1`, `0 ≤ r ≤ 1`; the special case `p = 1` after
  Theorem 3.2 is stated for `m ≥ 3`, `H_{0,m,k} = 1`;
* not stated: the special case `m = 2` after Theorem 3.2 (the complex plane, the Chebyshev
  polynomials `U_k = C_k^1`), which needs the Gegenbauer form of the kernels of `M_k` for `m = 2`,
  the library having it for `m ≥ 3`; and the intermediate normalizations of the proofs (the constant
  `c_{k,2n+1}` of p. 15 has `2^{2n+m/2+k+1}`, where the kernel it leads to on p. 16, stated here,
  has `2^{2n+m/2+k}`).

Each declaration's docstring gives the page. This file is [BSVA]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis.BSVA

open Filter Topology

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **[BSVA, Theorem 1.1], p. 4**: let `t ∈ Ω` be fixed; then there exists a constant `C_t(λ) > 0`
such that `|f(t)| ≤ C_t(λ) ‖f‖` for all `f ∈ WL₂(Ω)`. -/
theorem theorem_1_1 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (μ : ℝ)
    {t : EuclideanPoint n} (ht : t ∈ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenL2 μ Ω f →
      ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenNorm Ω f :=
  let ⟨C, hC⟩ := exists_norm_le_diracEigenNorm hn hΩ μ isCompact_singleton
    (Set.singleton_subset_iff.2 ht)
  ⟨C, fun f hf => hC f hf t rfl⟩

/-- **[BSVA, Theorem 1.2], p. 6**: the system of seminorms `p_K(f) = sup_{x ∈ K} |f(x)|`, `K ⊆ Ω`
compact, induced on `WL₂(Ω)`, is weaker than the norm of `WL₂(Ω)`. -/
theorem theorem_1_2 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (μ : ℝ)
    {K : Set (EuclideanPoint n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenL2 μ Ω f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenNorm Ω f :=
  exists_norm_le_diracEigenNorm hn hΩ μ hK hKΩ

/-- **[BSVA, Theorem 1.3], p. 6**: `WL₂(Ω)` is a right Hilbert module with reproducing kernel. -/
theorem theorem_1_3 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (μ : ℝ) :
    ∃ B : EuclideanPoint n → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ t ∈ Ω, IsDiracEigenL2 μ Ω (fun x => B x t)) ∧
      ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenL2 μ Ω f → ∀ t ∈ Ω,
        f t = diracEigenInner Ω (fun x => B x t) f :=
  exists_diracEigenKernel hn hΩ μ

/-- **[BSVA, Theorem 1.4], pp. 6–8**: the reproducing kernel for the Hilbert module
`WL₂(B_m(1))` is given by `B_λ(ρω′, rω) = ((rρ)^{1−m/2}/A_{m−1}) ∑_k [J_{k+m/2−1}(λr) −
ω J_{k+m/2}(λr)] [C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)] [J_{k+m/2−1}(λρ) + ω′ J_{k+m/2}(λρ)] /
(J_{k+m/2−1}(λ)² + J_{k+m/2}(λ)² − ((2k + m − 1)/λ) J_{k+m/2−1}(λ) J_{k+m/2}(λ))`,
`t = ⟨ω, ω′⟩`; here `m = n + 1`. -/
theorem theorem_1_4 (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ B : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w ω : unitSphere (n + 1),
        HasSum (fun k => 𝔈 (n + 1) (((r * ρ) ^ ((1 - (n : ℝ)) / 2) /
          ((sphereMeasure (n + 1)).real Set.univ *
            (besselJ (besselOrder n k) μ ^ 2 + besselJ (besselOrder n k + 1) μ ^ 2 -
              (2 * k + n) / μ * besselJ (besselOrder n k) μ *
                besselJ (besselOrder n k + 1) μ))) •
          ((besselJ (besselOrder n k) (μ * r) • (1 : EuclideanCliffordAlgebra (n + 1)) -
              besselJ (besselOrder n k + 1) (μ * r) •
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
            (besselJ (besselOrder n k) (μ * ρ) • (1 : EuclideanCliffordAlgebra (n + 1)) +
              besselJ (besselOrder n k + 1) (μ * ρ) •
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) w)))))
          (𝔈 (n + 1) (B ρ w (r • euclideanSpaceEquiv (n + 1) ω)))) ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ w : unitSphere (n + 1),
        IsDiracEigenL2 μ {x | euclideanNormSq x < 1} (B ρ w)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenL2 μ {x | euclideanNormSq x < 1} f → ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ w : unitSphere (n + 1), f (ρ • euclideanSpaceEquiv (n + 1) w) =
            diracEigenInner {x | euclideanNormSq x < 1} (B ρ w) f :=
  exists_diracEigenBergmanKernel_besselJ hn hμ

/-- **[BSVA, notice after Theorem 1.4], p. 8**: taking the limit `λ → 0` one recovers the Bergman
kernel of the monogenic functions in `B_m(1)`,
`lim_{λ→0} B_λ(ρω′, rω) = (1/A_{m−1}) ∑_k (2k + m)(ρr)^k [C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)]`;
here `m = n + 1`. -/
theorem notice_1_4 (hn : 2 ≤ n) {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (w ω : unitSphere (n + 1)) :
    Tendsto (fun μ => 𝔈 (n + 1)
        (diracEigenBergmanKernel μ ρ w (r • euclideanSpaceEquiv (n + 1) ω)))
      (𝓝 0) (𝓝 (∑' k : ℕ, 𝔈 (n + 1) (((2 * (k : ℝ) + (n + 1)) * (ρ * r) ^ k *
        ((sphereMeasure (n + 1)).real Set.univ)⁻¹) •
          ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
              (1 : EuclideanCliffordAlgebra (n + 1)) +
            (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
              (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
              (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                (euclideanSpaceEquiv (n + 1) ω) *
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) w)))))) :=
  tendsto_diracEigenBergmanKernel_zero hn hρ0 hρ1 hr0 hr1 w ω

/-- **[BSVA, §1], p. 2**: the Bergman kernel of the monogenic functions in the unit ball `B_m(1)`,
`B(ρω′, rω) = (1/A_{m−1}) ∑_k (2k + m)(ρr)^k [C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)]`, `t = ⟨ω, ω′⟩`,
reproducing `ML₂(B_m(1)) = WL₂(B_m(1))` at `λ = 0`; here `m = n + 1`, `0 ≤ ρ < 1`, `0 ≤ r ≤ 1`. -/
theorem section_1_bergman_kernel (hn : 2 ≤ n) :
    ∃ B : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ w ω : unitSphere (n + 1),
        HasSum (fun k : ℕ => 𝔈 (n + 1) (((2 * (k : ℝ) + (n + 1)) * (ρ * r) ^ k *
          ((sphereMeasure (n + 1)).real Set.univ)⁻¹) •
          ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
              (1 : EuclideanCliffordAlgebra (n + 1)) +
            (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
              (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
              (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                (euclideanSpaceEquiv (n + 1) ω) *
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) w)))))
          (𝔈 (n + 1) (B ρ w (r • euclideanSpaceEquiv (n + 1) ω)))) ∧
      (∀ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ w : unitSphere (n + 1),
        IsDiracEigenL2 0 {x | euclideanNormSq x < 1} (B ρ w)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenL2 0 {x | euclideanNormSq x < 1} f → ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
          ∀ w : unitSphere (n + 1), f (ρ • euclideanSpaceEquiv (n + 1) w) =
            diracEigenInner {x | euclideanNormSq x < 1} (B ρ w) f :=
  exists_monogenicBergmanKernel_ball hn

/-- **[BSVA, Theorem 2.1], p. 9**: `WL₂(ℝ^m, e^{−r²/2})` is a Hilbert module with reproducing
kernel. -/
theorem theorem_2_1 (hn : 1 ≤ n) (μ : ℝ) :
    ∃ B : EuclideanPoint n → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ t, IsDiracEigenGaussL2 μ (fun x => B x t)) ∧
      ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenGaussL2 μ f → ∀ t,
        f t = diracEigenGaussInner (fun x => B x t) f :=
  exists_diracEigenGaussKernel hn μ

/-- **[BSVA, Theorem 2.2], pp. 9–12**: the reproducing kernel for `WL₂(ℝ^m, e^{−r²/2})` is given
by `K^λ(ρω′, rω) = ((rρ)^{1−m/2}/A_{m−1}) ∑_k [J_{k+m/2−1}(λr) − ω J_{k+m/2}(λr)]
[C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)] [J_{k+m/2−1}(λρ) + ω′ J_{k+m/2}(λρ)] /
(λ^{2k+m−2}/(2^{k+m/2−1} Γ(k + m/2)) Φ(k + (m−1)/2; 2k + m − 1; −2λ²) +
λ^{2k+m}/(2^{k+m/2} Γ(k + m/2 + 1)) Φ(k + (m+1)/2; 2k + m + 1; −2λ²))`, `t = ⟨ω, ω′⟩`; here
`m = n + 1`. -/
theorem theorem_2_2 (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ K : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ : ℝ, 0 < ρ → ∀ r : ℝ, 0 < r → ∀ w ω : unitSphere (n + 1),
        HasSum (fun k => 𝔈 (n + 1) (((r * ρ) ^ ((1 - (n : ℝ)) / 2) /
          ((sphereMeasure (n + 1)).real Set.univ *
            (μ ^ (2 * k + (n + 1) - 2) / (2 ^ ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 - 1) *
                Real.Gamma ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2)) *
              kummerM ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) (2 * k + ((n + 1 : ℕ) : ℝ) - 1)
                (-2 * μ ^ 2) +
            μ ^ (2 * k + (n + 1)) / (2 ^ ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2) *
                Real.Gamma ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 + 1)) *
              kummerM ((k : ℝ) + (((n + 1 : ℕ) : ℝ) + 1) / 2) (2 * k + ((n + 1 : ℕ) : ℝ) + 1)
                (-2 * μ ^ 2)))) •
          ((besselJ (besselOrder n k) (μ * r) • (1 : EuclideanCliffordAlgebra (n + 1)) -
              besselJ (besselOrder n k + 1) (μ * r) •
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
            (besselJ (besselOrder n k) (μ * ρ) • (1 : EuclideanCliffordAlgebra (n + 1)) +
              besselJ (besselOrder n k + 1) (μ * ρ) •
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) w)))))
          (𝔈 (n + 1) (K ρ w (r • euclideanSpaceEquiv (n + 1) ω)))) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1), IsDiracEigenGaussL2 μ (K ρ w)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsDiracEigenGaussL2 μ f →
        ∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
          f (ρ • euclideanSpaceEquiv (n + 1) w) = diracEigenGaussInner (K ρ w) f :=
  exists_diracEigenGaussKernel_besselJ hn hμ

/-- **[BSVA, Theorem 3.1], p. 13**, the bound its proof verifies: for every `x ∈ ℝ^m` there is a
constant `C(x) > 0` with `|f(x)| ≤ C(x) ‖f‖` for every `f` polymonogenic of order `p` in `ℝ^m`
with `∫ e^{−r²/2} |f|² < ∞`. -/
theorem theorem_3_1 (hn : 2 ≤ n) {p : ℕ} (x : EuclideanPoint n) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n,
      ContDiff ℝ p (fun y => euclideanCliffordCoordinateEquiv n (f y)) →
      (∀ y, smoothDirac^[p] f y = 0) →
      MeasureTheory.Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
        ‖CliffordSelf.ofCl (f y)‖ ^ 2) →
        ‖CliffordSelf.ofCl (f x)‖ ≤ C * diracEigenGaussNorm f :=
  norm_le_diracEigenGaussNorm_of_polymonogenic hn x

/-- **[BSVA, Theorem 3.2], pp. 13–16**: the reproducing kernel for `ML_p2(ℝ^m, e^{−r²/2})` is
given by `K_p(ρω′, rω) = (1/A_{m−1}) ∑_k (rρ)^k [∑_{ℓ<p, ℓ=2n} H_{2n,m,k}(rω)
(C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)) \overline{H_{2n,m,k}(ρω′)} / (2^{2n+m/2+k−1} n! Γ(m/2 + k + n))
+ ∑_{ℓ<p, ℓ=2n+1} H_{2n+1,m,k}(rω) (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))
\overline{H_{2n+1,m,k}(ρω′)} / (2^{2n+m/2+k} n! Γ(m/2 + k + n + 1))]`, `t = ⟨ω, ω′⟩`; here
`m = n + 1` and `ℓ = 2j`, `ℓ = 2j + 1`. -/
theorem theorem_3_2 (hn : 2 ≤ n) {p : ℕ} :
    ∃ K : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ : ℝ, 0 < ρ → ∀ r : ℝ, 0 < r → ∀ w ω : unitSphere (n + 1),
        HasSum (fun k : ℕ => 𝔈 (n + 1) (((sphereMeasure (n + 1)).real Set.univ)⁻¹ • ((r * ρ) ^ k •
          ((∑ l ∈ (Finset.range p).filter Even,
              ((2 : ℝ) ^ ((l : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 + k - 1) * ((l / 2).factorial : ℝ) *
                Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + k + ((l / 2 : ℕ) : ℝ)))⁻¹ •
              (cliffordHermiteRadial (n + 1) k l (r • euclideanSpaceEquiv (n + 1) ω) *
                ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
                    (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
                    (1 : EuclideanCliffordAlgebra (n + 1)) +
                  (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
                    (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
                    (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                      (euclideanSpaceEquiv (n + 1) ω) *
                      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                        (euclideanSpaceEquiv (n + 1) w))) *
                cliffordConj (cliffordHermiteRadial (n + 1) k l
                  (ρ • euclideanSpaceEquiv (n + 1) w))) +
            ∑ l ∈ (Finset.range p).filter Odd,
              ((2 : ℝ) ^ ((l : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) / 2 + k) * ((l / 2).factorial : ℝ) *
                Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + k + ((l / 2 : ℕ) : ℝ) + 1))⁻¹ •
              (cliffordHermiteRadial (n + 1) k l (r • euclideanSpaceEquiv (n + 1) ω) *
                ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
                    (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
                    (1 : EuclideanCliffordAlgebra (n + 1)) +
                  (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
                    (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
                    (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                      (euclideanSpaceEquiv (n + 1) ω) *
                      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                        (euclideanSpaceEquiv (n + 1) w))) *
                cliffordConj (cliffordHermiteRadial (n + 1) k l
                  (ρ • euclideanSpaceEquiv (n + 1) w))))))))
          (𝔈 (n + 1) (K ρ w (r • euclideanSpaceEquiv (n + 1) ω)))) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
        ContDiff ℝ p (fun y => 𝔈 (n + 1) (K ρ w y)) ∧ (∀ y, smoothDirac^[p] (K ρ w) y = 0) ∧
          MeasureTheory.Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
            ‖CliffordSelf.ofCl (K ρ w y)‖ ^ 2)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        ContDiff ℝ p (fun y => 𝔈 (n + 1) (f y)) → (∀ y, smoothDirac^[p] f y = 0) →
        MeasureTheory.Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
          ‖CliffordSelf.ofCl (f y)‖ ^ 2) →
        ∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
          f (ρ • euclideanSpaceEquiv (n + 1) w) = diracEigenGaussInner (K ρ w) f :=
  exists_polyGaussKernel_printed hn p

/-- **[BSVA, after Theorem 3.2], p. 16**, `p = 1`: the reproducing kernel of the monogenic
`L₂`-functions in `ℝ^m` (weight `e^{−r²/2}`) is
`K₁(ρω′, rω) = (1/A_{m−1}) ∑_k (rρ)^k/(2^{k+m/2−1} Γ(k + m/2)) [C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)]`,
`t = ⟨ω, ω′⟩`; here `m = n + 1`. -/
theorem section_3_monogenic (hn : 2 ≤ n) :
    ∃ K : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ : ℝ, 0 < ρ → ∀ r : ℝ, 0 < r → ∀ w ω : unitSphere (n + 1),
        HasSum (fun k : ℕ => 𝔈 (n + 1) (((sphereMeasure (n + 1)).real Set.univ)⁻¹ • ((r * ρ) ^ k •
          (((2 : ℝ) ^ ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 - 1) *
            Real.Gamma ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2))⁻¹ •
          ((gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w) •
              (1 : EuclideanCliffordAlgebra (n + 1)) +
            (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1)
              (k - 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin (n + 1))) w)) •
              (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                (euclideanSpaceEquiv (n + 1) ω) *
                CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
                  (euclideanSpaceEquiv (n + 1) w)))))))
          (𝔈 (n + 1) (K ρ w (r • euclideanSpaceEquiv (n + 1) ω)))) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
        ContDiff ℝ 1 (fun y => 𝔈 (n + 1) (K ρ w y)) ∧ (∀ y, smoothDirac (K ρ w) y = 0) ∧
          MeasureTheory.Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
            ‖CliffordSelf.ofCl (K ρ w y)‖ ^ 2)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        ContDiff ℝ 1 (fun y => 𝔈 (n + 1) (f y)) → (∀ y, smoothDirac f y = 0) →
        MeasureTheory.Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
          ‖CliffordSelf.ofCl (f y)‖ ^ 2) →
        ∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
          f (ρ • euclideanSpaceEquiv (n + 1) w) = diracEigenGaussInner (K ρ w) f :=
  exists_monogenicGaussKernel_printed hn

end CliffordAnalysis.BSVA
