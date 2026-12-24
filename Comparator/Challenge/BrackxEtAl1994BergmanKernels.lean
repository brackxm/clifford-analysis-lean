/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.PolymonogenicBergmanGauss

/-!
# The comparator challenge: [BSVA]

Generated from `CliffordAnalysis/Literature/BrackxEtAl1994BergmanKernels.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis

open Filter Topology

namespace CliffordAnalysis.Comparator.BSVA

open Filter Topology

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **[BSVA, Theorem 1.1], p. 4**: let `t ∈ Ω` be fixed; then there exists a constant `C_t(λ) > 0`
such that `|f(t)| ≤ C_t(λ) ‖f‖` for all `f ∈ WL₂(Ω)`. -/
theorem theorem_1_1 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (μ : ℝ)
    {t : EuclideanPoint n} (ht : t ∈ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenL2 μ Ω f →
      ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenNorm Ω f := sorry

/-- **[BSVA, Theorem 1.2], p. 6**: the system of seminorms `p_K(f) = sup_{x ∈ K} |f(x)|`, `K ⊆ Ω`
compact, induced on `WL₂(Ω)`, is weaker than the norm of `WL₂(Ω)`. -/
theorem theorem_1_2 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (μ : ℝ)
    {K : Set (EuclideanPoint n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenL2 μ Ω f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenNorm Ω f := sorry

/-- **[BSVA, Theorem 1.3], p. 6**: `WL₂(Ω)` is a right Hilbert module with reproducing kernel. -/
theorem theorem_1_3 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (μ : ℝ) :
    ∃ B : EuclideanPoint n → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ t ∈ Ω, IsDiracEigenL2 μ Ω (fun x => B x t)) ∧
      ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenL2 μ Ω f → ∀ t ∈ Ω,
        f t = diracEigenInner Ω (fun x => B x t) f := sorry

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
            diracEigenInner {x | euclideanNormSq x < 1} (B ρ w) f := sorry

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
                  (euclideanSpaceEquiv (n + 1) w)))))) := sorry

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
            diracEigenInner {x | euclideanNormSq x < 1} (B ρ w) f := sorry

/-- **[BSVA, Theorem 2.1], p. 9**: `WL₂(ℝ^m, e^{−r²/2})` is a Hilbert module with reproducing
kernel. -/
theorem theorem_2_1 (hn : 1 ≤ n) (μ : ℝ) :
    ∃ B : EuclideanPoint n → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ t, IsDiracEigenGaussL2 μ (fun x => B x t)) ∧
      ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenGaussL2 μ f → ∀ t,
        f t = diracEigenGaussInner (fun x => B x t) f := sorry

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
          f (ρ • euclideanSpaceEquiv (n + 1) w) = diracEigenGaussInner (K ρ w) f := sorry

/-- **[BSVA, Theorem 3.1], p. 13**, the bound its proof verifies: for every `x ∈ ℝ^m` there is a
constant `C(x) > 0` with `|f(x)| ≤ C(x) ‖f‖` for every `f` polymonogenic of order `p` in `ℝ^m`
with `∫ e^{−r²/2} |f|² < ∞`. -/
theorem theorem_3_1 (hn : 2 ≤ n) {p : ℕ} (x : EuclideanPoint n) :
    ∃ C : ℝ, ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n,
      ContDiff ℝ p (fun y => euclideanCliffordCoordinateEquiv n (f y)) →
      (∀ y, smoothDirac^[p] f y = 0) →
      MeasureTheory.Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
        ‖CliffordSelf.ofCl (f y)‖ ^ 2) →
        ‖CliffordSelf.ofCl (f x)‖ ≤ C * diracEigenGaussNorm f := sorry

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
          f (ρ • euclideanSpaceEquiv (n + 1) w) = diracEigenGaussInner (K ρ w) f := sorry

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
          f (ρ • euclideanSpaceEquiv (n + 1) w) = diracEigenGaussInner (K ρ w) f := sorry

end CliffordAnalysis.Comparator.BSVA
