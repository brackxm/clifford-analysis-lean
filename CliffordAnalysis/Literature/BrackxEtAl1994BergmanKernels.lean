/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.DiracEigenBergman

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
* not stated: the Bergman kernel of the unit ball for monogenic functions (§1, p. 2), Theorems 1.4,
  2.2 and 3.2 (the kernels as series of Bessel functions, confluent hypergeometric functions and
  generalized Hermite polynomials, not legible in the OCR of the typescript), and the plane case of
  p. 16; nothing of [BSVA] is left in `Open/`.

Each declaration's docstring gives the page. This file is [BSVA]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis.BSVA

variable {n : ℕ}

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

/-- **[BSVA, Theorem 2.1], p. 9**: `WL₂(ℝ^m, e^{−r²/2})` is a Hilbert module with reproducing
kernel. -/
theorem theorem_2_1 (hn : 1 ≤ n) (μ : ℝ) :
    ∃ B : EuclideanPoint n → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ t, IsDiracEigenGaussL2 μ (fun x => B x t)) ∧
      ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, IsDiracEigenGaussL2 μ f → ∀ t,
        f t = diracEigenGaussInner (fun x => B x t) f :=
  exists_diracEigenGaussKernel hn μ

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

end CliffordAnalysis.BSVA
