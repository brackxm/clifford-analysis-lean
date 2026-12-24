/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordFourierClassL2
public import ClassicalAnalysis.ODE.BesselRatioSystem
public import ClassicalAnalysis.Fourier.PlaneWaveKernelUniqueness
public import ClassicalAnalysis.Gegenbauer.HalfIntegerSupBound
public import ClassicalAnalysis.SpecialFunctions.GegenbauerPlaneWaveExpansion

/-!
# [DBDS11]: The class of Clifford–Fourier transforms

H. De Bie, N. De Schepper and F. Sommen, "The class of Clifford–Fourier transforms," *Journal of
Fourier Analysis and Applications* 17 (2011), no. 6, 1198–1231, doi:10.1007/s00041-011-9177-2; read
in the preprint arXiv:1101.1793v1 (30 pp.), whose pages the docstrings give.  §1, pp. 1–4:
introduction, the formulations F1–F4 of the Fourier transform, (1.1).  §2, pp. 4–7: Clifford
analysis, the basis (2.1), (2.2)–(2.4), the Clifford–Fourier transform (2.5)–(2.10), the
Fourier–Bessel transform (2.11)–(2.13).  §3, pp. 7–10: Gegenbauer–Bessel series kernels (3.1)–(3.2),
Proposition 3.1, Theorems 3.2–3.3, (3.4).  §4, pp. 10–21: even dimension, (4.1)–(4.6),
Proposition 4.1, Theorem 4.2, (4.12), Theorem 4.3, Remark 4.4.  §5, pp. 21–26: odd dimension,
(5.1)–(5.3), Remark 5.1, Proposition 5.2, Theorems 5.3–5.4, Remark 5.5.  §6, pp. 26–28: Lemma 6.1,
Theorems 6.2–6.4, (6.1), Proposition 6.5.  References pp. 28–29.

The paper's results, each stated as the paper states it and proved by one declaration of the
library.  The setting: `ℝᵐ` is `E = EuclideanSpace ℝ (Fin m)`, `ℂ ⊗ Cl_{0,m}` the coordinate space
`CliffordCoordVec m`; `s = ⟨x, y⟩`, `t = |x ∧ y|` (`t² = wedgeNormSq x y`), `z = |x||y|`,
`w = ⟨ξ, η⟩`, `λ = (m − 2)/2`; `J̃_α(t) = t^{−α} J_α(t)` is `besselRatio α (t²)`, entire in `t²`;
`f̃^i_m`, `f̂^i_m`, `g^i_m` are `cfClassTilde m i`, `cfClassHat m i`, `cfClassG m i` (with the
constant `√(π/2)` for even `m`,
`ClassicalAnalysis/SpecialFunctions/CliffordFourierClassProfiles.lean`);
the kernels `K^i_{+,m}` of (4.6) and (5.3) are `cfClassKernelEven m i` and `cfClassKernelOdd m i
e_i`,
`K^i_{−,m}(x, y) = K^i_{+,m}(x, −y)ᶜ` is `cfClassKernelMinus`, and `F^i_{±,m}[f](y) =
(2π)^{−m/2} ∫ K^i_{±,m}(x, y) f(x) dV(x)` is `cfClassTransform m K f y`; the series kernels (3.1)
are `bgKernel m α β` with `F_−` = `bgTransform`; the basis `ψ_{2j,k,ℓ}`, `ψ_{2j+1,k,ℓ}` of (2.1) is
`gaussRadialMonogenic (generalizedLaguerre (m/2+k−1) j) P`, `gaussRadialVecMonogenic
(generalizedLaguerre (m/2+k) j) P`, `P ∈ homogeneousMonogenicSubmodule m k`; the Clifford–Hermite
functions `φ_{s,P}` (`cliffordHermiteFunction m s P`) are the `ψ` up to nonzero constants
(`equation_2_1_even`, `equation_2_1_odd`); `F_±` of [BDeSS05b] in the normalization of the paper is
`evenCliffordFourierL2 hm (±1)`, with the kernel `evenCliffordFourierKernel m (±1)` of [BDeSS10] in
even dimension.

Where the formal statement departs from the paper:

* the eigenvalue theorems (4.12), 4.3, 5.4 are stated on `φ_{s,P}`, the `ψ` up to constants; the
  series kernels of §3 have coefficients of polynomial growth (the paper's "rational function of
  `k`") and `m ≥ 3` (at `m = 2`, `C_k^0 = 0`); Proposition 3.1 assumes the integrability of the
  integrand, which the paper's `F_−[f M_k]` presupposes, and is stated at `y ≠ 0` (`η = y/|y|`);
  Theorem 3.3 assumes `N_k ≠ 0` and polynomial growth of the inverse coefficients, which the
  paper's inverse kernel presupposes; the (3.4) condition is derived at a point where
  `ψ_{2j+1,k,ℓ} ≠ 0`; the "recall" `ψ_j = ((−1)^j 2^{−j}/⌊j/2⌋!)(∂ − x)^j[M_k e^{−r²/2}]` of p. 10
  is stated in the step `ψ_{2j+1} = −½(∂ − x)ψ_{2j}` that the derivation uses;
* the series of Theorems 4.2, 5.3 are stated for `z > 0`, `|w| ≤ 1`, `s = zw`, `t = z√(1 − w²)`;
  Theorem 4.2 for `m ≥ 4`, and at `m = 2` for `g^0_2` as printed and for `f̂^0_2` in the
  Chebyshev form, the printed constant `(m/2 − 2)! = (−1)!` being undefined; the recursions of
  Propositions 4.1 and 5.2 and the relations in the proofs of Theorems 4.2, 5.3 are stated for
  every admissible index, the paper's being instances;
* (4.3)–(4.4) are indexed by the power `p = k − j` of `s`; the summary of §4.1 (§5.1) is stated for
  the solutions of degree `< N ≤ m − 1` in `s` that extend continuously to `t = 0`, the class the
  paper keeps
  (`k ≤ m − 2`); (2.2), (2.3) and (2.4) are stated multiplied out;
* Lemma 6.1, Theorems 6.2–6.4 and Proposition 6.5 are for `m ≥ 2`, `i ≤ m − 2`; Proposition 6.5 is
  stated on `𝓢(ℝᵐ; ℂ_m)` with the Dirac operators of `schwartzDiracWeyl`; Theorem 6.3's continuity
  is the existence of a continuous linear operator of `𝓢` equal to the integral transform;
* the sup bound of p. 8 quoted from Ben Saïd–Kobayashi–Ørsted is stated for `2λ ∈ ℕ` and `k ≥ 1`,
  with `B(λ) = 2`;
* the facts on the Clifford–Fourier kernel recalled from [10], (1.1), (2.6), (2.9), are proved for
  even `m`, with `K_±` the kernel of [BDeSS10] (the operator exponential (2.5) is
  `evenCliffordFourierL2`); (2.7)–(2.8) are stated through (4.6) and (6.1), `√(π/2) A = −f̃`,
  `√(π/2) B = −f̂`, `√(π/2) C = −g` at `i = (m − 2)/2`; in odd dimension the library has no
  integral kernel of `F_±`, and (1.1), (2.6), (2.9) are open
  (`Open/DeBieEtAl2011CliffordFourierClass.lean`);
* Theorem 4.3 at `m = 2` is stated as the eigenvalues of `F^0_{+,2} = −F_+`; Remark 4.4 at `i = 0`
as
  the eigenvalues (2.12)–(2.13) of `F^0_{+,m}` (`m ≥ 4`), at `i = (m − 2)/2` it is (6.1); Remark 5.5
  is its eigenvalue statement, its conclusion on the form of the odd kernel resting on the open
  kernel;
* in Theorem 6.4 "extends to a continuous map on `L²`" is a continuous operator of `L²` agreeing
with
  `F^i_{+,m}` on `𝓢`, its negation the absence of an `L²` bound on `𝓢`; the printed "but not for
  `i > (m − 2)/2`" fails for odd `m` and `e_i = 0` (`theorem_6_4_printed`) and is proved for
  `e_i ≠ 0`; "unitary" is an isometric extension, "only" the failure of isometry on `𝓢`.

Each declaration's docstring gives the page.  This file is [DBDS11]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Finset Polynomial
open scoped RealInnerProductSpace Nat ComplexConjugate

open ClassicalAnalysis

namespace CliffordAnalysis.DBDS11

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ### §1: introduction -/

/-- **[DBDS11, §1, F1], p. 2**: `𝓕[f](y) = (2π)^{−m/2} ∫ e^{−I⟨x, y⟩} f(x) dV(x)`. -/
theorem section_1_F1 (hm : 0 < m) (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ f ξ = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
      ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • f x :=
  (cliffordFourierPlus_toLp hm f).2 ξ

/-- **[DBDS11, §1, F3], p. 2**: `𝓕 = e^{Iπm/4} e^{Iπ/4(Δ − |x|²)} = exp(−iπ/2 𝓗)`,
`𝓗 = ½(−Δ + |x|² − m)`, on `L²(ℝᵐ; ℂ_m)`. -/
theorem section_1_F3 (hm : 0 < m) : fourierL2 m = oscillatorExp hm :=
  fourierL2_eq_oscillatorExp hm

/-! ### §2: preliminaries -/

/-- **[DBDS11, §2.1], p. 4**: `xy = x · y + x ∧ y`, `x · y = −⟨x, y⟩`. -/
theorem section_2_product (x y : E) :
    euclideanWedge x y = euclideanVec x * euclideanVec y + algebraMap ℝ _ ⟪x, y⟫ :=
  euclideanWedge_eq x y

/-- **[DBDS11, §2.1], p. 4**: `x² = −|x|²`. -/
theorem section_2_sq (x : E) : euclideanVec x * euclideanVec x = algebraMap ℝ _ (-‖x‖ ^ 2) :=
  euclideanVec_mul_self x

/-- **[DBDS11, §2.1], p. 5**: `∂_x² = −Δ`. -/
theorem section_2_laplace :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian :=
  (schwartzDiracWeyl m).dirac_mul_dirac

/-- **[DBDS11, (2.1)], p. 5**: `ψ_{2j,k,ℓ}` is the Clifford–Hermite function `φ_{2j,P}` up to the
constant `2^{k/2} 2^j j!`. -/
theorem equation_2_1_even {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : E) :
    cliffordHermiteFunction m (2 * p) P x = ((√2 ^ k : ℝ) : ℂ) •
      gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P x :=
  cliffordHermiteFunction_two_mul_eq hP p x

/-- **[DBDS11, (2.1)], p. 5**: `ψ_{2j+1,k,ℓ}` is `φ_{2j+1,P}` up to `2^{(k+1)/2} 2^j j!`. -/
theorem equation_2_1_odd {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : E) :
    cliffordHermiteFunction m (2 * p + 1) P x = ((√2 ^ (k + 1) : ℝ) : ℂ) •
      gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x :=
  cliffordHermiteFunction_two_mul_add_one_eq hP p x

/-- **[DBDS11, (2.2)], p. 5**, multiplied out: `(k + λ) C_k^λ(t) = λ (C_k^{λ+1}(t) −
C_{k−2}^{λ+1}(t))`. -/
theorem equation_2_2 (μ t : ℝ) (k : ℕ) :
    ((k : ℝ) + μ) * (gegenbauerPolynomial μ k).eval t =
      μ * ((gegenbauerPolynomial (μ + 1) k).eval t -
        if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval t else 0) :=
  add_mul_gegenbauerPolynomial_eval μ t k

/-- **[DBDS11, (2.4)], p. 5**, multiplied out: `J_{ν−1}(z) − (2ν/z) J_ν(z) = −J_{ν+1}(z)`. -/
theorem equation_2_4 {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    besselJ (ν - 1) z - 2 * ν / z * besselJ ν z = -besselJ (ν + 1) z :=
  besselJ_sub_recurrence hν hz

/-- **[DBDS11, (1.1)], p. 2**, even `m` (by (6.1) and (4.1)): the Clifford–Fourier kernel solves
`∂_y[K_+(x, y)] = (−I)^m K_+(x, −y)ᶜ x` and `[K_+(x, y)]∂_x = (−I)^m y K_+(x, −y)ᶜ`. -/
theorem equation_1_1 (hme : Even m) (hm : 2 ≤ m) (x y : E) :
    kernelDiracLeft (evenCliffordFourierKernel m 1) (x, y) =
        ((-Complex.I) ^ m) • cliffordCoordMul
          (cliffordCoordConj (evenCliffordFourierKernel m 1 (x, -y))) (cliffordC m (euclideanVec
              x)) ∧
      kernelDiracRight (evenCliffordFourierKernel m 1) (x, y) =
        ((-Complex.I) ^ m) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cliffordCoordConj (evenCliffordFourierKernel m 1 (x, -y))) :=
  CliffordAnalysis.evenCliffordFourierKernel_system hme hm x y

/-- **[DBDS11, (2.6)], p. 5**, even `m`: `∂_y[K_∓(x, y)] = ∓(±I)^m K_±(x, y) x` and
`[K_±(x, y)]∂_x = ±(∓I)^m y K_∓(x, y)`, `K_± = evenCliffordFourierKernel m (±1)`. -/
theorem equation_2_6 (hme : Even m) (hm : 2 ≤ m) (x y : E) :
    kernelDiracLeft (evenCliffordFourierKernel m (-1)) (x, y) =
        (-Complex.I ^ m) • cliffordCoordMul (evenCliffordFourierKernel m 1 (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracLeft (evenCliffordFourierKernel m 1) (x, y) =
        ((-Complex.I) ^ m) • cliffordCoordMul (evenCliffordFourierKernel m (-1) (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (evenCliffordFourierKernel m 1) (x, y) =
        ((-Complex.I) ^ m) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (evenCliffordFourierKernel m (-1) (x, y)) ∧
      kernelDiracRight (evenCliffordFourierKernel m (-1)) (x, y) =
        (-Complex.I ^ m) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (evenCliffordFourierKernel m 1 (x, y)) :=
  CliffordAnalysis.evenCliffordFourierKernel_system_pm hme hm x y

/-- **[DBDS11, (2.7)–(2.8)], p. 6**, read through (4.6) and (6.1): for even `m`,
`K_+(x, y) = √(π/2)(A + B + (x ∧ y) C)` with `√(π/2) A = −f̃^{m/2−1}_m`,
`√(π/2) B = −f̂^{m/2−1}_m`, `√(π/2) C = −g^{m/2−1}_m`, whose sums are `equation_4_6_tilde`,
`equation_4_6_hat`, `equation_4_6_g`. -/
theorem equation_2_7 (hme : Even m) (hm : 2 ≤ m) (x y : E) :
    evenCliffordFourierKernel m 1 (x, y) =
      -(((cfClassTilde m (m / 2 - 1) ⟪x, y⟫ √(wedgeNormSq x y) +
        cfClassHat m (m / 2 - 1) ⟪x, y⟫ √(wedgeNormSq x y) : ℝ) : ℂ) • cliffordC m 1 +
      ((cfClassG m (m / 2 - 1) ⟪x, y⟫ √(wedgeNormSq x y) : ℝ) : ℂ) •
        cliffordC m (euclideanWedge x y)) :=
  CliffordAnalysis.evenCliffordFourierKernel_eq_profiles hme hm x y

/-- **[DBDS11, (2.9)], p. 6**, even `m`: `K_+(x, y) = K_−(x, −y)ᶜ`. -/
theorem equation_2_9 (hme : Even m) (hm : 2 ≤ m) (x y : E) :
    evenCliffordFourierKernel m 1 (x, y) =
      cliffordCoordConj (evenCliffordFourierKernel m (-1) (x, -y)) :=
  CliffordAnalysis.evenCliffordFourierKernel_eq_conj hme hm x y

/-- **[DBDS11, §2.2], p. 6**: and for even `m` the kernel is real-valued, `K_−(x, y) = K_+(x, −y)`.
-/
theorem section_2_kernel_real (hme : Even m) (hm : 2 ≤ m) :
    evenCliffordFourierKernel m (-1) = fun p => evenCliffordFourierKernel m 1 (p.1, -p.2) :=
  CliffordAnalysis.evenCliffordFourierKernel_neg_one_eq hme hm

/-- **[DBDS11, (2.10)], p. 6**: `F_±[φ_{s,P}] = exp(−iπ/2(s + k ± γ_{s,k})) φ_{s,P}`, i.e.
`F_±[ψ_{2p}] = (−1)^{p+k}(∓1)^k ψ_{2p}`, `F_±[ψ_{2p+1}] = I^m(−1)^{p+1}(∓1)^{k+m−1} ψ_{2p+1}`
(`equation_2_10_plus_even` …). -/
theorem equation_2_10 (hm : 0 < m) (σ : ℝ) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm σ ((cliffordHermiteFunction m s P).toLp 2) =
      evenCliffordFourierEigen m σ s k • (cliffordHermiteFunction m s P).toLp 2 :=
  evenCliffordFourierL2_cliffordHermiteFunction hm σ hP

/-- **[DBDS11, (2.10)], p. 6**: `F_+[ψ_{2p}] = (−1)ᵖ ψ_{2p}`. -/
theorem equation_2_10_plus_even (p k : ℕ) :
    evenCliffordFourierEigen m 1 (2 * p) k = (-1) ^ p :=
  evenCliffordFourierEigen_one_two_mul p k

/-- **[DBDS11, (2.10)], p. 6**: `F_−[ψ_{2p}] = (−1)^{p+k} ψ_{2p}`. -/
theorem equation_2_10_minus_even (p k : ℕ) :
    evenCliffordFourierEigen m (-1) (2 * p) k = (-1) ^ (p + k) :=
  evenCliffordFourierEigen_neg_one_two_mul p k

/-- **[DBDS11, (2.10)], p. 6**: `F_+[ψ_{2p+1}] = I^m (−1)^{p+1} (−1)^{k+m−1} ψ_{2p+1}`, i.e.
`(−1)^{p+k}(−I)^m`. -/
theorem equation_2_10_plus_odd (p k : ℕ) :
    evenCliffordFourierEigen m 1 (2 * p + 1) k = (-1) ^ (p + k) * (-Complex.I) ^ m :=
  evenCliffordFourierEigen_one_two_mul_add_one p k

/-- **[DBDS11, (2.10)], p. 6**: `F_−[ψ_{2p+1}] = I^m (−1)^{p+1} ψ_{2p+1}`. -/
theorem equation_2_10_minus_odd (p k : ℕ) :
    evenCliffordFourierEigen m (-1) (2 * p + 1) k = (-1) ^ (p + 1) * Complex.I ^ m :=
  evenCliffordFourierEigen_neg_one_two_mul_add_one p k


/-- **[DBDS11, §1, F2], p. 2**: the Fourier kernel `K(x, y) = e^{−I⟨x, y⟩}` solves `∂_{y_j} K(x, y)
= −I x_j K(x, y)`, `j = 1, …, m`. -/
theorem section_1_F2_solution (x y : E) :
    HasFDerivAt (fun y : E => Complex.exp (-(Complex.I * (⟪x, y⟫ : ℂ))))
      (Complex.exp (-(Complex.I * (⟪x, y⟫ : ℂ))) •
        (-Complex.I) • ((Complex.ofRealCLM).comp (innerSL ℝ x))) y :=
  ClassicalAnalysis.hasFDerivAt_cexp_neg_I_inner x y

/-- **[DBDS11, §1, F2], p. 2**: up to a multiplicative constant it is the unique solution: a
differentiable solution `K(x, ·)` is `K(x, 0) e^{−I⟨x, y⟩}`. -/
theorem section_1_F2_unique {x : E} {K : E → ℂ} {K' : E → E →L[ℝ] ℂ}
    (hK : ∀ y, HasFDerivAt K (K' y) y)
    (hsys : ∀ y v, K' y v = -(Complex.I * (⟪x, v⟫ : ℂ)) * K y) (y : E) :
    K y = K 0 * Complex.exp (-(Complex.I * (⟪x, y⟫ : ℂ))) :=
  ClassicalAnalysis.eq_mul_cexp_of_hasFDerivAt hK hsys y

/-- **[DBDS11, §1, F4], p. 2** ([Watson, §11.5]): with `z = |x||y|`, `w = ⟨ξ, η⟩`, `λ = (m − 2)/2 >
0`, `e^{−I⟨x, y⟩} = 2^λ Γ(λ) ∑_k (k + λ)(−I)^k z^{−λ} J_{k+λ}(z) C_k^λ(w)`. -/
theorem section_1_F4 {lam : ℝ} (hlam : 0 < lam) {z w : ℝ} (hz : 0 < z)
    (hw : w ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => ((2 ^ lam * Gamma lam * ((k : ℝ) + lam) *
        besselGegenbauerTerm lam k w z : ℝ) : ℂ) * (-Complex.I) ^ k)
      (Complex.exp (-(Complex.I * z * w))) :=
  ClassicalAnalysis.hasSum_cexp_neg_mul_gegenbauer hlam hz hw

/-- **[DBDS11, §1], p. 3**: the `m − 1` solutions `K^i_{+,m}`, `i = 0, …, m − 2`, are linearly
independent — already their scalar parts `f^i` on the line `t = 0`. -/
theorem section_1_independent {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ≠ 0) :
    ∀ M ≤ m - 1, ∀ c : ℕ → ℝ, (∀ s, ∑ i ∈ range M, c i * cfClassF a m i s 0 = 0) →
      ∀ i < M, c i = 0 :=
  ClassicalAnalysis.eq_zero_of_sum_cfClassF_eq_zero hm ha

/-- **[DBDS11, (2.3)], p. 5**: `w C_{n−1}^{λ+1}(w) = n/(2(n+λ)) C_n^{λ+1}(w) + (n+2λ)/(2(n+λ))
C_{n−2}^{λ+1}(w)`, multiplied out (`μ = λ + 1`, `n + 2` for `n`). -/
theorem equation_2_3 (μ : ℝ) (n : ℕ) :
    C (2 * ((n : ℝ) + 1 + μ)) * X * gegenbauerPolynomial μ (n + 1) =
      C ((n : ℝ) + 2) * gegenbauerPolynomial μ (n + 2) +
        C ((n : ℝ) + 2 * μ) * gegenbauerPolynomial μ n :=
  ClassicalAnalysis.two_mul_X_mul_gegenbauerPolynomial_succ μ n

/-- **[DBDS11, §3], p. 7**: `|(z/2)^{−λ−k} J_{k+λ}(z)| ≤ 1/Γ(k + λ + 1)`, in the form `|z^{−λ}
J_{k+λ}(z)| ≤ 2^{−λ}(z/2)^k/Γ(k + λ + 1)`. -/
theorem section_3_bessel_estimate {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) {z : ℝ} (hz : 0 < z) :
    |z ^ (-μ) * besselJ ((k : ℝ) + μ) z| ≤ 2 ^ (-μ) * (z / 2) ^ k / Gamma (k + μ + 1) :=
  ClassicalAnalysis.abs_rpow_neg_mul_besselJ_le hμ k hz

/-- **[DBDS11, §3], p. 8** (Ben Saïd–Kobayashi–Ørsted, Lemma 4.9): `sup_{−1≤w≤1} |C_k^λ(w)|/λ ≤ B(λ)
k^{2λ−1}` for `λ = N/2` (the paper's `λ = (m − 2)/2`), `k ≥ 1`, with `B(λ) = 2`. -/
theorem section_3_gegenbauer_estimate {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) {w : ℝ}
    (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    |(gegenbauerPolynomial ((N : ℝ) / 2) k).eval w| / ((N : ℝ) / 2) ≤ 2 * (k : ℝ) ^ (N - 1) :=
  ClassicalAnalysis.abs_gegenbauerPolynomial_div_le hN hk hw

/-- **[DBDS11, §3], p. 8**: for coefficients of polynomial growth (`α_k` a rational function of `k`)
the series (3.2) converges absolutely. -/
theorem section_3_convergence (hμ : 0 < μ) (ha : CoeffPolyBounded a) {w z : ℝ}
    (hw : w ∈ Icc (-1 : ℝ) 1) (hz : 0 < z) :
    HasSum (fun k => a k * (besselGegenbauerTerm μ k w z : ℂ)) (besselGegenbauerSeries μ a w z) :=
  ClassicalAnalysis.hasSum_besselGegenbauerSeries hμ ha hw hz

/-- **[DBDS11, §3], p. 8**: and its sum is continuous on `[−1, 1] × (0, ∞)` (locally uniform
convergence). -/
theorem section_3_convergence_continuous (hμ : 0 < μ) (ha : CoeffPolyBounded a) :
    ContinuousOn (fun p : ℝ × ℝ => besselGegenbauerSeries μ a p.1 p.2) (Set.Icc (-1) 1 ×ˢ Set.Ioi
        0) :=
  ClassicalAnalysis.continuousOn_besselGegenbauerSeries_prod hμ ha

/-- **[DBDS11, Proposition 3.1], first display, p. 8**: `F_−[f(x) M_k(x)](y) = (λ/(λ+k) α_k −
k/(2(k+λ)) β_k) M_k(η) ∫₀^∞ r^{m+k−1} f₀(r) z^{−λ} J_{k+λ}(z) dr`, `z = r|y|`. -/
theorem proposition_3_1_monogenic (hm : 3 ≤ m) {α β : ℕ → ℂ} (hα : CoeffPolyBounded α)
    (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (f₀ : ℝ → ℝ) {y : E} (hy : y ≠ 0)
    (hint : Integrable fun x : E => cliffordCoordMul (bgKernel m α β (x, y))
      (f₀ ‖x‖ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)))) :
    bgTransform m (bgKernel m α β)
        (fun x => f₀ ‖x‖ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k -
          (((k : ℝ) / (2 * ((k : ℝ) + ((m : ℝ) - 2) / 2)) : ℝ) : ℂ) * β k) *
        ((∫ r in Ioi (0 : ℝ), r ^ (m + k - 1) * f₀ r * ((r * ‖y‖) ^ (-(((m : ℝ) - 2) / 2)) *
          besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) (r * ‖y‖)) : ℝ) : ℂ)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖y‖⁻¹ • y))) :=
  CliffordAnalysis.bgTransform_radial_mul_monogenic hm hα hβ hP f₀ hy hint

/-- **[DBDS11, Proposition 3.1], second display, p. 8**: `F_−[f(x) x M_k(x)](y) = (λ/(λ+k+1) α_{k+1}
+ (k+1+2λ)/(2(k+1+λ)) β_{k+1}) η M_k(η) ∫₀^∞ r^{m+k} f₀(r) z^{−λ} J_{k+1+λ}(z) dr`. -/
theorem proposition_3_1_vector (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (f₀ : ℝ → ℝ) {y : E} (hy : y ≠ 0)
    (hint : Integrable fun x : E => cliffordCoordMul (bgKernel m α β (x, y))
      (f₀ ‖x‖ • cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)))) :
    bgTransform m (bgKernel m α β)
        (fun x => f₀ ‖x‖ •
          cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x))) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + (k + 1)) : ℝ) : ℂ) * α (k + 1) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + (k + 1))) : ℝ) :
            ℂ) * β (k + 1)) *
        ((∫ r in Ioi (0 : ℝ), r ^ (m + k) * f₀ r * ((r * ‖y‖) ^ (-(((m : ℝ) - 2) / 2)) *
          besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) (r * ‖y‖)) : ℝ) : ℂ)) •
        cliffordC m (euclideanVec (‖y‖⁻¹ • y) *
          cliffordPolynomialRealize m P (WithLp.ofLp (‖y‖⁻¹ • y))) :=
  CliffordAnalysis.bgTransform_radial_mul_vector_monogenic hm hα hβ hP f₀ hy hint

/-- **[DBDS11, proof of Theorem 3.2], p. 9** ([Szegő, exercise 21, p. 371]): `∫₀^∞ r^{2λ+1}(rs)^{−λ}
J_{k+λ}(rs) r^k L_j^{k+λ}(r²) e^{−r²/2} dr = (−1)^j s^k L_j^{k+λ}(s²) e^{−s²/2}`. -/
theorem theorem_3_2_laguerre_hankel (hm : 3 ≤ m) (k j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), r ^ (m + k - 1) *
        ((generalizedLaguerre ((m : ℝ) / 2 + k - 1) j).eval (r ^ 2) * Real.exp (-r ^ 2 / 2)) *
        ((r * ρ) ^ (-(((m : ℝ) - 2) / 2)) * besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) (r * ρ)) =
      (-1) ^ j * ρ ^ k * Real.exp (-ρ ^ 2 / 2) *
        (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j).eval (ρ ^ 2) :=
  CliffordAnalysis.integral_radial_laguerre_besselJ hm k j hρ

/-- **[DBDS11, Theorem 3.2], (3.3) first display, p. 8**: `F_−[ψ_{2j,k,ℓ}] = (λ/(λ+k) α_k −
k/(2(λ+k)) β_k)(−1)^j ψ_{2j,k,ℓ}`. -/
theorem theorem_3_2_minus_even (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0) :
    bgTransform m (bgKernel m α β)
        (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k -
          (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * β k) * (-1) ^ j) •
        gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P y :=
  CliffordAnalysis.bgTransform_gaussRadialMonogenic hm hα hβ hP j hy

/-- **[DBDS11, Theorem 3.2], (3.3) second display, p. 8**: `F_−[ψ_{2j+1,k,ℓ}] = (λ/(λ+k+1) α_{k+1} +
(k+1+2λ)/(2(λ+k+1)) β_{k+1})(−1)^j ψ_{2j+1,k,ℓ}`. -/
theorem theorem_3_2_minus_odd (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0) :
    bgTransform m (bgKernel m α β)
        (gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) * α (k + 1) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) :
            ℂ) * β (k + 1)) * (-1) ^ j) •
        gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y :=
  CliffordAnalysis.bgTransform_gaussRadialVecMonogenic hm hα hβ hP j hy

/-- **[DBDS11, Theorem 3.2], third display, p. 8**: `F_+[ψ_{2j,k,ℓ}] = (λ/(λ+k) ᾱ_k − k/(2(λ+k))
β̄_k)(−1)^{j+k} ψ_{2j,k,ℓ}`. -/
theorem theorem_3_2_plus_even (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0) :
    bgTransform m (cfClassKernelMinus (bgKernel m α β))
        (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * conj (α k) -
          (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * conj (β k)) * (-1) ^ (j + k)) •
        gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P y :=
  CliffordAnalysis.bgTransform_minus_gaussRadialMonogenic hm hα hβ hP j hy

/-- **[DBDS11, Theorem 3.2], fourth display, p. 8**: `F_+[ψ_{2j+1,k,ℓ}] = (λ/(λ+k+1) ᾱ_{k+1} +
(k+1+2λ)/(2(λ+k+1)) β̄_{k+1})(−1)^{j+k+1} ψ_{2j+1,k,ℓ}`. -/
theorem theorem_3_2_plus_odd (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0) :
    bgTransform m (cfClassKernelMinus (bgKernel m α β))
        (gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) * conj (α (k + 1)) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) :
            ℂ) * conj (β (k + 1))) * (-1) ^ (j + k + 1)) •
        gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y :=
  CliffordAnalysis.bgTransform_minus_gaussRadialVecMonogenic hm hα hβ hP j hy

/-- **[DBDS11, Theorem 3.3], p. 9**: the kernel with `(α_k + β_k)/N` and `−β_k/N` inverts `F_−` on
`ψ_{2j,k,ℓ}`, both ways. -/
theorem theorem_3_3_even (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) (hN : ∀ k, bgInverseDenom m α β k ≠ 0)
    (hγ : CoeffPolyBounded fun k => (α k + β k) / bgInverseDenom m α β k)
    (hδ : CoeffPolyBounded fun k => -β k / bgInverseDenom m α β k) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E}
    (hy : y ≠ 0) :
    bgTransform m (bgKernel m (fun k => (α k + β k) / bgInverseDenom m α β k)
        (fun k => -β k / bgInverseDenom m α β k))
        (bgTransform m (bgKernel m α β)
          (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P)) y =
      gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P y ∧
    bgTransform m (bgKernel m α β)
        (bgTransform m (bgKernel m (fun k => (α k + β k) / bgInverseDenom m α β k)
          (fun k => -β k / bgInverseDenom m α β k))
          (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P)) y =
      gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P y :=
  CliffordAnalysis.bgTransform_inverse_gaussRadialMonogenic hm hα hβ hN hγ hδ hP j hy

/-- **[DBDS11, Theorem 3.3], p. 9**: and on `ψ_{2j+1,k,ℓ}`. -/
theorem theorem_3_3_odd (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) (hN : ∀ k, bgInverseDenom m α β k ≠ 0)
    (hγ : CoeffPolyBounded fun k => (α k + β k) / bgInverseDenom m α β k)
    (hδ : CoeffPolyBounded fun k => -β k / bgInverseDenom m α β k) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E}
    (hy : y ≠ 0) :
    bgTransform m (bgKernel m (fun k => (α k + β k) / bgInverseDenom m α β k)
        (fun k => -β k / bgInverseDenom m α β k))
        (bgTransform m (bgKernel m α β)
          (gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P)) y =
      gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y ∧
    bgTransform m (bgKernel m α β)
        (bgTransform m (bgKernel m (fun k => (α k + β k) / bgInverseDenom m α β k)
          (fun k => -β k / bgInverseDenom m α β k))
          (gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P)) y =
      gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y :=
  CliffordAnalysis.bgTransform_inverse_gaussRadialVecMonogenic hm hα hβ hN hγ hδ hP j hy

/-- **[DBDS11, §3], p. 10** ([Som88]): `ψ_{2j+1,k,ℓ} = −½(∂_x − x) ψ_{2j,k,ℓ}`, the step of
`ψ_{j,k,ℓ} = ((−1)^j 2^{−j}/⌊j/2⌋!)(∂_x − x)^j[M_k e^{−r²/2}]` used there. -/
theorem section_3_recall {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) (y : E) :
    diracSubPos (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P) y =
      (-2 : ℂ) • gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y :=
  CliffordAnalysis.diracSubPos_gaussRadialMonogenic hP j y

/-- **[DBDS11, §3], p. 10**: (3.4) on `ψ_{2j,k,ℓ}` forces `λ ᾱ_{k+1} + (k+1+2λ)/2 β̄_{k+1} = (−I)^m
(−1)^{k+1} (λ+k+1)/(λ+k) (λ α_k − k/2 β_k)`. -/
theorem section_3_condition (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0)
    (hψ : gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y ≠ 0)
    (h34 : bgTransform m (cfClassKernelMinus (bgKernel m α β))
        (diracSubPos (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P)) y =
      (-Complex.I) ^ m • diracSubPos (bgTransform m (bgKernel m α β)
        (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P)) y) :
    ((((m : ℝ) - 2) / 2 : ℝ) : ℂ) * conj (α (k + 1)) +
        (((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / 2 : ℝ) * conj (β (k + 1)) =
      (-Complex.I) ^ m * (-1) ^ (k + 1) *
        ((((((m : ℝ) - 2) / 2 + k + 1) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ)) *
        ((((m : ℝ) - 2) / 2 : ℝ) * α k - ((k : ℝ) / 2 : ℝ) * β k) :=
  CliffordAnalysis.bg_condition_of_cliffordFourierSystem hm hα hβ hP j hy hψ h34

/-- **[DBDS11, §4.1], p. 10**: `∂_y[f + (x ∧ y) g] = x(∂_s f + (m − 1) g + t ∂_t g) + x(x ∧ y)(∂_s g
− (1/t)∂_t f)`, in `q = t²`: `t∂_t = 2q∂_q`, `(1/t)∂_t = 2∂_q`. -/
theorem section_4_1_dirac {F G : ℝ × ℝ → ℝ} {Fq Fs Gq Gs : ℝ} (x y : E)
    (hF : HasFDerivAt F (Fq • ContinuousLinearMap.fst ℝ ℝ ℝ + Fs • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x y, ⟪x, y⟫))
    (hG : HasFDerivAt G (Gq • ContinuousLinearMap.fst ℝ ℝ ℝ + Gs • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x y, ⟪x, y⟫)) :
    kernelDiracLeft (scalarBivectorKernel F G) (x, y) =
      cliffordC m (euclideanVec x *
        ((Fs + ((m : ℝ) - 1) * G (wedgeNormSq x y, ⟪x, y⟫) + 2 * wedgeNormSq x y * Gq) • 1 +
          (Gs - 2 * Fq) • euclideanWedge x y)) :=
  CliffordAnalysis.kernelDiracLeft_scalarBivectorKernel x y hF hG

/-- **[DBDS11, §4.1], p. 11**: `x (x ∧ y) = −(x ∧ y) x`. -/
theorem section_4_1_wedge (x ξ : E) : euclideanVec x * euclideanWedge x ξ =
    -(euclideanWedge x ξ * euclideanVec x) :=
  CliffordAnalysis.euclideanVec_left_mul_euclideanWedge x ξ

/-- **[DBDS11, (4.1)], p. 10**: for even `m`, `K^i_{+,m}` solves `∂_y[K⁺] = a K⁻ x`, `[K⁺]∂_x = a y
K⁻`, `a = (−1)^{m/2}`, `K⁻(x, y) = K⁺(x, −y)`. -/
theorem equation_4_1 (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (x y : E) :
    kernelDiracLeft (cfClassKernelEven m i) (x, y) =
        ((-1) ^ (m / 2) : ℂ) • cliffordCoordMul (cfClassKernelMinus (cfClassKernelEven m i) (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (cfClassKernelEven m i) (x, y) =
        ((-1) ^ (m / 2) : ℂ) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cfClassKernelMinus (cfClassKernelEven m i) (x, y)) :=
  CliffordAnalysis.cfClassKernelEven_system m hm hi x y

/-- **[DBDS11, (4.3)–(4.4)], p. 11**: the ansatz `f = ∑ s^{k−j} f_j(t)`, `g = ∑ s^{k−j} g_j(t)`
turns (4.2) into the system for the coefficients (indexed by the power `p = k − j` of `s`). -/
theorem equation_4_3_4 {m : ℕ} {a : ℝ} {N : ℕ} {f g : ℝ → ℝ → ℝ} {F G : ℕ → ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hF : ∀ p, DifferentiableAt ℝ (F p) t) (hG : ∀ p, DifferentiableAt ℝ (G p) t)
    (hf : ∀ s, ∀ t > 0, f s t = ∑ p ∈ range (N + 1), s ^ p * F p t)
    (hg : ∀ s, ∀ t > 0, g s t = ∑ p ∈ range (N + 1), s ^ p * G p t)
    (h : IsCFSystemSolution m a f g) :
    ∀ p ≤ N, (if p < N then ((p : ℝ) + 1) * F (p + 1) t else 0) + t * deriv (G p) t +
        ((m : ℝ) - 1) * G p t = a * (-1) ^ p * F p t ∧
      (if p < N then ((p : ℝ) + 1) * G (p + 1) t else 0) - 1 / t * deriv (F p) t =
        a * (-1) ^ p * G p t :=
  ClassicalAnalysis.cfSystem_coeff ht hF hG hf hg h

/-- **[DBDS11, (4.5)], p. 11**: decoupled, `t g_j″ + m g_j′ + t g_j = −(k−j+1)(k−j+2) t g_{j−2}`. -/
theorem equation_4_5 {m : ℕ} {a : ℝ} (ha : a ^ 2 = 1) {F G F' G' G'' : ℕ → ℝ → ℝ}
    {p : ℕ} {t : ℝ} (ht : 0 < t)
    (h1 : ∀ t > 0, ((p : ℝ) + 1) * F (p + 1) t + t * G' p t + ((m : ℝ) - 1) * G p t =
      a * (-1) ^ p * F p t)
    (h2 : ((p : ℝ) + 1) * G (p + 1) t - 1 / t * F' p t = a * (-1) ^ p * G p t)
    (h2' : ((p : ℝ) + 2) * G (p + 2) t - 1 / t * F' (p + 1) t = a * (-1) ^ (p + 1) * G (p + 1) t)
    (hFp : HasDerivAt (F p) (F' p t) t) (hFp1 : HasDerivAt (F (p + 1)) (F' (p + 1) t) t)
    (hGp : HasDerivAt (G p) (G' p t) t) (hG'p : HasDerivAt (fun t => G' p t) (G'' p t) t) :
    t * G'' p t + m * G' p t + t * G p t = -(((p : ℝ) + 1) * ((p : ℝ) + 2)) * t * G (p + 2) t :=
  ClassicalAnalysis.cfSystem_secondOrder ha ht h1 h2 h2' hFp hFp1 hGp hG'p

/-- **[DBDS11, §4.1], p. 11**: `h = J̃_b` solves `t h″ + m h′ + t h = (2b − m + 1) t^{−b}
J_{b+1}(t)`. -/
theorem section_4_1_bessel_identity {b : ℝ} (hb : -1 < b) (m t : ℝ) :
    HasDerivAt (fun t => besselRatio b (t ^ 2)) (-(t * besselRatio (b + 1) (t ^ 2))) t ∧
      HasDerivAt (fun t => -(t * besselRatio (b + 1) (t ^ 2)))
        (-besselRatio (b + 1) (t ^ 2) + t ^ 2 * besselRatio (b + 2) (t ^ 2)) t ∧
      t * (-besselRatio (b + 1) (t ^ 2) + t ^ 2 * besselRatio (b + 2) (t ^ 2)) +
          m * -(t * besselRatio (b + 1) (t ^ 2)) + t * besselRatio b (t ^ 2) =
        (2 * b - m + 1) * (t * besselRatio (b + 1) (t ^ 2)) ∧
      (0 < t → t * besselRatio (b + 1) (t ^ 2) = t ^ (-b) * besselJ (b + 1) t) :=
  ClassicalAnalysis.besselODE_besselRatio hb m t

/-- **[DBDS11, §4.1], p. 11**: the solutions not singular at `t = 0` of the system for `(g₀, f₀)`
are `g₀ = c₀ J̃_{(m−1)/2}`, `f₀ = c₀ a (−1)^k J̃_{(m−3)/2}`. -/
theorem section_4_1_g0 {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : |α| = 1)
    {u v du dv : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hdu : ∀ t > 0, HasDerivAt u (du t) t) (hdv : ∀ t > 0, HasDerivAt v (dv t) t)
    (h1 : ∀ t > 0, ((m : ℝ) - 1) * u t + t * du t = α * v t)
    (h2 : ∀ t > 0, dv t = -(α * t * u t)) :
    ∀ t > 0, u t = α * v 0 / besselRatio (((m : ℝ) - 3) / 2) 0 *
        besselRatio (((m : ℝ) - 3) / 2 + 1) (t ^ 2) ∧
      v t = α * v 0 / besselRatio (((m : ℝ) - 3) / 2) 0 * α *
        besselRatio (((m : ℝ) - 3) / 2) (t ^ 2) :=
  ClassicalAnalysis.eq_besselRatio_of_besselSystem hm hα hu hv hdu hdv h1 h2

/-- **[DBDS11, §4.1], p. 11**: and these solve it. -/
theorem section_4_1_g0_solution {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : α ^ 2 = 1) (t : ℝ) :
    HasDerivAt (fun t => besselRatio (((m : ℝ) - 3) / 2 + 1) (t ^ 2))
        (-(t * besselRatio (((m : ℝ) - 3) / 2 + 2) (t ^ 2))) t ∧
      HasDerivAt (fun t => α * besselRatio (((m : ℝ) - 3) / 2) (t ^ 2))
        (-(α * t * besselRatio (((m : ℝ) - 3) / 2 + 1) (t ^ 2))) t ∧
      ((m : ℝ) - 1) * besselRatio (((m : ℝ) - 3) / 2 + 1) (t ^ 2) +
          t * -(t * besselRatio (((m : ℝ) - 3) / 2 + 2) (t ^ 2)) =
        α * (α * besselRatio (((m : ℝ) - 3) / 2) (t ^ 2)) :=
  ClassicalAnalysis.besselSystem_besselRatio hm hα t

/-- **[DBDS11, §4.1], p. 12**: each `(f^i_m, g^i_m)` solves (4.2). -/
theorem section_4_1_solutions {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ^ 2 = 1) {i : ℕ}
    (hi : i ≤ m - 2) : IsCFSystemSolution m a (cfClassF a m i) (cfSolG m i) :=
  ClassicalAnalysis.isCFSystemSolution_cfClass hm ha hi

/-- **[DBDS11, §4.1], p. 12**: every solution of (4.2) polynomial in `s` of degree `< N ≤ m − 1`,
regular at `t = 0`, is `∑_i c_i (f^i_m, g^i_m)`. -/
theorem section_4_1_general {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ^ 2 = 1) :
    ∀ N ≤ m - 1, ∀ f g, IsRegularPolyPair N f g → IsCFSystemSolution m a f g →
      ∃ c : ℕ → ℝ, ∀ s, ∀ t > 0, f s t = ∑ i ∈ range N, c i * cfClassF a m i s t ∧
        g s t = ∑ i ∈ range N, c i * cfSolG m i s t :=
  ClassicalAnalysis.eq_sum_cfClass_of_isCFSystemSolution hm ha

/-- **[DBDS11, (4.6)/(5.3)], p. 13**: `f̃^i_m(s, t) = −c_m ∑_ℓ s^{i−1−2ℓ}(1/(2^ℓ
ℓ!))(Γ(i+1)/Γ(i−2ℓ)) J̃_{(m−2ℓ−3)/2}(t)`, `c_m = √(π/2)` (even `m`), `1` (odd `m`). -/
theorem equation_4_6_tilde (m : ℕ) {i : ℕ} (hi : 1 ≤ i) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    cfClassTilde m i s t = -cfClassConst m * ∑ l ∈ range ((i - 1) / 2 + 1),
      s ^ (i - 1 - 2 * l) * (1 / (2 ^ l * (l ! : ℝ))) * (Gamma (i + 1) / Gamma (i - 2 * l)) *
        (t ^ (-(((m : ℝ) - 2 * l - 3) / 2)) * besselJ (((m : ℝ) - 2 * l - 3) / 2) t) :=
  ClassicalAnalysis.cfClassTilde_eq_sum m hi s ht

/-- **[DBDS11, (4.6)/(5.3)], p. 13**: `f̂^i_m(s, t) = (−1)^{⌈m/2⌉+i} c_m ∑_ℓ s^{i−2ℓ}(1/(2^ℓ
ℓ!))(Γ(i+1)/Γ(i+1−2ℓ)) J̃_{(m−2ℓ−3)/2}(t)`; at `i = 0` the Fourier–Bessel kernel (2.11). -/
theorem equation_4_6_hat (m i : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    cfClassHat m i s t = (-1) ^ ((m + 1) / 2 + i) * cfClassConst m * ∑ l ∈ range (i / 2 + 1),
      s ^ (i - 2 * l) * (1 / (2 ^ l * (l ! : ℝ))) * (Gamma (i + 1) / Gamma (i + 1 - 2 * l)) *
        (t ^ (-(((m : ℝ) - 2 * l - 3) / 2)) * besselJ (((m : ℝ) - 2 * l - 3) / 2) t) :=
  ClassicalAnalysis.cfClassHat_eq_sum m i s ht

/-- **[DBDS11, (4.6)/(5.3)], p. 13**: `g^i_m(s, t) = c_m ∑_ℓ s^{i−2ℓ}(1/(2^ℓ ℓ!))(Γ(i+1)/Γ(i+1−2ℓ))
J̃_{(m−2ℓ−1)/2}(t)`. -/
theorem equation_4_6_g (m i : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    cfClassG m i s t = cfClassConst m * ∑ l ∈ range (i / 2 + 1),
      s ^ (i - 2 * l) * (1 / (2 ^ l * (l ! : ℝ))) * (Gamma (i + 1) / Gamma (i + 1 - 2 * l)) *
        (t ^ (-(((m : ℝ) - 2 * l - 1) / 2)) * besselJ (((m : ℝ) - 2 * l - 1) / 2) t) :=
  ClassicalAnalysis.cfClassG_eq_sum m i s ht

/-- **[DBDS11, proof of Proposition 4.1], p. 15**: `z^{−1}∂_w J̃_α(t) = s J̃_{α+1}(t)`. -/
theorem proposition_4_1_derivative {α : ℝ} (hα : -1 < α) {z : ℝ} (hz : z ≠ 0) {w : ℝ}
    (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    z⁻¹ * deriv (fun w => besselRatio α ((z * √(1 - w ^ 2)) ^ 2)) w =
      z * w * besselRatio (α + 1) ((z * √(1 - w ^ 2)) ^ 2) :=
  ClassicalAnalysis.deriv_besselRatio_w hα hz hw

/-- **[DBDS11, proof of Proposition 4.1], p. 15**: `z^{−1}∂_w s^α = α s^{α−1}`. -/
theorem proposition_4_1_power (α : ℕ) {z : ℝ} (hz : z ≠ 0) (w : ℝ) :
    z⁻¹ * deriv (fun w => (z * w) ^ α) w = α * (z * w) ^ (α - 1) :=
  ClassicalAnalysis.deriv_pow_w α hz w

/-- **[DBDS11, Proposition 4.1, (4.7) and (4.11); Proposition 5.2, (5.4)], p. 14, p. 23**:
`f̃^{i+1}_{m+2} = ((i+1)/i) z^{−1}∂_w f̃^i_m`. -/
theorem proposition_4_1_tilde {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m - 2) {z : ℝ} (hz : 0 < z)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    cfClassTilde (m + 2) (i + 1) (z * w) (z * √(1 - w ^ 2)) =
      ((i + 1) / i) * z⁻¹ * deriv (fun w => cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) w :=
  ClassicalAnalysis.cfClassTilde_succ_eq_deriv hi him hz hw

/-- **[DBDS11, Proposition 4.1, (4.8), (4.10), (4.11); Proposition 5.2], p. 14, p. 23**:
`f̂^{i+1}_{m+2} = z^{−1}∂_w f̂^i_m`. -/
theorem proposition_4_1_hat {m i : ℕ} (him : i + 2 ≤ m) {z : ℝ} (hz : 0 < z)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    cfClassHat (m + 2) (i + 1) (z * w) (z * √(1 - w ^ 2)) =
      z⁻¹ * deriv (fun w => cfClassHat m i (z * w) (z * √(1 - w ^ 2))) w :=
  ClassicalAnalysis.cfClassHat_succ_eq_deriv him hz hw

/-- **[DBDS11, Proposition 4.1, (4.9), (4.10), (4.11); Proposition 5.2], p. 14, p. 23**:
`g^{i+1}_{m+2} = −(1/(i+1)) z^{−1}∂_w f̃^{i+1}_{m+2}`. -/
theorem proposition_4_1_g {m i : ℕ} (him : i ≤ m) {z : ℝ} (hz : 0 < z)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    cfClassG (m + 2) (i + 1) (z * w) (z * √(1 - w ^ 2)) =
      -(1 / ((i : ℝ) + 1)) * (z⁻¹ * deriv (fun w =>
        cfClassTilde (m + 2) (i + 1) (z * w) (z * √(1 - w ^ 2))) w) :=
  ClassicalAnalysis.cfClassG_succ_eq_deriv him hz hw

/-- **[DBDS11, (4.10); Proposition 5.2], p. 14, p. 23**: `f̃^1_{m+2} = (−1)^{m/2−1} s^{−1}
f̂^1_{m+2}` (`(−1)^{(m−1)/2}` for odd `m`). -/
theorem proposition_4_1_start (m : ℕ) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    cfClassTilde (m + 2) 1 s t = (-1) ^ ((m + 1) / 2 + 1) * s⁻¹ * cfClassHat (m + 2) 1 s t :=
  ClassicalAnalysis.cfClassTilde_one_eq m hs t

/-- **[DBDS11, Theorem 4.2], Case 1, p. 16**: the series of `f̃^i_m`, `i` even. -/
theorem theorem_4_2_tilde_even {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Even i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(i : ℝ) * ((m / 2 - 2) ! : ℝ) * 2 ^ (m / 2 - 2) * (4 * j + m) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - i - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2 + 1) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j + 1)).eval w))
      (cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassTilde_even_even hm hm4 hi him hz hw

/-- **[DBDS11, Theorem 4.2], Case 1, p. 16**: the series of `f̂^i_m`, `i` even. -/
theorem theorem_4_2_hat_even {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Even i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => (-1) ^ (m / 2) * ((m / 2 - 2) ! : ℝ) * 2 ^ (m / 2 - 1) *
        (2 * j + (m : ℝ) / 2 - 1) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - 3 - i)‼ : ℕ) : ℝ) *
        (z ^ (1 - (m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2 - 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j)).eval w))
      (cfClassHat m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassHat_even_even hm hm4 hi him hz hw

/-- **[DBDS11, Theorem 4.2], Case 1, p. 16**: the series of `g^i_m`, `i` even. -/
theorem theorem_4_2_g_even {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Even i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => ((m / 2 - 1) ! : ℝ) * 2 ^ (m / 2 - 1) * (4 * j + m) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - i - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval w))
      (cfClassG m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassG_even_even hm hm4 hi him hz hw

/-- **[DBDS11, Theorem 4.2], Case 2, p. 16**: the series of `f̃^i_m`, `i` odd. -/
theorem theorem_4_2_tilde_odd {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Odd i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(i : ℝ) * ((m / 2 - 2) ! : ℝ) * 2 ^ (m / 2 - 2) * (4 * j + m - 2) *
        (((2 * j + i - 2)‼ : ℕ) : ℝ) / (((2 * j + m - i - 2)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2 + 1) * besselJ (2 * j + (m : ℝ) / 2 - 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j)).eval w))
      (cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassTilde_even_odd hm hm4 hi him hz hw

/-- **[DBDS11, Theorem 4.2], Case 2, p. 16**: the series of `f̂^i_m`, `i` odd. -/
theorem theorem_4_2_hat_odd {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Odd i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => (-1) ^ (m / 2 + 1) * ((m / 2 - 2) ! : ℝ) * 2 ^ (m / 2 - 1) *
        (2 * j + (m : ℝ) / 2) *
        (((2 * j + i)‼ : ℕ) : ℝ) / (((2 * j + m - i - 2)‼ : ℕ) : ℝ) *
        (z ^ (1 - (m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j + 1)).eval w))
      (cfClassHat m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassHat_even_odd hm hm4 hi him hz hw

/-- **[DBDS11, Theorem 4.2], Case 2, p. 16**: the series of `g^i_m`, `i` odd. -/
theorem theorem_4_2_g_odd {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Odd i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => ((m / 2 - 1) ! : ℝ) * 2 ^ (m / 2 - 1) * (4 * j + m + 2) *
        (((2 * j + i)‼ : ℕ) : ℝ) / (((2 * j + m - i)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2 + 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j + 1)).eval w))
      (cfClassG m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassG_even_odd hm hm4 hi him hz hw

/-- **[DBDS11, Theorem 4.2] at `m = 2`, p. 16**: the series of `g^0_2`. -/
theorem theorem_4_2_g_two {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => ((2 / 2 - 1) ! : ℝ) * 2 ^ (2 / 2 - 1) * (4 * j + 2) *
        (((2 * j + 0 - 1)‼ : ℕ) : ℝ) / (((2 * j + 2 - 0 - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(2 : ℝ) / 2) * besselJ (2 * j + (2 : ℝ) / 2) z *
          (gegenbauerPolynomial ((2 : ℝ) / 2) (2 * j)).eval w))
      (cfClassG 2 0 (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassG_two hz hw

/-- **[DBDS11, Theorem 4.2] at `m = 2`, p. 16**: the series of `f̂^0_2`, read through
`Γ(λ)(k+λ)C_k^λ → C_k^1 − C_{k−2}^1`. -/
theorem theorem_4_2_hat_two {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => if Even k then -(besselJ k z * ((gegenbauerPolynomial 1 k).eval w -
        if 2 ≤ k then (gegenbauerPolynomial 1 (k - 2)).eval w else 0)) else 0)
      (cfClassHat 2 0 (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassHat_two hz hw

/-- **[DBDS11, proof of Theorem 4.2], p. 17**: `g^0_m = s^{−1} g^1_m`. -/
theorem section_4_3_g_zero (m : ℕ) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    cfClassG m 0 s t = s⁻¹ * cfClassG m 1 s t :=
  ClassicalAnalysis.cfClassG_zero_eq m hs t

/-- **[DBDS11, proof of Theorem 4.2], p. 18**: `g^{m−2}_m = s g^{m−3}_m + (m − 3) g^{m−4}_{m−2}`
(general index). -/
theorem section_4_3_g_top (m n : ℕ) (s t : ℝ) :
    cfClassG (m + 2) (n + 1) s t = s * cfClassG (m + 2) n s t + n * cfClassG m (n - 1) s t :=
  ClassicalAnalysis.cfClassG_succ_succ_eq m n s t

/-- **[DBDS11, proof of Theorem 4.2], p. 19**: `f̂^0_m = −(−1)^{m/2} f̃^1_m`. -/
theorem section_4_3_hat_zero (m : ℕ) (s t : ℝ) :
    cfClassHat m 0 s t = -(-1) ^ ((m + 1) / 2) * cfClassTilde m 1 s t :=
  ClassicalAnalysis.cfClassHat_zero_eq m s t

/-- **[DBDS11, proof of Theorem 4.2], p. 19**: `f̂^{m−2}_m = −s f̂^{m−3}_m − (m − 3) f̂^{m−4}_{m−2}`
(general index). -/
theorem section_4_3_hat_top (m n : ℕ) (s t : ℝ) :
    cfClassHat (m + 2) (n + 1) s t = -s * cfClassHat (m + 2) n s t - n * cfClassHat m (n - 1) s t :=
  ClassicalAnalysis.cfClassHat_succ_succ_eq m n s t

/-- **[DBDS11, proof of Theorem 4.2], p. 20**: `f̃^{m−2}_m = ((m−2)/(m−3)) s f̃^{m−3}_m + (m − 2)
f̃^{m−4}_{m−2}` (general index). -/
theorem section_4_3_tilde_top (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    cfClassTilde (m + 2) (n + 1) s t =
      ((n + 1) / n) * s * cfClassTilde (m + 2) n s t + (n + 1) * cfClassTilde m (n - 1) s t :=
  ClassicalAnalysis.cfClassTilde_succ_succ_eq m hn s t

/-- **[DBDS11, (4.12)], first display, p. 20**: `F^i_{+,m}[ψ_{2p,k,ℓ}] = 2^{1−m/2}/Γ(m/2) (λ/(λ+k)
α_k − k/(2(λ+k)) β_k)(−1)^p ψ_{2p,k,ℓ}`. -/
theorem equation_4_12_even (hm : 3 ≤ m) (a b : ℂ) {i : ℕ}
    (hi : i ≤ m - 2) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOf a b i (((m : ℝ) - 3) / 2))
        (cliffordHermiteFunction m (2 * p) P) = fun y =>
      (cfEigenConst m * cfEigenEvenIdx m a b i k * (-1) ^ p) •
        cliffordHermiteFunction m (2 * p) P y :=
  CliffordAnalysis.cfClassTransform_cliffordHermiteFunction_two_mul hm a b hi hP p

/-- **[DBDS11, (4.12)], second display, p. 20**: `F^i_{+,m}[ψ_{2p+1,k,ℓ}] = 2^{1−m/2}/Γ(m/2)
(λ/(λ+k+1) α_{k+1} + (k+1+2λ)/(2(λ+k+1)) β_{k+1})(−1)^p ψ_{2p+1,k,ℓ}`. -/
theorem equation_4_12_odd (hm : 3 ≤ m) (a b : ℂ) {i : ℕ}
    (hi : i ≤ m - 2) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOf a b i (((m : ℝ) - 3) / 2))
        (cliffordHermiteFunction m (2 * p + 1) P) = fun y =>
      (cfEigenConst m * cfEigenOddIdx m a b i k * (-1) ^ p) •
        cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassTransform_cliffordHermiteFunction_two_mul_add_one hm a b hi hP p

/-- **[DBDS11, Theorem 4.3], Case 1 a), p. 20**. -/
theorem theorem_4_3_case_1a (hme : Even m) (hm4 : 4 ≤ m) {i k : ℕ}
    (hi : Even i) (him : i ≤ m - 2) (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((-1) ^ (m / 2) * (((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - 3 - i)‼ : ℕ) : ℂ) *
          (-1) ^ p) • cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassKernelEven_spectrum_even_even hme hm4 hi him hk hP p

/-- **[DBDS11, Theorem 4.3], Case 1 b), p. 20**. -/
theorem theorem_4_3_case_1b (hme : Even m) (hm4 : 4 ≤ m) {i k : ℕ}
    (hi : Even i) (him : i ≤ m - 2) (hk : Odd k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((-1) ^ (m / 2) * (((k + i)‼ : ℕ) : ℂ) / (((k + m - 2 - i)‼ : ℕ) : ℂ) *
          (-1) ^ p) • cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassKernelEven_spectrum_even_odd hme hm4 hi him hk hP p

/-- **[DBDS11, Theorem 4.3], Case 2 a), p. 20**. -/
theorem theorem_4_3_case_2a (hme : Even m) (hm4 : 4 ≤ m) {i k : ℕ}
    (hi : Odd i) (him : i ≤ m - 3) (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((-1) ^ (m / 2) * (((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) *
          (-1) ^ (p + 1)) • cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassKernelEven_spectrum_odd_even hme hm4 hi him hk hP p

/-- **[DBDS11, Theorem 4.3], Case 2 b), p. 21**. -/
theorem theorem_4_3_case_2b (hme : Even m) (hm4 : 4 ≤ m) {i k : ℕ}
    (hi : Odd i) (him : i ≤ m - 3) (hk : Odd k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((-1) ^ (m / 2) * (((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) *
          (-1) ^ (p + 1)) • cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassKernelEven_spectrum_odd_odd hme hm4 hi him hk hP p

/-- **[DBDS11, Theorem 4.3] at `m = 2`, p. 20**: `F^0_{+,2}` has minus the eigenvalues of the
Clifford–Fourier transform (2.10). -/
theorem theorem_4_3_two :
    IsCliffordHermiteEigen (cfClassKernelEven 2 0) (fun s k => -evenCliffordFourierEigen 2 1 s k) :=
  CliffordAnalysis.isCliffordHermiteEigen_cfClassKernelEven_two

/-- **[DBDS11, Remark 4.4], `i = 0`, `k` even, p. 21**: the eigenvalue equations (2.12) of the
Fourier–Bessel transform. -/
theorem remark_4_4_even (hme : Even m) (hm4 : 4 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m 0) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((-1) ^ (m / 2) * (((k - 1)‼ : ℕ) : ℂ) / (((k + m - 3)‼ : ℕ) : ℂ) *
          (-1) ^ p) • cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m 0) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((((k - 1)‼ : ℕ) : ℂ) / (((k + m - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y := by
  simpa using CliffordAnalysis.cfClassKernelEven_spectrum_even_even hme hm4 (i := 0) ⟨0, rfl⟩ (by
      omega) hk hP p

/-- **[DBDS11, Remark 4.4], `i = 0`, `k` odd, p. 21**: the eigenvalue equations (2.13) of the
Fourier–Bessel transform. -/
theorem remark_4_4_odd (hme : Even m) (hm4 : 4 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m 0) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (((k‼ : ℕ) : ℂ) / (((k + m - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m 0) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((-1) ^ (m / 2) * ((k‼ : ℕ) : ℂ) / (((k + m - 2)‼ : ℕ) : ℂ) *
          (-1) ^ p) • cliffordHermiteFunction m (2 * p + 1) P y := by
  simpa using CliffordAnalysis.cfClassKernelEven_spectrum_even_odd hme hm4 (i := 0) ⟨0, rfl⟩ (by
      omega) hk hP p

/-- **[DBDS11, (5.1)], p. 21**: for odd `m`, `K^i_{+,m}` solves `∂_y[K⁺] = I a K⁻ x`, `[K⁺]∂_x = I a
y K⁻`, `a = (−1)^{(m+1)/2}`, `K⁻(x, y) = K⁺(x, −y)ᶜ`. -/
theorem equation_5_1 (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) (x y : E) :
    kernelDiracLeft (cfClassKernelOdd m i e) (x, y) =
        (Complex.I * (-1) ^ ((m + 1) / 2)) •
          cliffordCoordMul (cfClassKernelMinus (cfClassKernelOdd m i e) (x, y))
            (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (cfClassKernelOdd m i e) (x, y) =
        (Complex.I * (-1) ^ ((m + 1) / 2)) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cfClassKernelMinus (cfClassKernelOdd m i e) (x, y)) :=
  CliffordAnalysis.cfClassKernelOdd_system m hm hi e x y

/-- **[DBDS11, (5.2)], p. 21**: the system for `U, V, Z, T` splits into two systems (4.2) with `±a`
for `U ± V`, `Z ± T`. -/
theorem equation_5_2 {m : ℕ} {a : ℝ} {U V Z T : ℝ → ℝ → ℝ} :
    IsCFOddSystemSolution m a U V Z T ↔
      IsCFSystemSolution m a (fun s t => U s t + V s t) (fun s t => Z s t + T s t) ∧
        IsCFSystemSolution m (-a) (fun s t => U s t - V s t) (fun s t => Z s t - T s t) :=
  ClassicalAnalysis.isCFOddSystemSolution_iff

/-- **[DBDS11, §5.1], p. 22**: each `e_i (f̃^i_m + I ē_i f̂^i_m …)` solves (5.2). -/
theorem section_5_1_solutions {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ^ 2 = 1) {i : ℕ}
    (hi : i ≤ m - 2) (e : ℂ) :
    IsCFOddSystemSolution m a (fun s t => (cfClassOddF a m i e s t).re)
      (fun s t => (cfClassOddF a m i e s t).im) (fun s t => (cfClassOddG m i e s t).re)
      (fun s t => (cfClassOddG m i e s t).im) :=
  ClassicalAnalysis.isCFOddSystemSolution_cfClassOdd hm ha hi e

/-- **[DBDS11, §5.1], p. 22**: every regular polynomial solution of (5.2) is `∑_i` of these with
`e_i ∈ ℂ`. -/
theorem section_5_1_general {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ^ 2 = 1)
    {N : ℕ} (hN : N ≤ m - 1) {U V Z T : ℝ → ℝ → ℝ} (hUZ : IsRegularPolyPair N U Z)
    (hVT : IsRegularPolyPair N V T) (h : IsCFOddSystemSolution m a U V Z T) :
    ∃ e : ℕ → ℂ, ∀ s, ∀ t > 0,
      (U s t : ℂ) + Complex.I * V s t = ∑ i ∈ range N, cfClassOddF a m i (e i) s t ∧
        (Z s t : ℂ) + Complex.I * T s t = ∑ i ∈ range N, cfClassOddG m i (e i) s t :=
  ClassicalAnalysis.eq_sum_cfClassOdd_of_isCFOddSystemSolution hm ha hN hUZ hVT h

/-- **[DBDS11, Theorem 5.3], Case 1, p. 24**: the series of `f̃^i_m`, `i` even. -/
theorem theorem_5_3_tilde_even {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Even i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(i : ℝ) * 2 ^ ((m : ℝ) / 2 - 2) * Gamma ((m : ℝ) / 2 - 1) * (4 * j + m) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - i - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2 + 1) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j + 1)).eval w))
      (cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassTilde_odd_even hm hm3 hi him hz hw

/-- **[DBDS11, Theorem 5.3], Case 1, p. 24**: the series of `f̂^i_m`, `i` even. -/
theorem theorem_5_3_hat_even {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Even i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => (-1) ^ ((m + 1) / 2) * 2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2 - 1) *
        (2 * j + (m : ℝ) / 2 - 1) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - 3 - i)‼ : ℕ) : ℝ) *
        (z ^ (1 - (m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2 - 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j)).eval w))
      (cfClassHat m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassHat_odd_even hm hm3 hi him hz hw

/-- **[DBDS11, Theorem 5.3], Case 1, p. 24**: the series of `g^i_m`, `i` even. -/
theorem theorem_5_3_g_even {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Even i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => 2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2) * (4 * j + m) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - i - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval w))
      (cfClassG m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassG_odd_even hm hm3 hi him hz hw

/-- **[DBDS11, Theorem 5.3], Case 2, p. 24**: the series of `f̃^i_m`, `i` odd. -/
theorem theorem_5_3_tilde_odd {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Odd i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(i : ℝ) * 2 ^ ((m : ℝ) / 2 - 2) * Gamma ((m : ℝ) / 2 - 1) *
        (4 * j + m - 2) *
        (((2 * j + i - 2)‼ : ℕ) : ℝ) / (((2 * j + m - i - 2)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2 + 1) * besselJ (2 * j + (m : ℝ) / 2 - 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j)).eval w))
      (cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassTilde_odd_odd hm hm3 hi him hz hw

/-- **[DBDS11, Theorem 5.3], Case 2, p. 24**: the series of `f̂^i_m`, `i` odd. -/
theorem theorem_5_3_hat_odd {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Odd i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(-1) ^ ((m + 1) / 2) * 2 ^ ((m : ℝ) / 2 - 1) *
        Gamma ((m : ℝ) / 2 - 1) * (2 * j + (m : ℝ) / 2) *
        (((2 * j + i)‼ : ℕ) : ℝ) / (((2 * j + m - i - 2)‼ : ℕ) : ℝ) *
        (z ^ (1 - (m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j + 1)).eval w))
      (cfClassHat m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassHat_odd_odd hm hm3 hi him hz hw

/-- **[DBDS11, Theorem 5.3], Case 2, p. 24**: the series of `g^i_m`, `i` odd. -/
theorem theorem_5_3_g_odd {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Odd i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => 2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2) * (4 * j + m + 2) *
        (((2 * j + i)‼ : ℕ) : ℝ) / (((2 * j + m - i)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2 + 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j + 1)).eval w))
      (cfClassG m i (z * w) (z * √(1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_cfClassG_odd_odd hm hm3 hi him hz hw

/-- **[DBDS11, proof of Theorem 5.3], p. 24** ([EMOT, §7.15, (3)]): at `λ = 1/2`, `J₀(z√(1 − w²)) =
√2 ∑_j Γ(j+1/2)/j! (2j + 1/2) z^{−1/2} J_{2j+1/2}(z) C_{2j}^{1/2}(w)`; stated for every `λ > 0`. -/
theorem section_5_3_bessel_zero {lam : ℝ} (hlam : 0 < lam) {z w : ℝ} (hz : 0 < z)
    (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => besselGegenbauerCoeff lam 0 (2 * j) * besselGegenbauerTerm lam (2 * j) w z)
      (besselRatio (lam - 1 / 2) (z ^ 2 * (1 - w ^ 2))) :=
  ClassicalAnalysis.hasSum_besselRatio_gegenbauer hlam hz hw

/-- **[DBDS11, proof of Theorem 5.3], p. 24**: `g^0_3 = z^{−2} w^{−1} ∂_w f̂^0_3`. -/
theorem section_5_3_g_zero {z : ℝ} (hz : 0 < z) {w : ℝ}
    (hw : w ∈ Set.Ioo (-1 : ℝ) 1) (hw0 : w ≠ 0) :
    cfClassG 3 0 (z * w) (z * √(1 - w ^ 2)) =
      z⁻¹ ^ 2 * w⁻¹ * deriv (fun w => cfClassHat 3 0 (z * w) (z * √(1 - w ^ 2))) w :=
  ClassicalAnalysis.cfClassG_zero_three_eq_deriv hz hw hw0

/-- **[DBDS11, proof of Theorem 5.3], p. 25**: `f̃^1_3 = −f̂^0_3`, `f̂^1_3 = −s f̂^0_3`, `g^1_3 = s
g^0_3`. -/
theorem section_5_3_relations (s t : ℝ) :
    cfClassTilde 3 1 s t = -cfClassHat 3 0 s t ∧ cfClassHat 3 1 s t = -s * cfClassHat 3 0 s t ∧
      cfClassG 3 1 s t = s * cfClassG 3 0 s t :=
  ClassicalAnalysis.cfClassTilde_one_three_eq s t

/-- **[DBDS11, Theorem 5.4], Case 1 a), p. 25**. -/
theorem theorem_5_4_case_1a (hmo : Odd m) (hm3 : 3 ≤ m) {i k : ℕ}
    (hi : Even i) (him : i ≤ m - 3) (hk : Even k) (e : ℂ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (Complex.I * conj e * (-1) ^ ((m + 1) / 2) * (((k + i - 1)‼ : ℕ) : ℂ) /
          (((k + m - 3 - i)‼ : ℕ) : ℂ) * (-1) ^ p) • cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => (e * (((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassKernelOdd_spectrum_even_even hmo hm3 hi him hk e hP p

/-- **[DBDS11, Theorem 5.4], Case 1 b), p. 25**. -/
theorem theorem_5_4_case_1b (hmo : Odd m) (hm3 : 3 ≤ m) {i k : ℕ}
    (hi : Even i) (him : i ≤ m - 3) (hk : Odd k) (e : ℂ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (e * (((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => (Complex.I * conj e * (-1) ^ ((m + 1) / 2) * (((k + i)‼ : ℕ) : ℂ) /
          (((k + m - 2 - i)‼ : ℕ) : ℂ) * (-1) ^ p) • cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassKernelOdd_spectrum_even_odd hmo hm3 hi him hk e hP p

/-- **[DBDS11, Theorem 5.4], Case 2 a), p. 25**. -/
theorem theorem_5_4_case_2a (hmo : Odd m) (hm3 : 3 ≤ m) {i k : ℕ}
    (hi : Odd i) (him : i ≤ m - 2) (hk : Even k) (e : ℂ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (e * (((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => (Complex.I * conj e * (-1) ^ ((m + 1) / 2) * (((k + i)‼ : ℕ) : ℂ) /
          (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
            cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassKernelOdd_spectrum_odd_even hmo hm3 hi him hk e hP p

/-- **[DBDS11, Theorem 5.4], Case 2 b), p. 25**. -/
theorem theorem_5_4_case_2b (hmo : Odd m) (hm3 : 3 ≤ m) {i k : ℕ}
    (hi : Odd i) (him : i ≤ m - 2) (hk : Odd k) (e : ℂ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (Complex.I * conj e * (-1) ^ ((m + 1) / 2) * (((k - 1 + i)‼ : ℕ) : ℂ) /
          (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
            cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => (e * (((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y :=
  CliffordAnalysis.cfClassKernelOdd_spectrum_odd_odd hmo hm3 hi him hk e hP p

/-- **[DBDS11, Remark 5.5], p. 26**: for odd `m` and `i = 0, …, m − 2` the eigenvalue equations
of `F^i_{+,m}` never reduce to those (2.10) of the Clifford–Fourier transform. -/
theorem remark_5_5 (hmo : Odd m) (hm : 3 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    ¬ IsCliffordHermiteEigen (cfClassKernelOdd m i e) (evenCliffordFourierEigen m 1) :=
  CliffordAnalysis.not_isCliffordHermiteEigen_cfClassKernelOdd hmo hm hi e

/-- **[DBDS11, Lemma 6.1], even `m`, p. 26**. -/
theorem lemma_6_1_even (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    ∃ c, ∀ x y : E,
      |√(π / 2) * (-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) ⟪x, y⟫
          (wedgeNormSq x y)) + (-1) ^ (m / 2 + i) * √(π / 2) *
            besselRatioProfile i (((m : ℝ) - 3) / 2) ⟪x, y⟫ (wedgeNormSq x y)| ≤
          c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i ∧
      ∀ j k, |(x j * y k - x k * y j) *
          (√(π / 2) * besselRatioProfile i (((m : ℝ) - 3) / 2 + 1) ⟪x, y⟫ (wedgeNormSq x y))| ≤
          c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i :=
  CliffordAnalysis.lemma_6_1_even m hm hi

/-- **[DBDS11, Lemma 6.1], odd `m`, p. 26**. -/
theorem lemma_6_1_odd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    ∃ c, ∀ x y : E,
      ‖e * ((-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) ⟪x, y⟫
          (wedgeNormSq x y) : ℝ) : ℂ) + Complex.I * conj e *
            (((-1) ^ ((m + 1) / 2 + i) * besselRatioProfile i (((m : ℝ) - 3) / 2) ⟪x, y⟫
              (wedgeNormSq x y) : ℝ) : ℂ)‖ ≤ c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i ∧
      ∀ j k, ‖((x j * y k - x k * y j : ℝ) : ℂ) *
          (e * ((besselRatioProfile i (((m : ℝ) - 3) / 2 + 1) ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ))‖ ≤
          c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i :=
  CliffordAnalysis.lemma_6_1_odd m hm hi e

/-- **[DBDS11, Theorem 6.2], even `m`, p. 26**: `F^i_{+,m}` is defined on `B_i(ℝᵐ) ⊗ Cl_{0,m}` and
`F^i_{+,m}[f]` is continuous. -/
theorem theorem_6_2_even (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    {f : E → CliffordCoordVec m} (hf : Integrable f)
    (hfi : Integrable fun x => (1 + ‖x‖) ^ i * ‖f x‖) :
    (∀ y, Integrable fun x => cliffordCoordMul (cfClassKernelEven m i (x, y)) (f x)) ∧
      Continuous (cfClassTransform m (cfClassKernelEven m i) f) :=
  CliffordAnalysis.continuous_cfClassTransform_even hm hi hf hfi

/-- **[DBDS11, Theorem 6.2], odd `m`, p. 26**. -/
theorem theorem_6_2_odd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ)
    {f : E → CliffordCoordVec m} (hf : Integrable f)
    (hfi : Integrable fun x => (1 + ‖x‖) ^ i * ‖f x‖) :
    (∀ y, Integrable fun x => cliffordCoordMul (cfClassKernelOdd m i e (x, y)) (f x)) ∧
      Continuous (cfClassTransform m (cfClassKernelOdd m i e) f) :=
  CliffordAnalysis.continuous_cfClassTransform_odd hm hi e hf hfi

/-- **[DBDS11, Theorem 6.3], first claim, even `m`, p. 27**: `F^i_{±,m}` are continuous operators of
`𝓢(ℝᵐ) ⊗ Cl_{0,m}`. -/
theorem theorem_6_3_schwartz_even (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    (∃ T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m,
      ∀ f y, T f y = cfClassTransform m (cfClassKernelEven m i) f y) ∧
    ∃ T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m,
      ∀ f y, T f y = cfClassTransform m (cfClassKernelMinus (cfClassKernelEven m i)) f y :=
  CliffordAnalysis.exists_cfClassSchwartz_even hm hi

/-- **[DBDS11, Theorem 6.3], first claim, odd `m`, p. 27**. -/
theorem theorem_6_3_schwartz_odd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    (∃ T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m,
      ∀ f y, T f y = cfClassTransform m (cfClassKernelOdd m i e) f y) ∧
    ∃ T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m,
      ∀ f y, T f y = cfClassTransform m (cfClassKernelMinus (cfClassKernelOdd m i e)) f y :=
  CliffordAnalysis.exists_cfClassSchwartz_odd hm hi e

/-- **[DBDS11, (6.1)] and Remark 4.4, `i = (m − 2)/2`, p. 27**: for even `m`,
`K^{(m−2)/2}_{+,m}(x, y) = −e^{−iπΓ_y/2} e^{−i⟨x, y⟩}`, minus the Clifford–Fourier kernel. -/
theorem equation_6_1 (hme : Even m) (hm : 2 ≤ m) :
    cfClassKernelEven m (m / 2 - 1) = fun p => -evenCliffordFourierKernel m 1 p :=
  CliffordAnalysis.cfClassKernelEven_half_eq hme hm

/-- **[DBDS11, Theorem 6.3], second claim, p. 27**: for even `m`, `F^i_{+,m} F^{m−2−i}_{+,m} = id`
on `𝓢(ℝᵐ) ⊗ Cl_{0,m}`. -/
theorem theorem_6_3_inverse (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) :
    cfClassTransform m (cfClassKernelEven m i)
      (cfClassSchwartzEven m hm (Nat.sub_le (m - 2) i) f) = f :=
  CliffordAnalysis.cfClassTransform_cfClassKernelEven_comp hme hm hi f

/-- **[DBDS11, Theorem 6.4], even `m`, `i ≤ (m − 2)/2`, p. 27**: `F^i_{+,m}` extends to a
continuous operator of `L²(ℝᵐ) ⊗ Cl_{0,m}` (of norm `≤ 1`). -/
theorem theorem_6_4_even (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : 2 * i ≤ m - 2) :
    ∃ U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m,
      (∀ f : CliffordSchwartz m, U (f.toLp 2) =
        (cfClassSchwartzEven m hm (le_sub_two_of_two_mul_le hi) f).toLp 2) ∧
        ∀ u, ‖U u‖ ≤ ‖u‖ :=
  CliffordAnalysis.exists_L2_cfClassKernelEven hme hm hi

/-- **[DBDS11, Theorem 6.4], odd `m`, `i ≤ (m − 2)/2`, p. 27**: `F^i_{+,m}` extends to a
continuous operator of `L²(ℝᵐ) ⊗ Cl_{0,m}` (of norm `≤ |e_i|`). -/
theorem theorem_6_4_odd (hmo : Odd m) (hm : 3 ≤ m) {i : ℕ} (hi : 2 * i ≤ m - 2) (e : ℂ) :
    ∃ U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m,
      (∀ f : CliffordSchwartz m, U (f.toLp 2) =
        (cfClassSchwartzOdd m (Nat.le_of_succ_le hm) (le_sub_two_of_two_mul_le hi) e f).toLp 2) ∧
        ∀ u, ‖U u‖ ≤ ‖e‖ * ‖u‖ :=
  CliffordAnalysis.exists_L2_cfClassKernelOdd hmo hm hi e

/-- **[DBDS11, Theorem 6.4], "but not for `i > (m − 2)/2`", even `m`, p. 27**. -/
theorem theorem_6_4_even_not (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (hi' : m - 2 < 2 * i) :
    ¬ ∃ C : ℝ, ∀ f : CliffordSchwartz m,
      ‖(cfClassSchwartzEven m hm hi f).toLp 2‖ ≤ C * ‖f.toLp 2‖ :=
  CliffordAnalysis.not_exists_L2_cfClassKernelEven hme hm hi hi'

/-- **[DBDS11, Theorem 6.4], "but not for `i > (m − 2)/2`", odd `m`, corrected, p. 27**: true
when `e_i ≠ 0`. -/
theorem theorem_6_4_odd_not (hmo : Odd m) (hm : 3 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (hi' : m - 2 < 2 * i) {e : ℂ} (he : e ≠ 0) :
    ¬ ∃ C : ℝ, ∀ f : CliffordSchwartz m,
      ‖(cfClassSchwartzOdd m (Nat.le_of_succ_le hm) hi e f).toLp 2‖ ≤ C * ‖f.toLp 2‖ :=
  CliffordAnalysis.not_exists_L2_cfClassKernelOdd hmo hm hi hi' he

/-- **[DBDS11, Theorem 6.4], "but not for `i > (m − 2)/2`", as printed, p. 27, is false**: for odd
`m` and `e_i = 0` the kernel (5.3) vanishes and `F^i_{+,m} = 0` is bounded, e.g. `m = 3`, `i = 1`.
-/
theorem theorem_6_4_printed :
    ¬ ∀ (m : ℕ) (hm : 3 ≤ m) (i : ℕ) (hi : i ≤ m - 2) (e : ℂ), m - 2 < 2 * i →
      ¬ ∃ C : ℝ, ∀ f : CliffordSchwartz m,
        ‖(cfClassSchwartzOdd m (Nat.le_of_succ_le hm) hi e f).toLp 2‖ ≤ C * ‖f.toLp 2‖ :=
  fun h => h 3 le_rfl 1 le_rfl 0 (by norm_num) (exists_L2_bound_cfClassKernelOdd_zero le_rfl le_rfl)

/-- **[DBDS11, Theorem 6.4], unitarity, p. 27**: for even `m` and `i = (m − 2)/2`,
`‖F^{(m−2)/2}_{+,m}(f)‖ = ‖f‖` on `L²(ℝᵐ) ⊗ Cl_{0,m}`. -/
theorem theorem_6_4_unitary (hme : Even m) (hm : 2 ≤ m) :
    ∃ U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m,
      (∀ f : CliffordSchwartz m, U (f.toLp 2) =
        (cfClassSchwartzEven m hm (div_two_sub_one_le_sub_two m) f).toLp 2) ∧
        ∀ u, ‖U u‖ = ‖u‖ :=
  CliffordAnalysis.exists_L2_isometry_cfClassKernelEven_half hme hm

/-- **[DBDS11, Theorem 6.4], "only when `m` is even and `i = (m − 2)/2`", even `m`, p. 27**. -/
theorem theorem_6_4_only_even (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (hne : 2 * i ≠ m - 2) :
    ¬ ∀ f : CliffordSchwartz m, ‖(cfClassSchwartzEven m hm hi f).toLp 2‖ = ‖f.toLp 2‖ :=
  CliffordAnalysis.not_isometry_cfClassKernelEven hme hm hi hne

/-- **[DBDS11, Theorem 6.4], "only when `m` is even and `i = (m − 2)/2`", odd `m`, p. 27**. -/
theorem theorem_6_4_only_odd (hmo : Odd m) (hm : 3 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    ¬ ∀ f : CliffordSchwartz m, ‖(cfClassSchwartzOdd m (Nat.le_of_succ_le hm) hi e f).toLp 2‖ = ‖f.toLp 2‖ :=
  CliffordAnalysis.not_isometry_cfClassKernelOdd hmo hm hi e

/-- **[DBDS11, Proposition 6.5], `F^i_{+,m}[x f] = −(−I)^m ∂_y F^i_{−,m}[f]`, even `m`, p. 28**. -/
theorem proposition_6_5_pos_even (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) :
    cfClassTransformC (hasTemperateGrowth_cfClassKernelEven m hm hi) ((schwartzDiracWeyl m).pos f) =
      (-(-Complex.I) ^ m) • (smoothDiracWeylC m).dirac
        (cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_even m hm hi) f) :=
  CliffordAnalysis.cfClassTransform_pos_even hme hm hi f

/-- **[DBDS11, Proposition 6.5], `F^i_{−,m}[x f] = I^m ∂_y F^i_{+,m}[f]`, even `m`, p. 28**. -/
theorem proposition_6_5_pos_even_minus (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) :
    cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_even m hm hi)
        ((schwartzDiracWeyl m).pos f) =
      (Complex.I ^ m) • (smoothDiracWeylC m).dirac
        (cfClassTransformC (hasTemperateGrowth_cfClassKernelEven m hm hi) f) :=
  CliffordAnalysis.cfClassTransform_pos_even_minus hme hm hi f

/-- **[DBDS11, Proposition 6.5], `F^i_{+,m}[∂_x f] = −(−I)^m y F^i_{−,m}[f]`, even `m`, p. 28**. -/
theorem proposition_6_5_dirac_even (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m (cfClassKernelEven m i) ((schwartzDiracWeyl m).dirac f) y =
      (-(-Complex.I) ^ m) • cliffordMulC (euclideanVec y)
        (cfClassTransform m (cfClassKernelMinus (cfClassKernelEven m i)) f y) :=
  CliffordAnalysis.cfClassTransform_dirac_even hme hm hi f y

/-- **[DBDS11, Proposition 6.5], `F^i_{−,m}[∂_x f] = I^m y F^i_{+,m}[f]`, even `m`, p. 28**. -/
theorem proposition_6_5_dirac_even_minus (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m (cfClassKernelMinus (cfClassKernelEven m i))
        ((schwartzDiracWeyl m).dirac f) y =
      (Complex.I ^ m) • cliffordMulC (euclideanVec y)
        (cfClassTransform m (cfClassKernelEven m i) f y) :=
  CliffordAnalysis.cfClassTransform_dirac_even_minus hme hm hi f y

/-- **[DBDS11, Proposition 6.5], `F^i_{+,m}[x f] = −(−I)^m ∂_y F^i_{−,m}[f]`, odd `m`, p. 28**. -/
theorem proposition_6_5_pos_odd (hmo : Odd m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ)
    (f : CliffordSchwartz m) :
    cfClassTransformC (hasTemperateGrowth_cfClassKernelOdd m hm hi e)
        ((schwartzDiracWeyl m).pos f) =
      (-(-Complex.I) ^ m) • (smoothDiracWeylC m).dirac
        (cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e) f) :=
  CliffordAnalysis.cfClassTransform_pos_odd hmo hm hi e f

/-- **[DBDS11, Proposition 6.5], `F^i_{−,m}[x f] = I^m ∂_y F^i_{+,m}[f]`, odd `m`, p. 28**. -/
theorem proposition_6_5_pos_odd_minus (hmo : Odd m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (e : ℂ) (f : CliffordSchwartz m) :
    cfClassTransformC (hasTemperateGrowth_cfClassKernelMinus_odd m hm hi e)
        ((schwartzDiracWeyl m).pos f) =
      (Complex.I ^ m) • (smoothDiracWeylC m).dirac
        (cfClassTransformC (hasTemperateGrowth_cfClassKernelOdd m hm hi e) f) :=
  CliffordAnalysis.cfClassTransform_pos_odd_minus hmo hm hi e f

/-- **[DBDS11, Proposition 6.5], `F^i_{+,m}[∂_x f] = −(−I)^m y F^i_{−,m}[f]`, odd `m`, p. 28**. -/
theorem proposition_6_5_dirac_odd (hmo : Odd m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ)
    (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m (cfClassKernelOdd m i e) ((schwartzDiracWeyl m).dirac f) y =
      (-(-Complex.I) ^ m) • cliffordMulC (euclideanVec y)
        (cfClassTransform m (cfClassKernelMinus (cfClassKernelOdd m i e)) f y) :=
  CliffordAnalysis.cfClassTransform_dirac_odd hmo hm hi e f y

/-- **[DBDS11, Proposition 6.5], `F^i_{−,m}[∂_x f] = I^m y F^i_{+,m}[f]`, odd `m`, p. 28**. -/
theorem proposition_6_5_dirac_odd_minus (hmo : Odd m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (e : ℂ) (f : CliffordSchwartz m) (y : E) :
    cfClassTransform m (cfClassKernelMinus (cfClassKernelOdd m i e))
        ((schwartzDiracWeyl m).dirac f) y =
      (Complex.I ^ m) • cliffordMulC (euclideanVec y)
        (cfClassTransform m (cfClassKernelOdd m i e) f y) :=
  CliffordAnalysis.cfClassTransform_dirac_odd_minus hmo hm hi e f y

end CliffordAnalysis.DBDS11
