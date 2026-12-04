/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import CliffordAnalysis.Transform.CliffordWaveletNormalization
public import CliffordAnalysis.Transform.CliffordWaveletSpin
public import CliffordAnalysis.Transform.CliffordHermiteCombinedCWT
public import CliffordAnalysis.Transform.TwoSidedHermiteHeat

/-!
# [BS01]: The continuous wavelet transform in Clifford analysis

F. Brackx and F. Sommen, "The continuous wavelet transform in Clifford analysis," in *Clifford
Analysis and Its Applications* (Prague, 2000), F. Brackx, J. S. R. Chisholm and V. Souček (eds.),
NATO Sci. Ser. II Math. Phys. Chem. **25**, Kluwer, Dordrecht, 2001, 9–26
(doi:10.1007/978-94-010-0862-4_2, Zbl 1003.44004).  Read in full in the authors' preprint (the
scan of `procbrackx.tex`, 19/12/2000, 17 pp.), whose page numbers the docstrings give; every formula
was checked on the page images.  §1, pp. 1–4: the windowed Fourier transform and the one-dimensional
CWT.  §2, pp. 4–5: higher dimensional CWTs, the Marr and Clifford–Hermite wavelets.  §3, pp. 5–8:
Clifford analysis.  §4, pp. 8–11: Clifford wavelets, their Fourier transforms, the Parseval formula
and the THEOREM.  §5, pp. 11–14: two-sided Hermite wavelets.  §6, p. 15: the generalized Marr
wavelets.  §7, pp. 15–16: the wavelet differential equation.  The paper has one numbered statement
(the THEOREM of p. 11) and no numbered displays; every claim-making display is stated.

The setting.  `ℝ_{0,m}` is `EuclideanCliffordAlgebra m`, its complexification `ℂ_m` the coordinates
`CliffordCoordVec m` with the conjugation `λ ↦ λ†` (`ē_j = −e_j`, `ī = −i`); points are
`EuclideanPoint m` (Clifford layer) or `EuclideanSpace ℝ (Fin m)` (Fourier analysis).  `Spin(m)` is
mathlib's `spinGroup`, `ds` its Haar measure `spinHaar m` (`Axial/SpecialOrthogonalHaar.lean`);
`ψ^{a,b,s}` is `cliffordSpinWaveletFamily`, `F_ψ = T_ψ f` is `cliffordSpinWaveletTransform`,
`[F_ψ, G_ψ]` is `cliffordSpinWaveletBracket`, `C_ψ` is `cliffordSpinAdmissibility` and (i), (ii) of
the THEOREM are `CliffordSpinAdmissible`; `f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` is `cliffordHat`.

Where the formal statement departs from the paper:

* the one-dimensional CWT of §1 is the case `m = 1` of the Clifford transform
  (`Transform/CliffordWaveletTransform.lean`), on `ℝ¹ = EuclideanSpace ℝ (Fin 1)` with `ℂ_1`-valued
  signals (complex signals are the scalar ones, for which `†` is complex conjugation); its
  admissibility is `CliffordWaveletAdmissible g C`, `∫₀^∞ |ĝ(aξ)|² da/a = C` for `ξ > 0` and `ξ < 0`
  alike, without which no Parseval formula over `a > 0` holds; the frequency form of p. 2 is read
  with the unitary transform `ĝ_u = (2π)^{−1/2} ĝ`, the only normalization in which it holds, and
  then `C_g = ∫ |ĝ_u|²/|ξ| dξ = C/π` (`section_1_constant`), so the measure of the transform space is
  read as `C^{−1} a^{−2} da db` with `C = π C_g` (the same `L²` space);
* "filters out polynomial behaviour up to degree `N`" is stated for `q(x) c`, `q` a real polynomial of
  degree `≤ N` (`polyBelow`), and the vanishing moments as `∫ q ψ = 0` for those `q`;
* the integrals over `Spin(m)` are taken for the Haar measure `spinHaar m` on the `σ`-algebra pulled
  back from `SO(m)`, normalized to the total mass `a_m = σ(S^{m−1})`, the normalization in which the
  paper's `C_ψ = ∫ |ψ̂(u)|²/|u|ᵐ du` holds (the paper does not normalize `ds`); `m ≥ 2`, as in §3;
* the mother wavelet and the signals are Schwartz functions (`ψ ∈ L₁ ∩ L₂`, `f, g ∈ L₂` in the paper);
  the reconstruction is stated weakly, as its pairing with a Schwartz `g`; the isometry as the
  equality of the iterated `L²` norms, the integrals of nonnegative functions read in `[0, ∞]`;
  "`T_ψ` is no surjection onto `L²(ℝ₊ × ℝᵐ × Spin(m), …)`" as: some element of that space is not,
  almost everywhere, the transform of any signal of `L²`;
* (i) "`ψ̂ ψ̂‾` is real valued" is `∃ r : ℝ, ψ̂ ψ̂† = r`; the substitution `ξ = (r/a) ω` of p. 10 is
  read as the chain `∫_{Spin(m)} ∫₀^∞ |ψ̂(a s̄ξs)|² da/a ds = ∫₀^∞ ∫_{S^{m−1}} |ψ̂(rη)|² dη dr/r =
  ∫ |ψ̂(u)|²/|u|ᵐ du` for `ξ ≠ 0`, under (i), in `[0, ∞]`;
* typographical slips read as intended: `ψ̂_{n,k}` for `ψ̂` (p. 10), `exp(x − b)²` in the Gabor
  analysing functions (p. 2, a definition, not stated), `x/|x²|` for `x/|x|²` (p. 14, equal), the
  missing `= 0` of the last display (p. 16).

Not stated: the remarks on applications and the history of the subject (pp. 1–5), which make no
mathematical claim; the definitions of the windowed Fourier transform, the Marr wavelet and the
two-dimensional CWT with rotation angle (p. 4: the case `m = 2` of §4).

The section *Errata* states the printed forms that the library refutes, each proved by one
declaration (`decisions.md` D25).

This file is [BS01]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped RealInnerProductSpace ENNReal Convolution
open ClassicalAnalysis

namespace CliffordAnalysis.BS01

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "V" => CliffordCoordVec 1

/-! ## §1: the one-dimensional CWT (pp. 2–4) -/

/-- **[BS01, §1]**, p. 2: `F(a, b) = √a ∫ ĝ(aξ)‾ f̂(ξ) e^{ibξ} dξ`, the unitary Fourier transform
`ĝ_u = (2π)^{−1/2} ĝ`, `a > 0`. -/
theorem section_1_frequency (g f : SchwartzMap E V) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform g f a b = (a ^ (((1 : ℕ) : ℝ) / 2)) • ∫ u, Complex.exp (Complex.I * ⟪b, u⟫) •
      cliffordCoordMul (cliffordDagger 1 (((2 * π) ^ (-((1 : ℕ) : ℝ) / 2)) • cliffordHat g (a • u)))
        (((2 * π) ^ (-((1 : ℕ) : ℝ) / 2)) • cliffordHat f u) :=
  cliffordWaveletTransform_eq_unitaryHat g f ha b

/-- **[BS01, §1]**, p. 2: an admissible `g ∈ L¹` has mean value zero. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BS01, §1]**, p. 2: an admissible real `g ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BS01, §1]**, p. 2: `g ∈ L¹` decays to zero at infinity, `∫_{|x|>R} |g| → 0`. -/
theorem section_1_decay {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) :=
  tendsto_integral_norm_abs_gt hg

/-- **[BS01, §1]**, p. 3: with vanishing moments up to degree `N` the CWT filters out polynomial
behaviour of the signal up to degree `N`. -/
theorem section_1_moments {g : SchwartzMap E V} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : E → ℝ} (hq : q ∈ polyBelow 1 (N + 1)) (c : V)
    {a : ℝ} (ha : 0 < a) (b : E) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow_eq_zero hg hq c ha b

/-- **[BS01, §1]**, p. 3: `F(a, b) = h^{a,0} ⋆ f(b)` with `h(x) = g(−x)‾`, `a > 0`. -/
theorem section_1_convolution (g f : SchwartzMap E V) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform g f a b =
      ((fun t => cliffordWaveletFamily (fun x => cliffordDagger 1 (g (-x))) a 0 t) ⋆[cliffordCoordMulL 1, volume]
        (f : E → V)) b :=
  cliffordWaveletTransform_eq_convolution_reflect g f ha b

/-- **[BS01, §1]**, p. 3: the admissibility constant: for `g` admissible with constant `C`,
`∫ |ĝ(ξ)|²/|ξ| dξ = 2C` and, unitarily, `C_g = ∫ |ĝ_u(ξ)|²/|ξ| dξ = C/π`. -/
theorem section_1_constant {g : SchwartzMap E V} {C : ℝ} (hg : CliffordWaveletAdmissible g C) :
    ∫ u : E, ‖cliffordHat g u‖ ^ 2 / ‖u‖ ^ 1 = 2 * C ∧
      ∫ u : E, ‖((2 * π) ^ (-(1 : ℝ) / 2)) • cliffordHat g u‖ ^ 2 / ‖u‖ ^ 1 = C / π :=
  integral_norm_sq_unitary_cliffordHat_div_one hg

/-- **[BS01, §1]**, p. 3: the Parseval formula, with the corrected constant `C = π C_g`:
`C^{−1} ∫∫ F(a, b)‾ G(a, b) da/a² db = ⟨f, g⟩`. -/
theorem section_1_parseval {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0)
    (f g : SchwartzMap E V) :
    cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      ∫ x, cliffordPairingC 1 (f x) (g x) :=
  cliffordWaveletBracket_eq (m := 1) one_pos hψ hC f g

/-- **[BS01, §1]**, p. 3: the CWT maps `L²(ℝ)` into `L²(ℝ₊ × ℝ, C^{−1} a^{−2})` (as the isometry
`cliffordWaveletL2`, given by the integral almost everywhere). -/
theorem section_1_maps {ψ : SchwartzMap E V} {C : ℝ} (hC : 0 < C) (hψ : CliffordWaveletAdmissible ψ C)
    (f : Lp V 2 (volume : Measure E)) :
    cliffordWaveletL2 one_pos hC hψ f =ᵐ[cliffordWaveletMeasure 1 C] fun p => cliffordWaveletTransform ψ f p.1 p.2 :=
  cliffordWaveletL2_ae_eq one_pos hC hψ f

/-- **[BS01, §1]**, p. 3: the CWT is by no means a surjection onto `L²(ℝ₊ × ℝ, C^{−1} a^{−2})`. -/
theorem section_1_not_surjective {ψ : SchwartzMap E V} {C : ℝ} (hC : 0 < C) (hψ : CliffordWaveletAdmissible ψ C) :
    ∃ G : Lp V 2 (cliffordWaveletMeasure 1 C), G ∉ Set.range (cliffordWaveletL2 one_pos hC hψ) :=
  exists_not_mem_range_cliffordWaveletL2 one_pos hC hψ

/-- **[BS01, §1]**, p. 3: the reconstruction `f = C^{−1} ∫∫ g^{a,b} F(a, b) da/a² db`, weakly. -/
theorem section_1_reconstruction {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0)
    (f g : SchwartzMap E V) :
    C⁻¹ • ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (1 + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger 1 (g x)) (cliffordWaveletFamily ψ a b x))
          (cliffordWaveletTransform ψ f a b) =
      ∫ x, cliffordPairingC 1 (g x) (f x) :=
  cliffordWaveletTransform_reconstruction (m := 1) one_pos hψ hC f g

/-- **[BS01, §1]**, p. 4: the image of `L²(ℝ)` is a closed subspace. -/
theorem section_1_closed {ψ : SchwartzMap E V} {C : ℝ} (hC : 0 < C) (hψ : CliffordWaveletAdmissible ψ C) :
    IsClosed (Set.range (cliffordWaveletL2 one_pos hC hψ)) :=
  isClosed_range_cliffordWaveletL2 one_pos hC hψ

/-- **[BS01, §1]**, p. 4: the reproducing kernel, `F(a, b) = [K(a, b; ·, ·), F]`, for a Schwartz signal. -/
theorem section_1_reproducing {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0)
    (f : SchwartzMap E V) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ f a b =
      cliffordWaveletBracket C (cliffordWaveletKernelFunction ψ a b) (cliffordWaveletTransform ψ f) :=
  cliffordWaveletTransform_eq_cliffordWaveletBracket_kernel one_pos hψ hC f ha b

/-- **[BS01, §1]**, p. 4: `F ∈ L²(ℝ₊ × ℝ, C^{−1} a^{−2})` is the CWT of a signal of `L²(ℝ)` iff it has
the reproducing property. -/
theorem section_1_characterization {ψ : SchwartzMap E V} {C : ℝ} (hC : 0 < C) (hψ : CliffordWaveletAdmissible ψ C)
    (F : Lp V 2 (cliffordWaveletMeasure 1 C)) :
    F ∈ Set.range (cliffordWaveletL2 one_pos hC hψ) ↔
      F =ᵐ[cliffordWaveletMeasure 1 C] cliffordWaveletReproduce ψ C F :=
  cliffordWaveletL2_mem_range_iff one_pos hC hψ F

/-! ## §2: the CWT in higher dimensions (pp. 4–5) -/

/-- **[BS01, §2]**, p. 5: `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`, the radial Hermite polynomials. -/
theorem section_2_hermite {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x = ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
      (smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues n x

/-- **[BS01, §2]**, p. 5: `ψ_n = e^{−|x|²/2} H_n = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`. -/
theorem section_2_wavelet {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x = ((-1 : ℝ) ^ n) • smoothDirac^[n]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x :=
  cliffordHermiteWavelet_eq_iterate_smoothDirac n x

/-- **[BS01, §2]**, p. 5: the `ψ_n` are `SO(m)`-invariant, `ψ_n(s x s̄) = s ψ_n(x) s̄`. -/
theorem section_2_invariant {m : ℕ} (n : ℕ) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteWavelet m n (WithLp.ofLp (spinSandwich s x)) =
      (s : EuclideanCliffordAlgebra m) * cliffordHermiteWavelet m n (WithLp.ofLp x) *
        star (s : EuclideanCliffordAlgebra m) :=
  cliffordHermiteWavelet_spinSandwich n s x

/-- **[BS01, §2]**, p. 5: the `ψ_n` are real (`n` even) or vector valued (`n` odd). -/
theorem section_2_parity {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x =
      if Even n then (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) • 1
      else (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteWavelet_radialType n x

/-- **[BS01, §2]**, p. 5: the vanishing moments `∫ xʲ ψ_n(x) dx = 0`, `j < n`. -/
theorem section_2_moments {m n j : ℕ} (hj : j < n) :
    cliffordIntegral (fun x : EuclideanPoint m => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j *
      cliffordHermiteWavelet m n x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordHermiteWavelet hj

/-! ## §3: Clifford analysis (pp. 5–8) -/

/-- **[BS01, §3]**, p. 6: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_3_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BS01, §3]**, p. 6: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_3_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BS01, §3]**, p. 6: in `ℂ_m` the conjugation is conjugate linear, `(c λ)‾ = c̄ λ̄` (`ī = −i`). -/
theorem section_3_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BS01, §3]**, p. 6: the inversion is the anti-involution with `eⱼ† = eⱼ`. -/
theorem section_3_inversion {m : ℕ} (j : Fin m) :
    CliffordAlgebra.reverse (euclideanCliffordGenerator j) = euclideanCliffordGenerator j :=
  CliffordAlgebra.reverse_ι _

/-- **[BS01, §3]**, p. 6: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_3_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BS01, §3]**, p. 6: `Spin(m)` covers `SO(m)`: every rotation is `x ↦ s x s̄`, `s ∈ Spin(m)`, and
every such map is a rotation. -/
theorem section_3_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BS01, §3]**, p. 6: the covering is two-fold: its kernel is `{±1}`. -/
theorem section_3_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔
      (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

/-- **[BS01, §3]**, p. 7: the Dirac operator splits the Laplacian, `Δ = −∂²`. -/
theorem section_3_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BS01, §3]**, p. 7: `dim M_k = (m + k − 2)!/((m − 2)! k!)`, as the real dimension
`2ᵐ C(m + k − 2, k)`. -/
theorem section_3_dim {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial m k) = 2 ^ m * (m + k - 2).choose k :=
  finrank_homogeneousMonogenic_closedForm hm k

/-- **[BS01, §3]**, p. 7: the first fundamental formula `(−∂)(x R_k) = (m + 2k) R_k`, `R_k ∈ M_k`. -/
theorem section_3_fundamental_1 {m k : ℕ} (R : HomogeneousMonogenicPolynomial m k) :
    polynomialDirac (polynomialPosition R.1) = -((2 * k + m) • R.1) :=
  polynomialDirac_polynomialPosition_homogeneousMonogenic R

/-- **[BS01, §3]**, p. 7: `H_{k+1} = M_{k+1} ⊕ x M_k`, the sum direct, `m ≥ 1`. -/
theorem section_3_decomposition {m k : ℕ} (hm : 0 < m) :
    homogeneousHarmonicSubmodule m (k + 1) =
        homogeneousMonogenicSubmodule m (k + 1) ⊔ homogeneousMonogenicPositionSubmodule m k ∧
      Disjoint (homogeneousMonogenicSubmodule m (k + 1)) (homogeneousMonogenicPositionSubmodule m k) :=
  homogeneousHarmonic_fischer_directSum hm

/-! ## §4: Clifford wavelets (pp. 8–11) -/

section Section4

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)
local notation "Vₘ" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS01, §4]**, p. 8: `ψ^{a,b,s}(x) = a^{−m/2} s ψ(s̄ (x − b) s / a) s̄`. -/
theorem section_4_family (ψ : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) (x : Eₘ) :
    cliffordSpinWaveletFamily ψ a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (ψ (a⁻¹ • (spinSandwich s).symm (x - b))) :=
  cliffordSpinWaveletFamily_apply ψ a b s x

/-- **[BS01, §4]**, p. 8, Property 1: `ψ^{a,b,s}(x) = ψ^{a,0,s}(x − b)`. -/
theorem section_4_property_1 (ψ : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) (x : Eₘ) :
    cliffordSpinWaveletFamily ψ a b s x = cliffordSpinWaveletFamily ψ a 0 s (x - b) :=
  cliffordSpinWaveletFamily_sub ψ a b s x

/-- **[BS01, §4]**, pp. 8–9, Properties 2–5, Properties 3 and 4 corrected (see the Errata):
`ψ̂^{a,b,s}(ξ) = e^{−i⟨ξ, b⟩} ψ̂^{a,0,s}(ξ)`, `ψ̂^{a,0,s}(ξ) = s ψ̂^{a,0,1}(s̄ξs) s̄`,
`ψ̂^{a,0,1}(s̄ξs) = a^{m/2} ψ̂(a s̄ξs)`, `ψ̂^{a,b,s}(ξ) = e^{−i⟨ξ, b⟩} a^{m/2} s ψ̂(a s̄ξs) s̄`. -/
theorem section_4_properties (ψ : Eₘ → Vₘ) {a : ℝ} (ha : 0 < a) (b : Eₘ) (s : Spin) (ξ : Eₘ) :
    cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ =
        Complex.exp (-(Complex.I * ⟪ξ, b⟫)) • cliffordHat (cliffordSpinWaveletFamily ψ a 0 s) ξ ∧
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 s) ξ =
        cliffordSpinConj s (cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm ξ)) ∧
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm ξ) =
        (a ^ ((m : ℝ) / 2)) • cliffordHat ψ (a • (spinSandwich s).symm ξ) ∧
      cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ =
        Complex.exp (-(Complex.I * ⟪ξ, b⟫)) • ((a ^ ((m : ℝ) / 2)) •
          cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ))) :=
  cliffordHat_cliffordSpinWaveletFamily ψ ha b s ξ

/-- **[BS01, §4]**, p. 9: `F_ψ(a, b, s) = ⟨ψ^{a,b,s}, f⟩ = ∫ (ψ^{a,b,s}(x))† f(x) dx`. -/
theorem section_4_transform (ψ f : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s = ∫ x, cliffordPairingC m (cliffordSpinWaveletFamily ψ a b s x) (f x) :=
  cliffordSpinWaveletTransform_eq ψ f a b s

/-- **[BS01, §4]**, p. 9: the transform in terms of the Fourier transform,
`F_ψ(a, b, s) = (2π)^{−m} ⟨ψ̂^{a,b,s}, f̂⟩ = (2π)^{−m} ⟨a^{m/2} e^{−i⟨b, ξ⟩} s ψ̂(a s̄ξs) s̄, f̂⟩
= a^{m/2}/(2π)ᵐ (s ψ̂(a s̄ξs)‾ s̄ f̂(ξ))^(−b)`. -/
theorem section_4_fourier (ψ f : SchwartzMap Eₘ Vₘ) {a : ℝ} (ha : 0 < a) (b : Eₘ) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ)
          (cliffordHat f ξ) ∧
      cliffordSpinWaveletTransform ψ f a b s =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m ((a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, ξ⟫)) •
          cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ)))) (cliffordHat f ξ) ∧
      cliffordSpinWaveletTransform ψ f a b s =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordHat (fun ξ =>
          cliffordCoordMul (cliffordSpinConj s (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
            (cliffordHat f ξ)) (-b) :=
  cliffordSpinWaveletTransform_eq_cliffordHat ψ f ha b s

/-- **[BS01, §4]**, p. 9: the CCWT maps `L²(ℝᵐ)` isometrically into `L²(ℝ₊ × ℝᵐ × Spin(m),
C_ψ^{−1} a^{−(m+1)} da db ds)`: `∫∫∫ |F_ψ|² da/a^{m+1} db ds = C_ψ ∫ |f|²`, `m ≥ 2`. -/
theorem section_4_isometry (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ} (hψ : CliffordSpinAdmissible ψ) (f : SchwartzMap Eₘ Vₘ) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform hm hψ f

/-- **[BS01, §4]**, p. 10: under (i), `s ψ̂(a s̄ξs) ψ̂(a s̄ξs)‾ s̄ = |ψ̂(a s̄ξs)|²` (and `s̄ s = 1`). -/
theorem section_4_real {ψ : Eₘ → Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (s : Spin) (η : Eₘ) :
    cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ η) (cliffordDagger m (cliffordHat ψ η))) =
      ((‖cliffordHat ψ η‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 :=
  cliffordSpinConj_cliffordHat_mul_dagger hi s η

/-- **[BS01, §4]**, p. 10: the Parseval formula `[F_ψ, G_ψ] = (2π)^{−m} ⟨f̂, ĝ⟩ = ⟨f, g⟩`, with the
admissibility constant `C_ψ`, `m ≥ 2`. -/
theorem section_4_parseval (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ} (hψ : CliffordSpinAdmissible ψ)
    (hC : cliffordSpinAdmissibility m ψ ≠ 0) (f g : SchwartzMap Eₘ Vₘ) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
      (cliffordSpinWaveletTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_eq hm hψ hC f g

/-- **[BS01, §4]**, p. 10: `(2π)^{−m} ⟨f̂, ĝ⟩ = ⟨f, g⟩`. -/
theorem section_4_plancherel (f g : SchwartzMap Eₘ Vₘ) :
    (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat f u) (cliffordHat g u) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  integral_cliffordPairingC_cliffordHat f g

/-- **[BS01, §4]**, p. 10: the admissibility condition simplified: for `ξ ≠ 0`, `m ≥ 2`,
`∫_{Spin(m)} ∫₀^∞ |ψ̂(a s̄ξs)|² da/a ds = ∫₀^∞ ∫_{S^{m−1}} |ψ̂(rη)|² dη dr/r = ∫ |ψ̂(u)|²/|u|ᵐ du`. -/
theorem section_4_admissibility (hm : 2 ≤ m) (ψ : SchwartzMap Eₘ Vₘ) {ξ : Eₘ} (hξ : ξ ≠ 0) :
    ∫⁻ s, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ ^ 2)) ∂spinHaar m =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : Eₘ))‖ ^ 2) ∂sphereMeasure m ∧
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : Eₘ))‖ ^ 2) ∂sphereMeasure m =
        ∫⁻ u, ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) :=
  lintegral_cliffordHat_chain hm ψ hξ

/-- **[BS01, §4]**, p. 10: `C_ψ = ∫ |ψ̂(u)|²/|u|ᵐ du`, in either normalization of the Fourier
transform. -/
theorem section_4_constant (ψ : SchwartzMap Eₘ Vₘ) :
    cliffordSpinAdmissibility m ψ = ∫ u : Eₘ, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m :=
  cliffordSpinAdmissibility_eq_cliffordHat ψ

/-- **[BS01, §4]**, p. 11, THEOREM: `ψ` with (i) `ψ̂ ψ̂‾` real valued and (ii)
`∫ |ψ̂(u)|²/|u|ᵐ du < ∞` is a basic wavelet function: it is admissible, and then the Parseval
formula holds. -/
theorem theorem_1 (ψ : SchwartzMap Eₘ Vₘ)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) : CliffordSpinAdmissible ψ :=
  cliffordSpinAdmissible_of_cliffordHat ψ hi hii

/-- **[BS01, §4]**, p. 11: the admissibility condition (ii) implies zero momentum, `∫ ψ = 0`. -/
theorem section_4_zero_momentum (hm : 0 < m) (ψ : SchwartzMap Eₘ Vₘ)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) : ∫ x, ψ x = 0 :=
  integral_eq_zero_of_integrable_cliffordHat hm ψ hii

/-- **[BS01, §4]**, p. 11: `T_ψ` is no surjection onto `L²(ℝ₊ × ℝᵐ × Spin(m), C^{−1} a^{−(m+1)} da db ds)`. -/
theorem section_4_not_surjective (hm : 0 < m) (ψ : SchwartzMap Eₘ Vₘ) {C : ℝ} (hC : 0 < C) :
    ∃ G : Lp Vₘ 2 ((cliffordWaveletMeasure m C).prod (spinHaar m)), ∀ f : Lp Vₘ 2 (volume : Measure Eₘ),
      ¬ (fun p : (ℝ × Eₘ) × Spin => cliffordSpinWaveletTransform ψ f p.1.1 p.1.2 p.2) =ᵐ[(cliffordWaveletMeasure m C).prod
        (spinHaar m)] G :=
  exists_not_ae_eq_cliffordSpinWaveletTransform hm ψ hC

/-- **[BS01, §4]**, p. 11: the reconstruction `f = C_ψ^{−1} ∫∫∫ ψ^{a,b,s} F_ψ(a, b, s) da/a^{m+1} db ds`,
weakly. -/
theorem section_4_reconstruction (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ} (hψ : CliffordSpinAdmissible ψ)
    (hC : cliffordSpinAdmissibility m ψ ≠ 0) (f g : SchwartzMap Eₘ Vₘ) :
    (cliffordSpinAdmissibility m ψ)⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordSpinWaveletFamily ψ a b s x))
          (cliffordSpinWaveletTransform ψ f a b s)) ∂spinHaar m =
      ∫ x, cliffordPairingC m (g x) (f x) :=
  cliffordSpinWaveletTransform_reconstruction hm hψ hC f g

end Section4

/-! ## §3 continued: spherical harmonics and monogenics (pp. 7–8) -/

section Section3b

variable {m k : ℕ} {S : MvPolynomial (Fin m) ℝ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **[BS01, §3]**, p. 7: the second fundamental formula for `P_k = ∂S_{k+1}`,
`(−∂)(P_k x) = −(m − 2) P_k` (see the Errata for the printed form, for every `R_k ∈ M_k`). -/
theorem section_3_fundamental_2 (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) :
    polynomialDirac (polynomialRightPosition (harmonicGradient S)) = ((m : ℝ) - 2) • harmonicGradient S :=
  polynomialDirac_polynomialRightPosition_harmonicGradient hS hΔ

/-- **[BS01, §3]**, p. 7: `P_k = ∂S_{k+1}` is homogeneous of degree `k`, left and right monogenic. -/
theorem section_3_gradient (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) :
    harmonicGradient S ∈ homogeneousTwoSidedMonogenicSubmodule m k :=
  harmonicGradient_mem_homogeneousTwoSidedMonogenicSubmodule hS hΔ

/-- **[BS01, §3]**, p. 7: `S_{k+1} = R_{k+1} − (m + 2k)⁻¹ x P_k`. -/
theorem section_3_split (S : MvPolynomial (Fin m) ℝ) (k : ℕ) :
    CliffordPolynomial.ofMvPolynomial S =
      harmonicMonogenicPart k S - ((m : ℝ) + 2 * k)⁻¹ • polynomialPosition (harmonicGradient S) :=
  ofMvPolynomial_eq_harmonicMonogenicPart_sub k S

/-- **[BS01, §3]**, p. 7: `R_{k+1} ∈ M_{k+1}`: homogeneous of degree `k + 1` … -/
theorem section_3_split_homogeneous (hS : S.IsHomogeneous (k + 1)) :
    harmonicMonogenicPart k S ∈ homogeneousCliffordSubmodule m (k + 1) :=
  harmonicMonogenicPart_mem_homogeneous hS

/-- **[BS01, §3]**, p. 7: … and monogenic, `m ≥ 1`. -/
theorem section_3_split_monogenic (hm : 0 < m) (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) :
    PolynomialMonogenic (harmonicMonogenicPart k S) :=
  polynomialMonogenic_harmonicMonogenicPart hm hS hΔ

/-- **[BS01, §3]**, p. 7: by conjugation, `S_{k+1} = R̄_{k+1} − (m + 2k)⁻¹ P_k x`. -/
theorem section_3_split_conj (S : MvPolynomial (Fin m) ℝ) (k : ℕ) :
    CliffordPolynomial.ofMvPolynomial S = polynomialReverse (harmonicMonogenicPart k S) -
      ((m : ℝ) + 2 * k)⁻¹ • polynomialRightPosition (harmonicGradient S) :=
  ofMvPolynomial_eq_polynomialReverse_harmonicMonogenicPart_sub k S

/-- **[BS01, §3]**, p. 7: `R̄_{k+1}` is a right spherical monogenic. -/
theorem section_3_split_conj_monogenic (hm : 0 < m) (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) :
    PolynomialRightMonogenic (polynomialReverse (harmonicMonogenicPart k S)) :=
  polynomialRightMonogenic_polynomialReverse_harmonicMonogenicPart hm hS hΔ

/-- **[BS01, §3]**, p. 7: `x P_k = −⟨x, ∂⟩ S_{k+1} + x ∧ ∂ S_{k+1}`. -/
theorem section_3_left (x : EuclideanPoint m) :
    ιₘ x * cliffordPolynomialRealize m (harmonicGradient S) x =
      wedgeBivector x (scalarGradientAt S x) - algebraMap ℝ (EuclideanCliffordAlgebra m) (x ⬝ᵥ scalarGradientAt S x) :=
  ι_mul_cliffordPolynomialRealize_harmonicGradient S x

/-- **[BS01, §3]**, p. 7: `P_k x = −⟨x, ∂⟩ S_{k+1} − x ∧ ∂ S_{k+1}`. -/
theorem section_3_right (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicGradient S) x * ιₘ x =
      -wedgeBivector x (scalarGradientAt S x) - algebraMap ℝ (EuclideanCliffordAlgebra m) (x ⬝ᵥ scalarGradientAt S x) :=
  cliffordPolynomialRealize_harmonicGradient_mul_ι S x

/-- **[BS01, §3]**, p. 7: `⟨x, ∂⟩ S_{k+1} = (k + 1) S_{k+1}`. -/
theorem section_3_euler (hS : S.IsHomogeneous (k + 1)) (x : EuclideanPoint m) :
    x ⬝ᵥ scalarGradientAt S x = ((k : ℝ) + 1) * MvPolynomial.eval x S :=
  dotProduct_scalarGradientAt hS x

/-- **[BS01, §3]**, p. 7: `x P_k + P_k x = −2(k + 1) S_{k+1}`. -/
theorem section_3_sum (hS : S.IsHomogeneous (k + 1)) :
    polynomialPosition (harmonicGradient S) + polynomialRightPosition (harmonicGradient S) =
      (-(2 * ((k : ℝ) + 1))) • CliffordPolynomial.ofMvPolynomial S :=
  polynomialPosition_add_polynomialRightPosition_harmonicGradient hS

/-- **[BS01, §3]**, p. 8: `R_{k+1} = −(2k + 2)⁻¹ ((m − 2)/(m + 2k) x P_k + P_k x)`, `m ≥ 1`. -/
theorem section_3_R (hm : 0 < m) (hS : S.IsHomogeneous (k + 1)) :
    harmonicMonogenicPart k S = (-(2 * (k : ℝ) + 2)⁻¹) •
      ((((m : ℝ) - 2) / ((m : ℝ) + 2 * k)) • polynomialPosition (harmonicGradient S) +
        polynomialRightPosition (harmonicGradient S)) :=
  harmonicMonogenicPart_eq hm hS

/-- **[BS01, §3]**, p. 8: `R_{k+1} = S − (m + 2k)⁻¹⟨x, ∂⟩S + (m + 2k)⁻¹ x ∧ ∂S`, a scalar plus a
bivector. -/
theorem section_3_R_parts (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicMonogenicPart k S) x =
      (MvPolynomial.eval x S - ((m : ℝ) + 2 * k)⁻¹ * (x ⬝ᵥ scalarGradientAt S x)) • 1 +
        ((m : ℝ) + 2 * k)⁻¹ • wedgeBivector x (scalarGradientAt S x) :=
  cliffordPolynomialRealize_harmonicMonogenicPart k S x

/-- **[BS01, §3]**, p. 8: `R_{k+1} = (m + k − 1)/(m + 2k) S_{k+1} + (m + 2k)⁻¹ x ∧ ∂S_{k+1}`, `m ≥ 1`. -/
theorem section_3_R_closed (hm : 0 < m) (hS : S.IsHomogeneous (k + 1)) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicMonogenicPart k S) x =
      (((m : ℝ) + k - 1) / ((m : ℝ) + 2 * k) * MvPolynomial.eval x S) • 1 +
        ((m : ℝ) + 2 * k)⁻¹ • wedgeBivector x (scalarGradientAt S x) :=
  cliffordPolynomialRealize_harmonicMonogenicPart_eq hm hS x

end Section3b

/-! ## §§2, 5–6: two-sided Hermite wavelets and the generalized Marr wavelets (pp. 5, 11–15) -/

section Section5

variable {m k : ℕ} {P : CliffordPolynomial m}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **[BS01, §2]**, p. 5: `e^{|x|²/2}(−∂)ⁿ(e^{−|x|²/2} P_k) = H_{n,k} P_k`. -/
theorem section_2_generalized (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (x : EuclideanPoint m) :
    Real.exp (euclideanNormSq x / 2) • ((fun h => -smoothDirac h)^[n]
      (fun y => gaussian y • cliffordPolynomialRealize m P y)) x =
        cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x :=
  exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize hP hPm n x

/-- **[BS01, §2]**, p. 5: `ψ_{n,k} = e^{−|x|²/2} H_{n,k} P_k = (−1)ⁿ ∂ⁿ(e^{−|x|²/2} P_k)`. -/
theorem section_2_generalized_wavelet (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (n : ℕ) :
    (fun y => gaussian y • (cliffordHermiteRadial m k n y * cliffordPolynomialRealize m P y)) =
      ((-1 : ℝ) ^ n) • smoothDirac^[n] (fun y => gaussian y • cliffordPolynomialRealize m P y) :=
  gaussian_smul_cliffordHermiteRadial_mul_realize hP hPm n

/-- **[BS01, §5]**, p. 11: the left and right operators commute,
`(−∂)ᵖ((e^{−|x|²/2} P)(−∂)^q) = ((−∂)ᵖ(e^{−|x|²/2} P))(−∂)^q`. -/
theorem section_5_commute (P : CliffordPolynomial m) (p q : ℕ) :
    (fun h => -smoothDirac h)^[p] ((fun h => -smoothRightDirac h)^[q]
      (fun y => gaussian y • cliffordPolynomialRealize m P y)) = twoSidedHermiteWavelet P p q :=
  iterate_neg_smoothDirac_iterate_neg_smoothRightDirac P p q

/-- **[BS01, §5]**, p. 12: `∂² = −Δ` on both sides, so even powers move across. -/
theorem section_5_move (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (p + 2) q = twoSidedHermiteWavelet P p (q + 2) :=
  twoSidedHermiteWavelet_add_two P p q

/-- **[BS01, §5]**, p. 12, Case A: `ψ_{2p',2q',k} = ψ_{2p'+2q',0,k} = ψ_{0,2p'+2q',k} = (−∂)^{2p'+2q'}(e P_k)`. -/
theorem section_5_case_A (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p) (2 * q) = twoSidedHermiteWavelet P (2 * (p + q)) 0 ∧
      twoSidedHermiteWavelet P (2 * (p + q)) 0 = twoSidedHermiteWavelet P 0 (2 * (p + q)) ∧
      twoSidedHermiteWavelet P (2 * (p + q)) 0 =
        (fun h => -smoothDirac h)^[2 * (p + q)] (fun y => gaussian y • cliffordPolynomialRealize m P y) :=
  twoSidedHermiteWavelet_two_mul_two_mul P p q

/-- **[BS01, §5]**, p. 12, Case A: `ψ_{2p',2q',k} = e^{−|x|²/2} H_{2p'+2q',k} P_k`. -/
theorem section_5_case_A_eq (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p) (2 * q) =
      fun y => gaussian y • (cliffordHermiteRadial m k (2 * (p + q)) y * cliffordPolynomialRealize m P y) :=
  twoSidedHermiteWavelet_two_mul_two_mul_eq hP hPm p q

/-- **[BS01, §5]**, p. 12, Case B: `ψ_{2p'+1,2q',k} = ψ_{2p'+2q'+1,0,k} = ψ_{1,2p'+2q',k} = (−∂)ψ_{0,2p'+2q',k}`. -/
theorem section_5_case_B (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p + 1) (2 * q) = twoSidedHermiteWavelet P (2 * (p + q) + 1) 0 ∧
      twoSidedHermiteWavelet P (2 * (p + q) + 1) 0 = twoSidedHermiteWavelet P 1 (2 * (p + q)) ∧
      -smoothDirac (twoSidedHermiteWavelet P 0 (2 * (p + q))) = twoSidedHermiteWavelet P 1 (2 * (p + q)) :=
  twoSidedHermiteWavelet_two_mul_add_one_two_mul P p q

/-- **[BS01, §5]**, p. 12, Case B: `ψ_{2n+1,0,k} = e((x − ∂)H_{2n,k})P_k = e H_{2n+1,k} P_k = e H̃_{2n,k} x P_k`. -/
theorem section_5_case_B_eq (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) :
    twoSidedHermiteWavelet P (2 * n + 1) 0 = (fun y => gaussian y • ((ιₘ y * cliffordHermiteRadial m k (2 * n) y -
        smoothDirac (cliffordHermiteRadial m k (2 * n)) y) * cliffordPolynomialRealize m P y)) ∧
      twoSidedHermiteWavelet P (2 * n + 1) 0 =
        (fun y => gaussian y • (cliffordHermiteRadial m k (2 * n + 1) y * cliffordPolynomialRealize m P y)) ∧
      twoSidedHermiteWavelet P (2 * n + 1) 0 =
        (fun y => gaussian y • (cliffordHermiteTilde m k (2 * n) y * ιₘ y * cliffordPolynomialRealize m P y)) :=
  twoSidedHermiteWavelet_two_mul_add_one_zero_eq hP hPm n

/-- **[BS01, §5]**, pp. 12–13, (ii): `H_{2n+1,k} = (x − ∂) H_{2n,k}`. -/
theorem section_5_odd (k n : ℕ) :
    (fun y => ιₘ y * cliffordHermiteRadial m k (2 * n) y - smoothDirac (cliffordHermiteRadial m k (2 * n)) y) =
      cliffordHermiteRadial m k (2 * n + 1) :=
  ι_mul_cliffordHermiteRadial_sub_smoothDirac k n

/-- **[BS01, §5]**, p. 13, (ii): `H_{2n+1,k} = H̃_{2n,k} x = x H̃_{2n,k}`. -/
theorem section_5_tilde (k n : ℕ) (y : EuclideanPoint m) :
    cliffordHermiteRadial m k (2 * n + 1) y = cliffordHermiteTilde m k (2 * n) y * ιₘ y ∧
      cliffordHermiteRadial m k (2 * n + 1) y = ιₘ y * cliffordHermiteTilde m k (2 * n) y :=
  cliffordHermiteRadial_two_mul_add_one_eq_tilde k n y

/-- **[BS01, §5]**, p. 13, Case C: `ψ_{2p',2q'+1,k} = ψ_{2p'+2q',1,k} = ψ_{0,2p'+2q'+1,k} = ψ_{0,2p'+2q',k}(−∂)`. -/
theorem section_5_case_C (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p) (2 * q + 1) = twoSidedHermiteWavelet P (2 * (p + q)) 1 ∧
      twoSidedHermiteWavelet P (2 * (p + q)) 1 = twoSidedHermiteWavelet P 0 (2 * (p + q) + 1) ∧
      twoSidedHermiteWavelet P 0 (2 * (p + q) + 1) = -smoothRightDirac (twoSidedHermiteWavelet P 0 (2 * (p + q))) :=
  twoSidedHermiteWavelet_two_mul_two_mul_add_one P p q

/-- **[BS01, §5]**, p. 13, Case C: `ψ_{2n,1,k} = (e H_{2n,k} P_k)(−∂) = e P_k H_{2n+1,k} = e H̃_{2n,k} P_k x`. -/
theorem section_5_case_C_eq (hP : P ∈ homogeneousCliffordSubmodule m k) (hPt : PolynomialTwoSidedMonogenic P)
    (n : ℕ) :
    twoSidedHermiteWavelet P (2 * n) 1 = -smoothRightDirac (fun y => gaussian y •
        (cliffordHermiteRadial m k (2 * n) y * cliffordPolynomialRealize m P y)) ∧
      twoSidedHermiteWavelet P (2 * n) 1 =
        (fun y => gaussian y • (cliffordPolynomialRealize m P y * cliffordHermiteRadial m k (2 * n + 1) y)) ∧
      twoSidedHermiteWavelet P (2 * n) 1 =
        (fun y => gaussian y • (cliffordHermiteTilde m k (2 * n) y * cliffordPolynomialRealize m P y * ιₘ y)) :=
  twoSidedHermiteWavelet_two_mul_one_eq hP hPt n

/-- **[BS01, §5]**, p. 13, Case D: `ψ_{2p'+1,2q'+1,k} = ψ_{2p'+2q'+1,1,k} = ψ_{1,2p'+2q'+1,k} = (−∂)ψ_{0,2p'+2q'+1,k}`. -/
theorem section_5_case_D (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p + 1) (2 * q + 1) = twoSidedHermiteWavelet P (2 * (p + q) + 1) 1 ∧
      twoSidedHermiteWavelet P (2 * (p + q) + 1) 1 = twoSidedHermiteWavelet P 1 (2 * (p + q) + 1) ∧
      -smoothDirac (twoSidedHermiteWavelet P 0 (2 * (p + q) + 1)) = twoSidedHermiteWavelet P 1 (2 * (p + q) + 1) :=
  twoSidedHermiteWavelet_two_mul_add_one_two_mul_add_one P p q

/-- **[BS01, §5]**, p. 13, (iii): `H̃_{2n+1,k} = (x − ∂) H̃_{2n,k}`. -/
theorem section_5_tilde_odd (k n : ℕ) :
    (fun y => ιₘ y * cliffordHermiteTilde m k (2 * n) y - smoothDirac (cliffordHermiteTilde m k (2 * n)) y) =
      cliffordHermiteTilde m k (2 * n + 1) :=
  ι_mul_cliffordHermiteTilde_sub_smoothDirac k n

/-- **[BS01, §5]**, p. 14: `H_{0,k} = 1`, `H_{2,k} = x² + 2k + m`, `H_{4,k} = x⁴ + 2(2k + m + 2)x² + (2k + m)(2k + m + 2)`. -/
theorem section_5_even_examples (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 0 x = 1 ∧
      cliffordHermiteRadial m k 2 x = ιₘ x ^ 2 + (2 * (k : ℝ) + m) • 1 ∧
      cliffordHermiteRadial m k 4 x = ιₘ x ^ 4 + (2 * (2 * (k : ℝ) + m + 2)) • ιₘ x ^ 2 +
        ((2 * (k : ℝ) + m) * (2 * k + m + 2)) • 1 :=
  cliffordHermiteRadial_even_le_four k x

/-- **[BS01, §5]**, p. 14: `H_{1,k} = x H̃_{0,k} = x`, `H_{3,k} = x H̃_{2,k} = x(x² + (2k + m + 2))`,
`H_{5,k} = x H̃_{4,k} = x(x⁴ + 2(2k + m + 4)x² + (2k + m + 2)(2k + m + 4))` (corrected; see the Errata). -/
theorem section_5_odd_examples (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 1 x = ιₘ x * cliffordHermiteTilde m k 0 x ∧ cliffordHermiteRadial m k 1 x = ιₘ x ∧
      cliffordHermiteRadial m k 3 x = ιₘ x * cliffordHermiteTilde m k 2 x ∧
      cliffordHermiteRadial m k 3 x = ιₘ x * (ιₘ x ^ 2 + (2 * (k : ℝ) + m + 2) • 1) ∧
      cliffordHermiteRadial m k 5 x = ιₘ x * cliffordHermiteTilde m k 4 x ∧
      cliffordHermiteRadial m k 5 x = ιₘ x * (ιₘ x ^ 4 + (2 * (2 * (k : ℝ) + m + 4)) • ιₘ x ^ 2 +
        ((2 * (k : ℝ) + m + 2) * (2 * k + m + 4)) • 1) :=
  cliffordHermiteRadial_odd_le_five k x

/-- **[BS01, §5]**, p. 14: `H̃_{1,k} = x`, `H̃_{3,k} = x(x² + (2k + m + 4))`. -/
theorem section_5_tilde_examples (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteTilde m k 1 x = ιₘ x ∧ cliffordHermiteTilde m k 3 x = ιₘ x * (ιₘ x ^ 2 + (2 * (k : ℝ) + m + 4) • 1) :=
  cliffordHermiteTilde_one_three k x

/-- **[BS01, §5]**, p. 14: `H_{2n+2,k} = H̃_{2n+1,k} x + (m + 2k) H̃_{2n,k}`. -/
theorem section_5_relation (k n : ℕ) (y : EuclideanPoint m) :
    cliffordHermiteRadial m k (2 * n + 2) y =
      cliffordHermiteTilde m k (2 * n + 1) y * ιₘ y + ((m : ℝ) + 2 * k) • cliffordHermiteTilde m k (2 * n) y :=
  cliffordHermiteRadial_two_mul_add_two k n y

/-- **[BS01, §5]**, p. 14: the recurrence `H_{2n+2,k} = (x − ∂) H_{2n+1,k} − 2k (x/|x|²) H_{2n+1,k}`, `x ≠ 0`. -/
theorem section_5_recurrence {y : EuclideanPoint m} (hy : y ≠ 0) (k n : ℕ) :
    cliffordHermiteRadial m k (2 * n + 2) y = ιₘ y * cliffordHermiteRadial m k (2 * n + 1) y -
      smoothDirac (cliffordHermiteRadial m k (2 * n + 1)) y -
        (2 * (k : ℝ)) • (((euclideanNormSq y)⁻¹ • ιₘ y) * cliffordHermiteRadial m k (2 * n + 1) y) :=
  cliffordHermiteRadial_two_mul_add_two_eq_sub hy k n

end Section5

section Section5S

variable {m k : ℕ} {S : MvPolynomial (Fin m) ℝ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **[BS01, §5]**, p. 12: `P_k(x) P̄_k(x)` is real valued. -/
theorem section_5_real (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicGradient S) x *
        cliffordConj (cliffordPolynomialRealize m (harmonicGradient S) x) = (∑ j, scalarGradientAt S x j ^ 2) • 1 :=
  cliffordPolynomialRealize_harmonicGradient_mul_cliffordConj S x

/-- **[BS01, §5]**, p. 13, Case D: `ψ_{2n+1,1,k} = (−∂)(e H̃_{2n,k} P_k x)
= e((x − ∂)H̃_{2n,k} P_k x − (m − 2) H̃_{2n,k} P_k)`, `P_k = ∂S_{k+1}`. -/
theorem section_5_case_D_eq (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) (n : ℕ) :
    twoSidedHermiteWavelet (harmonicGradient S) (2 * n + 1) 1 = -smoothDirac (fun y => gaussian y •
        (cliffordHermiteTilde m k (2 * n) y * cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y)) ∧
      twoSidedHermiteWavelet (harmonicGradient S) (2 * n + 1) 1 = fun y => gaussian y •
        ((ιₘ y * cliffordHermiteTilde m k (2 * n) y - smoothDirac (cliffordHermiteTilde m k (2 * n)) y) *
          cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y -
            ((m : ℝ) - 2) • (cliffordHermiteTilde m k (2 * n) y * cliffordPolynomialRealize m (harmonicGradient S) y)) :=
  twoSidedHermiteWavelet_two_mul_add_one_one_eq hS hΔ n

/-- **[BS01, §6]**, p. 15: the generalized Marr wavelets
`φ_{N,k+1} = (−Δ)ᴺ(e S_{k+1}) = (−∂)^{2N}(e S_{k+1}) = −(2(k + 1))⁻¹ (−∂)^{2N}(e (x P_k + P_k x))
= −(2(k + 1))⁻¹ (ψ_{2N+1,0,k} + ψ_{2N,1,k})`. -/
theorem section_6_marr (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) (N : ℕ) :
    generalizedMarrWavelet S N = (fun h => -smoothDirac h)^[2 * N]
        (fun y => gaussian y • cliffordPolynomialRealize m (CliffordPolynomial.ofMvPolynomial S) y) ∧
      generalizedMarrWavelet S N = (-(2 * ((k : ℝ) + 1))⁻¹) • (fun h => -smoothDirac h)^[2 * N]
        (fun y => gaussian y • (ιₘ y * cliffordPolynomialRealize m (harmonicGradient S) y +
          cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y)) ∧
      generalizedMarrWavelet S N = (-(2 * ((k : ℝ) + 1))⁻¹) •
        (twoSidedHermiteWavelet (harmonicGradient S) (2 * N + 1) 0 + twoSidedHermiteWavelet (harmonicGradient S) (2 * N) 1) :=
  generalizedMarrWavelet_eq hS hΔ N

end Section5S

/-! ## §7: the wavelet differential equation (pp. 15–16) -/

section Section7

variable {m k : ℕ} {P : CliffordPolynomial m}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- **[BS01, §7]**, p. 15: `ψ_{0,0,0} = e^{−|x|²/2}` has nonvanishing zero momentum, `∫ e^{−|x|²/2} = (2π)^{m/2} ≠ 0`. -/
theorem section_7_gaussian (hm : 0 < m) :
    (∀ y : EuclideanPoint m, twoSidedHermiteWavelet (CliffordPolynomial.ofClifford 1) 0 0 y =
        gaussian y • (1 : EuclideanCliffordAlgebra m)) ∧
      ∫ y : EuclideanPoint m, gaussian y = (2 * π) ^ ((m : ℝ) / 2) ∧ (2 * π) ^ ((m : ℝ) / 2) ≠ 0 :=
  integral_twoSidedHermiteWavelet_zero hm

/-- **[BS01, §7]**, p. 15: the printed `h = (2π)^{−m}ψ_{0,0,0}` gives `h_t = (2π)^{−m/2}` times the heat kernel, with `∫ h_t = (2π)^{−m/2}`. -/
theorem section_7_window {t : ℝ} (ht : 0 < t) (x : Fin m → ℝ) :
    printedHeatKernel m t x = (2 * π) ^ (-(m : ℝ) / 2) * euclideanHeatKernel m t x ∧
      ∫ y : Fin m → ℝ, printedHeatKernel m t y = (2 * π) ^ (-(m : ℝ) / 2) :=
  printedHeatKernel_eq ht x

/-- **[BS01, §7]**, p. 16, corrected: `(∂_t + ∂²)(e^{−|x|²/(4t)} P_k(x/√(2t))) = ((m + k)/(2t)) e^{−|x|²/(4t)} P_k(x/√(2t))` (see the Errata). -/
theorem section_7_heat_1 (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 (Real.exp (-euclideanNormSq x / (4 * s)) •
        cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        (((m : ℝ) + k) / (2 * t)) • (Real.exp (-euclideanNormSq x / (4 * t)) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t :=
  hasDerivAt_exp_smul_realize_heat hP hΔ ht x

/-- **[BS01, §7]**, p. 16, corrected: `(∂_t + ∂²)(t^{−(m+k)/2} e^{−|x|²/(4t)} P_k(x/√(2t))) = 0`. -/
theorem section_7_heat_2 (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 ((s ^ (-((m : ℝ) + k) / 2) * Real.exp (-euclideanNormSq x / (4 * s))) •
        cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  hasDerivAt_rpow_exp_smul_realize_heat hP hΔ ht x

/-- **[BS01, §7]**, p. 16, corrected: `(∂_t + ∂²)(t^{−(p+q+m+k)/2} ψ_{p,q,k}(x/√(2t))) = 0`. -/
theorem section_7_heat_3 (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 ((s ^ (-((p : ℝ) + q + m + k) / 2)) •
        twoSidedHermiteWavelet P p q (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((p : ℝ) + q + m + k) / 2)) •
          twoSidedHermiteWavelet P p q (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  hasDerivAt_twoSidedHermiteWavelet_heat hP hΔ p q ht x

/-- **[BS01, §7]**, p. 16, corrected: `(∂_t + ∂²)(t^{−(2p+2q+m+2k)/4} ψ^{√(2t),b,s}_{p,q,k}) = 0`. -/
theorem section_7_heat_4 (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) {t : ℝ}
    (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (r ^ (-(2 * (p : ℝ) + 2 * q + m + 2 * k) / 4) •
        twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun x' => t ^ (-(2 * (p : ℝ) + 2 * q + m + 2 * k) / 4) •
        twoSidedHermiteWaveletFamily P p q √(2 * t) b s x') x)) t :=
  hasDerivAt_twoSidedHermiteWaveletFamily_heat hP hΔ p q s ht b x

/-- **[BS01, §7]**, p. 16, corrected: the modified heat equation `(∂_t − Δ_b − (m + 2(p + q + k))/(4t)) ψ^{√(2t),b,s}_{p,q,k}(x) = 0`. -/
theorem section_7_modified (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) {t : ℝ}
    (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteWaveletFamily P p q √(2 * t) b' s x) b +
        (((m : ℝ) + 2 * (p + q + k)) / (4 * t)) • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x)) t :=
  hasDerivAt_twoSidedHermiteWaveletFamily_sqrt hP hΔ p q s ht b x

/-- **[BS01, §7]**, p. 16, corrected: the umbrella wavelets `Ψ = e^{(2(p+q+k)+m)x₀} ψ^{√(2t),b,s}_{p,q,k}` satisfy the wavelet differential equation `(∂_t − Δ_b − (1/(4t))∂_{x₀})Ψ = 0`, `∂_{x₀}Ψ = D`. -/
theorem section_7_umbrella (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hΔ : polynomialLaplacian P = 0) (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) {t : ℝ}
    (ht : 0 < t) (x₀ : ℝ) (b x : EuclideanPoint m) (D : EuclideanCliffordAlgebra m)
    (hD : HasDerivAt (fun y₀ => 𝔈 (twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q + k) + m) t y₀ b s x))
      (𝔈 D) x₀) :
    HasDerivAt (fun r => 𝔈 (twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q + k) + m) r x₀ b s x))
      (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q + k) + m) t x₀ b' s x) b +
        (1 / (4 * t)) • D)) t :=
  hasDerivAt_twoSidedHermiteUmbrella hP hΔ p q s ht x₀ b x D hD

end Section7

/-! ## Errata -/

/-- **[BS01, §1]**, p. 3, the Parseval formula as printed, `C_g^{−1} ∫∫ F‾G da/a² db = ⟨f, g⟩` with
`C_g = ∫ |ĝ_u(ξ)|²/|ξ| dξ = C/π`, is false: the integral is `π C_g ⟨f, g⟩` (for `C > 0`). -/
theorem section_1_parseval_printed {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) (hC : 0 < C) :
    ¬ ∀ f g : SchwartzMap E V, cliffordWaveletBracket (C / π) (cliffordWaveletTransform ψ f)
      (cliffordWaveletTransform ψ g) = ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_eq_of_ne (m := 1) one_pos hψ hC (div_ne_self_of_pi hC)

/-- **[BS01, §1]**, p. 3, the reconstruction formula as printed, with `C_g = C/π`, is false. -/
theorem section_1_reconstruction_printed {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (hC : 0 < C) :
    ¬ ∀ f g : SchwartzMap E V, (C / π)⁻¹ • ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (1 + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger 1 (g x)) (cliffordWaveletFamily ψ a b x))
          (cliffordWaveletTransform ψ f a b) = ∫ x, cliffordPairingC 1 (g x) (f x) :=
  not_forall_cliffordWaveletReconstruction_of_ne (m := 1) one_pos hψ hC (div_ne_self_of_pi hC)

/-- **[BS01, §1]**, p. 4, the reproducing property as printed, with `C_g = C/π`, is false. -/
theorem section_1_reproducing_printed {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (hC : 0 < C) :
    ¬ ∀ (f : SchwartzMap E V) (a : ℝ), 0 < a → ∀ b : E, cliffordWaveletTransform ψ f a b =
      cliffordWaveletBracket (C / π) (cliffordWaveletKernelFunction ψ a b) (cliffordWaveletTransform ψ f) :=
  not_forall_cliffordWaveletReproducing_of_ne (m := 1) one_pos hψ hC (div_ne_self_of_pi hC)

section Errata4

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)
local notation "Vₘ" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS01, §4]**, p. 8, Property 3 as printed, `ψ̂^{a,0,s}(ξ) = ψ̂^{a,0,1}(s̄ξs)`, is false, `m ≥ 2`:
the rotation also acts on the values, `ψ̂^{a,0,s}(ξ) = s ψ̂^{a,0,1}(s̄ξs) s̄`. -/
theorem section_4_property_3_printed (hm : 2 ≤ m) :
    ¬ ∀ (ψ : SchwartzMap Eₘ Vₘ) (a : ℝ), 0 < a → ∀ (s : Spin) (ξ : Eₘ),
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 s) ξ =
        cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm ξ) :=
  not_forall_cliffordHat_cliffordSpinWaveletFamily_printed_3 hm

/-- **[BS01, §4]**, p. 8, Property 4 as printed, `ψ̂^{a,0,1}(s̄ξs) = a^{m/2} s ψ̂(a s̄ξs) s̄`, is false,
`m ≥ 2`: `ψ̂^{a,0,1}(s̄ξs) = a^{m/2} ψ̂(a s̄ξs)`. -/
theorem section_4_property_4_printed (hm : 2 ≤ m) :
    ¬ ∀ (ψ : SchwartzMap Eₘ Vₘ) (a : ℝ), 0 < a → ∀ (s : Spin) (ξ : Eₘ),
      cliffordHat (cliffordSpinWaveletFamily ψ a 0 1) ((spinSandwich s).symm ξ) =
        (a ^ ((m : ℝ) / 2)) • cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ)) :=
  not_forall_cliffordHat_cliffordSpinWaveletFamily_printed_4 hm

/-- **[BS01, §4]**, p. 10, the second line of the Parseval chain, corrected (`(2π)ᵐ` for `(2π)^{2m}`):
`∫_{Spin(m)} ∫ ∫₀^∞ f̂‾ s ψ̂(a s̄ξs) ψ̂(a s̄ξs)‾ s̄ ĝ da/a dξ ds = C_ψ ⟨f̂, ĝ⟩`, under (i), (ii), `m ≥ 2`. -/
theorem section_4_parseval_2 (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (f g : SchwartzMap Eₘ Vₘ) :
    ∫ s, (∫ ξ, ∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordPairingC m (cliffordHat f ξ)
        (cliffordCoordMul (cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
          (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) (cliffordHat g ξ))) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • ∫ ξ, cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ) :=
  integral_cliffordSpinConj_cliffordHat_pairing hm hi hii f g

/-- **[BS01, §4]**, p. 10, the second line of the Parseval chain as printed, with `(C_ψ (2π)^{2m})^{−1}`,
is false. -/
theorem section_4_parseval_2_printed (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0) :
    ¬ ∀ f g : SchwartzMap Eₘ Vₘ, cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ)
        (cliffordSpinWaveletTransform ψ f) (cliffordSpinWaveletTransform ψ g) =
      ((cliffordSpinAdmissibility m ψ * (2 * π) ^ (2 * m))⁻¹ : ℝ) • ∫ s, (∫ ξ, ∫ a in Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m (cliffordHat f ξ)
          (cliffordCoordMul (cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
            (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) (cliffordHat g ξ))) ∂spinHaar m :=
  not_forall_cliffordSpinWaveletBracket_eq_printed hm hi hii hC

end Errata4

/-- **[BS01, §3]**, p. 7, the second fundamental formula as printed, `(−∂)(R_k x) = −(m − 2) R_k` for every
`R_k ∈ M_k`, is false for `m ≥ 2`: for `R_0 = 1`, `(−∂)x = m`. -/
theorem section_3_fundamental_2_printed {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (R : CliffordPolynomial m), R ∈ homogeneousMonogenicSubmodule m k →
      -polynomialDirac (polynomialRightPosition R) = -(((m : ℝ) - 2) • R) :=
  not_forall_neg_polynomialDirac_polynomialRightPosition hm

/-- **[BS01, §5]**, p. 14, `H_{5,k}` as printed, `x(x⁴ + 2(2k + m + 2)x² + (2k + m + 2)(2k + m + 4))`, is
false (the middle coefficient is `2(2k + m + 4)`), `m ≥ 1`. -/
theorem section_5_H5_printed {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ¬ ∀ x : EuclideanPoint m, cliffordHermiteRadial m k 5 x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 4 +
        (2 * (2 * (k : ℝ) + m + 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 +
          ((2 * (k : ℝ) + m + 2) * (2 * k + m + 4)) • 1) :=
  not_forall_cliffordHermiteRadial_five_eq_printed hm k

section Errata7

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- **[BS01, §7]**, p. 15, `h = (2π)^{−m}ψ_{0,0,0}` as printed: `h_t` is not the fundamental solution of the heat operator, `∫ h_t ≠ 1`, `m ≥ 1` (the normalization is `(2π)^{−m/2}`). -/
theorem section_7_window_printed (hm : 0 < m) :
    ¬ ∀ t : ℝ, 0 < t → ∫ y : Fin m → ℝ, printedHeatKernel m t y = 1 :=
  not_forall_integral_printedHeatKernel_eq_one hm

/-- **[BS01, §7]**, p. 16, the first two displays as printed, with `(m − k)/(2t)` and `t^{−(m−k)/2}`, are false (`m ≥ 1`). -/
theorem section_7_heat_printed (hm : 0 < m) :
    (¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 (Real.exp (-euclideanNormSq x / (4 * s)) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
          (((m : ℝ) - k) / (2 * t)) • (Real.exp (-euclideanNormSq x / (4 * t)) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t) ∧
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 ((s ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x / (4 * s))) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  not_forall_hasDerivAt_rpow_exp_smul_realize_printed hm

/-- **[BS01, §7]**, p. 16, `t^{−(p+q+m−k)/2}` as printed is false. -/
theorem section_7_heat_3_printed (hm : 0 < m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ p q : ℕ, ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 ((s ^ (-((p : ℝ) + q + m - k) / 2)) •
          twoSidedHermiteWavelet P p q (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((p : ℝ) + q + m - k) / 2)) •
            twoSidedHermiteWavelet P p q (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  not_forall_hasDerivAt_twoSidedHermiteWavelet_heat_printed hm

/-- **[BS01, §7]**, p. 16, `t^{−(2p+2q+m−2k)/4}` as printed is false. -/
theorem section_7_heat_4_printed (hm : 0 < m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (t : ℝ), 0 < t →
      ∀ b x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 (r ^ (-(2 * (p : ℝ) + 2 * q + m - 2 * k) / 4) •
          twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
        (𝔈 (smoothLaplacian (fun x' => t ^ (-(2 * (p : ℝ) + 2 * q + m - 2 * k) / 4) •
          twoSidedHermiteWaveletFamily P p q √(2 * t) b s x') x)) t :=
  not_forall_hasDerivAt_twoSidedHermiteWaveletFamily_heat_printed hm

/-- **[BS01, §7]**, p. 16, the modified heat equation as printed, with `(m + 2(p + q − k))/(4t)`, is false. -/
theorem section_7_modified_printed (hm : 0 < m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (t : ℝ), 0 < t →
      ∀ b x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 (twoSidedHermiteWaveletFamily P p q √(2 * r) b s x))
        (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteWaveletFamily P p q √(2 * t) b' s x) b +
          (((m : ℝ) + 2 * (p + q - k)) / (4 * t)) • twoSidedHermiteWaveletFamily P p q √(2 * t) b s x)) t :=
  not_forall_hasDerivAt_twoSidedHermiteWaveletFamily_sqrt_printed hm

/-- **[BS01, §7]**, p. 16, the umbrella wavelets as printed, with `e^{(2(p+q−k)+m)x₀}`, do not satisfy the wavelet differential equation. -/
theorem section_7_umbrella_printed (hm : 0 < m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k →
      polynomialLaplacian P = 0 → ∀ (p q : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (t : ℝ), 0 < t →
      ∀ (x₀ : ℝ) (b x : EuclideanPoint m) (D : EuclideanCliffordAlgebra m),
      HasDerivAt (fun y₀ => 𝔈 (twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q - k) + m) t y₀ b s x)) (𝔈 D) x₀ →
      HasDerivAt (fun r => 𝔈 (twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q - k) + m) r x₀ b s x))
        (𝔈 (smoothLaplacian (fun b' => twoSidedHermiteUmbrella P p q (2 * ((p : ℝ) + q - k) + m) t x₀ b' s x) b +
          (1 / (4 * t)) • D)) t :=
  not_forall_hasDerivAt_twoSidedHermiteUmbrella_printed hm

end Errata7

end CliffordAnalysis.BS01
