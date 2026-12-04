/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletBenchmark
public import CliffordAnalysis.Transform.CliffordWaveletNormalization
public import CliffordAnalysis.Transform.CliffordHermiteCombinedCWT
public import CliffordAnalysis.Transform.CliffordHermiteWaveletSignals
public import CliffordAnalysis.Spherical.Spin.PinSurjective

/-!
# [BS02b]: Benchmarking of three-dimensional Clifford wavelet functions

F. Brackx and F. Sommen, "Benchmarking of three-dimensional Clifford wavelet functions," *Complex
Variables Theory Appl.* **47** (2002), no. 7, 577–588 (the Kreyszig special issue,
doi:10.1080/02781070290016269, Zbl 1041.42026).  Read in full in the authors' LaTeX source and its
15-page preprint PDF (11 pages of text, the references and four pages of figures), whose page
numbers the docstrings give (the journal's pages could not be mapped); every formula was checked on
the rendered pages.  §1, pp. 1–3: the continuous wavelet transform, the Marr and Morlet wavelets.
§2.1, pp. 3–5: Clifford analysis, `Spin(m)` and the family `ψ^{a,b,s}`.  §2.2, pp. 5–6: the
Clifford–Hermite wavelets of [BS00].  §2.3, pp. 6–7: the wavelet equation and the Clifford–Morlet
wavelets.  §3, pp. 7–9: benchmarking `ψ₁` in `ℝ³` on the infinite rod, the thin plate, the
semi-infinite rod and the rod on `[−1, 1]`.  §4, pp. 9–11: benchmarking the Clifford–Morlet wavelet
`Ψ₁` on the rods.  §5, p. 12: conclusion.  The paper has no numbered statements; every
claim-making display is stated.

The setting.  `ℝ_{0,m}` is `EuclideanCliffordAlgebra m`, `ℂ_m` the coordinates `CliffordCoordVec m`
with the conjugation `λ ↦ λ†` (`ē_j = −e_j`, `ī = −i`); points are `EuclideanPoint m` (Clifford layer)
or `EuclideanSpace ℝ (Fin m)` (Fourier analysis), the vector `x ∈ ℂ_m` of a point `x` is
`cliffordVecCL m x`.  `ψ_n` is `cliffordHermiteWavelet m n` (in `ℂ_m`, `cliffordHermiteWaveletC m n`),
`H_n` is `cliffordHermiteRadial m 0 n`, `Ψ_n` is `cliffordMorletWavelet m n ξ₀`,
`Ψ_n^{√(2t),b,c}(θ, x)` is `combinedWavelet`; `ψ^{a,b,s}` is `cliffordSpinWaveletFamily`, the
representation `H(s)` is `cliffordSpinRotate s`, `ξ₁ = s ξ₀ s̄` is `spinSandwich s ξ₀`;
`f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` is `cliffordHat`.  In `ℝ³` the signals are `rodSignal`
(`δ(y)δ(z)`), `thinPlateSignal` (`δ(z)`), `halfRodSignal` and `segmentSignal`, the transform
`F(a, b, s) = ∫ (ψ^{a,b,s}(x))† f(x) dx` of a signal is `cliffordSpinWaveletMeasureTransform`, the
displayed integral `∫ ψ^{a,b,s}(x) f(x) dx` is `cliffordSpinWaveletMeasurePairing`; `e^{iku} u e^{−u²/2}`
is `morletProfile k u`.  The paper's `b_1, b_2, b_3` are Lean's `b 0, b 1, b 2`.

Where the formal statement departs from the paper:

* §1 as in [BS01]: the one-dimensional CWT is the case `m = 1` of the Clifford transform, its
  frequency form read with the unitary transform `ĝ_u = (2π)^{−1/2} ĝ`; the vanishing moments for
  `q(x)c`, `q` a real polynomial of degree `≤ N`;
* the benchmark signals are measures: `δ(y)δ(z)` is the length on the `x`-axis, `δ(z)` the area on the
  `(x, y)`-plane, the rods the length on `(0, ∞)e₁` and on `[−1, 1]e₁`, and the transform of a signal
  `μ` is `∫ (ψ^{a,b,s}(x))† dμ(x)`, which for `μ = f dx` is `⟨ψ^{a,b,s}, f⟩`
  (`cliffordSpinWaveletMeasureTransform_withDensity`);
* §3's values are those of the transform `⟨ψ₁^{a,b,s}, f⟩`; §4's values are those of the displayed
  integral `G_1 = ∫ Ψ₁^{a,b,s} f`, without the conjugation, which the paper computes (the transform is
  its conjugate `G_1†`, `cliffordSpinWaveletMeasureTransform_eq_dagger`); that the displays of pp. 7
  and 10 are not the transform is in the Errata;
* "decays to zero for `(b_2, b_3) → ∞`" is read along `comap (b_2² + b_3²) atTop` with every power of
  `b_2² + b_3²` (uniformly in `b_1`), "for `b_3 → ∞`" along `comap |b_3| atTop`, "for `b_1 → ±∞`,
  independently of `b_2` and `b_3`" along `comap b_1 atTop/atBot`; "perpendicular to the `x`-axis"
  for `b_1 → +∞` as: the transform of the semi-infinite rod minus that of the infinite rod, which has
  no `e₁`-component, tends to `0`;
* "a peak at the origin, the more pronounced the smaller `a`" as: on the `x`-axis `|F_1^{(3)}|` is
  largest at `b_1 = 0`, with height `a^{−1/2}`, decreasing in `a`; "two peaks at `b_1 = −1` and
  `b_1 = 1`" as: the profile `e^{−(1+b_1)²/(2a²)} − e^{−(1−b_1)²/(2a²)}` has its maximum at
  `−(1 + s*)` and its minimum at `1 + s*`, `s* > 0`, which tend to `∓1` as `a → 0`
  (`ClassicalAnalysis/HermiteTransform/HermiteTransformBenchmark.lean`): the extrema are near, not
  at, `∓1`;
* "in the plane `Ψ₁` coincides with the Morlet wavelet, up to the anisotropy matrix" is stated as
  `Ψ₁(x) = e^{i⟨ξ₀, x⟩} e^{−|x|²/2} x`, the Morlet wavelet with `A = 1` times the vector `x`;
* "a correction term should be added in order to have `Ψ̂_n(ξ) = 0`" is read at `ξ = 0`: `Ψ̂_n(0) ≠ 0`
  for `ξ₀ ≠ 0`, so that `Ψ_n` is not admissible (`∫ |Ψ̂_n(u)|²/|u|ᵐ du = ∞`);
* `ξ₁ = s̄⁻¹ ξ₀ s⁻¹ = s ξ₀ s̄` is stated through `s̄⁻¹ = s`, `s⁻¹ = s̄` in the group `Spin(m)`,
  `ξ₁ = s ξ₀ s̄` as vectors and `⟨ξ₀, s̄ y s⟩ = ⟨ξ₁, y⟩`; §4's cases `ξ₁ = λe₁`, `ξ₁ = μe₂ + νe₃` and
  `ξ₁ = λe₁ + μe₂ + νe₃` as hypotheses on `ξ₁`, the measured values depending only on `λ`;
* typographical slips read as intended: `G_1^{(3)}(a, b, s)` and `G_1^{(4)}(a, b, s)` for
  `G_1^{(3)}(a, b_1e_1, s)` and `G_1^{(4)}(a, b_1e_1, s)` (p. 11), `ξ_1 = s̄⁻¹ξ_0s⁻¹` with the inverses in
  `Spin(m)` (p. 10).

Not stated: the remarks on wavelet analysis and its applications (pp. 1–3), the definitions of the
two-dimensional CWT and the Morlet wavelet (p. 3), of the even subalgebra, the Clifford group and
monogenicity (p. 4); "the effective support of `|Ψ̂_n|` is a ball centred at `nξ₀`, contained in a
convex cone, the smaller the higher `n`" (p. 9) and "this correction term is numerically negligible"
(p. 7), qualitative; Figures 1–4 (pp. 14–15) and their descriptions ("a smooth approximation of the
step function", "of the block function", p. 11), plots of the computed transforms with no further
claim; the conclusion (p. 12).

The section *Errata* states the printed forms that the library refutes, each proved by one
declaration (`decisions.md` D25).

This file is [BS02b]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped RealInnerProductSpace
open ClassicalAnalysis

namespace CliffordAnalysis.BS02b

/-! ## §1: the continuous wavelet transform (pp. 1–3) -/

section Line

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "V₁" => CliffordCoordVec 1

/-- **[BS02b, §1]**, p. 2: `F(a, b) = √a ∫ ĝ(aξ)‾ f̂(ξ) e^{ibξ} dξ`, the unitary Fourier transform
`ĝ_u = (2π)^{−1/2} ĝ`, `a > 0`. -/
theorem section_1_frequency (g f : SchwartzMap E₁ V₁) {a : ℝ} (ha : 0 < a) (b : E₁) :
    cliffordWaveletTransform g f a b = (a ^ (((1 : ℕ) : ℝ) / 2)) • ∫ u, Complex.exp (Complex.I * ⟪b, u⟫) •
      cliffordCoordMul (cliffordDagger 1 (((2 * π) ^ (-((1 : ℕ) : ℝ) / 2)) • cliffordHat g (a • u)))
        (((2 * π) ^ (-((1 : ℕ) : ℝ) / 2)) • cliffordHat f u) :=
  cliffordWaveletTransform_eq_unitaryHat g f ha b

/-- **[BS02b, §1]**, p. 2: an admissible `g ∈ L¹` has mean value zero. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BS02b, §1]**, p. 2: an admissible real `g ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BS02b, §1]**, p. 2: `g ∈ L¹` decays to zero at infinity, `∫_{|x|>R} |g| → 0`. -/
theorem section_1_decay {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) :=
  tendsto_integral_norm_abs_gt hg

/-- **[BS02b, §1]**, p. 2: with vanishing moments up to degree `N` the CWT filters out polynomial
behaviour of the signal up to degree `N`. -/
theorem section_1_moments {g : SchwartzMap E₁ V₁} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : E₁ → ℝ} (hq : q ∈ polyBelow 1 (N + 1)) (c : V₁)
    {a : ℝ} (ha : 0 < a) (b : E₁) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow_eq_zero hg hq c ha b

end Line

/-- **[BS02b, §1]**, p. 3: the Marr wavelet or Mexican hat `ψ₁^{Marr} = −Δ e^{−|x|²/2} =
(m − |x|²) e^{−|x|²/2}`. -/
theorem section_1_marr {m : ℕ} (x : EuclideanPoint m) :
    cliffordHermiteWavelet m 2 x =
        -smoothLaplacian (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x ∧
      cliffordHermiteWavelet m 2 x = (((m : ℝ) - euclideanNormSq x) * Real.exp (-euclideanNormSq x / 2)) • 1 :=
  cliffordHermiteWavelet_two x

/-! ## §2.1: Clifford analysis (pp. 3–5) -/

/-- **[BS02b, §2.1]**, p. 3: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_1_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BS02b, §2.1]**, p. 3: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_1_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BS02b, §2.1]**, p. 4: in `ℂ_m` the conjugation is conjugate linear, `ī = −i`. -/
theorem section_2_1_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BS02b, §2.1]**, p. 4: the inversion is the anti-involution with `eⱼ† = eⱼ`. -/
theorem section_2_1_inversion {m : ℕ} (j : Fin m) :
    CliffordAlgebra.reverse (euclideanCliffordGenerator j) = euclideanCliffordGenerator j :=
  CliffordAlgebra.reverse_ι _

/-- **[BS02b, §2.1]**, p. 4: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_2_1_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BS02b, §2.1]**, p. 4: the Dirac operator splits the Laplacian, `Δ = −∂²`. -/
theorem section_2_1_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BS02b, §2.1]**, p. 4: every `s ∈ Spin(m)` is a product `ω₁ ⋯ ω₂ₗ` of an even number of unit
vectors. -/
theorem section_2_1_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) = (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_spinGroup hm s

/-- **[BS02b, §2.1]**, p. 4: conversely every product `ω₁ ⋯ ω₂ₗ` of unit vectors lies in `Spin(m)`. -/
theorem section_2_1_spin_prod {m : ℕ} {w : List (Fin m → ℝ)} (he : Even w.length)
    (hw : ∀ u ∈ w, ∑ k, u k ^ 2 = 1) :
    (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod ∈ spinGroup (euclideanQuadraticForm m) :=
  list_prod_map_ι_mem_spinGroup he hw

/-- **[BS02b, §2.1]**, p. 5: `Spin(m)` covers `SO(m)`. -/
theorem section_2_1_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BS02b, §2.1]**, p. 5: the covering is two-fold. -/
theorem section_2_1_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔
      (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

section Family

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)
local notation "Vₘ" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS02b, §2.1]**, p. 5: `H(s)[f](x) = s f(s̄ x s) s̄` is a representation of `Spin(m)`,
`H(st) = H(s) H(t)`. -/
theorem section_2_1_representation (s t : Spin) (f : Eₘ → Vₘ) :
    cliffordSpinRotate (s * t) f = cliffordSpinRotate s (cliffordSpinRotate t f) :=
  cliffordSpinRotate_mul s t f

/-- **[BS02b, §2.1]**, p. 5: `ψ^{a,b,s}(x) = a^{−m/2} s ψ(s̄ (x − b) s / a) s̄`. -/
theorem section_2_1_family (ψ : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) (x : Eₘ) :
    cliffordSpinWaveletFamily ψ a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (ψ (a⁻¹ • (spinSandwich s).symm (x - b))) :=
  cliffordSpinWaveletFamily_apply ψ a b s x

end Family

/-! ## §2.2: the Clifford–Hermite wavelets (pp. 5–6) -/

/-- **[BS02b, §2.2]**, p. 5: `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`. -/
theorem section_2_2_hermite {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x = ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
      (smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues n x

/-- **[BS02b, §2.2]**, p. 5: `ψ_n = e^{−|x|²/2} H_n = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`. -/
theorem section_2_2_wavelet {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x = ((-1 : ℝ) ^ n) • smoothDirac^[n]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x :=
  cliffordHermiteWavelet_eq_iterate_smoothDirac n x

/-- **[BS02b, §2.2]**, p. 5: `ψ_n ∈ L¹ ∩ L²`. -/
theorem section_2_2_integrable {m : ℕ} (n : ℕ) :
    Integrable (cliffordHermiteWaveletC m n) ∧ MemLp (cliffordHermiteWaveletC m n) 2 :=
  ⟨integrable_cliffordHermiteWaveletC n, memLp_two_cliffordHermiteWaveletC n⟩

/-- **[BS02b, §2.2]**, p. 5: the wavelets are `SO(m)`-invariant, `ψ_n(s x s̄) = s ψ_n(x) s̄`. -/
theorem section_2_2_invariant {m : ℕ} (n : ℕ) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteWavelet m n (WithLp.ofLp (spinSandwich s x)) =
      (s : EuclideanCliffordAlgebra m) * cliffordHermiteWavelet m n (WithLp.ofLp x) *
        star (s : EuclideanCliffordAlgebra m) :=
  cliffordHermiteWavelet_spinSandwich n s x

/-- **[BS02b, §2.2]**, p. 5: the wavelets are alternately real and vector valued. -/
theorem section_2_2_parity {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x =
      if Even n then (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) • 1
      else (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteWavelet_radialType n x

/-- **[BS02b, §2.2]**, p. 5: `ψ̂_n(ξ) = (2π)^{m/2} (−i)ⁿ ξⁿ e^{−|ξ|²/2}`. -/
theorem section_2_2_fourier {m : ℕ} (hm : 0 < m) (n : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (cliffordHermiteWaveletC m n) u =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ n) :=
  cliffordHat_cliffordHermiteWaveletC hm n u

/-- **[BS02b, §2.2]**, p. 5: `C_n = A_m^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ = (2π)ᵐ (n − 1)!/2`, `n ≥ 1`. -/
theorem section_2_2_admissibility {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility m n = (2 * π) ^ m * (n - 1).factorial / 2 :=
  cliffordHermiteAdmissibility_eq hm hn

/-- **[BS02b, §2.2]**, p. 6: `ψ_{2N} = (−Δ)ᴺ e^{−|x|²/2} = ψ_N^{Marr}`. -/
theorem section_2_2_marr {m : ℕ} (N : ℕ) :
    cliffordHermiteWavelet m (2 * N) = (fun f => -smoothLaplacian f)^[N]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) :=
  cliffordHermiteWavelet_two_mul N

/-- **[BS02b, §2.2]**, p. 6: `ψ_{2N+1} = −∂ ψ_N^{Marr}`. -/
theorem section_2_2_marr_odd {m : ℕ} (N : ℕ) :
    cliffordHermiteWavelet m (2 * N + 1) = -smoothDirac (cliffordHermiteWavelet m (2 * N)) :=
  cliffordHermiteWavelet_two_mul_add_one N

/-- **[BS02b, §2.2]**, p. 6: the vanishing moments `∫ xʲ ψ_n(x) dx = 0`, `j = 0, …, n − 1`. -/
theorem section_2_2_moments {m n j : ℕ} (hj : j < n) :
    cliffordIntegral (fun x : EuclideanPoint m => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j *
      cliffordHermiteWavelet m n x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordHermiteWavelet hj

/-! ## §2.3: the Clifford–Morlet wavelets (pp. 6–7) -/

/-- **[BS02b, §2.3]**, p. 6: the wavelet equation `(∂_t − Δ_b − (m + 2n)/(4t)) ψ_n^{√(2t), b}(x) = 0`
of [BS00]. -/
theorem section_2_3_wavelet_equation {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m (cliffordHermiteWaveletFamily n √(2 * s) b x))
      (euclideanCliffordCoordinateEquiv m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b +
        (((m : ℝ) + 2 * n) / (4 * t)) • cliffordHermiteWaveletFamily n √(2 * t) b x)) t :=
  hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht b x

/-- **[BS02b, §2.3]**, p. 6: `Ψ_n(θ, x) = e^{inθ} ψ_n(x) = (−1)ⁿ e^{inθ} ∂ⁿ e^{−|x|²/2} =
e^{inθ} e^{−|x|²/2} H_n(x)`. -/
theorem section_2_3_phase_wavelet {m : ℕ} (n : ℕ) (θ : ℝ) (x : EuclideanPoint m) :
    Complex.exp (n * θ * Complex.I) • cliffordC m (cliffordHermiteWavelet m n x) =
        Complex.exp (n * θ * Complex.I) • cliffordC m (((-1 : ℝ) ^ n) • smoothDirac^[n]
          (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x) ∧
      Complex.exp (n * θ * Complex.I) • cliffordC m (cliffordHermiteWavelet m n x) =
        Complex.exp (n * θ * Complex.I) •
          cliffordC m (Real.exp (-euclideanNormSq x / 2) • cliffordHermiteRadial m 0 n x) :=
  ⟨congrArg (fun v => Complex.exp (n * θ * Complex.I) • cliffordC m v)
    (cliffordHermiteWavelet_eq_iterate_smoothDirac n x), rfl⟩

/-- **[BS02b, §2.3]**, p. 7: the wavelets `Ψ_n^{√(2t), b, c}(θ, x) = e^{in(θ−c)} ψ_n^{√(2t), b}(x)` all solve
`(∂_t − Δ_b − (i/(2t)) ∂_c − m/(4t)) Ψ_n^{√(2t), b, c} = 0`, `∂_c Ψ_n^{√(2t), b, c} = −in Ψ_n^{√(2t), b, c}`. -/
theorem section_2_3_combined_equation {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) (c θ : ℝ)
    (x : EuclideanPoint m) :
    HasDerivAt (fun s => combinedWavelet n s b c θ x)
      (Complex.exp (n * (θ - c) * Complex.I) •
          cliffordC m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b) +
        (Complex.I / (2 * t)) • ((-(n * Complex.I)) • combinedWavelet n t b c θ x) +
        ((m : ℂ) / (4 * t)) • combinedWavelet n t b c θ x) t :=
  hasDerivAt_combinedWavelet n ht b c θ x

section Morlet

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)

/-- **[BS02b, §2.3]**, p. 7: the Clifford–Morlet wavelets `Ψ_n(x) = e^{in⟨ξ₀, x⟩} ψ_n(x) =
(−1)ⁿ e^{in⟨ξ₀, x⟩} ∂ⁿ e^{−|x|²/2} = e^{in⟨ξ₀, x⟩} e^{−|x|²/2} H_n(x)`. -/
theorem section_2_3_morlet (n : ℕ) (ξ₀ x : Eₘ) :
    cliffordMorletWavelet m n ξ₀ x = Complex.exp (n * ⟪ξ₀, x⟫ * Complex.I) •
        cliffordC m (((-1 : ℝ) ^ n) • smoothDirac^[n]
          (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) (WithLp.ofLp x)) ∧
      cliffordMorletWavelet m n ξ₀ x = Complex.exp (n * ⟪ξ₀, x⟫ * Complex.I) •
        cliffordC m (Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) •
          cliffordHermiteRadial m 0 n (WithLp.ofLp x)) :=
  cliffordMorletWavelet_eq n ξ₀ x

/-- **[BS02b, §2.3]**, p. 7: in the plane `Ψ₁(x) = e^{i⟨ξ₀, x⟩} e^{−|x|²/2} x`, the Morlet wavelet with
`A = 1` times the vector `x`. -/
theorem section_2_3_morlet_plane (ξ₀ x : EuclideanSpace ℝ (Fin 2)) :
    cliffordMorletWavelet 2 1 ξ₀ x =
      (Complex.exp (⟪ξ₀, x⟫ * Complex.I) * (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) • cliffordVecCL 2 x :=
  cliffordMorletWavelet_one ξ₀ x

/-- **[BS02b, §2.3]**, p. 7: `Ψ̂_n(ξ) = (2π)^{m/2} (−i)ⁿ (ξ − nξ₀)ⁿ e^{−|ξ−nξ₀|²/2}`. -/
theorem section_2_3_morlet_fourier (hm : 0 < m) (n : ℕ) (ξ₀ u : Eₘ) :
    cliffordHat (cliffordMorletWavelet m n ξ₀) u =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-‖u - (n : ℝ) • ξ₀‖ ^ 2 / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp (u - (n : ℝ) • ξ₀)) ^ n) :=
  cliffordHat_cliffordMorletWavelet hm n ξ₀ u

/-- **[BS02b, §2.3]**, p. 7: a correction term is needed for `Ψ̂_n(0) = 0`: `Ψ̂_n(0) ≠ 0` for `ξ₀ ≠ 0`. -/
theorem section_2_3_correction (hm : 0 < m) (n : ℕ) {ξ₀ : Eₘ} (hξ : ξ₀ ≠ 0) :
    cliffordHat (cliffordMorletWavelet m n ξ₀) 0 ≠ 0 :=
  cliffordHat_cliffordMorletWavelet_zero_ne_zero hm n hξ

/-- **[BS02b, §2.3]**, p. 7: without it `Ψ_n` is not admissible, `∫ |Ψ̂_n(u)|²/|u|ᵐ du = ∞`. -/
theorem section_2_3_not_admissible (hm : 0 < m) (n : ℕ) {ξ₀ : Eₘ} (hξ : ξ₀ ≠ 0) :
    ¬ Integrable fun u : Eₘ => ‖cliffordHat (cliffordMorletWavelet m n ξ₀) u‖ ^ 2 / ‖u‖ ^ m :=
  not_integrable_cliffordMorletWavelet hm n hξ

end Morlet

/-! ## §3: benchmarking the Clifford–Hermite wavelet `ψ₁` (pp. 7–9) -/

section Hermite

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝐞₁" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₂" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₃" => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "Spin₃" => spinGroup (euclideanQuadraticForm 3)
local notation "ψ₁" => (cliffordHermiteWaveletC 3 1 : ℝ³ → CliffordCoordVec 3)

/-- **[BS02b, §3]**, p. 7: the vector valued wavelet `ψ₁(x) = e^{−|x|²/2} x`. -/
theorem section_3_psi_1 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteWaveletC m 1 x = Real.exp (-‖x‖ ^ 2 / 2) • cliffordVecCL m x :=
  cliffordHermiteWaveletC_one x

/-- **[BS02b, §3]**, p. 7: the integrand of `F_1`, `s e^{−|x−b|²/(2a²)} (s̄ (x − b)/a s) s̄ =
e^{−|x−b|²/(2a²)} (x − b)/a`, apparently `Spin(m)`-independent. -/
theorem section_3_family {m : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    cliffordSpinWaveletFamily (cliffordHermiteWaveletC m 1) a b s x =
      (a ^ (-(m : ℝ) / 2)) • (Real.exp (-‖a⁻¹ • (x - b)‖ ^ 2 / 2) • cliffordVecCL m (a⁻¹ • (x - b))) :=
  cliffordSpinWaveletFamily_cliffordHermiteWaveletC_one a b s x

/-- **[BS02b, §3]**, p. 8: the `s`-variable in `F_1` may be dropped. -/
theorem section_3_spin_independent {m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC m 1) μ a b s =
      cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC m 1) μ a b 1 :=
  cliffordSpinWaveletMeasureTransform_hermite_spin 1 μ a b s

/-- **[BS02b, §3]**, p. 8: the infinite rod `δ(y)δ(z)`,
`F_1^{(1)}(a, b) = √(2π)/a^{3/2} e^{−b_2²/(2a²)} e^{−b_3²/(2a²)} (b_2e_2 + b_3e_3)`. -/
theorem section_3_infinite_rod {a : ℝ} (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform ψ₁ rodSignal a b s =
      cliffordVecCL 3 ((√(2 * π) / a ^ ((3 : ℝ) / 2) * rexp (-b 1 ^ 2 / (2 * a ^ 2)) *
        rexp (-b 2 ^ 2 / (2 * a ^ 2))) • (b 1 • 𝐞₂ + b 2 • 𝐞₃)) :=
  hermiteTransform_rodSignal_eq ha b s

/-- **[BS02b, §3]**, p. 8: the infinite rod: the transform is zero along the `x`-axis. -/
theorem section_3_infinite_rod_axis {a : ℝ} (ha : 0 < a) {b : ℝ³} (h₂ : b 1 = 0) (h₃ : b 2 = 0) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform ψ₁ rodSignal a b s = 0 :=
  hermiteTransform_rodSignal_eq_zero ha h₂ h₃ s

/-- **[BS02b, §3]**, p. 8: the infinite rod: the transform is perpendicular to the `x`-axis. -/
theorem section_3_infinite_rod_perp {a : ℝ} (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    ∃ v : ℝ³, v 0 = 0 ∧ cliffordSpinWaveletMeasureTransform ψ₁ rodSignal a b s = cliffordVecCL 3 v :=
  hermiteTransform_rodSignal_perp ha b s

/-- **[BS02b, §3]**, p. 8: the infinite rod: the transform rapidly decays to zero for
`(b_2, b_3) → ∞`, faster than any power, uniformly in `b_1`. -/
theorem section_3_infinite_rod_decay {a : ℝ} (ha : 0 < a) (s : Spin₃) (k : ℕ) :
    Tendsto (fun b : ℝ³ => (b 1 ^ 2 + b 2 ^ 2) ^ k • cliffordSpinWaveletMeasureTransform ψ₁ rodSignal a b s)
      (comap (fun b : ℝ³ => b 1 ^ 2 + b 2 ^ 2) atTop) (𝓝 0) :=
  tendsto_pow_smul_hermiteTransform_rodSignal ha s k

/-- **[BS02b, §3]**, p. 8, corrected (see the Errata): the thin plate `δ(z)`,
`F_1^{(2)}(a, b) = 2π/a^{1/2} e^{−b_3²/(2a²)} b_3 e_3`. -/
theorem section_3_thin_plate {a : ℝ} (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform ψ₁ thinPlateSignal a b s =
      cliffordVecCL 3 ((2 * π / √a * rexp (-b 2 ^ 2 / (2 * a ^ 2)) * b 2) • 𝐞₃) :=
  hermiteTransform_thinPlateSignal_eq ha b s

/-- **[BS02b, §3]**, p. 8: the thin plate: the transform is zero in the `(x, y)`-plane. -/
theorem section_3_thin_plate_plane {a : ℝ} (ha : 0 < a) {b : ℝ³} (h : b 2 = 0) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform ψ₁ thinPlateSignal a b s = 0 :=
  hermiteTransform_thinPlateSignal_eq_zero ha h s

/-- **[BS02b, §3]**, p. 8: the thin plate: the transform vanishes for `b_3 → ∞`. -/
theorem section_3_thin_plate_decay {a : ℝ} (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform ψ₁ thinPlateSignal a b s)
      (comap (fun b : ℝ³ => |b 2|) atTop) (𝓝 0) :=
  tendsto_hermiteTransform_thinPlateSignal ha s

/-- **[BS02b, §3]**, p. 8: `erf(x) = 2/√π ∫_0^x e^{−t²} dt`. -/
theorem section_3_erf (x : ℝ) : erf x = 2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2) :=
  rfl

/-- **[BS02b, §3]**, p. 8: the semi-infinite rod, `F_1^{(3)}(a, b) = e_1(−a^{−1/2} e^{−|b|²/(2a²)}) +
√π/(a^{3/2}√2) (1 + erf(b_1/(a√2))) e^{−b_2²/(2a²)} e^{−b_3²/(2a²)} (b_2e_2 + b_3e_3)`. -/
theorem section_3_semi_infinite_rod {a : ℝ} (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform ψ₁ halfRodSignal a b s =
      cliffordVecCL 3 ((-(√a)⁻¹ * rexp (-‖b‖ ^ 2 / (2 * a ^ 2))) • 𝐞₁ +
        (√π / (a ^ ((3 : ℝ) / 2) * √2) * (1 + erf (b 0 / (a * √2))) * rexp (-b 1 ^ 2 / (2 * a ^ 2)) *
          rexp (-b 2 ^ 2 / (2 * a ^ 2))) • (b 1 • 𝐞₂ + b 2 • 𝐞₃)) :=
  hermiteTransform_halfRodSignal_eq ha b s

/-- **[BS02b, §3]**, p. 8: on the `x`-axis, `F_1^{(3)}(a, b_1e_1) = e_1(−a^{−1/2} e^{−b_1²/(2a²)})`. -/
theorem section_3_semi_infinite_rod_axis {a : ℝ} (ha : 0 < a) (t : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform ψ₁ halfRodSignal a (t • 𝐞₁) s =
      cliffordVecCL 3 ((-(√a)⁻¹ * rexp (-t ^ 2 / (2 * a ^ 2))) • 𝐞₁) :=
  hermiteTransform_halfRodSignal_axis ha t s

/-- **[BS02b, §3]**, p. 9: a peak at the origin: `|F_1^{(3)}(a, b_1e_1)|` is largest at `b_1 = 0`, with
height `a^{−1/2}`. -/
theorem section_3_semi_infinite_rod_peak {a : ℝ} (ha : 0 < a) (s : Spin₃) :
    IsMaxOn (fun t : ℝ => ‖cliffordSpinWaveletMeasureTransform ψ₁ halfRodSignal a (t • 𝐞₁) s‖) univ 0 ∧
      ‖cliffordSpinWaveletMeasureTransform ψ₁ halfRodSignal a ((0 : ℝ) • 𝐞₁) s‖ = (√a)⁻¹ :=
  hermiteTransform_halfRodSignal_peak ha s

/-- **[BS02b, §3]**, p. 9: the peak is the more pronounced the smaller `a`: `a^{−1/2}` decreases. -/
theorem section_3_semi_infinite_rod_peak_height : StrictAntiOn (fun a : ℝ => (√a)⁻¹) (Ioi 0) :=
  strictAntiOn_inv_sqrt

/-- **[BS02b, §3]**, p. 9: for `b_1 → −∞`, independently of `b_2` and `b_3`, the transform vanishes. -/
theorem section_3_semi_infinite_rod_atBot {a : ℝ} (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform ψ₁ halfRodSignal a b s)
      (comap (fun b : ℝ³ => b 0) atBot) (𝓝 0) :=
  tendsto_hermiteTransform_halfRodSignal_atBot ha s

/-- **[BS02b, §3]**, p. 9: for `b_1 → +∞` the transform becomes perpendicular to the `x`-axis: it
approaches that of the infinite rod, uniformly in `(b_2, b_3)`. -/
theorem section_3_semi_infinite_rod_atTop {a : ℝ} (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform ψ₁ halfRodSignal a b s -
        cliffordSpinWaveletMeasureTransform ψ₁ rodSignal a b s)
      (comap (fun b : ℝ³ => b 0) atTop) (𝓝 0) :=
  tendsto_hermiteTransform_halfRodSignal_sub_atTop ha s

/-- **[BS02b, §3]**, p. 9: the rod on `[−1, 1]`, `F_1^{(4)}(a, b) = −e_1 a^{−1/2} e^{−(b_2²+b_3²)/(2a²)}
(e^{−(1+b_1)²/(2a²)} − e^{−(1−b_1)²/(2a²)}) + (b_2e_2 + b_3e_3) √π/(a^{3/2}√2)
(erf((1+b_1)/(a√2)) − erf((−1+b_1)/(a√2))) e^{−b_2²/(2a²)} e^{−b_3²/(2a²)}`. -/
theorem section_3_finite_rod {a : ℝ} (ha : 0 < a) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform ψ₁ segmentSignal a b s =
      cliffordVecCL 3 (-(((√a)⁻¹ * rexp (-(b 1 ^ 2 + b 2 ^ 2) / (2 * a ^ 2)) *
          (rexp (-(1 + b 0) ^ 2 / (2 * a ^ 2)) - rexp (-(1 - b 0) ^ 2 / (2 * a ^ 2)))) • 𝐞₁) +
        (√π / (a ^ ((3 : ℝ) / 2) * √2) * (erf ((1 + b 0) / (a * √2)) - erf ((-1 + b 0) / (a * √2))) *
          rexp (-b 1 ^ 2 / (2 * a ^ 2)) * rexp (-b 2 ^ 2 / (2 * a ^ 2))) • (b 1 • 𝐞₂ + b 2 • 𝐞₃)) :=
  hermiteTransform_segmentSignal_eq ha b s

/-- **[BS02b, §3]**, p. 9: the transform of the rod on `[−1, 1]` vanishes for `b_1 → +∞`,
independently of `b_2` and `b_3`. -/
theorem section_3_finite_rod_atTop {a : ℝ} (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform ψ₁ segmentSignal a b s)
      (comap (fun b : ℝ³ => b 0) atTop) (𝓝 0) :=
  tendsto_hermiteTransform_segmentSignal_atTop ha s

/-- **[BS02b, §3]**, p. 9: … and for `b_1 → −∞`. -/
theorem section_3_finite_rod_atBot {a : ℝ} (ha : 0 < a) (s : Spin₃) :
    Tendsto (fun b : ℝ³ => cliffordSpinWaveletMeasureTransform ψ₁ segmentSignal a b s)
      (comap (fun b : ℝ³ => b 0) atBot) (𝓝 0) :=
  tendsto_hermiteTransform_segmentSignal_atBot ha s

/-- **[BS02b, §3]**, p. 9: on the `x`-axis,
`F_1^{(4)}(a, b_1e_1) = −e_1 a^{−1/2} (e^{−(1+b_1)²/(2a²)} − e^{−(1−b_1)²/(2a²)})`, with the profile
`f(b_1) = e^{−(1+b_1)²/(2a²)} − e^{−(1−b_1)²/(2a²)}` of [BDeSS03] at `σ = √2 a`. -/
theorem section_3_finite_rod_axis {a : ℝ} (ha : 0 < a) (t : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform ψ₁ segmentSignal a (t • 𝐞₁) s =
        cliffordVecCL 3 (-(((√a)⁻¹ * (rexp (-(1 + t) ^ 2 / (2 * a ^ 2)) - rexp (-(1 - t) ^ 2 / (2 * a ^ 2)))) •
          𝐞₁)) ∧
      cliffordSpinWaveletMeasureTransform ψ₁ segmentSignal a (t • 𝐞₁) s =
        cliffordVecCL 3 ((-(√a)⁻¹ * finiteRodProfile (√2 * a) t) • 𝐞₁) :=
  hermiteTransform_segmentSignal_axis ha t s

/-- **[BS02b, §3]**, p. 9: the two peaks: the profile `f` has its maximum at `−(1 + s*)` and its minimum
at `1 + s*`, `s* > 0` the root of `s e^{−s²/σ²} = (2 + s) e^{−(2+s)²/σ²}`, `σ = √2 a`. -/
theorem section_3_finite_rod_peaks {a : ℝ} (ha : 0 < a) {s : ℝ} (hs0 : 0 < s)
    (hs : s * rexp (-s ^ 2 / (√2 * a) ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / (√2 * a) ^ 2)) :
    IsMaxOn (finiteRodProfile (√2 * a)) univ (-(1 + s)) ∧ IsMinOn (finiteRodProfile (√2 * a)) univ (1 + s) :=
  isMaxOn_isMinOn_finiteRodProfile (by positivity) hs0 hs

/-- **[BS02b, §3]**, p. 9: the peaks approach `∓1` as the scale decreases: the maximum point of `f`
tends to `−1` as `σ = √2 a → 0⁺`. -/
theorem section_3_finite_rod_peaks_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsMaxOn (finiteRodProfile σ) univ q → |q + 1| < ε :=
  eventually_abs_add_one_lt_of_isMaxOn_finiteRodProfile hε

end Hermite

/-! ## §4: benchmarking the Clifford–Morlet wavelet `Ψ₁` (pp. 9–11) -/

section MorletBenchmark

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝐞₁" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₂" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₃" => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "Spin₃" => spinGroup (euclideanQuadraticForm 3)

/-- **[BS02b, §4]**, p. 9: `|Ψ̂_n(ξ)| = (2π)^{m/2} |ξ − nξ₀|ⁿ e^{−|ξ−nξ₀|²/2}`. -/
theorem section_4_norm {m : ℕ} (hm : 0 < m) (n : ℕ) (ξ₀ u : EuclideanSpace ℝ (Fin m)) :
    ‖cliffordHat (cliffordMorletWavelet m n ξ₀) u‖ =
      (2 * π) ^ ((m : ℝ) / 2) * ‖u - (n : ℝ) • ξ₀‖ ^ n * Real.exp (-‖u - (n : ℝ) • ξ₀‖ ^ 2 / 2) :=
  norm_cliffordHat_cliffordMorletWavelet hm n ξ₀ u

/-- **[BS02b, §4]**, p. 10: `Ψ₁(x) = e^{i⟨ξ₀, x⟩} e^{−|x|²/2} x`. -/
theorem section_4_psi_1 (ξ₀ x : ℝ³) :
    cliffordMorletWavelet 3 1 ξ₀ x =
      (Complex.exp (⟪ξ₀, x⟫ * Complex.I) * (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) • cliffordVecCL 3 x :=
  cliffordMorletWavelet_one ξ₀ x

/-- **[BS02b, §4]**, p. 10: the integrand of `G_1`, `s e^{i⟨ξ₀, s̄ (x−b)/a s⟩} e^{−|x−b|²/(2a²)}
(s̄ (x − b)/a s) s̄ = e^{i⟨ξ₁, (x−b)/a⟩} e^{−|x−b|²/(2a²)} (x − b)/a`, `ξ₁ = s ξ₀ s̄`. -/
theorem section_4_family (ξ₀ : ℝ³) (a : ℝ) (b : ℝ³) (s : Spin₃) (x : ℝ³) :
    cliffordSpinWaveletFamily (cliffordMorletWavelet 3 1 ξ₀) a b s x =
      (a ^ (-((3 : ℕ) : ℝ) / 2)) • ((Complex.exp (⟪spinSandwich s ξ₀, a⁻¹ • (x - b)⟫ * Complex.I) *
        (Real.exp (-‖a⁻¹ • (x - b)‖ ^ 2 / 2) : ℂ)) • cliffordVecCL 3 (a⁻¹ • (x - b))) :=
  cliffordSpinWaveletFamily_cliffordMorletWavelet_one ξ₀ a b s x

/-- **[BS02b, §4]**, p. 10: `ξ₁ = s ξ₀ s̄` as a Clifford vector. -/
theorem section_4_xi_1 (s : Spin₃) (ξ₀ : ℝ³) :
    euclideanVec (spinSandwich s ξ₀) = (s : EuclideanCliffordAlgebra 3) * euclideanVec ξ₀ * star (s : EuclideanCliffordAlgebra 3) :=
  euclideanVec_spinSandwich s ξ₀

/-- **[BS02b, §4]**, p. 10: `⟨ξ₀, s̄ y s⟩ = ⟨ξ₁, y⟩`. -/
theorem section_4_xi_1_inner (s : Spin₃) (ξ₀ y : ℝ³) : ⟪ξ₀, spinSandwich (star s) y⟫ = ⟪spinSandwich s ξ₀, y⟫ :=
  inner_spinSandwich_star s ξ₀ y

/-- **[BS02b, §4]**, p. 10: `s⁻¹ = s̄` in `Spin(m)`, so that `s̄⁻¹ = s`. -/
theorem section_4_xi_1_inverse (s : Spin₃) : s⁻¹ = star s :=
  (spinGroup.star_eq_inv s).symm

/-- **[BS02b, §4]**, p. 10: the transform is the conjugate of the displayed integral, `F = G_1†`. -/
theorem section_4_transform (ξ₀ : ℝ³) (μ : Measure ℝ³) (a : ℝ) (b : ℝ³) (s : Spin₃) :
    cliffordSpinWaveletMeasureTransform (cliffordMorletWavelet 3 1 ξ₀) μ a b s =
      cliffordDagger 3 (cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) μ a b s) :=
  cliffordSpinWaveletMeasureTransform_eq_dagger _ μ a b s

/-- **[BS02b, §4.1]**, p. 10: the infinite rod with `ξ₁ = λe₁`, measured along the `x`-axis,
`G_1^{(1)}(a, b_1e_1, s) = a^{−1/2} ĝ(−λ) e₁`, `g(u) = u e^{−u²/2}`, independent of `b_1`. -/
theorem section_4_1_infinite_rod {a : ℝ} (ha : 0 < a) {ξ₀ : ℝ³} {l : ℝ} {s : Spin₃}
    (h : spinSandwich s ξ₀ = l • 𝐞₁) (b₁ : ℝ) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) rodSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ : ℝ) * waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-l)) • cliffordVecCL 3 𝐞₁ :=
  morletPairing_rodSignal_parallel ha h b₁

/-- **[BS02b, §4.1]**, p. 10: `ĝ(−λ) = ∫ e^{iλu} u e^{−u²/2} du = i√(2π) λ e^{−λ²/2}`. -/
theorem section_4_1_hat (l : ℝ) :
    ∫ u, morletProfile l u = waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-l) ∧
      ∫ u, morletProfile l u = Complex.I * √(2 * π) * l * rexp (-(l ^ 2) / 2) :=
  integral_morletProfile l

/-- **[BS02b, §4.1]**, p. 10: the constant is non-vanishing for `λ ≠ 0`. -/
theorem section_4_1_nonvanishing {l : ℝ} (hl : l ≠ 0) :
    waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-l) ≠ 0 :=
  waveletFourier_morlet_ne_zero hl

/-- **[BS02b, §4.1]**, p. 10: with `ξ₁ = μe₂ + νe₃` perpendicular to the `x`-axis,
`G_1^{(1)}(a, b_1e_1, s) = 0`. -/
theorem section_4_1_infinite_rod_perp {a : ℝ} (ha : 0 < a) {ξ₀ : ℝ³} {μ ν : ℝ} {s : Spin₃}
    (h : spinSandwich s ξ₀ = μ • 𝐞₂ + ν • 𝐞₃) (b₁ : ℝ) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) rodSignal a (b₁ • 𝐞₁) s = 0 :=
  morletPairing_rodSignal_perp ha h b₁

/-- **[BS02b, §4.2]**, p. 10: the semi-infinite rod, `ξ₁ = λe₁ + μe₂ + νe₃`, measured along the
`x`-axis: `G_1^{(3)}(a, b_1e_1, s) = e₁ a^{−1/2} ∫_{−b_1/a}^∞ e^{iλu} e^{−u²/2} u du`. -/
theorem section_4_2_semi_infinite_rod {a : ℝ} (ha : 0 < a) (ξ₀ : ℝ³) (b₁ : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ : ℝ) * ∫ u in Ioi (-b₁ / a), morletProfile (spinSandwich s ξ₀ 0) u) • cliffordVecCL 3 𝐞₁ :=
  morletPairing_halfRodSignal ha ξ₀ b₁ s

/-- **[BS02b, §4.2]**, p. 11: the transform tends to zero for `b_1 → −∞`. -/
theorem section_4_2_atBot {a : ℝ} (ha : 0 < a) (ξ₀ : ℝ³) (s : Spin₃) :
    Tendsto (fun b₁ : ℝ => cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
      (b₁ • 𝐞₁) s) atBot (𝓝 0) :=
  tendsto_morletPairing_halfRodSignal_atBot ha ξ₀ s

/-- **[BS02b, §4.2]**, p. 11, corrected (see the Errata): for `b_1 → +∞` it tends to
`e₁ i√(2π/a) λ e^{−λ²/2}`. -/
theorem section_4_2_atTop {a : ℝ} (ha : 0 < a) (ξ₀ : ℝ³) (s : Spin₃) :
    Tendsto (fun b₁ : ℝ => cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
      (b₁ • 𝐞₁) s) atTop
      (𝓝 ((((√a)⁻¹ : ℝ) * (Complex.I * √(2 * π) * spinSandwich s ξ₀ 0 * rexp (-(spinSandwich s ξ₀ 0 ^ 2) / 2))) •
        cliffordVecCL 3 𝐞₁)) :=
  tendsto_morletPairing_halfRodSignal_atTop ha ξ₀ s

/-- **[BS02b, §4.2]**, p. 11: for `λ = 0` the transform reduces to `e₁ a^{−1/2} e^{−b_1²/(2a²)}`. -/
theorem section_4_2_perp {a : ℝ} (ha : 0 < a) {ξ₀ : ℝ³} {s : Spin₃} (h : spinSandwich s ξ₀ 0 = 0) (b₁ : ℝ) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ * rexp (-b₁ ^ 2 / (2 * a ^ 2)) : ℝ) : ℂ) • cliffordVecCL 3 𝐞₁ :=
  morletPairing_halfRodSignal_perp ha h b₁

/-- **[BS02b, §4.2]**, p. 11: … offering the expected sharp peak at `b_1 = 0`. -/
theorem section_4_2_peak {a : ℝ} (ha : 0 < a) {ξ₀ : ℝ³} {s : Spin₃} (h : spinSandwich s ξ₀ 0 = 0) :
    IsMaxOn (fun b₁ : ℝ => ‖cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
      (b₁ • 𝐞₁) s‖) univ 0 :=
  morletPairing_halfRodSignal_perp_peak ha h

/-- **[BS02b, §4.3]**, p. 11, corrected (see the Errata): the rod on `[−1, 1]`, measured along the
`x`-axis, `G_1^{(4)}(a, b_1e_1, s) = e₁ a^{−1/2} ∫_{(−1−b_1)/a}^{(1−b_1)/a} e^{iλu} e^{−u²/2} u du`. -/
theorem section_4_3_finite_rod {a : ℝ} (ha : 0 < a) (ξ₀ : ℝ³) (b₁ : ℝ) (s : Spin₃) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) segmentSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ : ℝ) * ∫ u in (-1 - b₁) / a..(1 - b₁) / a, morletProfile (spinSandwich s ξ₀ 0) u) •
        cliffordVecCL 3 𝐞₁ :=
  morletPairing_segmentSignal ha ξ₀ b₁ s

/-- **[BS02b, §4.3]**, p. 11: for `λ = 0` the transform reduces to
`e₁ a^{−1/2} (e^{−(b_1+1)²/(2a²)} − e^{−(b_1−1)²/(2a²)})`. -/
theorem section_4_3_perp {a : ℝ} (ha : 0 < a) {ξ₀ : ℝ³} {s : Spin₃} (h : spinSandwich s ξ₀ 0 = 0) (b₁ : ℝ) :
    cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) segmentSignal a (b₁ • 𝐞₁) s =
      (((√a)⁻¹ * (rexp (-(b₁ + 1) ^ 2 / (2 * a ^ 2)) - rexp (-(b₁ - 1) ^ 2 / (2 * a ^ 2))) : ℝ) : ℂ) •
        cliffordVecCL 3 𝐞₁ :=
  morletPairing_segmentSignal_perp ha h b₁

end MorletBenchmark

/-! ## Errata -/

section Errata

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝐞₁" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "𝐞₃" => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
local notation "Spin₃" => spinGroup (euclideanQuadraticForm 3)

/-- **[BS02b, §3]**, p. 7, as printed: the transform `F_1 = ⟨ψ₁^{a,b,s}, f⟩` displayed as
`a^{−m/2} ∫ s e^{−|x−b|²/(2a²)} (s̄ (x − b)/a s) s̄ f(x) dx`, without the conjugation of the wavelet, is
false: for the infinite rod the display is `−F_1^{(1)}`, nonzero at `a = 1`, `b = e_2`. -/
theorem section_3_transform_printed :
    ¬ ∀ a : ℝ, 0 < a → ∀ (b : ℝ³) (s : Spin₃),
      cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) rodSignal a b s =
        cliffordSpinWaveletMeasurePairing (cliffordHermiteWaveletC 3 1) rodSignal a b s :=
  not_hermiteTransform_rodSignal_eq_pairing

/-- **[BS02b, §3]**, p. 8, as printed: the thin plate `F_1^{(2)}(a, b) = √(2π)/a^{1/2} e^{−b_3²/(2a²)} b_3 e_3`
is false: the constant is `2π`, the Gaussian integral over the plane. -/
theorem section_3_thin_plate_printed :
    ¬ ∀ a : ℝ, 0 < a → ∀ (b : ℝ³) (s : Spin₃),
      cliffordSpinWaveletMeasureTransform (cliffordHermiteWaveletC 3 1) thinPlateSignal a b s =
        cliffordVecCL 3 ((√(2 * π) / √a * rexp (-b 2 ^ 2 / (2 * a ^ 2)) * b 2) • 𝐞₃) :=
  not_hermiteTransform_thinPlateSignal_printed

/-- **[BS02b, §4]**, p. 10, as printed: the transform `G_1 = ⟨Ψ₁^{a,b,s}, f⟩` displayed without the
conjugation of the wavelet is false: for `ξ₀ = e_2`, `s = 1`, `a = 1` the semi-infinite rod at the
origin. -/
theorem section_4_transform_printed :
    ¬ ∀ (ξ₀ : ℝ³) (a : ℝ), 0 < a → ∀ (b : ℝ³) (s : Spin₃),
      cliffordSpinWaveletMeasureTransform (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a b s =
        cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a b s :=
  not_morletTransform_halfRodSignal_eq_pairing

/-- **[BS02b, §4.1]**, p. 10, as printed: `G_1^{(1)}(a, b_1e_1, s) = a^{−1/2} ĝ(−λ)`, a scalar, is false:
the value is `a^{−1/2} ĝ(−λ) e₁`. -/
theorem section_4_1_infinite_rod_printed :
    ¬ ∀ (ξ₀ : ℝ³) (a : ℝ), 0 < a → ∀ (l b₁ : ℝ) (s : Spin₃), spinSandwich s ξ₀ = l • 𝐞₁ →
      cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) rodSignal a (b₁ • 𝐞₁) s =
        (((√a)⁻¹ : ℝ) * waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-l)) • cliffordC 3 1 :=
  not_morletPairing_rodSignal_printed

/-- **[BS02b, §4.2]**, p. 11, as printed: the limit `e₁ i√(π/(2a)) λ e^{−λ²/2}` for `b_1 → +∞` is false:
the constant is `√(2π/a)`. -/
theorem section_4_2_limit_printed :
    ¬ ∀ (ξ₀ : ℝ³) (a : ℝ), 0 < a → ∀ s : Spin₃,
      Tendsto (fun b₁ : ℝ => cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) halfRodSignal a
        (b₁ • 𝐞₁) s) atTop
        (𝓝 ((Complex.I * √(π / (2 * a)) * spinSandwich s ξ₀ 0 * rexp (-(spinSandwich s ξ₀ 0 ^ 2) / 2)) •
          cliffordVecCL 3 𝐞₁)) :=
  not_tendsto_morletPairing_halfRodSignal_printed

/-- **[BS02b, §4.3]**, p. 11, as printed: the lower limit `−(−1 − b_1)/a` for `(−1 − b_1)/a` is false:
for `ξ₀ = e₁`, `s = 1`, `a = 1`, `b_1 = 0` the printed integral is `∫_1^1 = 0`. -/
theorem section_4_3_finite_rod_printed :
    ¬ ∀ (ξ₀ : ℝ³) (a : ℝ), 0 < a → ∀ (b₁ : ℝ) (s : Spin₃),
      cliffordSpinWaveletMeasurePairing (cliffordMorletWavelet 3 1 ξ₀) segmentSignal a (b₁ • 𝐞₁) s =
        (((√a)⁻¹ : ℝ) * ∫ u in -((-1 - b₁) / a)..(1 - b₁) / a, morletProfile (spinSandwich s ξ₀ 0) u) •
          cliffordVecCL 3 𝐞₁ :=
  not_morletPairing_segmentSignal_printed

end Errata

end CliffordAnalysis.BS02b
