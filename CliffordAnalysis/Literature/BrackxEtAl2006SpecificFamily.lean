/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicWFourier
public import CliffordAnalysis.Harmonic.MonogenicModule

/-!
# [BDKD06b]: A specific family of Clifford distributions

F. Brackx, B. De Knock and H. De Schepper, "A specific family of Clifford distributions," in:
Le Hung Son, W. Tutschke and S. Jain (eds.), *Methods of Complex and Clifford Analysis*
(Proceedings of ICAM, Hanoi, August 2004), SAS International Publications, Delhi, 2006, pp. 215–228
(the data from the reference lists of the later papers that cite it, some of which give the year
2004 and the pages 215–227; Crossref has no record of the volume).  Read in the authors' preprint
(8 pp., numbered 1–8) and its LaTeX source, whose page numbers are the ones cited here.  §1,
pp. 1–2: introduction, with the action of `∂` on `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}`.  §2, pp. 2–3:
Clifford analysis, the inner and outer spherical monogenics, the Fourier transform.  §3, pp. 3–7:
`Fp x₊^μ`, Remark 3.1, the mean `Σ²_p` and `W_{λ,p}`, Remark 3.2, (3.1), Propositions 3.3–3.4
((3.2)), CASES A and B, Proposition 3.5, the normalization `W*_{λ,p}` (p. 6), the families `T*`,
`U*`, `V*` (p. 6), Propositions 3.6–3.7 (p. 7).  §4, pp. 7–8: Lemma 4.1 and its proof, Remark 4.2,
Theorem 4.3 and its proof.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting is that of `Literature/BrackxEtAl2006FourierSpectra.lean`
([BDKD06], the paper's [1]) and `Literature/BrackxEtAl2003ConvolutionOperators.lean` ([BDS03], its
[5]): `P_p = ∑ₖ Pₖeₖ` a vector-valued homogeneous monogenic of degree `p`
(`IsVectorMonogenicHomogeneous p P`), real test functions `φ` on `EuclideanPoint m`, smooth with
compact support, `p_e = 2⌊p/2⌋`, `e = p % 2`, `a_m = (sphereMeasure m).real univ`; [BDS03]'s
`W_{λ,p}` (`sphericalMonogenicW`, real `λ`, the monomial pseudofunctions at the negative
integers), `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}` (`sphericalMonogenicT`, `…U`, `…V`) as Clifford-valued
functionals, `⟨F∂, φ⟩ = −∑ⱼ ⟨F, ∂ⱼφ⟩eⱼ` (`rightDiracFunctional`); for complex `λ` the continuation
`⟨W_{λ,p}, φ⟩` read by a linear functional `ℓ` on `R_{0,m}` is
`weightedFinitePartCont m e (weightW P ℓ) φ (λ + m − 1 + p_e)`, `weightW P ℓ = ℓ(xP_px)`, and the
same for `T_{λ,p}` with `weightT P 𝐠 ℓ = ℓ(P_p)`.  The Fourier side is that of [BDKD06]: mathlib's
`𝓕`, tempered distributions `𝓢'(V, ℂ)`, `φ` as such `testSchwartz`.  A Clifford-valued tempered
distribution `A` is the family `ℓ ↦ ℓ(A)`; `xA`, `Ax`, `∂A`, `A∂` are `cliffordMulLeftX`,
`cliffordMulRightX`, `cliffordDiracLeft`, `cliffordDiracRight` (`ℓ(xA) = ∑ⱼ xⱼℓ(eⱼA)`,
`ℓ(∂A) = ∑ⱼ ∂ⱼℓ(eⱼA)`).  The normalized `ℓ(T*_{λ,p})` is `sphericalTStarDual`
(`T*_{λ,ℓ(P_p)}`), `ℓ(U*_{λ,p})`, `ℓ(V*_{λ,p})` are [BDKD06]'s `sphericalUStarCoord`,
`sphericalVStarCoord`, and `ℓ(W*_{λ,p})` is `sphericalWStarCoord`,
`((λ + m)/2 + p)/π T*_{λ−2,ℓ(H)} + (m − 2)/(m + 2p) T*_{λ,ℓ(P_p)}` with
`H = xP_px − (m − 2)/(m + 2p) r²P_p` harmonic of degree `p + 2` (`harmonicPartW`).

Where the formal statement departs from the paper:

* `W*_{λ,p}` is built for every complex `λ` as an entire family of tempered distributions, through
  `xP_px = H + (m − 2)/(m + 2p) r²P_p`, not as the paper's two-branch definition; that it is the
  paper's is proved (`section_3_normalization`, `_real`, `_exceptional`);
* Clifford-valued distributions are stated through every linear functional `ℓ` (in [BDKD06]'s
  statements recalled here, through the coordinates `bₖ`); `xP_px∂^{2K}δ` acts by
  `(−1)ᴷΔᴷ(ℓ(xP_px)φ)(0)`;
* residues are stated as limits `(λ − λ₀)⟨W_{λ,p}, φ⟩ → ⋯` in the complex `λ`, (3.1) indexed by
  `n + 1`, with `⟨δ⁽ⁿ⁾, f⟩ = (−1)ⁿf⁽ⁿ⁾(0)`; the limits of CASES A and B at the removable points are
  taken in the complex `λ` and their values are [BDS03]'s `W_{λ₀,p}` with the pseudofunction;
* CASE B's chain `xP_px∂^{2K}δ = 2K xP_p∂^{2K−1}δ = 2K[(xP_p∂^{2K−2}δ)∂ − (m − 2)P_p∂^{2K−2}δ]` is
  stated on test functions, the printed `P_p∂^{p_e+2l}` read as `P_p∂^{p_e+2l}δ`; its "does not
  vanish for general `m`" (for `p_e/2 + l ≥ p`) is stated by the case `p = 0`, `P_0 = e_{k₀}`,
  `l = 0`, where the residue at `λ = −m` is `C̃(1) · 2(m − 2)ℓ(e_{k₀})φ(0)`, not zero for `m ≠ 2`
  (`case_B_nonvanishing`; `Δ(xe_{k₀}x) = 2(m − 2)e_{k₀}`), and vanishes for `m = 2`;
* Proposition 3.6 (iii) is read as `lim_{λ→−m−2p} xW_{λ,p} = −V_{−m−2p+1,p}` (printed
  `x W_{−m−2p}`), on test functions, `xW_{λ,p}` acting by `∑ⱼ eⱼ⟨W_{λ,p}, xⱼφ⟩` and
  `V_{−m−2p+1,p}` the value `V*_{−m−2p+1,p}/π` of the continuation of
  `Γ((λ + m + 1)/2 + p)/π^{(λ+m+1)/2+p} V*_{λ,p}` (a removable point of the finite part for
  `p ≥ 1`); Remark 4.2's `U_{−m−2p+1,p}∂` is read in the same way, `U*_{−m−2p+1,p}∂/π`;
* Lemma 4.1 (ii) is also stated in the entire form `(λ + m + 2p − 1)U*_{λ,p}∂ = 2π(…)`, which
  at `λ = −m − 2p + 1` gives the identity of Remark 4.2 and so fills the hiatus `U*_{−m−2p+1,p}∂`
  only as a limit; Theorem 4.3 is also stated as `λF[W*_{λ,p}] = ⋯` for every `λ`, whose value at
  `λ = 0` is again Remark 4.2;
* the proof of Lemma 4.1 is stated in its two facts, [BDS03, Proposition 4.2] and the refined
  [BDS03, Propositions 5.1–5.3] (`U_{λ,p}∂ = (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}` for every real
  `λ ≠ −m − 2p − 2l + 1`, the δ-term vanishing by (3.2)); its computation at
  `λ = −m − 2p − 2l − 1` is not stated separately, the lemma being proved for every `λ`;
* the proof of Theorem 4.3 is stated in its facts `F[U*_{λ,p}] = i^{−p−1}U*_{−λ−m−2p,p}` and
  `2πi F[Ax] = −F[A]∂`;
* §2 is stated in the facts it recalls: `x² = −|x|²`, `xy + yx = −2⟨x, y⟩`, `x̄ = −x`, `−∂² = Δ`,
  monogenic functions are harmonic, the outer spherical monogenics, and the Fourier formulas for
  Clifford-valued distributions; (the inner spherical monogenic `r^pP_p(ω) = P_p(x)` is the
  homogeneity of `P_p`, the hypothesis);
* §1's formulas are recalled from [BDS04], [BDS03] (`section_1`), for real `λ` off the integers of
  the finite part.

Not stated: Remark 3.2 (notation), the introduction's prose, and "similar results hold for the
multiplication and for the action of the Dirac operator from the right" after Proposition 3.7,
which gives no formula.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDKD06b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

open ClassicalAnalysis

namespace CliffordAnalysis.BDKD06b

/-! ### §1: introduction, pp. 1–2 -/

/-- **[BDKD06b, §1], p. 1**, recalled from [BDS04], [BDS03] (corrected, `2p` for the printed
`2p_e`): off the exceptional values, `∂T_{λ,p} = λU_{λ−1,p}`, `T_{λ,p}∂ = λV_{λ−1,p}` and
`∂U_{λ,p} = V_{λ,p}∂ = −(λ + m + 2p − 1)T_{λ−1,p}`. -/
theorem section_1 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {s : ℝ} (hν : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    (leftDiracFunctional (sphericalMonogenicT m p P s) φ =
        s • sphericalMonogenicU m p P (s - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicT m p P s) φ =
        s • sphericalMonogenicV m p P (s - 1) φ) ∧
    (leftDiracFunctional (sphericalMonogenicU m p P s) φ =
        (-(s + m - 1 + 2 * p)) • sphericalMonogenicT m p P (s - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicV m p P s) φ =
        (-(s + m - 1 + 2 * p)) • sphericalMonogenicT m p P (s - 1) φ) :=
  dirac_cliffordSpherical_of_ne hm hP hφ hcs hν

/-! ### §2: Clifford analysis, pp. 2–3 -/

/-- **[BDKD06b, §2], p. 2**: for a vector `x`, `x² = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDKD06b, §2], p. 2**: `xy = −⟨x, y⟩ + x ∧ y`, so `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDKD06b, §2], p. 2**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDKD06b, §2], p. 2**: the Dirac operator factorizes the Laplace operator, `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDKD06b, §2], p. 2**: a monogenic function is harmonic. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDKD06b, §2], p. 3**: the outer spherical monogenics: `Q^{(l)}_p(x) = ωP_p(ω)/r^{m+p−1} =
xP_p(x)/r^{m+2p}` and `Q^{(r)}_p(x) = P_p(x)x/r^{m+2p}` are left, respectively right, monogenic
homogeneous functions of order `−(m + p − 1)` in `ℝ^m ∖ {0}`. -/
theorem section_2_outer {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          ∑ k, P k y • euclideanCliffordGenerator k)) x = 0 ∧
      smoothRightDirac (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) •
        ((∑ k, P k y • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x = 0 ∧
      (euclideanNorm x ^ (-((m : ℝ) + 2 * p)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) =
        euclideanNorm x ^ (-((m : ℝ) + p - 1)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
            ∑ k, P k ((euclideanNorm x)⁻¹ • x) • euclideanCliffordGenerator k) ∧
      euclideanNorm x ^ (-((m : ℝ) + 2 * p)) • ((∑ k, P k x • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
        euclideanNorm x ^ (-((m : ℝ) + p - 1)) •
          ((∑ k, P k ((euclideanNorm x)⁻¹ • x) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x))) :=
  ⟨hP.smoothDirac_outer_left hx,
    hP.smoothRightDirac_outer_right (fun k => by rw [one_smul]; exact CliffordAlgebra.reverse_ι _) hx,
    hP.outer_eq_rpow_sphere hx⟩

/-- **[BDKD06b, §2], p. 3**: `F[∂A] = 2πi yF[A]` for a Clifford-valued tempered distribution. -/
theorem section_2_fourier_dirac {m : ℕ}
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (cliffordDiracLeft A ℓ) =
      (2 * Real.pi * Complex.I) • cliffordMulLeftX (fun ℓ' => 𝓕 (A ℓ')) ℓ :=
  fourier_cliffordDiracLeft A ℓ

/-- **[BDKD06b, §2], p. 3**: `2πi F[xA] = −∂F[A]`. -/
theorem section_2_fourier_mul {m : ℕ}
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (2 * Real.pi * Complex.I) • 𝓕 (cliffordMulLeftX A ℓ) =
      -cliffordDiracLeft (fun ℓ' => 𝓕 (A ℓ')) ℓ :=
  fourier_cliffordMulLeftX A ℓ

/-- **[BDKD06b, §2], p. 3**: `F[A∂] = 2πi F[A]y`. -/
theorem section_2_fourier_dirac_right {m : ℕ}
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (cliffordDiracRight A ℓ) =
      (2 * Real.pi * Complex.I) • cliffordMulRightX (fun ℓ' => 𝓕 (A ℓ')) ℓ :=
  fourier_cliffordDiracRight A ℓ

/-- **[BDKD06b, §2], p. 3**: `2πi F[Ax] = −F[A]∂`. -/
theorem section_2_fourier_mul_right {m : ℕ}
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (2 * Real.pi * Complex.I) • 𝓕 (cliffordMulRightX A ℓ) =
      -cliffordDiracRight (fun ℓ' => 𝓕 (A ℓ')) ℓ :=
  fourier_cliffordMulRightX A ℓ

/-- **[BDKD06b, §2], p. 3**: `F[δ] = 1`. -/
theorem section_2_fourier_delta {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    𝓕 (TemperedDistribution.delta (0 : V)) = volume.toTemperedDistribution :=
  TemperedDistribution.fourier_delta_zero

/-- **[BDKD06b, §2], p. 3**: `F[1] = δ`. -/
theorem section_2_fourier_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    𝓕 (volume.toTemperedDistribution : 𝓢'(V, ℂ)) = TemperedDistribution.delta 0 :=
  fourier_volume_eq_delta

/-! ### §3: the distributions `W*_{λ,p}`, pp. 3–7 -/

/-- **[BDKD06b, §3], p. 3**: the finite part `⟨Fp x₊^μ, φ⟩ = lim_{ε→0⁺}(∫_ε^∞ x^μφ + ⋯)` for
`−n − 1 < μ < −n` (or `n = 0`, `μ > −1`, where `x₊^μ` is a regular distribution). -/
theorem section_3_finite_part {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) :=
  tendsto_finitePart hφ hc h1 h2

/-- **[BDKD06b, §3], p. 3**: `x₊^μ` is holomorphic for `Re μ > −1`, `Fp x₊^μ` holomorphic in
`ℂ ∖ {−1, −2, …}` with simple poles of residue `(−1)^{n−1}/(n − 1)! δ^{(n−1)}` (here at `−n − 1`). -/
theorem section_3_holomorphic {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∀ μ : ℂ, -1 < μ.re → DifferentiableAt ℂ
        (fun μ : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) μ) ∧
      (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
        DifferentiableAt ℂ (finitePartCont fun x => (φ x : ℂ)) μ) ∧
      (∀ μ : ℂ, -1 < μ.re → finitePartCont (fun x => (φ x : ℂ)) μ =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) ∧
      (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
        finitePartCont (fun x => (φ x : ℂ)) μ = finitePart N μ φ) ∧
      ∀ n : ℕ, Tendsto (fun μ : ℂ => (μ + n + 1) * finitePartCont (fun x => (φ x : ℂ)) μ)
        (𝓝[≠] (-(n : ℂ) - 1))
        (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n φ 0 : ℝ) : ℂ)))) :=
  finitePartCont_ofReal hφ hc

/-- **[BDKD06b, §3], p. 3**: `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `μ ≠ 0, −1, …`. -/
theorem section_3_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) < μ) (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    -finitePart (N - 1) μ (deriv φ) = μ * finitePart N (μ - 1) φ :=
  finitePart_deriv hφ hc h1 h2

/-- **[BDKD06b, §3], p. 3**: `x Fp x₊^μ = Fp x₊^{μ+1}`, `μ ≠ −1, −2, …`. -/
theorem section_3_multiplication {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (μ : ℝ) :
    finitePart n μ (fun x => x * φ x) = finitePart (n - 1) (μ + 1) φ :=
  finitePart_mul_id hφ n μ

/-- **[BDKD06b, Remark 3.1], p. 4**: the monomial pseudofunctions `Fp x₊^{−n}`. -/
theorem remark_3_1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {n : ℕ}
    (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * φ x) + ∑ j ∈ Finset.range (n - 1),
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) +
        iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ) * Real.log ε)
      (𝓝[>] 0) (𝓝 (pseudofunction n φ)) :=
  tendsto_pseudofunction hφ hc hn

/-- **[BDKD06b, Remark 3.1], p. 4**: `(d/dx) Fp x₊^{−n} = (−n)Fp x₊^{−n−1} + (−1)ⁿ(1/n!)δ⁽ⁿ⁾`. -/
theorem remark_3_1_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (n : ℕ) :
    -pseudofunction n (deriv φ) = -(n : ℝ) * pseudofunction (n + 1) φ +
      (-1) ^ n / (n.factorial : ℝ) * ((-1) ^ n * iteratedDeriv n φ 0) :=
  pseudofunction_deriv_delta hφ hc n

/-- **[BDKD06b, Remark 3.1], p. 4**: `x Fp x₊^{−n} = Fp x₊^{−n+1}`, here for `n + 1`. -/
theorem remark_3_1_multiplication {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    pseudofunction (n + 1) (fun x => x * φ x) = pseudofunction n φ :=
  pseudofunction_mul_id hφ n

/-- **[BDKD06b, §3], p. 4**: `⟨W_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ²_p[φ]⟩`, read by `ℓ`:
`⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{ℓ(xP_px)}[φ]⟩`, `Σ²_p` the mean of `rᵉωP_p(ω)ωφ(rω)`. -/
theorem section_3_W {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    ℓ (sphericalMonogenicW m p P s φ) =
      weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (weightW P ℓ) φ :=
  hP.dual_sphericalMonogenicW hφ hcs ℓ s

/-- **[BDKD06b, (3.1)], p. 4**: at `λ = −m − p_e − n` the residue of `⟨W_{λ,p}, φ⟩` (coordinate `ℓ`)
is `a_m⟨(−1)ⁿ/n! δ_r⁽ⁿ⁾, Σ²_p[φ]⟩ = (−1)ⁿ/n! (−1)ⁿ(rᵉM_{ℓ(xP_px)})⁽ⁿ⁾(0)`. -/
theorem eq_3_1 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (n : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n)) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n))
      (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ r) 0 : ℝ) : ℂ)))) :=
  hP.tendsto_mul_weightedFinitePartCont_weightW hφ hcs ℓ n

/-- **[BDKD06b, Proposition 3.3], p. 4**, read by `ℓ`, times `a_m`: `Σ²_p[φ]` is even, its odd
derivatives vanish at `0`, and `∂_r^{2l}Σ²_p[φ](0) = (2l)!/((p_e + 2l + 2)! C(K))
(−1)ᴷ⟨xP_px∂^{2K}δ, φ⟩ = (2l)!/((p_e + 2l + 2)! C(K)) Δᴷ(ℓ(xP_px)φ)(0)`, `K = p_e/2 + l + 1`. -/
theorem proposition_3_3 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ (-r) =
      r ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ r) ∧
    (∀ n : ℕ, Odd n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ r) 0 = 0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ r) 0 =
        (2 * l).factorial / ((2 * (p / 2 + l + 1)).factorial * sphericalMeanCoeff m (p / 2 + l + 1)) *
          ((sphereMeasure m).real univ *
            (hessianTrace^[p / 2 + l + 1] (fun x => weightW P ℓ x * φ x)) 0) :=
  hP.sandwichDualMean_taylor hφ hm ℓ

/-- **[BDKD06b, Proposition 3.4], p. 5**: `P_p(∂)r^{2l} = 2ᵖ l!/(l − p)! P_p(x)r^{2(l−p)}` for
`l ≥ p`, `0` for `l < p`, for each coordinate, a solid harmonic `Q` of degree `p`. -/
theorem proposition_3_4_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) (l : ℕ) :
    polyDerivOp V Q p (normSqPowDist V l) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        solidMul V Q (normSqPowDist V (l - p)) else 0 :=
  hQ.polyDerivOp_normSqPowDist l

/-- **[BDKD06b, Proposition 3.4, (3.2)], p. 5**: `P_p(x)∂^{2l}δ = 2ᵖ l!/(l − p)! P_p(∂)∂^{2(l−p)}δ`
for `l ≥ p`, coordinatewise. -/
theorem eq_3_2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) {l : ℕ} (hl : p ≤ l) :
    solidMul V Q (negLapPowDelta V l) =
      ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        polyDerivOp V Q p (negLapPowDelta V (l - p)) :=
  hQ.solidMul_negLapPowDelta hl

/-- **[BDKD06b, (3.2)] for `l < p`**, p. 5: `P_p(x)∂^{2l}δ = 0`, on test functions:
`Δˡ(Qφ)(0) = 0`. -/
theorem eq_3_2_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) {l : ℕ} (hl : l < p) (φ : 𝓢(V, ℂ)) :
    ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (schwartzMul Q φ)) 0 = 0 :=
  hQ.iterate_laplacian_schwartzMul_apply_zero hl φ

/-- **CASE A of [BDKD06b, §3]**, p. 5: at `λ = −m − p_e − 2l − 1` the residue vanishes. -/
theorem case_A {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) (𝓝 0) :=
  hP.residue_W_case_A hφ hcs hm ℓ l

/-- **CASE A of [BDKD06b, §3]**, p. 5: `W_{−m−p_e−2l−1,p} = a_m lim_{μ→−2l−2}⟨Fp r₊^μ, Σ²_p[φ]⟩`,
the limit being the monomial pseudofunction `Fp r₊^{−2l−2}`. -/
theorem case_A_limit {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    Tendsto (fun z : ℂ => weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (((-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - (2 * l + 1 : ℕ) : ℝ)) : ℂ))
      (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - (2 * l + 1 : ℕ)) φ) :
        ℂ)) :=
  hP.tendsto_weightedFinitePartCont_weightW_odd hφ hcs hm ℓ l

/-- **CASE B of [BDKD06b, §3]**, p. 5: at `λ = −m − p_e − 2l` the residue of `⟨W_{λ,p}, φ⟩`,
coordinate `ℓ`, is `a_m/((p_e + 2l + 2)! C(K)) (−1)ᴷ⟨xP_px∂^{2K}δ, φ⟩`, `K = p_e/2 + l + 1`. -/
theorem case_B {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ)))
      (𝓝 ((radialResidueCoeff m (p / 2 + l + 1) *
        hessianTrace^[p / 2 + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ)) :=
  hP.residue_W_case_B hφ hcs hm ℓ l

/-- **CASE B of [BDKD06b, §3]**, p. 5, the first equality: `xP_px∂^{2K}δ = 2K xP_p∂^{2K−1}δ`,
`K = N + 1`, coordinate `ℓ`: `Δᴷ(ℓ(xP_px)φ)(0) = 2K ∑ⱼ ∂ⱼΔ^{K−1}(ℓ(xP_peⱼ)φ)(0)`. -/
theorem case_B_eq_1 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (N : ℕ) :
    hessianTrace^[N + 1] (fun x => weightW P ℓ x * φ x) 0 =
      2 * (N + 1 : ℕ) * ∑ j, coordDeriv j (hessianTrace^[N]
        (fun x => weightU P euclideanCliffordGenerator
          (ℓ ∘ₗ LinearMap.mulRight ℝ (euclideanCliffordGenerator j)) x * φ x)) 0 :=
  hP.hessianTrace_iterate_weightW_eq_sum hφ ℓ N

/-- **CASE B of [BDKD06b, §3]**, p. 5, the second equality: `xP_p∂^{2N+1}δ = (xP_p∂^{2N}δ)∂ −
(m − 2)P_p∂^{2N}δ`, coordinate `ℓ`. -/
theorem case_B_eq_2 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (N : ℕ) :
    ∑ j, coordDeriv j (hessianTrace^[N]
        (fun x => weightU P euclideanCliffordGenerator
          (ℓ ∘ₗ LinearMap.mulRight ℝ (euclideanCliffordGenerator j)) x * φ x)) 0 =
      ∑ j, hessianTrace^[N]
        (fun x => weightU P euclideanCliffordGenerator
          (ℓ ∘ₗ LinearMap.mulRight ℝ (euclideanCliffordGenerator j)) x * coordDeriv j φ x) 0 +
      ((m : ℝ) - 2) * hessianTrace^[N] (fun x => weightT P euclideanCliffordGenerator ℓ x * φ x) 0 :=
  hP.sum_coordDeriv_hessianTrace_iterate_weightU hφ ℓ N

/-- **CASE B of [BDKD06b, §3]**, p. 5: by (3.2) the residue at `λ = −m − p_e − 2l` vanishes for
`l = 0, 1, …, p − p_e/2 − 1`. -/
theorem case_B_removable {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {l : ℕ}
    (hl : p / 2 + l < p) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) (𝓝 0) :=
  hP.residue_W_case_B_eq_zero hφ hcs hm ℓ hl

/-- **CASE B of [BDKD06b, §3]**, p. 5: at these removable points `W_{−m−p_e−2l,p}` is defined by the
limiting process, the monomial pseudofunction `Fp r₊^{−2l−1}`. -/
theorem case_B_limit {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {l : ℕ}
    (hl : p / 2 + l < p) :
    Tendsto (fun z : ℂ => weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (((-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - (2 * l : ℕ) : ℝ)) : ℂ))
      (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - (2 * l : ℕ)) φ) :
        ℂ)) :=
  hP.tendsto_weightedFinitePartCont_weightW_even hφ hcs hm ℓ hl

/-- **CASE B of [BDKD06b, §3]**, p. 5: the residue "does not vanish if `p_e/2 + l ≥ p` for general
`m`": for `p = 0`, `P_0 = e_{k₀}` and `l = 0` the residue of `⟨W_{λ,0}, φ⟩` at `λ = −m`,
coordinate `ℓ`, is `C̃(1) · 2(m − 2)ℓ(e_{k₀})φ(0)`, not zero for `m ≠ 2`, `ℓ(e_{k₀}) ≠ 0`,
`φ(0) ≠ 0`. -/
theorem case_B_nonvanishing {m : ℕ} (hm : 0 < m) (k₀ : Fin m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ))) * weightedFinitePartCont m 0
        (weightW (fun k (_ : EuclideanPoint m) => if k = k₀ then (1 : ℝ) else 0) ℓ) φ
        (z + m - 1)) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((radialResidueCoeff m 1 *
        (2 * ((m : ℝ) - 2) * (ℓ (euclideanCliffordGenerator k₀) * φ 0)) : ℝ) : ℂ)) ∧
    (m ≠ 2 → ℓ (euclideanCliffordGenerator k₀) ≠ 0 → φ 0 ≠ 0 →
      radialResidueCoeff m 1 * (2 * ((m : ℝ) - 2) * (ℓ (euclideanCliffordGenerator k₀) * φ 0)) ≠
        0) :=
  IsVectorMonogenicHomogeneous.residue_W_case_B_const hφ hcs hm k₀ ℓ

/-- **[BDKD06b, Proposition 3.5]**, p. 5: `W_{λ,p}` has simple poles at `λ = −m − 2p − 2l` with
residue `a_m/((2p + 2l + 2)! C(p + l + 1)) xP_pxΔ^{p+l+1}δ`, coordinate `ℓ`. -/
theorem proposition_3_5 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - 2 * p - 2 * l)) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p - 2 * l))
      (𝓝 ((radialResidueCoeff m (p + l + 1) *
        hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ)) :=
  hP.residue_W_pole hφ hcs hm ℓ l

/-- **[BDKD06b, §3]**, p. 6: `Res_{λ=−m−2p−2l} Γ((λ + m + 2p)/2) = 2(−1)ˡ/l!`, real `λ`. -/
theorem section_3_Gamma (m p l : ℕ) :
    Tendsto (fun s : ℝ => (s - (-(m : ℝ) - 2 * p - 2 * l)) * Real.Gamma ((s + m + 2 * p) / 2))
      (𝓝[≠] (-(m : ℝ) - 2 * p - 2 * l)) (𝓝 (2 * ((-1) ^ l / (l.factorial : ℝ)))) :=
  tendsto_sub_mul_Gamma_half m p l

/-- **[BDKD06b, §3, and the abstract]**, p. 6: `λ ↦ W*_{λ,p}` is entire, on every Schwartz
function, coordinate `ℓ`. -/
theorem section_3_entire {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Differentiable ℂ (fun s => sphericalWStarCoord m p P ℓ s φ) :=
  hP.differentiable_sphericalWStarCoord hm ℓ φ

/-- **[BDKD06b, §3]**, p. 6: `W*_{λ,p} = π^{(λ+m)/2+p}W_{λ,p}/Γ((λ+m)/2+p)` for complex `λ` off the
poles of the finite part, coordinate `ℓ`. -/
theorem section_3_normalization {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalWStarCoord m p P ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) :=
  hP.sphericalWStarCoord_testSchwartz hφ hcs hm ℓ hs

/-- **[BDKD06b, §3]**, p. 6: `W*_{λ,p} = π^{(λ+m)/2+p}W_{λ,p}/Γ((λ+m)/2+p)` for every real
`λ ≠ −m − 2p − 2l`, `W_{λ,p}` interpreted through the monomial pseudofunctions at
`λ = −m − p_e − n + 1`, coordinate `ℓ`. -/
theorem section_3_normalization_real {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalWStarCoord m p P ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (ℓ (sphericalMonogenicW m p P s φ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_of_ne hφ hcs hm ℓ hs

/-- **[BDKD06b, §3]**, p. 6: `W*_{−m−2p−2l,p} = (−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+2}(p + l + 1)!
Γ(m/2 + p + l + 1)) xP_px∂^{2p+2l+2}δ`, coordinate `ℓ`. -/
theorem section_3_exceptional {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalWStarCoord m p P ℓ (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 2) * ((p + l + 1).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) :
          ℝ) : ℂ) * (((-1) ^ (p + l + 1) *
            hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_exceptional' hφ hcs hm ℓ l

/-- **[BDKD06b, §3]**, p. 6, recalled from [BDKD06]: `T*_{λ,p} = π^{(λ+m)/2+p}T_{λ,p}/Γ((λ+m)/2+p)`
for every real `λ ≠ −m − 2p − 2l`, coordinate `bₖ`. -/
theorem section_3_T {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_of_ne hb hφ hcs hm k hs

/-- **[BDKD06b, §3]**, p. 6, recalled from [BDKD06]: `T*_{−m−2p−2l,p} = (−1)ᵖ l! π^{m/2−l}/
(2^{2p+2l}(p + l)! Γ(m/2 + p + l)) P_p∂^{2p+2l}δ = (−1)ˡ ⋯ P_pΔ^{p+l}δ`, coordinate `bₖ`. -/
theorem section_3_T_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_exceptional hb hφ hcs hm k l

/-- **[BDKD06b, §3]**, p. 6, recalled from [BDKD06]: `U*_{λ,p} = π^{(λ+m+1)/2+p}U_{λ,p}/
Γ((λ+m+1)/2+p)` for real `λ` off the integers of the finite part, coordinate `ℓ`. -/
theorem section_3_U {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalUStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalU m p P b s φ) : ℂ) :=
  hP.sphericalUStarCoord_testSchwartz_ofReal hφ hcs hb hm ℓ hs

/-- **[BDKD06b, §3]**, p. 6, recalled from [BDKD06]: `U*_{−m−2p−2l−1,p} = (−1)^{p+1} l! π^{m/2−l}/
(2^{2p+2l+1}(p + l)! Γ(m/2 + p + l + 1)) (∂^{2p+2l+1}δ)P_p`, coordinate `ℓ`. -/
theorem section_3_U_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalUStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (euclideanCliffordGenerator i * b k)) : ℝ) : ℂ) :=
  hP.sphericalUStarCoord_testSchwartz_exceptional hφ hcs hb hm ℓ l

/-- **[BDKD06b, §3]**, p. 6, recalled from [BDKD06]: the same for `V*_{λ,p}`. -/
theorem section_3_V {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalVStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalV m p P b s φ) : ℂ) :=
  hP.sphericalVStarCoord_testSchwartz_ofReal hφ hcs hb hm ℓ hs

/-- **[BDKD06b, §3]**, p. 6, recalled from [BDKD06]: `V*_{−m−2p−2l−1,p} = (−1)^{p+1} l! π^{m/2−l}/
(2^{2p+2l+1}(p + l)! Γ(m/2 + p + l + 1)) P_p(∂^{2p+2l+1}δ)`, coordinate `ℓ`. -/
theorem section_3_V_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalVStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (b k * euclideanCliffordGenerator i)) : ℝ) : ℂ) :=
  hP.sphericalVStarCoord_testSchwartz_exceptional hφ hcs hb hm ℓ l

/-- **[BDKD06b, Proposition 3.6 (i)]**, p. 7: `xW*_{λ,p} = −(λ + m + 2p)/(2π) V*_{λ+1,p}` (for every
`λ`, the printed `λ ≠ −m − 2p` included). -/
theorem proposition_3_6_i {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-(s + m + 2 * p) / (2 * Real.pi)) •
        sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (s + 1) :=
  hP.cliffordMulLeftX_sphericalWStar hm s

/-- **[BDKD06b, Proposition 3.6 (ii)]**, p. 7: `xW*_{−m−2p,p} = 0`. -/
theorem proposition_3_6_ii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    cliffordMulLeftX (fun ℓ => sphericalWStarCoord m p P ℓ (-m - 2 * p)) = 0 :=
  hP.cliffordMulLeftX_sphericalWStar_neg hm

/-- **[BDKD06b, Proposition 3.6 (iii)]**, p. 7: `lim_{λ→−m−2p} xW_{λ,p} = −V_{−m−2p+1,p}` on test
functions, coordinate `ℓ`, `V_{−m−2p+1,p} = V*_{−m−2p+1,p}/π`. -/
theorem proposition_3_6_iii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightW P (ℓ ∘ₗ LinearMap.mulLeft ℝ (euclideanCliffordGenerator j))) (fun y => y j * φ y)
          (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (-(sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (-m - 2 * p + 1)
        (testSchwartz hφ hcs)) / Real.pi)) :=
  hP.tendsto_cliffordMulLeftX_sphericalW hφ hcs hm ℓ

/-- **[BDKD06b, Proposition 3.7]**, p. 7: for all `λ ∈ ℂ`,
`∂W*_{λ,p} = −(m − 2)U*_{λ−1,p} − (λ + m + 2p)V*_{λ−1,p}`. -/
theorem proposition_3_7 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordDiracLeft (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-((m : ℂ) - 2)) • sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (s - 1) -
        (s + m + 2 * p) • sphericalVStarCoord m p P euclideanCliffordGenerator ℓ (s - 1) :=
  hP.cliffordDiracLeft_sphericalWStar hm s

/-! ### §4: the Fourier spectra of `W*_{λ,p}`, pp. 7–8 -/

/-- **[BDKD06b, Lemma 4.1 (i)]**, p. 7: for all `(λ, p)`, `U*_{λ,p}x = W*_{λ+1,p}`. -/
theorem lemma_4_1_i {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ s) =
      fun ℓ => sphericalWStarCoord m p P ℓ (s + 1) :=
  hP.cliffordMulRightX_sphericalUStar hm s

/-- **[BDKD06b, Lemma 4.1 (ii)]**, p. 7: for `λ ≠ −m − 2p + 1`,
`U*_{λ,p}∂ = 2π/(λ + m + 2p − 1) ((m − 2)T*_{λ−1,p} + (λ − 1)W*_{λ−1,p})`. -/
theorem lemma_4_1_ii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {s : ℂ} (hs : s ≠ -m - 2 * p + 1) :
    cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ s) =
      fun ℓ => (2 * Real.pi / (s + m + 2 * p - 1) : ℂ) •
        (((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (s - 1) +
          (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) :=
  hP.cliffordDiracRight_sphericalUStar hm hs

/-- **[BDKD06b, Lemma 4.1 (ii)]**, p. 7, in the entire form: for all `λ`,
`(λ + m + 2p − 1)U*_{λ,p}∂ = 2π((m − 2)T*_{λ−1,p} + (λ − 1)W*_{λ−1,p})`. -/
theorem lemma_4_1_ii_entire {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (s + m + 2 * p - 1) •
        cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ s) ℓ =
      (2 * Real.pi : ℂ) • (((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ
        (s - 1) + (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) :=
  hP.cliffordDiracRight_sphericalUStar_mul hm s ℓ

/-- **The proof of [BDKD06b, Lemma 4.1]**, p. 7, by [BDS03, Proposition 4.2], times `a_m`, for
`r > 0`: `r Σ¹_p[∂φ] = −(m − 2)Σ⁰_p[φ] + (r∂_r + m + p_e)Σ²_p[φ]`. -/
theorem lemma_4_1_proof_mean {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) =
      r • ∑ i, ∑ k, ∑ j, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) -
        ((m : ℝ) - 2) • ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) •
          euclideanCliffordGenerator k :=
  mul_sandwichMean_rightDirac hm hP sum_euclideanCliffordGenerator_sandwich hφ hr

/-- **The proof of [BDKD06b, Lemma 4.1]**, p. 7, [BDS03, Propositions 5.1–5.3] refined by (3.2)
(corrected, `+(m − 2)` for the printed `−(m − 2)`): for real `λ ≠ −m − 2p − 2l + 1`,
`U_{λ,p}∂ = (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}`. -/
theorem lemma_4_1_proof {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {s : ℝ} (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l + 1) :
    rightDiracFunctional (sphericalMonogenicU m p P s) φ =
      (s - 1) • sphericalMonogenicW m p P (s - 1) φ +
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (s - 1) φ :=
  hP.rightDirac_sphericalMonogenicU_of_ne hφ hcs hm hs

/-- **[BDKD06b, Remark 4.2]**, p. 8: `(m + 2p)W*_{−m−2p,p} − (m − 2)T*_{−m−2p,p} = 0`. -/
theorem remark_4_2 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ((m : ℂ) + 2 * p) • sphericalWStarCoord m p P ℓ (-m - 2 * p) -
      ((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - 2 * p) = 0 :=
  hP.sphericalWStarCoord_neg hm ℓ

/-- **[BDKD06b, Remark 4.2]**, p. 8: `U_{−m−2p+1,p}∂ = lim_{λ→−m−2p+1} ((λ − 1)W_{λ−1,p} +
(m − 2)T_{λ−1,p})`, on test functions, coordinate `ℓ`, `U_{−m−2p+1,p}∂ = U*_{−m−2p+1,p}∂/π`. -/
theorem remark_4_2_limit {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - 1) * weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) + ((m : ℂ) - 2) *
          weightedFinitePartCont m (p % 2) (weightT P euclideanCliffordGenerator ℓ) φ
            (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p + 1))
      (𝓝 (cliffordDiracRight
        (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (-m - 2 * p + 1)) ℓ
          (testSchwartz hφ hcs) / Real.pi)) :=
  hP.tendsto_sphericalW_add_sphericalT_cliffordDiracRight hφ hcs hm ℓ

/-- **[BDKD06b, Theorem 4.3]**, p. 8: for `λ ≠ 0`, `F[W*_{λ,p}] = i^{−p−2}(1/λ)((m − 2)T*_{−λ−m−2p,p}
− (λ + m + 2p)W*_{−λ−m−2p,p})`, coordinate `ℓ`. -/
theorem theorem_4_3 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : s ≠ 0) :
    𝓕 (sphericalWStarCoord m p P ℓ s) = ((-Complex.I) ^ (p + 2) * s⁻¹) •
      (((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-s - m - 2 * p) -
        (s + m + 2 * p) • sphericalWStarCoord m p P ℓ (-s - m - 2 * p)) :=
  hP.fourier_sphericalWStarCoord hm ℓ hs

/-- **[BDKD06b, Theorem 4.3]**, p. 8, in the entire form: for every `λ`,
`λF[W*_{λ,p}] = i^{−p}((λ + m + 2p)W*_{−λ−m−2p,p} − (m − 2)T*_{−λ−m−2p,p})`. -/
theorem theorem_4_3_entire {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) :
    s • 𝓕 (sphericalWStarCoord m p P ℓ s) = ((-Complex.I) ^ p) •
      ((s + m + 2 * p) • sphericalWStarCoord m p P ℓ (-s - m - 2 * p) -
        ((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-s - m - 2 * p)) :=
  hP.fourier_sphericalWStarCoord_mul hm ℓ s

/-- **The proof of [BDKD06b, Theorem 4.3]**, p. 8, from [BDKD06]:
`F[U*_{λ,p}] = i^{−p−1}U*_{−λ−m−2p,p}`. -/
theorem theorem_4_3_proof {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) :
    𝓕 (sphericalUStarCoord m p P euclideanCliffordGenerator ℓ s) =
      ((-Complex.I) ^ (p + 1)) •
        sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (-s - m - 2 * p) :=
  hP.fourier_sphericalUStarCoord linearIndependent_euclideanCliffordGenerator hm ℓ s

/-! ### Errata: the printed forms that fail -/

/-- **[BDKD06b, §1], p. 1**, as printed (recalled from [BDS03, Proposition 3.2 (iii)]):
`∂U_{λ,p} = −(λ + m + 2p_e − 1)T_{λ−1,p}`; it fails for odd `p`: at `m = 2`, `p = 1`,
`P_1 = (x₁, x₀)`, `λ = 1` and a bump `φ` the two sides differ (the factor is `2p`, `section_1`). -/
theorem section_1_printed :
    IsVectorMonogenicHomogeneous 1 gradientProductPlane ∧
      ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        leftDiracFunctional (sphericalMonogenicU 2 1 gradientProductPlane 1) φ ≠
          (-((1 : ℝ) + ((2 : ℕ) : ℝ) - 1 + 2 * ((2 * (1 / 2) : ℕ) : ℝ))) •
            sphericalMonogenicT 2 1 gradientProductPlane (1 - 1) φ :=
  ⟨isVectorMonogenicHomogeneous_gradientProductPlane,
    exists_leftDirac_sphericalMonogenicU_ne_printed⟩

/-- **The proof of [BDKD06b, Lemma 4.1]**, p. 7, as printed: `⟨U_{λ,p}∂, φ⟩ =
−(m − 2)⟨T_{λ−1,p}, φ⟩ + (λ − 1)⟨W_{λ−1,p}, φ⟩` for `λ ≠ −m − 2p − 2l + 1` (and the line before it,
`−(m − 2)a_m⟨Fp r₊^{μ+p_e−1}, Σ⁰_p[φ]⟩`); the sign of `m − 2` is `+` (`lemma_4_1_proof`), as in
the statement of the lemma; it fails at `m = 3`, `p = 0`, `P_0 = e₀`, `λ = 1` and a bump `φ ≥ 0`, where the
two sides differ by `2T_{0,0} = 2(∫φ)e₀`. -/
theorem lemma_4_1_proof_printed :
    ¬ ∀ (m p : ℕ) (P : Fin m → EuclideanPoint m → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ s : ℝ,
        (∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l + 1) →
        rightDiracFunctional (cliffordSphericalU m p P euclideanCliffordGenerator s) φ =
          -((m : ℝ) - 2) • cliffordSphericalT m p P euclideanCliffordGenerator (s - 1) φ +
            (s - 1) • cliffordSphericalW m p P euclideanCliffordGenerator (s - 1) φ :=
  not_forall_rightDirac_sphericalMonogenicU_printed

end CliffordAnalysis.BDKD06b
