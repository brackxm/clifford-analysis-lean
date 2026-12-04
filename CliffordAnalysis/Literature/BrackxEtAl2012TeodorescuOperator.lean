/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PolydiscCauchy
public import CliffordAnalysis.Distribution.FundamentalSolutionComponents
public import CliffordAnalysis.Euclidean.InnerOuter
public import ClassicalAnalysis.PotentialTheory.BochnerMartinelliBall
public import ClassicalAnalysis.PotentialTheory.TeodorescuComplexKernel
public import CliffordAnalysis.FunctionTheory.CK.CKBochnerMartinelliFormula
public import CliffordAnalysis.Harmonic.TeodorescuComponents

/-!
# [BDeSLES12b]: The Teodorescu operator in Clifford analysis

F. Brackx, H. De Schepper, M. E. Luna-Elizarrarás and M. Shapiro, "The Teodorescu operator in
Clifford analysis," *Chinese Annals of Mathematics, Series B* 33(4), 625–640, 2012
(doi:10.1007/s11401-012-0717-0); read in the authors' version, 13 pp., whose pages are cited.

The paper's Euclidean and several complex variables results, each stated as the paper states it and
proved by one declaration of the library.  `ℝ^m` is `EuclideanPoint m`, `|X|` is `euclideanNorm`,
`a_m = σ(S^{m−1})` is `sphereArea m`; in `ℝ^{2n} ≅ ℂⁿ` the coordinate `xⱼ` is `Fin.castAdd n j` and
`yⱼ` is `Fin.natAdd n j`.  `E_α(X) = −(1/a_m) X_α/r^m` is `fundamentalSolutionComp m α` (as a
distribution `fundamentalSolutionCompD m α`, see [BDeSLES12]), `T_α[u](X) = −∫_Ω E_α(Y − X) u(Y) dV(Y)`
is `teodorescuComp m Ω α u`, for `u` with values in any real Banach space (the Clifford algebra in
its coordinates, or `ℂ`).  `∂_{X_β}` at `X` is `fderiv ℝ · X (Pi.single β 1)`.

Where the formal statement departs from the paper:

* the class `C₁(Ω̄)` of a bounded `Ω` with smooth boundary is replaced throughout §3 by the class of
  the second Remark, `u` of class `C¹` on an open `Ω` and integrable there, which contains it: the
  results are stated for every open `Ω`;
* `T_α` is printed `−∫_{∂Ω} E_α(Y − X) u(Y) dV(Y)` (p. 6); with the volume element `dV(Y)` and
  `T = ∑_α e_α T_α` the domain of integration is `Ω`, as in the proof of Proposition 1;
* `T[u] = −∫_Ω E(Y − X) u(Y) dV(Y)` is the library's `∫_Ω E(X − Y) u(Y) dV(Y)` (`E` is odd), and
  (4) is stated in `ℝ^{2n}`, `2n = (n + 1) + (n + 1)`;
* the operators `∂ •` and `∂ ∧` applied to `T = ∑_α e_α T_α` are, as in the proof of Proposition 2,
  `∂ • T[u] = −∑_α ∂_α T_α[u]` and `∂ ∧ T[u] = ∑_{α<β} e_α e_β (∂_α T_β[u] − ∂_β T_α[u])`; (5), (6) and
  Proposition 2 are stated as `−∑_α ∂_α T_α[u] = u` and `∂_α T_β[u] = ∂_β T_α[u]` for every `α, β`;
* the finite parts `Fp ∫_Ω K(X − Y) u(Y) dV(Y)` of (7)–(8), "the multi-dimensional
  Fp-distributions defined using the Fp-distribution on the real line" applied to the extension
  `ũ` of `u` by zero, are the values at `X` of these convolutions, with the radial finite part
  `Fp r₊^{−1}` cut at `r = 1` as the library's `pseudofunction`: `finitePartIntegral`,
  `∫_{|X−Y|<1} K(X − Y)(ũ(Y) − ũ(X)) dV(Y) + ∫_{|X−Y|≥1} K(X − Y) ũ(Y) dV(Y)`;
* the principal values of (9)–(10) and of the Corollary are the limits as `ε → 0⁺` of the integrals
  over `{Y ∈ Ω : |X − Y| > ε}`; the Corollary is stated in the components `T_α` of `T = ∑ e_α T_α`;
* Lemma 2 is stated for every dimension `m ≥ 1`, (i) for `α ≠ β`;
* the planar operator of §1 is stated on `ℝ²` with `∂̄ = ½(∂_x + i∂_y)` (the paper's `∂_{z^c}` of §2)
  and the constant `−1/π` for which `∂̄T[u] = u`: the printed `1/(2πi)` with `dV(ξ, η)` gives
  `∂̄T[u] = (i/2) u`, refuted in `section_1_teodorescu_printed`; correspondingly the fundamental
  solution of `∂̄` is `1/(πz)`, not the printed `1/(2πi z)`;
* Lemma 2 (ii) is printed with `−(1/m) Fp 1/r^m` (p. 6); the coefficient is `−1/a_m`, as in (7) and
  in [BDeSLES12, Lemma 2] (`lemma_2_ii`); the printed form is refuted in `lemma_2_ii_printed`, in
  dimension `m = 2`, where `a₂ = 2π ≠ 2` (it fails in every dimension with `a_m ≠ m`);
* `a_{2n}` is printed `2ⁿπ/(n − 1)!` (p. 2); the area of `S^{2n−1}` is `2πⁿ/(n − 1)!`
  (`section_1_area`), the printed form is refuted in `section_1_area_printed`;
* the two identities of §5 are stated with `dV`: the paper's `dW = (−1)^{n(n+1)/2}(2i)ⁿ dV(Y)` (§4)
  multiplies both sides by the same constant.

Not stated (`decisions.md` D1, Hermitean Clifford analysis): the complex structure `J`, the Witt basis,
the Hermitean conjugation, the twisted vector `X|` and Lemma 1 (i)–(iv), the Hermitean variables and
Dirac operators and their relations, the group `Ũ(n)` (§2); the twisted operator `T|`, `E|` and the
twisted halves of (4)–(6) (§3); all of §4 (`𝓔`, `𝓔^†`, Lemma 3, Proposition 3, (11), the matrix
fundamental solution, the operators `𝒯^{(1)}`, `𝒯^{(2)}`, `dW`, Theorems 1–2, Propositions 4–5,
the Corollary and the Remark of §4) and the `𝒯^{(j)}`-forms of the identities of §5.  Also not
restated: the definitions of §2 (`e_A`, `[a]_k`, monogenicity, `Δ = −∂²`) and the closing interpretation
of §5 (the kernels are those of the Martinelli–Bochner formula, [BDeSLES12, (2)]).

The section *Errata* states the printed forms the library refutes (`decisions.md` D25); the README's
errors found in the sources lists them with the corrected forms.

This file is [BDeSLES12b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Complex Real Filter Topology
open scoped Distributions

namespace CliffordAnalysis.BDeSLES12b

open ClassicalAnalysis

/-! ### §1: Introduction -/

/-- **[BDeSLES12b, §1], p. 1**: the planar Teodorescu operator `T[u](x, y) = −(1/π) ∫_Ω u(ζ)/(ζ − z)
dV(ξ, η)` is a right inverse of `∂̄ = ½(∂_x + i∂_y)` in `Ω`: `∂̄T[u] = u`. -/
theorem section_1_teodorescu {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω)
    {u : EuclideanPoint 2 → ℂ} (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω)
    {p : EuclideanPoint 2} (hp : p ∈ Ω) :
    (2 : ℂ)⁻¹ * (fderiv ℝ (planarTeodorescu Ω u) p (Pi.single 0 1) +
      I * fderiv ℝ (planarTeodorescu Ω u) p (Pi.single 1 1)) = u p :=
  dbar_planarTeodorescu hΩ hu hui hp

/-- **[BDeSLES12b, (1)], p. 1**: the Cauchy integral formula on a polydisc of `ℂⁿ`. -/
theorem equation_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ}
    {c z : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ j, 0 < R j) {f : (Fin n → ℂ) → E}
    (hf : DifferentiableOn ℂ f (closedPolydisc c R)) (hz : z ∈ openPolydisc c R) :
    f z = ((2 * π * I) ^ n)⁻¹ • ∯ ξ in T(c, R), (∏ j, (ξ j - z j))⁻¹ • f ξ :=
  eq_inv_smul_torusIntegral hR hf hz

/-- **[BDeSLES12b, (2)], p. 1**: the Martinelli–Bochner formula on a ball of `ℝ^{2n} ≅ ℂⁿ`. -/
theorem equation_2 {n : ℕ} (hn : 0 < n) {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f W) {c z : EuclideanSpace ℝ (Fin (n + n))} {R : ℝ}
    (hz : z ∈ ball c R) (hD : closedBall c R ⊆ complexCoord n ⁻¹' W) :
    f (complexCoord n z) =
      ∫ ν, R ^ (n + n - 1) • (f (complexCoord n (c + R • (ν : EuclideanSpace ℝ (Fin (n + n))))) *
        ((sphereArea (n + n))⁻¹ * ∑ j, (starRingEnd ℂ)
          (complexCoord n (c + R • (ν : EuclideanSpace ℝ (Fin (n + n)))) j - complexCoord n z j) *
          complexCoord n ν j / ‖c + R • (ν : EuclideanSpace ℝ (Fin (n + n))) - z‖ ^ (2 * n)))
        ∂sphereMeasure (n + n) :=
  (integral_sphere_bochnerMartinelli hn hW hf hz hD).symm

/-- **[BDeSLES12b, §1], p. 2**: the Clifford–Cauchy formula on a ball of `ℝ^{2n}`. -/
theorem section_1_cauchy {n : ℕ} {c x : EuclideanPoint (n + 1 + (n + 1))} {R : ℝ}
    (hx : x ∈ euclideanBall c R)
    {f : EuclideanPoint (n + 1 + (n + 1)) → EuclideanCliffordAlgebra (n + 1 + (n + 1))}
    {U : Set (EuclideanPoint (n + 1 + (n + 1)))} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : Set.EqOn (smoothDirac f) 0 U) :
    cliffordCoordinates f x =
      ballFluxMul c R (fun y => fundamentalSolution (n + 1 + (n + 1)) (y - x)) f :=
  (ballFluxMul_fundamentalSolution_sub hx hU hsub hf hD).symm

/-- **[BDeSLES12b, §1], p. 2**, corrected: `a_{2n} = 2πⁿ/(n − 1)!`, the area of `S^{2n−1}`. -/
theorem section_1_area {n : ℕ} (hn : 0 < n) :
    sphereArea (n + n) = 2 * π ^ n / (n - 1).factorial :=
  sphereArea_add_self hn

/-- **[BDeSLES12b, §1], p. 2**: `∂_X E(X) = δ(X)` in distributional sense on `ℝ^{2n}`. -/
theorem section_1_fundamental {n : ℕ} (hn : 0 < n) :
    distributionalDirac (n + n) (cliffordOfFun (fundamentalSolution (n + n))) =
      cliffordDelta (n + n) :=
  distributionalDirac_cliffordOfFun_fundamentalSolution (by omega)

/-! ### §2: Preliminaries of Clifford analysis -/

/-- **[BDeSLES12b, (3)], p. 3**: `e_α e_β + e_β e_α = −2δ_{αβ}`. -/
theorem equation_3 {m : ℕ} (α β : Fin m) :
    euclideanCliffordGenerator α * euclideanCliffordGenerator β +
        euclideanCliffordGenerator β * euclideanCliffordGenerator α =
      if α = β then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator α β

/-- **[BDeSLES12b, §2], p. 3**: `X Y = X • Y + X ∧ Y`. -/
theorem section_2_product {m : ℕ} (X Y : Fin m → ℝ) :
    vectorInner X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) +
        vectorOuter X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      CliffordAlgebra.ι (euclideanQuadraticForm m) X * CliffordAlgebra.ι (euclideanQuadraticForm m) Y :=
  vectorInner_add_vectorOuter X _

/-- **[BDeSLES12b, §2], p. 3**: `X • Y = ½(X Y + Y X)`. -/
theorem section_2_dot {m : ℕ} (X Y : Fin m → ℝ) :
    vectorInner X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) X *
          CliffordAlgebra.ι (euclideanQuadraticForm m) Y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) Y * CliffordAlgebra.ι (euclideanQuadraticForm m) X) :=
  vectorInner_ι_eq X Y

/-- **[BDeSLES12b, §2], p. 3**, corrected: `X • Y = −∑ₐ XₐYₐ` (the printed `∑ₐ XₐYₐ` is refuted in
`section_2_dot_printed`). -/
theorem section_2_dot_sum {m : ℕ} (X Y : Fin m → ℝ) :
    vectorInner X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      (-∑ α, X α * Y α) • (1 : EuclideanCliffordAlgebra m) :=
  vectorInner_ι X Y

/-- **[BDeSLES12b, §2], p. 3**: `X ∧ Y = ∑_{α<β} e_α e_β (X_α Y_β − Y_α X_β)`. -/
theorem section_2_wedge {m : ℕ} (X Y : Fin m → ℝ) :
    vectorOuter X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        (X p.1 * Y p.2 - Y p.1 * X p.2) • (euclideanCliffordGenerator p.1 * euclideanCliffordGenerator p.2) :=
  vectorOuter_ι_eq_sum X Y

/-- **[BDeSLES12b, §2], p. 3**: `X ∧ Y = ½(X Y − Y X)`. -/
theorem section_2_wedge_half {m : ℕ} (X Y : Fin m → ℝ) :
    vectorOuter X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) X *
          CliffordAlgebra.ι (euclideanQuadraticForm m) Y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) Y * CliffordAlgebra.ι (euclideanQuadraticForm m) X) :=
  vectorOuter_ι_eq X Y

/-! ### §3: The Euclidean Teodorescu operators -/

/-- **[BDeSLES12b, §3], p. 5**: `E = ∑_α E_α e_α`, `E_α(X) = −(1/a_m) X_α/r^m`. -/
theorem section_3_components {m : ℕ} (X : EuclideanPoint m) :
    fundamentalSolution m X = ∑ α, fundamentalSolutionComp m α X •
      CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector α) :=
  fundamentalSolution_eq_sum X

/-- **[BDeSLES12b, §3], p. 5**: `E_α(X) = −(1/a_m) X_α/r^m`. -/
theorem section_3_component {m : ℕ} (α : Fin m) (X : EuclideanPoint m) :
    fundamentalSolutionComp m α X = -(1 / sphereArea m) * (X α / euclideanNorm X ^ m) :=
  fundamentalSolutionComp_eq α X

/-- **[BDeSLES12b, (4)], p. 5**: `∂_X T = 𝟏_Ω`: for `u` of class `C¹` on `Ω` and integrable there,
`T[u] = −∫_Ω E(Y − X) u(Y) dV(Y)` is of class `C¹` in `Ω` and `∂_X T[u] = u` there. -/
theorem equation_4 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1 + (n + 1)))} (hΩ : IsOpen Ω)
    {u : EuclideanPoint (n + 1 + (n + 1)) → EuclideanCliffordAlgebra (n + 1 + (n + 1))}
    (hu : CliffordContDiffOn 1 u Ω) (hui : Integrable (Ω.indicator (cliffordCoordinates u))) :
    CliffordContDiffOn 1 (fun x => (euclideanCliffordCoordinateEquiv _).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution _ (x - y) * Ω.indicator u y) y)) Ω ∧
      ∀ x ∈ Ω, smoothDirac (fun x => (euclideanCliffordCoordinateEquiv _).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution _ (x - y) * Ω.indicator u y) y)) x =
          u x :=
  smoothDirac_integral_fundamentalSolution_mul_indicator (n := n + 1 + n) (by omega) hΩ hu hui

/-- **[BDeSLES12b, (5)], p. 5**: `∂_X • T = 𝟏_Ω`, i.e. `−∑_α ∂_α T_α[u] = u` in `Ω`. -/
theorem equation_5 {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    -∑ α, fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single α 1) = u x :=
  neg_sum_fderiv_teodorescuComp hm hΩ hu hui hx

/-- **[BDeSLES12b, (6)], p. 5**: `∂_X ∧ T = 0`, i.e. `∂_α T_β[u] = ∂_β T_α[u]` in `Ω`. -/
theorem equation_6 {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α β : Fin m) :
    fderiv ℝ (teodorescuComp m Ω β u) x (Pi.single α 1) =
      fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) :=
  fderiv_teodorescuComp_comm hm hΩ hu hui hx β α

/-- **[BDeSLES12b, Lemma 2 (i)], p. 6**: `∂_{X_β}E_α = (m/a_m) Fp X_αX_β/r^{m+2}`, `α ≠ β`. -/
theorem lemma_2_i {m : ℕ} (hm : 0 < m) {α β : Fin m} (h : α ≠ β) :
    coordDerivD β (fundamentalSolutionCompD m α) =
      ((m / sphereArea m : ℝ) : ℂ) • coordMulD β (coordMulD α (distT m (-(m : ℂ) - 2))) :=
  coordDerivD_fundamentalSolutionCompD_of_ne hm h.symm

/-- **[BDeSLES12b, Lemma 2 (ii)], p. 6**, corrected: `∂_{X_α}E_α = (m/a_m) Fp X_α²/r^{m+2}
− (1/a_m) Fp 1/r^m − (1/m)δ` (printed with `−(1/m) Fp 1/r^m`). -/
theorem lemma_2_ii {m : ℕ} (hm : 0 < m) (α : Fin m) :
    coordDerivD α (fundamentalSolutionCompD m α) =
      -((1 / m : ℝ) : ℂ) • deltaD m - ((1 / sphereArea m : ℝ) : ℂ) • distT m (-(m : ℂ)) +
        ((m / sphereArea m : ℝ) : ℂ) • coordMulD α (coordMulD α (distT m (-(m : ℂ) - 2))) :=
  coordDerivD_fundamentalSolutionCompD_self hm α

/-- **[BDeSLES12b, Proposition 1, (7)], p. 6**: `∂_{X_α}T_α[u](X) = −(1/m) u(X)
− (1/a_m) Fp∫_Ω u(Y)/|X − Y|^m dV(Y) + (m/a_m) Fp∫_Ω (X_α − Y_α)²/|X − Y|^{m+2} u(Y) dV(Y)`. -/
theorem equation_7 {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α : Fin m) :
    fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single α 1) =
      -(m : ℝ)⁻¹ • u x -
        (sphereArea m)⁻¹ • finitePartIntegral m (fun z => (euclideanNorm z ^ m)⁻¹) Ω u x +
        (m / sphereArea m) •
          finitePartIntegral m (fun z => z α * z α / euclideanNorm z ^ (m + 2)) Ω u x := by
  simpa using fderiv_teodorescuComp_eq_finitePart hm hΩ hu hui hx α α

/-- **[BDeSLES12b, Proposition 1, (8)], p. 6**: `∂_{X_β}T_α[u](X) = (m/a_m)
Fp∫_Ω (X_α − Y_α)(X_β − Y_β)/|X − Y|^{m+2} u(Y) dV(Y)`, `α ≠ β`. -/
theorem equation_8 {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    {α β : Fin m} (h : α ≠ β) :
    fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) = (m / sphereArea m) •
      finitePartIntegral m (fun z => z α * z β / euclideanNorm z ^ (m + 2)) Ω u x := by
  simpa [h] using fderiv_teodorescuComp_eq_finitePart hm hΩ hu hui hx α β

/-- **[BDeSLES12b, Remark 1, (9)], p. 6**: `∂_{X_α} ∫_Ω E_α(Y − X) u(Y) dV(Y) = (1/m) u(X)
+ pv ∫_Ω ∂_{X_α}E_α(Y − X) u(Y) dV(Y)`. -/
theorem equation_9 {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α : Fin m) :
    Tendsto (fun ε => ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        fderiv ℝ (fun x' => fundamentalSolutionComp m α (y - x')) x (Pi.single α 1) • u y)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fun x' => ∫ y in Ω, fundamentalSolutionComp m α (y - x') • u y) x
        (Pi.single α 1) - (m : ℝ)⁻¹ • u x)) := by
  simpa using tendsto_setIntegral_fderiv_fundamentalSolutionComp_smul hm hΩ hu hui hx α α

/-- **[BDeSLES12b, Remark 1, (10)], p. 6**: `∂_{X_β} ∫_Ω E_α(Y − X) u(Y) dV(Y)
= pv ∫_Ω ∂_{X_β}E_α(Y − X) u(Y) dV(Y)`, `α ≠ β`. -/
theorem equation_10 {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    {α β : Fin m} (h : α ≠ β) :
    Tendsto (fun ε => ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        fderiv ℝ (fun x' => fundamentalSolutionComp m α (y - x')) x (Pi.single β 1) • u y)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fun x' => ∫ y in Ω, fundamentalSolutionComp m α (y - x') • u y) x
        (Pi.single β 1))) := by
  simpa [h] using tendsto_setIntegral_fderiv_fundamentalSolutionComp_smul hm hΩ hu hui hx α β

/-- **[BDeSLES12b, Remark 2], p. 6**: the technique needs only `u ∈ C₁(Ω) ∩ L₁`: (7) for such `u`. -/
theorem remark_2 {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α β : Fin m) :
    fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) =
      -(if α = β then (m : ℝ)⁻¹ else 0) • u x -
        (if α = β then (sphereArea m)⁻¹ else 0) •
          finitePartIntegral m (fun z => (euclideanNorm z ^ m)⁻¹) Ω u x +
        (m / sphereArea m) •
          finitePartIntegral m (fun z => z α * z β / euclideanNorm z ^ (m + 2)) Ω u x :=
  fderiv_teodorescuComp_eq_finitePart hm hΩ hu hui hx α β

/-- **[BDeSLES12b, Corollary], p. 7**, in the components of `T = ∑_α e_α T_α`:
`∂_{X_β}T_α[u](X) = −(δ_{αβ}/m) u(X) − pv ∫_Ω ∂_{X_β}E_α(Y − X) u(Y) dV(Y)`. -/
theorem corollary {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α β : Fin m) :
    Tendsto (fun ε => ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        fundamentalSolutionCompDeriv m α β (x - y) • u y)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) +
        (if α = β then (m : ℝ)⁻¹ else 0) • u x)) :=
  (differentiableAt_teodorescuComp_and_tendsto hm hΩ hu hui hx α).2.2 β

/-- **[BDeSLES12b, Proposition 2 (i)], p. 7**: `∂_X • T = 𝟏_Ω`. -/
theorem proposition_2_i {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    -∑ α, fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single α 1) = u x :=
  neg_sum_fderiv_teodorescuComp hm hΩ hu hui hx

/-- **[BDeSLES12b, Proposition 2 (ii)], p. 7**: `∂_X ∧ T = 0`: `∂_α T_β[u] − ∂_β T_α[u] = 0`. -/
theorem proposition_2_ii {m : ℕ} (hm : 0 < m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α β : Fin m) :
    fderiv ℝ (teodorescuComp m Ω β u) x (Pi.single α 1) -
      fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) = 0 :=
  sub_eq_zero.2 (fderiv_teodorescuComp_comm hm hΩ hu hui hx β α)

/-! ### §5: The several complex variables case -/

/-- **[BDeSLES12b, §5], p. 12**: `∑ⱼ ∂_{zⱼ} ∫_Ω (2/a_{2n}) (zⱼ − wⱼ)/ρ^{2n} f(W) dV(W) = f(Z)`,
`∂_{zⱼ} = ½(∂_{xⱼ} − i∂_{yⱼ})`, `ρ = |Z − W|`. -/
theorem section_5_holomorphic {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint (n + n))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + n) → ℂ} (hf : ContDiffOn ℝ 1 f Ω)
    (hfi : IntegrableOn f Ω) {x : EuclideanPoint (n + n)} (hx : x ∈ Ω) :
    ∑ j : Fin n, (2 : ℂ)⁻¹ * (fderiv ℝ (fun x' => ∫ y in Ω,
        ((2 / sphereArea (n + n) : ℝ) : ℂ) * (((x' - y) (Fin.castAdd n j) : ℂ) +
          ((1 : ℝ) : ℂ) * ((x' - y) (Fin.natAdd n j) : ℂ) * I) /
            ((euclideanNorm (x' - y) ^ (n + n) : ℝ) : ℂ) * f y) x (Pi.single (Fin.castAdd n j) 1) -
      ((1 : ℝ) : ℂ) * I * fderiv ℝ (fun x' => ∫ y in Ω,
        ((2 / sphereArea (n + n) : ℝ) : ℂ) * (((x' - y) (Fin.castAdd n j) : ℂ) +
          ((1 : ℝ) : ℂ) * ((x' - y) (Fin.natAdd n j) : ℂ) * I) /
            ((euclideanNorm (x' - y) ^ (n + n) : ℝ) : ℂ) * f y) x (Pi.single (Fin.natAdd n j) 1)) =
      f x :=
  sum_fderiv_integral_complexKernel_smul hn (by norm_num) hΩ hf hfi hx

/-- **[BDeSLES12b, §5], p. 12**: `∑ⱼ ∂_{zⱼᶜ} ∫_Ω (2/a_{2n}) (zⱼᶜ − wⱼᶜ)/ρ^{2n} f(W) dV(W) = f(Z)`,
`∂_{zⱼᶜ} = ½(∂_{xⱼ} + i∂_{yⱼ})`. -/
theorem section_5_antiholomorphic {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint (n + n))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + n) → ℂ} (hf : ContDiffOn ℝ 1 f Ω)
    (hfi : IntegrableOn f Ω) {x : EuclideanPoint (n + n)} (hx : x ∈ Ω) :
    ∑ j : Fin n, (2 : ℂ)⁻¹ * (fderiv ℝ (fun x' => ∫ y in Ω,
        ((2 / sphereArea (n + n) : ℝ) : ℂ) * (((x' - y) (Fin.castAdd n j) : ℂ) +
          ((-1 : ℝ) : ℂ) * ((x' - y) (Fin.natAdd n j) : ℂ) * I) /
            ((euclideanNorm (x' - y) ^ (n + n) : ℝ) : ℂ) * f y) x (Pi.single (Fin.castAdd n j) 1) -
      ((-1 : ℝ) : ℂ) * I * fderiv ℝ (fun x' => ∫ y in Ω,
        ((2 / sphereArea (n + n) : ℝ) : ℂ) * (((x' - y) (Fin.castAdd n j) : ℂ) +
          ((-1 : ℝ) : ℂ) * ((x' - y) (Fin.natAdd n j) : ℂ) * I) /
            ((euclideanNorm (x' - y) ^ (n + n) : ℝ) : ℂ) * f y) x (Pi.single (Fin.natAdd n j) 1)) =
      f x :=
  sum_fderiv_integral_complexKernel_smul hn (by norm_num) hΩ hf hfi hx

/-! ### Errata -/

/-- **[BDeSLES12b, §1], p. 1, as printed**: `T[u] = (1/2πi) ∫_Ω u(ζ)/(ζ − z) dV(ξ, η)` with
`∂̄T[u] = u`; false: this operator is `(i/2)` times the right inverse (`section_1_teodorescu`). -/
theorem section_1_teodorescu_printed :
    ¬ ∀ (Ω : Set (EuclideanPoint 2)) (u : EuclideanPoint 2 → ℂ), IsOpen Ω → ContDiffOn ℝ 1 u Ω →
      IntegrableOn u Ω → ∀ p ∈ Ω,
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun p : EuclideanPoint 2 => ∫ q in Ω,
            1 / (2 * π * I) * (u q / ((q 0 + q 1 * I) - (p 0 + p 1 * I)))) p (Pi.single 0 1) +
          I * fderiv ℝ (fun p : EuclideanPoint 2 => ∫ q in Ω,
            1 / (2 * π * I) * (u q / ((q 0 + q 1 * I) - (p 0 + p 1 * I)))) p (Pi.single 1 1)) =
          u p :=
  not_forall_dbar_planarTeodorescu_printed

/-- **[BDeSLES12b, §1], p. 2, as printed**: `a_{2n} = 2ⁿπ/(n − 1)!`; false at `n = 2`
(`section_1_area`). -/
theorem section_1_area_printed :
    ¬ ∀ n : ℕ, 0 < n → sphereArea (n + n) = 2 ^ n * π / (n - 1).factorial :=
  not_forall_sphereArea_add_self_eq_two_pow_mul_pi

/-- **[BDeSLES12b, Lemma 2 (ii)], p. 6, as printed**: `∂_{X_α}E_α = (m/a_m) Fp X_α²/r^{m+2}
− (1/m) Fp 1/r^m − (1/m) δ`; false in dimension `m = 2` (`lemma_2_ii`). -/
theorem lemma_2_ii_printed :
    ¬ ∀ (m : ℕ), 0 < m → ∀ α : Fin m, coordDerivD α (fundamentalSolutionCompD m α) =
      ((m / sphereArea m : ℝ) : ℂ) • coordMulD α (coordMulD α (distT m (-(m : ℂ) - 2))) -
        ((1 / m : ℝ) : ℂ) • distT m (-(m : ℂ)) - ((1 / m : ℝ) : ℂ) • deltaD m :=
  not_forall_coordDerivD_fundamentalSolutionCompD_self_printed

/-- **[BDeSLES12b, §2], p. 3, as printed**: `X • Y = ∑ₐ XₐYₐ = ½(XY + YX)`; the first equality is
false in `ℝ_{0,m}`, `m ≥ 1` (`section_2_dot_sum`). -/
theorem section_2_dot_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ X Y : Fin m → ℝ, vectorInner X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      (∑ α, X α * Y α) • (1 : EuclideanCliffordAlgebra m) :=
  not_forall_vectorInner_ι_eq_sum hm

end CliffordAnalysis.BDeSLES12b
