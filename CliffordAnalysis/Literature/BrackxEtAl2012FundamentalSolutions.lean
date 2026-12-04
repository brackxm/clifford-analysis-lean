/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PolydiscCauchy
public import CliffordAnalysis.Distribution.FundamentalSolutionComponents
public import ClassicalAnalysis.PotentialTheory.BochnerMartinelliBall
public import CliffordAnalysis.Smooth.MultivectorDirac
public import CliffordAnalysis.FunctionTheory.CK.CKBochnerMartinelliFormula

/-!
# [BDeSLES12]: On fundamental solutions in Clifford analysis

F. Brackx, H. De Schepper, M. E. Luna-Elizarrarás and M. Shapiro, "On fundamental solutions in
Clifford analysis," *Complex Analysis and Operator Theory* 6(2), 325–339, 2012
(doi:10.1007/s11785-010-0055-8); read in the authors' version, 11 pp., whose pages are cited.

The paper's Euclidean results, each stated as the paper states it and proved by one declaration of
the library.  The paper works in `ℝ^{2n} ≅ ℂⁿ`, `X = ∑ⱼ (eⱼ xⱼ + e_{n+j} yⱼ)`, `zⱼ = xⱼ + i yⱼ`;
here `ℝ^{2n}` is `EuclideanPoint (n + n)` (or `EuclideanSpace ℝ (Fin (n + n))`), `xⱼ` the coordinate
`Fin.castAdd n j` and `yⱼ` the coordinate `Fin.natAdd n j` (`complexCoord`).  `a_m = σ(S^{m−1})` is
`sphereArea m`, the Dirac operator `∂ = ∑ₐ eₐ ∂_{Xₐ}`.  The distributions of §3 are those of the
radial families of [Bra24a] (`CliffordDist m`, values in `ℂ ⊗ ℝ_{0,m}`, on real test functions):
`δ` is `deltaD m`, `Fp 1/r^m` is `T_{−m}` (`distT m (−m)`) and `Fp xₖxⱼ/r^{m+2}` is `xₖxⱼT_{−m−2}`,
both the finite part `Fp r₊^μ` on the half-line applied to spherical means, the "multi-dimensional
Fp-distributions defined using the Finite Part-distribution on the real line" of p. 6;
`E = −(1/a_m) X/r^m` is `fundamentalSolutionD m` and its components `Eⱼ`, `E_{n+j}` are
`fundamentalSolutionCompD m (Fin.castAdd n j)`, `fundamentalSolutionCompD m (Fin.natAdd n j)`.

Where the formal statement departs from the paper:

* (1) is stated for `f` complex differentiable on the closed polydisc with values in a complex Banach
  space, the integral over the distinguished boundary being mathlib's `torusIntegral`;
* (2) is stated on balls `D = B(c, R)` of `ℝ^{2n}`, the domain class of the library's divergence
  theorem, for `f` holomorphic (analytic) near the closed ball.  The form `U(ξ, z)` on `∂D` is read as
  its density against the surface measure: with `ℝ^{2n}` oriented by the paper's coordinates
  `(x₁, …, xₙ, y₁, …, yₙ)` and `∂D` by the outer normal `ν`, `U(ξ, z) = (1/a_{2n}) ∑ⱼ (ξⱼᶜ − zⱼᶜ) νⱼ
  /|ξ − z|^{2n} dS(ξ)`, `νⱼ = ν_{xⱼ} + i ν_{yⱼ}` (for `n = 1` this is `dξ/(2πi(ξ − z))` on the circle);
  in the orientation of `(x₁, y₁, …, xₙ, yₙ)` the printed `U` would be off by `(−1)^{n(n−1)/2}`;
* the Clifford–Cauchy formula of §1 is stated on balls, for `f` monogenic of class `C¹` near the
  closed ball, `dσ_Ξ` being `ν dS` (`ballFluxMul`), in `ℝ^{2n}` with the paper's `n` written `n + 1`;
* the dot product of two vectors is `X • Y = ½(XY + YX)` (`vectorInner`), the wedge product
  `X ∧ Y = ½(XY − YX)` (`vectorOuter`); the printed `X • Y = ∑ₐ XₐYₐ` is refuted (`Errata`): in
  `ℝ_{0,m}`, `½(XY + YX) = −∑ₐ XₐYₐ`;
* the operators `∂ •` and `∂ ∧` act on Clifford distributions by `∂ • T = ∑ₐ ½(eₐ∂ₐT + ∂ₐT eₐ)`,
  `∂ ∧ T = ∑ₐ ½(eₐ∂ₐT − ∂ₐT eₐ)` (`diracDotD`, `diracWedgeD`), the dot and wedge parts of the
  product of the vector `∂` with the vector `E`; their identification with `d*` and `d` is stated on
  smooth multivector functions, where `∂^− = ∑ₐ eₐ · ∂ₐ` and `∂^+ = ∑ₐ eₐ ∧ ∂ₐ` are the graded inner
  and outer parts (`multivectorCalculus`), the same operators on vector-valued functions;
* Lemma 2 is stated for every dimension `m ≥ 1`, its six cases read off `∂ₖEⱼ`, `k = j` and
  `k ≠ j`, at `m = n + n`, `n ≥ 1`; the constants `1/(2n)` and `2n/a_{2n}` are `1/m` and `m/a_m`.

Not stated (`decisions.md` D1, Hermitean Clifford analysis): the complex structure `J`, the Witt basis
`𝔣ⱼ`, `𝔣ⱼ^†` and its relations, the Hermitean conjugation, the twisted vector `X|` and Lemma 1 (i)–(iv),
the Hermitean variables `z`, `z^†`, the Hermitean and twisted Dirac operators `∂_z`, `∂_{z^†}`, `∂_{X|}`
and their relations, the group `Ũ(n)` and the idempotent (5) (§2); the twisted fundamental solution
`E|` and its components, Proposition 1 (ii)–(v), the twisted `d|`, `d|*`, Proposition 2 (iii)–(ix)
and the twisted half of the closing observation (§3); and all of §4 (`𝓔`, `𝓔^†`, Proposition 3,
Lemma 3 (i)–(vi), Proposition 4 (i)–(viii), the fundamental solutions `2𝓔`, `2𝓔^†`, `∂_z𝓔 + ∂_{z^†}𝓔^† = δ`
and the matrix approach).  Also not restated: the definitions of §2 (the basis `e_A`, the `k`-vector
parts, monogenicity, `Δ_m = −∂²`), which are the library's.

The section *Errata* states the printed form the library refutes (`decisions.md` D25); the README's
errors found in the sources lists it with the corrected form.

This file is [BDeSLES12]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Complex Real
open scoped Distributions

namespace CliffordAnalysis.BDeSLES12

open ClassicalAnalysis

/-! ### §1: Introduction -/

/-- **[BDeSLES12, (1)], p. 1**: the Cauchy integral formula on a polydisc `D̃ = ∏ⱼ D̃ⱼ` of `ℂⁿ`,
`f(z) = (2πi)^{−n} ∫_{∂₀D̃} f(ξ)/((ξ₁ − z₁) ⋯ (ξₙ − zₙ)) dξ₁ ∧ ⋯ ∧ dξₙ`, `zⱼ ∈ D̃ⱼ°`. -/
theorem equation_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ}
    {c z : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ j, 0 < R j) {f : (Fin n → ℂ) → E}
    (hf : DifferentiableOn ℂ f (closedPolydisc c R)) (hz : z ∈ openPolydisc c R) :
    f z = ((2 * π * I) ^ n)⁻¹ • ∯ ξ in T(c, R), (∏ j, (ξ j - z j))⁻¹ • f ξ :=
  eq_inv_smul_torusIntegral hR hf hz

/-- **[BDeSLES12, (2)], p. 1**: the Martinelli–Bochner formula `f(z) = ∫_{∂D} f(ξ) U(ξ, z)`, on a
ball `D = B(c, R)` of `ℝ^{2n} ≅ ℂⁿ`, `U(ξ, z) = (1/a_{2n}) ∑ⱼ (ξⱼᶜ − zⱼᶜ) νⱼ/|ξ − z|^{2n} dS(ξ)`. -/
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

/-- **[BDeSLES12, §1], p. 2**: the Clifford–Cauchy formula
`f(X) = ∫_{∂D} E(Ξ − X) dσ_Ξ f(Ξ)`, `E(Ξ − X) = (1/a_{2n})(Ξ̄ − X̄)/|Ξ − X|^{2n}`, on a ball of
`ℝ^{2n}` (`2n = (n + 1) + (n + 1)`), for `f` monogenic of class `C¹` near the closed ball. -/
theorem section_1_cauchy {n : ℕ} {c x : EuclideanPoint (n + 1 + (n + 1))} {R : ℝ}
    (hx : x ∈ euclideanBall c R)
    {f : EuclideanPoint (n + 1 + (n + 1)) → EuclideanCliffordAlgebra (n + 1 + (n + 1))}
    {U : Set (EuclideanPoint (n + 1 + (n + 1)))} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : Set.EqOn (smoothDirac f) 0 U) :
    cliffordCoordinates f x =
      ballFluxMul c R (fun y => fundamentalSolution (n + 1 + (n + 1)) (y - x)) f :=
  (ballFluxMul_fundamentalSolution_sub hx hU hsub hf hD).symm

/-- **[BDeSLES12, (3)], p. 2**: `∂_X E(X) = δ(X)` in distributional sense, for
`E(X) = (1/a_{2n}) X̄/|X|^{2n}` on `ℝ^{2n}`. -/
theorem equation_3 {n : ℕ} (hn : 0 < n) :
    distributionalDirac (n + n) (cliffordOfFun (fundamentalSolution (n + n))) =
      cliffordDelta (n + n) :=
  distributionalDirac_cliffordOfFun_fundamentalSolution (by omega)

/-! ### §2: Preliminaries of Clifford analysis -/

/-- **[BDeSLES12, (4)], p. 3**: `e_α e_β + e_β e_α = −2δ_{αβ}`. -/
theorem equation_4 {m : ℕ} (α β : Fin m) :
    euclideanCliffordGenerator α * euclideanCliffordGenerator β +
        euclideanCliffordGenerator β * euclideanCliffordGenerator α =
      if α = β then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator α β

/-- **[BDeSLES12, §2], p. 3**: `X Y = X • Y + X ∧ Y`. -/
theorem section_2_product {m : ℕ} (X Y : Fin m → ℝ) :
    vectorInner X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) +
        vectorOuter X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      CliffordAlgebra.ι (euclideanQuadraticForm m) X * CliffordAlgebra.ι (euclideanQuadraticForm m) Y :=
  vectorInner_add_vectorOuter X _

/-- **[BDeSLES12, §2], p. 3**: `X • Y = ½(X Y + Y X)`. -/
theorem section_2_dot {m : ℕ} (X Y : Fin m → ℝ) :
    vectorInner X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) X *
          CliffordAlgebra.ι (euclideanQuadraticForm m) Y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) Y * CliffordAlgebra.ι (euclideanQuadraticForm m) X) :=
  vectorInner_ι_eq X Y

/-- **[BDeSLES12, §2], p. 3**, corrected: `X • Y = −∑ₐ XₐYₐ` (the printed `∑ₐ XₐYₐ` is refuted in
`section_2_dot_printed`). -/
theorem section_2_dot_sum {m : ℕ} (X Y : Fin m → ℝ) :
    vectorInner X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      (-∑ α, X α * Y α) • (1 : EuclideanCliffordAlgebra m) :=
  vectorInner_ι X Y

/-- **[BDeSLES12, §2], p. 3**: `X ∧ Y = ∑_{α<β} e_α e_β (X_α Y_β − Y_α X_β)`. -/
theorem section_2_wedge {m : ℕ} (X Y : Fin m → ℝ) :
    vectorOuter X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        (X p.1 * Y p.2 - Y p.1 * X p.2) • (euclideanCliffordGenerator p.1 * euclideanCliffordGenerator p.2) :=
  vectorOuter_ι_eq_sum X Y

/-- **[BDeSLES12, §2], p. 3**: `X ∧ Y = ½(X Y − Y X)`. -/
theorem section_2_wedge_half {m : ℕ} (X Y : Fin m → ℝ) :
    vectorOuter X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) X *
          CliffordAlgebra.ι (euclideanQuadraticForm m) Y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) Y * CliffordAlgebra.ι (euclideanQuadraticForm m) X) :=
  vectorOuter_ι_eq X Y

/-! ### §3: The Euclidean Dirac operators -/

/-- **[BDeSLES12, §3], p. 5**: `a_m = 2π^{m/2}/Γ(m/2)`, the area of `S^{m−1}`. -/
theorem section_3_area (m : ℕ) : sphereArea m = 2 * Real.sqrt π ^ m / Real.Gamma (m / 2) :=
  sphereMeasure_real_univ_eq_two_mul

/-- **[BDeSLES12, §3], p. 5**: `E = ∑ⱼ (Eⱼ eⱼ + E_{n+j} e_{n+j})`. -/
theorem section_3_components (n : ℕ) :
    fundamentalSolutionD (n + n) = ∑ j : Fin n,
      (rmulD (cliffordE (Fin.castAdd n j)) (fundamentalSolutionCompD (n + n) (Fin.castAdd n j)) +
        rmulD (cliffordE (Fin.natAdd n j)) (fundamentalSolutionCompD (n + n) (Fin.natAdd n j))) := by
  rw [fundamentalSolutionD_eq_sum, Fin.sum_univ_add, Finset.sum_add_distrib]

/-- **[BDeSLES12, §3], p. 5**: the component `E_α = −(1/a_m) X_α/r^m` of `E`, a regular
distribution (`Eⱼ = −(1/a_{2n}) xⱼ/r^{2n}`, `E_{n+j} = −(1/a_{2n}) yⱼ/r^{2n}`). -/
theorem section_3_component {m : ℕ} (hm : 0 < m) (α : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    fundamentalSolutionCompD m α φ =
      ((∫ y, -(1 / sphereArea m) * (y α / euclideanNorm y ^ m) * φ y : ℝ) : ℂ) •
        (1 : ComplexClifford m) :=
  fundamentalSolutionCompD_apply hm α φ

/-- **[BDeSLES12, Lemma 2 (i)], p. 6**: `∂_{xⱼ}Eⱼ = −(1/2n)δ − (1/a_{2n}) Fp 1/r^{2n}
+ (2n/a_{2n}) Fp xⱼ²/r^{2n+2}`. -/
theorem lemma_2_i {n : ℕ} (hn : 0 < n) (j : Fin n) :
    coordDerivD (Fin.castAdd n j) (fundamentalSolutionCompD (n + n) (Fin.castAdd n j)) =
      -((1 / (n + n : ℕ) : ℝ) : ℂ) • deltaD (n + n) -
          ((1 / sphereArea (n + n) : ℝ) : ℂ) • distT (n + n) (-((n + n : ℕ) : ℂ)) +
        (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • coordMulD (Fin.castAdd n j)
          (coordMulD (Fin.castAdd n j) (distT (n + n) (-((n + n : ℕ) : ℂ) - 2))) :=
  coordDerivD_fundamentalSolutionCompD_self (by omega) _

/-- **[BDeSLES12, Lemma 2 (ii)], p. 6**: `∂_{yⱼ}E_{n+j} = −(1/2n)δ − (1/a_{2n}) Fp 1/r^{2n}
+ (2n/a_{2n}) Fp yⱼ²/r^{2n+2}`. -/
theorem lemma_2_ii {n : ℕ} (hn : 0 < n) (j : Fin n) :
    coordDerivD (Fin.natAdd n j) (fundamentalSolutionCompD (n + n) (Fin.natAdd n j)) =
      -((1 / (n + n : ℕ) : ℝ) : ℂ) • deltaD (n + n) -
          ((1 / sphereArea (n + n) : ℝ) : ℂ) • distT (n + n) (-((n + n : ℕ) : ℂ)) +
        (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • coordMulD (Fin.natAdd n j)
          (coordMulD (Fin.natAdd n j) (distT (n + n) (-((n + n : ℕ) : ℂ) - 2))) :=
  coordDerivD_fundamentalSolutionCompD_self (by omega) _

/-- **[BDeSLES12, Lemma 2 (iii)], p. 6**: `∂_{xₖ}Eⱼ = (2n/a_{2n}) Fp xₖxⱼ/r^{2n+2}`, `k ≠ j`. -/
theorem lemma_2_iii {n : ℕ} (hn : 0 < n) {k j : Fin n} (hkj : k ≠ j) :
    coordDerivD (Fin.castAdd n k) (fundamentalSolutionCompD (n + n) (Fin.castAdd n j)) =
      (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • coordMulD (Fin.castAdd n k)
        (coordMulD (Fin.castAdd n j) (distT (n + n) (-((n + n : ℕ) : ℂ) - 2))) :=
  coordDerivD_fundamentalSolutionCompD_of_ne (by omega) (fun h => hkj (Fin.castAdd_inj.1 h))

/-- **[BDeSLES12, Lemma 2 (iv)], p. 6**: `∂_{yₖ}E_{n+j} = (2n/a_{2n}) Fp yₖyⱼ/r^{2n+2}`, `k ≠ j`. -/
theorem lemma_2_iv {n : ℕ} (hn : 0 < n) {k j : Fin n} (hkj : k ≠ j) :
    coordDerivD (Fin.natAdd n k) (fundamentalSolutionCompD (n + n) (Fin.natAdd n j)) =
      (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • coordMulD (Fin.natAdd n k)
        (coordMulD (Fin.natAdd n j) (distT (n + n) (-((n + n : ℕ) : ℂ) - 2))) :=
  coordDerivD_fundamentalSolutionCompD_of_ne (by omega) (fun h => hkj ((Fin.natAdd_inj n).1 h))

/-- **[BDeSLES12, Lemma 2 (v)], p. 6**: `∂_{xₖ}E_{n+j} = (2n/a_{2n}) Fp xₖyⱼ/r^{2n+2}`. -/
theorem lemma_2_v {n : ℕ} (hn : 0 < n) (k j : Fin n) :
    coordDerivD (Fin.castAdd n k) (fundamentalSolutionCompD (n + n) (Fin.natAdd n j)) =
      (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • coordMulD (Fin.castAdd n k)
        (coordMulD (Fin.natAdd n j) (distT (n + n) (-((n + n : ℕ) : ℂ) - 2))) :=
  coordDerivD_fundamentalSolutionCompD_of_ne (by omega) (castAdd_ne_natAdd k j)

/-- **[BDeSLES12, Lemma 2 (vi)], p. 6**: `∂_{yₖ}Eⱼ = (2n/a_{2n}) Fp yₖxⱼ/r^{2n+2}`. -/
theorem lemma_2_vi {n : ℕ} (hn : 0 < n) (k j : Fin n) :
    coordDerivD (Fin.natAdd n k) (fundamentalSolutionCompD (n + n) (Fin.castAdd n j)) =
      (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • coordMulD (Fin.natAdd n k)
        (coordMulD (Fin.castAdd n j) (distT (n + n) (-((n + n : ℕ) : ℂ) - 2))) :=
  coordDerivD_fundamentalSolutionCompD_of_ne (by omega) (castAdd_ne_natAdd j k).symm

/-- **[BDeSLES12, Proposition 1 (i)], p. 6**: `∂_X E = δ` in distributional sense. -/
theorem proposition_1_i {m : ℕ} (hm : 0 < m) : diracD (fundamentalSolutionD m) = deltaD m :=
  diracD_fundamentalSolutionD hm

/-- **[BDeSLES12, §3], p. 7**: the Clifford product splits into its dot and wedge parts,
`∂_X T = ∂_X • T + ∂_X ∧ T`. -/
theorem section_3_dot_wedge {m : ℕ} (T : CliffordDist m) :
    diracDotD T + diracWedgeD T = diracD T :=
  diracDotD_add_diracWedgeD T

/-- **[BDeSLES12, §3], p. 7**: `∂_X ∧` is the exterior derivative `d` of smooth differential forms. -/
theorem section_3_d {m : ℕ} {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    (w : Finset (Fin m) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.d w) =
      (multivectorCalculus hΩ).d (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_d hΩ w

/-- **[BDeSLES12, §3], p. 7**: `∂_X •` is the co-derivative `d*` of smooth differential forms. -/
theorem section_3_dStar {m : ℕ} {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    (w : Finset (Fin m) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.dStar w) =
      (multivectorCalculus hΩ).dStar (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_dStar hΩ w

/-- **[BDeSLES12, Proposition 2 (i)], p. 7**: `∂_X • E = δ`. -/
theorem proposition_2_i {m : ℕ} (hm : 0 < m) : diracDotD (fundamentalSolutionD m) = deltaD m :=
  diracDotD_fundamentalSolutionD hm

/-- **[BDeSLES12, Proposition 2 (ii)], p. 7**: `∂_X ∧ E = 0`. -/
theorem proposition_2_ii {m : ℕ} : diracWedgeD (fundamentalSolutionD m) = 0 :=
  diracWedgeD_fundamentalSolutionD

/-- **[BDeSLES12, §3], p. 7**: the regular distribution `E`, with components
`E_α = −(1/a_m) X_α/r^m`, is the fundamental solution of `∂_X •`. -/
theorem section_3_observation {m : ℕ} (hm : 0 < m) :
    (∀ (α : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)), fundamentalSolutionCompD m α φ =
      ((∫ y, -(1 / sphereArea m) * (y α / euclideanNorm y ^ m) * φ y : ℝ) : ℂ) •
        (1 : ComplexClifford m)) ∧
      diracDotD (fundamentalSolutionD m) = deltaD m :=
  ⟨fundamentalSolutionCompD_apply hm, diracDotD_fundamentalSolutionD hm⟩

/-! ### Errata -/

/-- **[BDeSLES12, §2], p. 3, as printed**: `X • Y = ∑ₐ XₐYₐ = ½(XY + YX)`; the first equality is
false in `ℝ_{0,m}`, `m ≥ 1`, where `½(XY + YX) = −∑ₐ XₐYₐ` (`section_2_dot_sum`). -/
theorem section_2_dot_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ X Y : Fin m → ℝ, vectorInner X (CliffordAlgebra.ι (euclideanQuadraticForm m) Y) =
      (∑ α, X α * Y α) • (1 : EuclideanCliffordAlgebra m) :=
  not_forall_vectorInner_ι_eq_sum hm

end CliffordAnalysis.BDeSLES12
