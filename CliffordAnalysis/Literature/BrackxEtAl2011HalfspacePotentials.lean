/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HarmonicPotentialGreen

/-!
# [BDeBDeS11]: Harmonic and monogenic potentials in Euclidean halfspace

F. Brackx, H. De Bie and H. De Schepper, "Harmonic and monogenic potentials in Euclidean
halfspace," in T. E. Simos et al. (eds.), *Numerical Analysis and Applied Mathematics ICNAAM 2011*,
AIP Conference Proceedings **1389**, American Institute of Physics, Melville, NY, 2011, 259–263,
doi:10.1063/1.3636717 (the volume is Zbl 1262.65002; the paper itself is not reviewed).  Read in
the authors' PDF dated July 1, 2011 (5 pages, numbered 1–5, whose pages the docstrings give), with
its LaTeX source beside it, checked against the rendered pages.  The paper has no numbered
statements: its claims are its displays and the statements of its text.  §1, p. 1: introduction.
§2, pp. 1–2: Clifford analysis.  §3, pp. 2–3: Green's function `K` and its conjugate `L`.  §4,
pp. 3–4: the downstream potentials, (i)–(iv).  §5, p. 4: the upstream potentials, (i)–(iv).  It
announces the chain proved in [BDeBDeS14]
(`Literature/BrackxEtAl2014HarmonicMonogenicPotentials.lean`).

The setting is that of [BDeBDeS14]: `ℝ_{0,m+1}` is `EuclideanCliffordAlgebra (m + 1)`, `ē₀ = −e₀`,
points `(x̲, x₀)`, `a_{m+1} = σ_{m+1}` (`sphereAreaHS m`), `a_m = 2π^{m/2}/Γ(m/2)` written out.  The
paper's `D = ∂_{x₀} + ē₀∂` and `D̄ = ∂_{x₀} − ē₀∂` are twice the library's `cauchyRiemannHS`,
`cauchyRiemannConjHS`, and its potentials are the chain's `C(k, X)` (`chainKernel m k X`) with
scaled coefficients (`Hardy/HarmonicPotentialGreen.lean`):

* `K = C(0, ½a)` (`= ½A₀`), `L = C(0, ½h)`, `ē₀L = C(0, ½ē₀h)`, with boundary values
  `k = D(0, 0, ½a)`, `l = D(0, 0, ½h)` (`chainDist`); `P = C(−1, a)`, `Q = C(−1, h)`,
  `C = C(−1, c)`, `δ = D(−1, 0, a)`, `H = D(−1, 0, h)`;
* `C_{−k−1} = C(−k − 1, 2ᵏc)`, `A_{−k−1} = C(−k − 1, 2ᵏa)`, `B_{−k−1} = C(−k − 1, 2ᵏh)`,
  `½A_{−k−1} = C(−k − 1, ½2ᵏa)`, and their boundary values;
* `C₀ = C(0, ½c)`, `A₁ = C(1, ¼a)`, `B₁ = C(1, ¼h)`, `C₁ = C(1, ¼c)`, `a₁ = D(1, 0, ¼a)`,
  `b₁ = D(1, 0, ¼h)`;
* `S ∗ T = W` is `IsBasisConvolution (euclideanCliffordBasis (m + 1)) S T W`, a genuine
  convolution, the potential at `x₀` read as a distribution in `x̲`; `H[T] = H ∗ T`.

Where the formal statement departs from the paper:

* the limits `x₀ → 0+` are the distributional limits of [BDeBDeS14]'s key, `∫ ℓ(C(x̲, x₀))φ(x̲)
  dx̲` for every `ℓ` and Schwartz `φ`; scalar coordinates are named where the paper gives a
  function; `Fp|x̲|^λ` is [BDeS04b]'s `T*_λ/N(λ)` (`tStar_testSchwartz_eq_finitePartCont`), a
  function for `λ > −m`; `Pv x̲/|x̲|^{m+1}` is `U*_{−m}` (normalizer `1`);
* `(−∂)ⁿ` is the iterate of `−∂` on distributions, `∂ⁿ = (−1)ⁿ(−∂)ⁿ`; `(−Δ)^β δ`, `(−Δ)^β H`
  are [BDeBDeS13]'s kernels `powKernel m (2β) 1 0`, `powKernel m (2β) 0 1`;
* the identities "`∂_{x₀}A₁ = ∂_{x₀}K ∗ k = ½P ∗ k = ½K`" of §5 are stated link by link, the
  derivative passing the convolution being the pointwise derivative of `A₁ = K ∗ k`;
* §2's `∂² = −Δ`, `∂_{x̲}² = −Δ_m` are stated for smooth functions (`smoothDirac`), `DD̄ = D̄D =
  Δ_{m+1}` in the library's CK model for polynomials (`e₀` read as the identity, [BDS02]'s key);
* `F_m` and `F̃_m` as `₂F₁` on the disc of convergence `[0, 1)`; `F_m` for every `v ≥ 0` also in
  Pfaff's form, as in [BDeBDeS14]'s key;
* the closed forms in each coordinate, away from `x̲ = 0`; "well defined for `x̲ = 0`" is the limit
  `x̲ → 0` of the closed form;
* the paper writes `a_m` for `a_{m+1}` in `K`, `P`, `Q`, `H` (and `|x|^m` for `|x|^{m−1}` in `K`),
  `C = ½P + ½Q` for `½P + ½ē₀Q`, `(−Δ)^{1/2}` for `−(−Δ)^{1/2}` and `x̲/|x̲|^{m−1}` for
  `x̲/|x|^{m−1}`
  in `B₁`: the corrected forms are stated, the printed ones refuted (*Errata*).

Not stated: §1 (introduction); §2's splitting `ℝ_{0,m+1} = ℝ_{0,m} ⊕ ē₀ℝ_{0,m}` and the names
"real" and "imaginary" part (notation); §3's opening recall of [BDS02] (a harmonic `U` in the half
space has a conjugate `V = −∂Ĥ`, `F = D̄Ĥ`), stated in [BDS02]'s key (`theorem_1_iii`); the remark
that the Cauchy kernel is the fundamental solution of `∂` (recalled, "as is well known").

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25); the README's errors found in the
sources lists them with the corrected forms.

This file is [BDeBDeS11]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology ClassicalAnalysis Set
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace Laplacian

namespace CliffordAnalysis.BDeBDeS11

/-! ### §2: Clifford analysis -/

/-- **[BDeBDeS11, §2], p. 1**: the Dirac operator squares to the negative Laplacian,
`∂² = −Δ_{m+1}` and `∂_{x̲}² = −Δ_m` (`n = m + 1`, `n = m`). -/
theorem section_2_dirac_sq {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeBDeS11, §2], p. 2**: `DD̄ = D̄D = Δ_{m+1}`, in the CK model, for polynomials. -/
theorem section_2_laplace {n : ℕ} (f : CKPolynomial n) :
    ckDirac (ckConjugateDirac f) = ckLaplacian f ∧ ckConjugateDirac (ckDirac f) = ckLaplacian f :=
  ⟨ckDirac_ckConjugateDirac f, ckConjugateDirac_ckDirac f⟩

/-- **[BDeBDeS11, §2], p. 2**: `DF = 0` iff `∂F = 0`: `∂F = e₀DF`, `D = ∂_{x₀} + ē₀∂`. -/
theorem section_2_monogenic {m : ℕ} (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m)
    (q : EuclideanSpace ℝ (Fin m) × ℝ) :
    diracHS F q = cliffordLift m (Algebra.lmul ℝ _
      (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0)))
        ((2 : ℂ) • cauchyRiemannHS F q) := by
  rw [map_smul]; exact diracHS_eq_cauchyRiemannHS F q

/-! ### §3: a conjugate harmonic to Green's function -/

/-- **[BDeBDeS11, §3], p. 2**, corrected: Green's function `K = −(1/(m − 1))(1/a_{m+1})|x|^{1−m}`
of `ℝ^{m+1}` satisfies `Δ_{m+1}K = δ`, `m ≥ 2`; the printed `a_m`, `|x|^m` fail
(`section_3_green_printed`). -/
theorem section_3_green_fundamental {m : ℕ} (hm : 2 ≤ m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    ∫ y, ((-(1 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) * ‖y‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) *
      (Δ φ) y = φ 0 := by
  rw [show -(1 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) = -(poissonConst m / 2 / ((m : ℝ) - 1))
    by rw [← two_div_sphereAreaHS]; ring]; exact integral_greenKernel_mul_laplacian hm φ

/-- **[BDeBDeS11, §3], p. 2**: in `ℝ₊^{m+1}`, `K(x₀, x̲) = ½A₀ = −(1/(m − 1))(1/a_{m+1})
|x|^{1−m}`, `|x|² = x₀² + |x̲|²`, `m ≥ 2`. -/
theorem section_3_green {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    (2⁻¹ : ℂ) * chainKernelA 0 (x, t) = ((-(1 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) *
      (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rw [chainKernelA_zero_eq hm ht x, ← two_div_sphereAreaHS]; push_cast; ring

/-- **[BDeBDeS11, §3], p. 2**: the generalized Cauchy–Riemann system `∂_{x₀}K + ∂L = 0`,
`∂_{x₀}L + ∂K = 0` in `ℝ₊^{m+1}`, `m ≥ 2`. -/
theorem section_3_cauchy_riemann {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q (0, 1) +
        spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) q = 0 ∧
      fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) q (0, 1) +
        spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q = 0 := by
  simpa [mul_smul_comm] using cauchyRiemann_chainKernel (k := 0) (by omega) (by omega)
    ((2⁻¹ : ℂ) • ChainCoeff.a) hq

/-- **[BDeBDeS11, §3], p. 2**: `K + ē₀L` is monogenic in `ℝ₊^{m+1}`, `m ≥ 2`. -/
theorem section_3_monogenic {m : ℕ} (hm : 2 ≤ m) :
    IsMonogenicHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a + (2⁻¹ : ℂ) • ChainCoeff.e0b))
      {q | 0 < q.2} := by
  rw [← ChainCoeff.c_eq]; exact isMonogenicHS_chainKernel_c (by omega) (by omega)

/-- **[BDeBDeS11, §3], p. 2**: `F_m(v) = ∫₀^v η^{m−1}(1 + η²)^{−(m+1)/2} dη =
(v^m/m) ₂F₁(m/2, (m + 1)/2; m/2 + 1; −v²)`, on the disc of convergence, `0 ≤ v < 1`. -/
theorem section_3_F {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    upPotF m v = ∫ η in (0 : ℝ)..v, η ^ (m - 1) * (1 + η ^ 2) ^ (-((m : ℝ) + 1) / 2) ∧
      upPotF m v = v ^ m / m *
        ordinaryHypergeometric ((m : ℝ) / 2) (((m : ℝ) + 1) / 2) ((m : ℝ) / 2 + 1) (-v ^ 2) :=
  ⟨rfl, by rw [upPotF_eq_hypergeometric hm hv hv1, ordinaryHypergeometric,
    ordinaryHypergeometricSeries_symm, ← ordinaryHypergeometric]⟩

/-- **[BDeBDeS11, §3], p. 2**, for every `v ≥ 0`, the printed `₂F₁` read in Pfaff's form:
`F_m(v) = (v^m/(m(1 + v²)^{m/2})) ₂F₁(1/2, m/2; m/2 + 1; v²/(1 + v²))`. -/
theorem section_3_F_pfaff {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : 0 ≤ v) :
    upPotF m v = v ^ m / (m * √(1 + v ^ 2) ^ m) *
      ordinaryHypergeometric (1 / 2 : ℝ) ((m : ℝ) / 2) ((m : ℝ) / 2 + 1) (v ^ 2 / (1 + v ^ 2)) :=
  upPotF_eq_hypergeometric_pfaff hm hv

/-- **[BDeBDeS11, §3], p. 2**: `L(x₀, x̲) = (1/a_{m+1})(x̲/|x̲|^m)F_m(|x̲|/x₀)`, in each coordinate,
`x̲ ≠ 0`, `m ≥ 2`. -/
theorem section_3_L {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    (2⁻¹ : ℂ) * chainKernelB 0 j (x, t) =
      ((1 / sphereAreaHS m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) : ℝ) : ℂ) := by
  rw [chainKernelB_zero_eq hm ht j hx, ← two_div_sphereAreaHS]; push_cast; ring

/-- **[BDeBDeS11, §3], p. 2**: `L` is well defined for `x̲ = 0`: the closed form tends to `0` as
`x̲ → 0`, the value of `L(x₀, 0)`, `x₀ > 0`. -/
theorem section_3_L_zero {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin m) =>
      1 / sphereAreaHS m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t)) (𝓝[≠] 0) (𝓝 0) ∧
      (2⁻¹ : ℂ) * chainKernelB 0 j ((0 : EuclideanSpace ℝ (Fin m)), t) = 0 :=
  ⟨tendsto_mul_upPotF_div_nhdsNE (by omega) _ ht j, by rw [chainKernelB_zero_point, mul_zero]⟩

/-- **[BDeBDeS11, §3], p. 2**: `F̃_m(u) = ∫₀^u (1 + ξ²)^{−(m+1)/2} dξ =
u ₂F₁(1/2, (m + 1)/2; 3/2; −u²)`, on the disc of convergence, `0 ≤ u < 1`. -/
theorem section_3_Ft (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    upPotFt m u = ∫ ξ in (0 : ℝ)..u, (1 + ξ ^ 2) ^ (-((m : ℝ) + 1) / 2) ∧
      upPotFt m u = u * ordinaryHypergeometric (1 / 2 : ℝ) (((m : ℝ) + 1) / 2) (3 / 2) (-u ^ 2) :=
  ⟨rfl, upPotFt_eq_hypergeometric m hu hu1⟩

/-- **[BDeBDeS11, §3], p. 2**: `L(x₀, x̲) = (1/a_{m+1})(x̲/|x̲|^m)((√π/2)Γ(m/2)/Γ((m + 1)/2) −
F̃_m(x₀/|x̲|))`, in each coordinate, `x̲ ≠ 0`, `m ≥ 2`. -/
theorem section_3_L_alternative {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    (2⁻¹ : ℂ) * chainKernelB 0 j (x, t) = ((1 / sphereAreaHS m * (x j / ‖x‖ ^ m) *
      (√Real.pi / 2 * Real.Gamma ((m : ℝ) / 2) / Real.Gamma (((m : ℝ) + 1) / 2) -
        upPotFt m (t / ‖x‖)) : ℝ) : ℂ) := by
  rw [chainKernelB_zero_eq_upPotFt hm ht j hx, ← two_div_sphereAreaHS, upPotFInf]; push_cast; ring

/-- **[BDeBDeS11, §3], p. 2**: for `x̲ ≠ 0`, `l(x̲) = lim_{x₀→0+} L(x₀, x̲) = ½(1/a_m)x̲/|x̲|^m`,
pointwise, in each coordinate. -/
theorem section_3_l_pointwise {m : ℕ} (hm : 2 ≤ m) (j : Fin m) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ≠ 0) :
    Tendsto (fun t => (2⁻¹ : ℂ) * chainKernelB 0 j (x, t)) (𝓝[>] 0)
      (𝓝 ((2⁻¹ : ℂ) * ((1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) *
        (x j / ‖x‖ ^ m) : ℝ) : ℂ))) :=
  (tendsto_chainKernelB_zero_boundary' hm j hx).const_mul _

/-- **[BDeBDeS11, §3], p. 2**: `l = lim_{x₀→0+} L` as distributions, the vector distribution with
coordinates `½(1/a_m)xⱼ/|x̲|^m`, `m ≥ 2`. -/
theorem section_3_l {m : ℕ} (hm : 2 ≤ m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b) (x, t)) *
      φ x) (𝓝[>] 0) (𝓝 (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b) ℓ φ)) ∧
      chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b) ℓ = (2⁻¹ : ℂ) • vectorCl m (chainDistB 0 0) ℓ :=
  ⟨tendsto_integral_chainKernel (by omega) _ ℓ φ, by rw [chainDist_smul, chainDist_b]⟩

/-- **[BDeBDeS11, §3], p. 2**: the coordinates of `l` are the functions
`½(1/a_m)xⱼ/|x̲|^m`, `m ≥ 2`. -/
theorem section_3_l_function {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    IsFunctionDist ((2⁻¹ : ℂ) • chainDistB (m := m) 0 0 j) fun x =>
      ((1 / 2 * (1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) *
        (x j / ‖x‖ ^ m) : ℝ) : ℂ) :=
  ((isFunctionDist_chainDistB_zero_zero hm j).smul _).congr_ae (ae_of_all _ fun x => by
    push_cast; ring)

/-- **[BDeBDeS11, §3], p. 2**: `l` is, up to `−½`, the fundamental solution of `∂`:
`−∂l = ½δ` (§5: `∂l = −½δ`), `m ≥ 2`. -/
theorem section_3_l_fundamental {m : ℕ} (hm : 2 ≤ m) :
    (fun ℓ => -chainDiracDist (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) ℓ) =
      chainDist m (-1) 0 ((2⁻¹ : ℂ) • ChainCoeff.a) :=
  neg_chainDiracDist_chainDist_eq (by omega) (by omega) (by norm_num) le_rfl
    (by rw [mul_smul_comm, ChainCoeff.b_mul_b])

/-- **[BDeBDeS11, §3], p. 2**: `k = lim_{x₀→0+} K` as distributions, the scalar distribution
`½a₀`, `m ≥ 2`. -/
theorem section_3_k {m : ℕ} (hm : 2 ≤ m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a) (x, t)) *
      φ x) (𝓝[>] 0) (𝓝 (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a) ℓ φ)) ∧
      chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a) ℓ = (2⁻¹ : ℂ) • scalarCl m (chainDistA 0 0) ℓ :=
  ⟨tendsto_integral_chainKernel (by omega) _ ℓ φ, by rw [chainDist_smul, chainDist_a]⟩

/-- **[BDeBDeS11, §3], p. 2**: `k = −(1/(m − 1))(1/a_{m+1})Fp|x̲|^{1−m}`, the finite part of a
locally integrable function being the function, `m ≥ 2`. -/
theorem section_3_k_function {m : ℕ} (hm : 2 ≤ m) :
    IsFunctionDist ((2⁻¹ : ℂ) • chainDistA (m := m) 0 0) fun x =>
      ((-(1 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) * ‖x‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) :=
  ((isFunctionDist_chainDistA_zero_zero hm).smul _).congr_ae (ae_of_all _ fun x => by
    push_cast; ring)

/-- **[BDeBDeS11, §3], p. 3**: `k` is, up to `−½`, the operator `(−Δ)^{−1/2}`:
`k = −½(−Δ)^{−1/2}δ`, `(−Δ)^{−1/2}δ = K_{1/2}` (`chainDist_two_mul_a`), `m ≥ 2`. -/
theorem section_3_k_laplace {m : ℕ} (hm : 2 ≤ m) :
    chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a) =
      fun ℓ => (2⁻¹ : ℂ) • -powKernel m (-(2 * ((0 : ℤ) : ℂ) + 1)) 1 0 ℓ := funext fun ℓ => by
  have h := (chainDist_two_mul_a (m := m) (by omega) 0 (by omega)).2
  rw [mul_zero] at h; rw [chainDist_smul, h]

/-- **[BDeBDeS11, §3], p. 3**: `k` and `l` form a Hilbert pair: `H ∗ k = l`, `H ∗ l = k`. -/
theorem section_3_hilbert_pair {m : ℕ} (hm : 2 ≤ m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) :=
  hilbert_chainDist_smul (by omega) (by omega) _ le_rfl

/-! ### §4: downstream potentials -/

/-- **[BDeBDeS11, §4], p. 3**, corrected: the Cauchy kernel `C = ½P + ½ē₀Q` is monogenic in
`ℝ₊^{m+1}`; the printed `C = ½P + ½Q` fails (`section_4_C_printed`). -/
theorem section_4_C {m : ℕ} (hm : 0 < m) :
    IsMonogenicHS (chainKernel m (-1) ChainCoeff.c) {q | 0 < q.2} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        chainKernel m (-1) ChainCoeff.c q = (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.a q +
          (2⁻¹ : ℂ) • cliffordLift m (conjGenZeroOp m) (chainKernel m (-1) ChainCoeff.b q) :=
  ⟨isMonogenicHS_chainKernel_c hm (by omega), fun _ hq => by
    rw [chainKernel_c_eq (by omega) hq, chainKernel_e0b (by omega) hq]⟩

/-- **[BDeBDeS11, §4], p. 3**: `P = 2∂_{x₀}K = −2∂L`, `m ≥ 2`. -/
theorem section_4_P {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (2 : ℂ) • fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q (0, 1) =
        chainKernel m (-1) ChainCoeff.a q ∧
      (2 : ℂ) • -spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) q =
        chainKernel m (-1) ChainCoeff.a q :=
  (poisson_half_chainKernel (by omega) hq).1

/-- **[BDeBDeS11, §4], p. 3**: `Q = 2∂_{x₀}L = −2∂K`, `m ≥ 2`. -/
theorem section_4_Q {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (2 : ℂ) • fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) q (0, 1) =
        chainKernel m (-1) ChainCoeff.b q ∧
      (2 : ℂ) • -spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q =
        chainKernel m (-1) ChainCoeff.b q :=
  (poisson_half_chainKernel (by omega) hq).2

/-- **[BDeBDeS11, §4], p. 3**, corrected: `P = (2/a_{m+1})x₀/|x|^{m+1}`,
`Q = −(2/a_{m+1})x̲/|x|^{m+1}`, in each coordinate; the printed `2/a_m` fails
(`section_4_P_printed`, `section_4_Q_printed`). -/
theorem section_4_P_Q_closed {m : ℕ} {t : ℝ} (ht : 0 < t) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    chainKernelA (-1) (x, t) =
        ((2 / sphereAreaHS m * t / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-1) j (x, t) =
        ((-(2 / sphereAreaHS m * x j / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2)) : ℝ) : ℂ) :=
  chainKernel_neg_one_eq ht j x

/-- **[BDeBDeS11, §4], p. 3**: `lim_{x₀→0+} P = δ` and `lim_{x₀→0+} Q = H`. -/
theorem section_4_limits {m : ℕ} (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m (-1) ChainCoeff.a (x, t)) * φ x)
        (𝓝[>] 0) (𝓝 (chainDist m (-1) 0 ChainCoeff.a ℓ φ)) ∧
      Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m (-1) ChainCoeff.b (x, t)) * φ x)
        (𝓝[>] 0) (𝓝 (chainDist m (-1) 0 ChainCoeff.b ℓ φ)) :=
  ⟨tendsto_integral_chainKernel (by omega) _ ℓ φ, tendsto_integral_chainKernel (by omega) _ ℓ φ⟩

/-- **[BDeBDeS11, §4], p. 3**, corrected: the limits are `δ` and the Hilbert kernel
`H = −(2/a_{m+1})Pv x̲/|x̲|^{m+1}`, `Pv x̲/|x̲|^{m+1} = U*_{−m}`; the printed `2/a_m` fails
(`section_4_H_printed`). -/
theorem section_4_delta_H {m : ℕ} (hm : 0 < m) (j : Fin m) :
    chainDistA (m := m) (-1) 0 = TemperedDistribution.delta 0 ∧
      chainDistB (m := m) (-1) 0 j = ((-(2 / sphereAreaHS m) : ℝ) : ℂ) •
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ)) :=
  ⟨chainDistA_neg_one_zero_eq_delta hm, chainDistB_neg_one_zero hm j⟩

/-- **[BDeBDeS11, §4], p. 3**: `H[δ] = H ∗ δ = H`, `H[H] = H ∗ H = δ`. -/
theorem section_4_hilbert {m : ℕ} (hm : 0 < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-1) 0 ChainCoeff.a) (chainDist m (-1) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m (-1) 0 ChainCoeff.a) :=
  ⟨isBasisConvolution_chainDist_eq hm (by omega) (by omega) (by norm_num) (by omega) le_rfl le_rfl
    (add_zero 0) (ChainCoeff.mul_a _), isBasisConvolution_chainDist_eq hm (by omega) (by omega)
    (by norm_num) (by omega) le_rfl le_rfl (add_zero 0) ChainCoeff.b_mul_b⟩

/-- **[BDeBDeS11, §4], p. 3**: `C` is a monogenic potential of `C_{−2}`:
`D̄C = 2∂_{x₀}C = −2ē₀∂C = C_{−2}`. -/
theorem section_4_C_neg_two {m : ℕ} (hm : 0 < m) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    (2 : ℂ) • cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.c) q =
        chainKernel m (-2) ((2 : ℂ) ^ 1 • ChainCoeff.c) q ∧
      (2 : ℂ) • fderiv ℝ (chainKernel m (-1) ChainCoeff.c) q (0, 1) =
        chainKernel m (-2) ((2 : ℂ) ^ 1 • ChainCoeff.c) q ∧
      (2 : ℂ) • cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m (-1) ChainCoeff.c)
          q) =
        chainKernel m (-2) ((2 : ℂ) ^ 1 • ChainCoeff.c) q := by
  simpa [one_smul] using potential_chainKernel_pow_two_smul_c hm 0 hq

/-- **[BDeBDeS11, §4], p. 3**: `P` and `ē₀Q` are conjugate harmonic potentials of `C_{−2}`:
`D̄P = D̄(ē₀Q) = C_{−2}`. -/
theorem section_4_P_Q_potentials {m : ℕ} (hm : 0 < m) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    (2 : ℂ) • cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.a) q =
        chainKernel m (-2) ((2 : ℂ) • ChainCoeff.c) q ∧
      (2 : ℂ) • cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.e0b) q =
        chainKernel m (-2) ((2 : ℂ) • ChainCoeff.c) q :=
  ⟨two_smul_cauchyRiemannConjHS_chainKernel_eq hm (by omega) (by norm_num)
    (congrArg _ (ChainCoeff.mul_a _)) hq, two_smul_cauchyRiemannConjHS_chainKernel_eq hm
    (by omega) (by norm_num) (congrArg _ ChainCoeff.c_mul_e0b) hq⟩

/-- **[BDeBDeS11, §4], p. 3**: `C_{−k−1} = ½A_{−k−1} + ½ē₀B_{−k−1}`, `A_{−k−1} = C(−k − 1, 2ᵏa)`,
`ē₀B_{−k−1} = C(−k − 1, 2ᵏē₀h)`, `k = 0, 1, …` (`k = 1`: `C_{−2} = ½A_{−2} + ½ē₀B_{−2}`). -/
theorem section_4_real_imaginary {m : ℕ} (hm : 0 < m) (k : ℕ) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    chainKernel m (-1 - k) ((2 : ℂ) ^ k • ChainCoeff.c) q =
      (2⁻¹ : ℂ) • chainKernel m (-1 - k) ((2 : ℂ) ^ k • ChainCoeff.a) q +
        (2⁻¹ : ℂ) • chainKernel m (-1 - k) ((2 : ℂ) ^ k • ChainCoeff.e0b) q :=
  chainKernel_smul_c_eq (by omega) _ hq

/-- **[BDeBDeS11, §4], p. 3**: `½a_{−2} = lim ½A_{−2} = (2/a_{m+1})Fp|x̲|^{−m−1}`,
`½A_{−2} = A_{−2}`
of the chain. -/
theorem section_4_a_neg_two {m : ℕ} (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m (-2) ChainCoeff.a (x, t)) * φ x)
        (𝓝[>] 0) (𝓝 (chainDist m (-2) 0 ChainCoeff.a ℓ φ)) ∧
      chainDistA (m := m) (-2) 0 = ((2 / sphereAreaHS m : ℝ) : ℂ) •
        (radialNormalizer (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 1))⁻¹ •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 1) :=
  ⟨tendsto_integral_chainKernel (by omega) _ ℓ φ, chainDistA_neg_two_zero_eq_finitePart hm⟩

/-- **[BDeBDeS11, §4], p. 3**: `½b_{−2} = lim ½B_{−2} = −∂δ`. -/
theorem section_4_b_neg_two {m : ℕ} (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m (-2) ChainCoeff.b (x, t)) * φ x)
        (𝓝[>] 0) (𝓝 (chainDist m (-2) 0 ChainCoeff.b ℓ φ)) ∧
      (fun ℓ => -chainDiracDist (chainDist m (-1) 0 ChainCoeff.a) ℓ) =
        chainDist m (-2) 0 ChainCoeff.b :=
  ⟨tendsto_integral_chainKernel (by omega) _ ℓ φ, (neg_chainDiracDist_chainDist_abc hm (by omega)
    (by norm_num) le_rfl).1⟩

/-- **[BDeBDeS11, §4], p. 3**, corrected: `½a_{−2} = −∂H = −H∂` (`H ∗ (−∂δ)`), the Hilbert–Dirac
operator, `= −(−Δ)^{1/2}δ`; the printed `(−Δ)^{1/2}` fails (`section_4_laplace_half_printed`). -/
theorem section_4_hilbert_dirac {m : ℕ} (hm : 0 < m) :
    (fun ℓ => -chainDiracDist (chainDist m (-1) 0 ChainCoeff.b) ℓ) = chainDist m (-2) 0
        ChainCoeff.a ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-2) 0 ChainCoeff.b) (chainDist m (-2) 0 ChainCoeff.a) ∧
      chainDist m (-2) 0 ChainCoeff.a = fun ℓ => -powKernel m 1 1 0 ℓ :=
  chainDist_neg_two_a_eq_hilbertDirac hm

/-- **[BDeBDeS11, §4], p. 3**: `½a_{−2}`, `½b_{−2}` form a Hilbert pair:
`H[½a_{−2}] = ½b_{−2}`, `H[½b_{−2}] = ½a_{−2}`. -/
theorem section_4_hilbert_pair_neg_two {m : ℕ} (hm : 0 < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-2) 0 ChainCoeff.a) (chainDist m (-2) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-2) 0 ChainCoeff.b) (chainDist m (-2) 0 ChainCoeff.a) :=
  (fun h => ⟨h.1, h.2.1⟩) (hilbert_chainDist hm (by omega) (by norm_num) (by omega) le_rfl)

/-- **[BDeBDeS11, §4], p. 3**: for `k = 1, 2, …`, `C_{−k−1} = D̄C_{−k} = 2∂_{x₀}C_{−k} =
(−2ē₀∂)C_{−k}`, here at `C_{−n−1}`, `n = k − 1`, and `C_{−k−1}` is monogenic. -/
theorem section_4_recursion {m : ℕ} (hm : 0 < m) (n : ℕ) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    ((2 : ℂ) • cauchyRiemannConjHS (chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c)) q =
        chainKernel m (-1 - (n + 1 : ℕ)) ((2 : ℂ) ^ (n + 1) • ChainCoeff.c) q ∧
      (2 : ℂ) • fderiv ℝ (chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c)) q (0, 1) =
        chainKernel m (-1 - (n + 1 : ℕ)) ((2 : ℂ) ^ (n + 1) • ChainCoeff.c) q ∧
      (2 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (-spatialDiracHS (chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c)) q) =
        chainKernel m (-1 - (n + 1 : ℕ)) ((2 : ℂ) ^ (n + 1) • ChainCoeff.c) q) ∧
      IsMonogenicHS (chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c)) {q | 0 < q.2} :=
  ⟨potential_chainKernel_pow_two_smul_c hm n hq, isMonogenicHS_chainKernel_smul_c hm (by omega) _⟩

/-- **[BDeBDeS11, §4], p. 3**: `C_{−k−1} = D̄ᵏC = (2∂_{x₀})ᵏC = (−2ē₀∂)ᵏC`. -/
theorem section_4_iterates {m : ℕ} (hm : 0 < m) (k : ℕ) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    (fun F q => (2 : ℂ) • cauchyRiemannConjHS F q)^[k] (chainKernel m (-1) ChainCoeff.c) q =
        chainKernel m (-1 - k) ((2 : ℂ) ^ k • ChainCoeff.c) q ∧
      (fun F q => (2 : ℂ) • fderiv ℝ F q (0, 1))^[k] (chainKernel m (-1) ChainCoeff.c) q =
        chainKernel m (-1 - k) ((2 : ℂ) ^ k • ChainCoeff.c) q ∧
      (fun F q => (2 : ℂ) • cliffordLift m (conjGenZeroOp m) (-spatialDiracHS F q))^[k]
          (chainKernel m (-1) ChainCoeff.c) q = chainKernel m (-1 - k) ((2 : ℂ) ^ k • ChainCoeff.c)
              q :=
  ⟨iterate_two_smul_cauchyRiemannConjHS_chainKernel hm k hq,
    iterate_two_smul_fderiv_chainKernel_time hm k hq,
    iterate_two_smul_neg_conjGenZero_spatialDiracHS_chainKernel hm k hq⟩

/-- **[BDeBDeS11, §4 (i)–(iv)], pp. 3–4**: the limits `x₀ → 0+` of `½A_{−k−1}`, `½B_{−k−1}`
(`½A_{−k−1} = C(−k − 1, ½2ᵏa)`) are the distributions `½a_{−k−1}`, `½b_{−k−1}`. -/
theorem section_4_limits_downstream {m : ℕ} (hm : 0 < m) (k : ℕ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (X : ChainCoeff) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ
        (chainKernel m (-1 - k) ((2⁻¹ : ℂ) • (2 : ℂ) ^ k • X) (x, t)) * φ x)
      (𝓝[>] 0) (𝓝 (chainDist m (-1 - k) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ k • X) ℓ φ)) :=
  tendsto_integral_chainKernel (by omega) _ ℓ φ

/-- **[BDeBDeS11, §4 (i)–(ii)], pp. 3–4**: `½a_{−2l} = −2^{2l−2}∂^{2l−1}H`,
`½b_{−2l} = −2^{2l−2}∂^{2l−1}δ`, `l ≥ 1`, `−∂^{2l−1} = (−∂)^{2l−1}`. -/
theorem section_4_i_ii {m : ℕ} (hm : 0 < m) (l : ℕ) (hl : 1 ≤ l) :
    chainDist m (-(2 * (l : ℤ))) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ (2 * l - 1) • ChainCoeff.a) =
        (fun ℓ => (2 : ℂ) ^ (2 * l - 2) •
          (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[
            2 * l - 1] (chainDist m (-1) 0 ChainCoeff.b) ℓ) ∧
      chainDist m (-(2 * (l : ℤ))) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ (2 * l - 1) • ChainCoeff.b) =
        (fun ℓ => (2 : ℂ) ^ (2 * l - 2) •
          (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[
            2 * l - 1] (chainDist m (-1) 0 ChainCoeff.a) ℓ) :=
  (half_smul_chainDist_pow_eq_iterate hm l hl).1

/-- **[BDeBDeS11, §4 (iii)–(iv)], p. 4**: `½a_{−2l−1} = 2^{2l−1}∂^{2l}δ`,
`½b_{−2l−1} = 2^{2l−1}∂^{2l}H`, `l ≥ 1`, `∂^{2l} = (−∂)^{2l}`. -/
theorem section_4_iii_iv {m : ℕ} (hm : 0 < m) (l : ℕ) (hl : 1 ≤ l) :
    chainDist m (-(2 * (l : ℤ)) - 1) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ (2 * l) • ChainCoeff.a) =
        (fun ℓ => (2 : ℂ) ^ (2 * l - 1) •
          (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[
            2 * l] (chainDist m (-1) 0 ChainCoeff.a) ℓ) ∧
      chainDist m (-(2 * (l : ℤ)) - 1) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ (2 * l) • ChainCoeff.b) =
        (fun ℓ => (2 : ℂ) ^ (2 * l - 1) •
          (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[
            2 * l] (chainDist m (-1) 0 ChainCoeff.b) ℓ) :=
  (half_smul_chainDist_pow_eq_iterate hm l hl).2

/-- **[BDeBDeS11, §4 (iii)–(iv)], p. 4**: `∂^{2l}δ = (−Δ)ˡδ`, `∂^{2l}H = (−Δ)ˡH`:
`a_{−2l−1} = (−Δ)ˡδ`, `b_{−2l−1} = (−Δ)ˡH`. -/
theorem section_4_iii_iv_laplace {m : ℕ} (hm : 0 < m) (l : ℕ) :
    chainDist m (-(2 * (l : ℤ)) - 1) 0 ChainCoeff.a = powKernel m (2 * l) 1 0 ∧
      chainDist m (-(2 * (l : ℤ)) - 1) 0 ChainCoeff.b = powKernel m (2 * l) 0 1 :=
  chainDist_neg_two_mul_sub_one_eq_powKernel hm l

/-- **[BDeBDeS11, §4], p. 4**: the Hilbert pairs `H[½a_{−k−1}] = ½b_{−k−1}`. -/
theorem section_4_hilbert_pairs {m : ℕ} (hm : 0 < m) (k : ℕ) (r : ℂ) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
      (chainDist m (-1 - k) 0 (r • ChainCoeff.a)) (chainDist m (-1 - k) 0 (r • ChainCoeff.b)) :=
  (hilbert_chainDist_smul hm (by omega) r le_rfl).1

/-! ### §5: upstream potentials -/

/-- **[BDeBDeS11, §5], p. 4**: `D̄K = D̄(ē₀L) = C`, `m ≥ 2`. -/
theorem section_5_K_L {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (2 : ℂ) • cauchyRiemannConjHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q =
        chainKernel m (-1) ChainCoeff.c q ∧
      (2 : ℂ) • cauchyRiemannConjHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.e0b)) q =
        chainKernel m (-1) ChainCoeff.c q :=
  (upstream_C_zero (by omega) hq).1

/-- **[BDeBDeS11, §5], p. 4**: `C₀ = ½K + ½ē₀L` is a monogenic potential of `C`:
`D̄C₀ = 2∂_{x₀}C₀ = −2ē₀∂C₀ = C`, `m ≥ 2`. -/
theorem section_5_C_zero {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (2 : ℂ) • cauchyRiemannConjHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c)) q =
        chainKernel m (-1) ChainCoeff.c q ∧
      (2 : ℂ) • fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c)) q (0, 1) =
        chainKernel m (-1) ChainCoeff.c q ∧
      (2 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (-spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c)) q) =
        chainKernel m (-1) ChainCoeff.c q :=
  (upstream_C_zero (by omega) hq).2

/-- **[BDeBDeS11, §5], p. 4**: `C₀ = ½K + ½ē₀L` is monogenic in `ℝ₊^{m+1}`, `m ≥ 2`. -/
theorem section_5_C_zero_monogenic {m : ℕ} (hm : 2 ≤ m) :
    IsMonogenicHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c)) {q | 0 < q.2} :=
  isMonogenicHS_chainKernel_smul_c (by omega) (by omega) _

/-- **[BDeBDeS11, §5], p. 4**: `k`, `l` are Dirac primitives of the limits of the Poisson
kernels: `−∂k = ½H`, `−∂l = ½δ` (`∂k = −½H`, `∂l = −½δ`), `m ≥ 2`. -/
theorem section_5_primitives {m : ℕ} (hm : 2 ≤ m) :
    (fun ℓ => -chainDiracDist (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) ℓ) =
        chainDist m (-1) 0 ((2⁻¹ : ℂ) • ChainCoeff.b) ∧
      (fun ℓ => -chainDiracDist (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) ℓ) =
        chainDist m (-1) 0 ((2⁻¹ : ℂ) • ChainCoeff.a) :=
  ⟨neg_chainDiracDist_chainDist_eq (by omega) (by omega) (by norm_num) le_rfl (by rw
      [mul_smul_comm, ChainCoeff.mul_a]),
    section_3_l_fundamental hm⟩

/-- **[BDeBDeS11, §5], p. 4**: the definitions `A₁ = K ∗ k = L ∗ l`, `B₁ = K ∗ l = L ∗ k`,
genuine convolutions at every `x₀ > 0`, `m ≥ 3`. -/
theorem section_5_definitions {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ((2⁻¹ : ℂ) •
        ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 1 t ((4⁻¹ : ℂ) • ChainCoeff.a)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ((2⁻¹ : ℂ) •
          ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 1 t ((4⁻¹ : ℂ) • ChainCoeff.a))) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ((2⁻¹ : ℂ) •
        ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 1 t ((4⁻¹ : ℂ) • ChainCoeff.b)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ((2⁻¹ : ℂ) •
          ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 1 t ((4⁻¹ : ℂ) • ChainCoeff.b)))
            :=
  isBasisConvolution_chainDist_zero_half (by omega) ht.le

/-- **[BDeBDeS11, §5 (i)], p. 4**: `∂_{x₀}A₁ = ½K`, `∂_{x₀}K = ½P` and `½P ∗ k = ½K`, `m ≥ 3`. -/
theorem section_5_i {m : ℕ} (hm : 3 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.a)) q (0, 1) =
        (2⁻¹ : ℂ) • chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a) q ∧
      fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q (0, 1) =
        (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.a q ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) q.2 ((2⁻¹ : ℂ) •
          ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 0 q.2 ((4⁻¹ : ℂ) • ChainCoeff.a))
            :=
  (upstream_half_chainKernel (by omega) hq).1

/-- **[BDeBDeS11, §5 (ii)], p. 4**: `−∂A₁ = ½L`, `−∂K = ½Q` and `½Q ∗ k = ½L`, `m ≥ 3`. -/
theorem section_5_ii {m : ℕ} (hm : 3 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    -spatialDiracHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.a)) q =
        (2⁻¹ : ℂ) • chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b) q ∧
      -spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q =
        (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.b q ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) q.2 ((2⁻¹ : ℂ) •
          ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 0 q.2 ((4⁻¹ : ℂ) • ChainCoeff.b))
            :=
  (upstream_half_chainKernel (by omega) hq).2.1

/-- **[BDeBDeS11, §5 (iii)], p. 4**: `∂_{x₀}B₁ = ½L` and `½P ∗ l = ½L`, `m ≥ 3`. -/
theorem section_5_iii {m : ℕ} (hm : 3 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.b)) q (0, 1) =
        (2⁻¹ : ℂ) • chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b) q ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) q.2 ((2⁻¹ : ℂ) •
          ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 0 q.2 ((4⁻¹ : ℂ) • ChainCoeff.b))
            :=
  (upstream_half_chainKernel (by omega) hq).2.2.1

/-- **[BDeBDeS11, §5 (iv)], p. 4**: `−∂B₁ = ½K` and `½Q ∗ l = ½K`, `m ≥ 3`. -/
theorem section_5_iv {m : ℕ} (hm : 3 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    -spatialDiracHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.b)) q =
        (2⁻¹ : ℂ) • chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a) q ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) q.2 ((2⁻¹ : ℂ) •
          ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 0 q.2 ((4⁻¹ : ℂ) • ChainCoeff.a))
            :=
  (upstream_half_chainKernel (by omega) hq).2.2.2

/-- **[BDeBDeS11, §5], p. 4**: `C₁ = ½A₁ + ½ē₀B₁` is a monogenic potential of `C₀`:
`D̄C₁ = 2∂_{x₀}C₁ = −2ē₀∂C₁ = C₀`, `m ≥ 3`. -/
theorem section_5_C_one {m : ℕ} (hm : 3 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    IsMonogenicHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.c)) {q | 0 < q.2} ∧
    (2 : ℂ) • cauchyRiemannConjHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.c)) q =
        chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c) q ∧
      (2 : ℂ) • fderiv ℝ (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.c)) q (0, 1) =
        chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c) q ∧
      (2 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (-spatialDiracHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.c)) q) =
        chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c) q :=
  ⟨isMonogenicHS_chainKernel_smul_c (by omega) (by omega) _, upstream_C_one (by omega) hq⟩

/-- **[BDeBDeS11, §5], p. 4**: `½a₁ = lim_{x₀→0+} ½A₁`, `½b₁ = lim_{x₀→0+} ½B₁`
(`½A₁ = C(1, ½¼a)`), `m ≥ 3`. -/
theorem section_5_limits {m : ℕ} (hm : 3 ≤ m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ
        (chainKernel m 1 ((2⁻¹ : ℂ) • (4⁻¹ : ℂ) • ChainCoeff.a) (x, t)) * φ x)
        (𝓝[>] 0) (𝓝 (chainDist m 1 0 ((2⁻¹ : ℂ) • (4⁻¹ : ℂ) • ChainCoeff.a) ℓ φ)) ∧
      Tendsto (fun t => ∫ x, cliffordEvalC ℓ
        (chainKernel m 1 ((2⁻¹ : ℂ) • (4⁻¹ : ℂ) • ChainCoeff.b) (x, t)) * φ x)
        (𝓝[>] 0) (𝓝 (chainDist m 1 0 ((2⁻¹ : ℂ) • (4⁻¹ : ℂ) • ChainCoeff.b) ℓ φ)) :=
  ⟨tendsto_integral_chainKernel (by omega) _ ℓ φ, tendsto_integral_chainKernel (by omega) _ ℓ φ⟩

/-- **[BDeBDeS11, §5], p. 4**: `a₁ = k ∗ k = l ∗ l`, `b₁ = k ∗ l = l ∗ k` (`a₁ = D(1, 0, ¼a)`,
`b₁ = D(1, 0, ¼h)`), `m ≥ 3`. -/
theorem section_5_convolutions {m : ℕ} (hm : 3 ≤ m) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ((2⁻¹ : ℂ) •
        ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 1 0 ((4⁻¹ : ℂ) • ChainCoeff.a)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ((2⁻¹ : ℂ) •
          ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 1 0 ((4⁻¹ : ℂ) • ChainCoeff.a))) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ((2⁻¹ : ℂ) •
        ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 1 0 ((4⁻¹ : ℂ) • ChainCoeff.b)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ((2⁻¹ : ℂ) •
          ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 1 0 ((4⁻¹ : ℂ) • ChainCoeff.b)))
            :=
  isBasisConvolution_chainDist_zero_half (by omega) le_rfl

/-- **[BDeBDeS11, §5], p. 4**: `½a₁ = (1/8)(1/a_m)(1/(m − 2))|x̲|^{2−m}`, the scalar coordinate
`(1/8)a₁` of the chain, `m ≥ 3`. -/
theorem section_5_a_one {m : ℕ} (hm : 3 ≤ m) :
    IsFunctionDist ((2⁻¹ * 4⁻¹ : ℂ) • chainDistA (m := m) 1 0) fun x =>
      ((1 / 8 * (1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) *
        (1 / ((m : ℝ) - 2)) * ‖x‖ ^ (2 - (m : ℝ)) : ℝ) : ℂ) :=
  ((isFunctionDist_chainDistA_one_zero hm).smul _).congr_ae (ae_of_all _ fun x => by
    push_cast; ring)

/-- **[BDeBDeS11, §5], p. 4**: `½b₁ = −(1/4)(1/a_{m+1})(1/(m − 1))x̲/|x̲|^{m−1}`, in each
coordinate, `m ≥ 3`. -/
theorem section_5_b_one {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    IsFunctionDist ((2⁻¹ * 4⁻¹ : ℂ) • chainDistB (m := m) 1 0 j) fun x =>
      ((-(1 / 4) * (1 / sphereAreaHS m) * (1 / ((m : ℝ) - 1)) * (x j / ‖x‖ ^ (m - 1)) : ℝ) : ℂ) :=
  ((isFunctionDist_chainDistB_one_zero hm j).smul _).congr_ae (ae_of_all _ fun x => by
    push_cast; ring)

/-- **[BDeBDeS11, §5], p. 4**: the Hilbert pair `H[a₁] = H ∗ a₁ = b₁`, `H[b₁] = a₁`, `m ≥ 3`. -/
theorem section_5_hilbert_pair {m : ℕ} (hm : 3 ≤ m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 1 0 ((4⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 1 0 ((4⁻¹ : ℂ) • ChainCoeff.b)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 1 0 ((4⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 1 0 ((4⁻¹ : ℂ) • ChainCoeff.a)) :=
  hilbert_chainDist_smul (by omega) (by omega) _ le_rfl

/-- **[BDeBDeS11, §5], p. 4**: `a₁` is, up to the constant `4`, the fundamental solution of the
Laplace operator of `ℝᵐ`: `4a₁ = (−Δ)^{−1}δ = K₁` and `(−∂)²(4a₁) = −Δ(4a₁) = δ`, `m ≥ 3`. -/
theorem section_5_a_one_fundamental {m : ℕ} (hm : 3 ≤ m) :
    chainDist m (2 * 1 - 1) 0 ChainCoeff.a = powKernel m (-(2 * ((1 : ℤ) : ℂ))) 1 0 ∧
      (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[2 * 1]
        (chainDist m (2 * (1 : ℕ) - 1) 0 ChainCoeff.a) = chainDist m (-1) 0 ChainCoeff.a :=
  ⟨(chainDist_two_mul_sub_one_a (by omega) 1 (by omega)).2,
    (iterate_neg_chainDiracDist_two_mul_sub_one 1 (by omega)).1⟩

/-- **[BDeBDeS11, §5], p. 4**: `A₁ = ½(1/(m − 1))(1/a_{m+1})|x̲|^{2−m}F_{m−2}(|x̲|/x₀)`, `x̲ ≠ 0`,
`m ≥ 3`. -/
theorem section_5_A_one {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ≠ 0) :
    (4⁻¹ : ℂ) * chainKernelA 1 (x, t) = ((1 / 2 * (1 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) /
      ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) := by
  rw [chainKernelA_one_eq hm ht hx, ← two_div_sphereAreaHS]; push_cast; ring

/-- **[BDeBDeS11, §5], p. 4**: `A₁` is well defined for `x̲ = 0`: its closed form tends to
`(1/(2(m − 1)(m − 2)a_{m+1}))x₀^{2−m}` as `x̲ → 0`, `m ≥ 3`. -/
theorem section_5_A_one_zero {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin m) => 1 / 2 * (1 / ((m : ℝ) - 1)) *
      (1 / sphereAreaHS m) / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t)) (𝓝[≠] 0)
      (𝓝 (1 / 2 * (1 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) / (((m : ℝ) - 2) * t ^ (m - 2)))) :=
  tendsto_div_pow_mul_upPotF_nhdsNE hm _ ht

/-- **[BDeBDeS11, §5], p. 4**, corrected: `B₁ = ½(1/a_{m+1})x₀(x̲/|x̲|^m)F_m(|x̲|/x₀) −
½(1/a_{m+1})(1/(m − 1))x̲/|x|^{m−1}`, `|x|² = x₀² + |x̲|²`, in each coordinate, `x̲ ≠ 0`, `m ≥ 3`;
the printed `x̲/|x̲|^{m−1}` fails (`section_5_B_one_printed`). -/
theorem section_5_B_one {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    (4⁻¹ : ℂ) * chainKernelB 1 j (x, t) = ((1 / 2 * (1 / sphereAreaHS m) * t * (x j / ‖x‖ ^ m) *
      upPotF m (‖x‖ / t) - 1 / 2 * (1 / sphereAreaHS m) * (1 / ((m : ℝ) - 1)) * x j *
        (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rw [chainKernelB_one_eq hm ht j hx, ← two_div_sphereAreaHS]; push_cast; ring

/-- **[BDeBDeS11, §5], p. 4**: `B₁` is well defined for `x̲ = 0`: its closed form tends to `0` as
`x̲ → 0`, the value `B₁(x₀, 0) = 0`, `m ≥ 3`. -/
theorem section_5_B_one_zero {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin m) => 1 / 2 * (1 / sphereAreaHS m) * t *
      (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) - 1 / 2 * (1 / sphereAreaHS m) * (1 / ((m : ℝ) - 1)) *
        x j * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2)) (𝓝[≠] 0) (𝓝 0) ∧
      (4⁻¹ : ℂ) * chainKernelB 1 j ((0 : EuclideanSpace ℝ (Fin m)), t) = 0 :=
  ⟨tendsto_B_one_closedForm_nhdsNE (by omega) _ _ ht j, by rw [chainKernelB_zero_point, mul_zero]⟩

/-! ### Errata -/

/-- **[BDeBDeS11, §3], p. 2**, as printed: `K = −(1/(m − 1))(1/a_m)|x|^{−m}`. It fails at `m = 2`
(`section_3_green`: `a_{m+1}` and `|x|^{1−m}`). -/
theorem section_3_green_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 0 < t →
    ∀ x : EuclideanSpace ℝ (Fin m), (2⁻¹ : ℂ) * chainKernelA 0 (x, t) =
      ((-(1 / ((m : ℝ) - 1)) * (1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) *
        (t ^ 2 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) :=
  not_half_chainKernelA_zero_printed

/-- **[BDeBDeS11, §4], p. 3**, as printed: `C = ½P + ½Q`. It fails (`section_4_C`:
`C = ½P + ½ē₀Q`). -/
theorem section_4_C_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → chainKernel m (-1) ChainCoeff.c q =
      (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.a q + (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.b q
          :=
  not_chainKernel_neg_one_c_printed hm

/-- **[BDeBDeS11, §4], p. 3**, as printed: `P = (2/a_m)x₀/|x|^{m+1}`. It fails at `m = 2`
(`section_4_P_Q_closed`: `2/a_{m+1}`). -/
theorem section_4_P_printed : ¬ ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 < t →
    ∀ x : EuclideanSpace ℝ (Fin m), chainKernelA (-1) (x, t) =
      ((2 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * t /
        (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) :=
  not_chainKernelA_neg_one_printed

/-- **[BDeBDeS11, §4], p. 3**, as printed: `Q = −(2/a_m)x̲/|x|^{m+1}`. It fails at `m = 2`. -/
theorem section_4_Q_printed : ¬ ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 < t → ∀ j : Fin m,
    ∀ x : EuclideanSpace ℝ (Fin m), chainKernelB (-1) j (x, t) =
      ((-(2 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * x j /
        (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2)) : ℝ) : ℂ) :=
  not_chainKernelB_neg_one_printed

/-- **[BDeBDeS11, §4], p. 3**, as printed: `H = −(2/a_m)Pv x̲/|x̲|^{m+1}`. It fails at `m = 2`
(`section_4_delta_H`: `2/a_{m+1}`). -/
theorem section_4_H_printed : ¬ ∀ m : ℕ, 1 ≤ m → ∀ j : Fin m,
    chainDistB (m := m) (-1) 0 j = ((-(2 / (2 * Real.pi ^ ((m : ℝ) / 2) /
      Real.Gamma ((m : ℝ) / 2))) : ℝ) : ℂ) •
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ)) :=
  not_chainDistB_neg_one_printed

/-- **[BDeBDeS11, §4], p. 3**, as printed: `½a_{−2} = (−Δ)^{1/2}δ`. It fails
(`section_4_hilbert_dirac`: `½a_{−2} = −(−Δ)^{1/2}δ`). -/
theorem section_4_laplace_half_printed {m : ℕ} (hm : 0 < m) :
    chainDist m (-2) 0 ChainCoeff.a ≠ powKernel m 1 1 0 :=
  chainDist_neg_two_a_ne_laplaceHalf hm

/-- **[BDeBDeS11, §5], p. 4**, as printed: `B₁ = ½(1/a_{m+1})x₀(x̲/|x̲|^m)F_m(|x̲|/x₀) −
½(1/a_{m+1})(1/(m − 1))x̲/|x̲|^{m−1}`. It fails (`section_5_B_one`: `x̲/|x|^{m−1}`). -/
theorem section_5_B_one_printed {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    ¬ ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.1 ≠ 0 → 0 < q.2 → (4⁻¹ : ℂ) * chainKernelB 1 j q =
      ((1 / 2 * (1 / sphereAreaHS m) * (q.2 * q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) -
        1 / 2 * (1 / sphereAreaHS m) * (1 / ((m : ℝ) - 1)) * (q.1 j / ‖q.1‖ ^ (m - 1)) : ℝ) : ℂ) :=
  not_quarter_chainKernelB_one_printed hm j

end CliffordAnalysis.BDeBDeS11
