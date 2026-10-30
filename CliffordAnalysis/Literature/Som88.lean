/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.PlaneWaveSeries
public import CliffordAnalysis.GeneralizedPower.SommenRatioNegative
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal
public import CliffordAnalysis.GeneralizedPower.PlaneWaveNegativeInteger
public import CliffordAnalysis.GeneralizedPower.PlaneWaveNegativeLower
public import CliffordAnalysis.GeneralizedPower.PlaneWaveInteger
public import CliffordAnalysis.FunctionTheory.FunkHeckeIntegrable
public import CliffordAnalysis.Spherical.FunkHeckeContinuous
public import CliffordAnalysis.Spherical.MonogenicFunkHecke

/-!
# [Som88]: Plane wave decompositions of monogenic functions

F. Sommen, "Plane wave decompositions of monogenic functions," *Annales Polonici Mathematici*
49(1), 101–114, 1988.

The paper's results, each stated as the paper states it and proved by one declaration of the
library.  The paper's setting is the complex Clifford algebra `C_m`, `eᵢeⱼ + eⱼeᵢ = −2δᵢⱼ`, and
`x = x₀ + x⃗` in `R^{m+1}`, left monogenic meaning `(∂_{x₀} + D) f = 0` (p. 102); the library's is
the real `Cl_{0,n}` (`EuclideanCliffordAlgebra n`), `m = n`, points `(x₀, x⃗)` in
`ℝ × EuclideanPoint n`, left and right monogenic meaning `smoothCKDirac f = 0` and
`smoothCKRightDirac f = 0`, and `D` the spatial Dirac operator `smoothCKSpatialDirac`.  For a unit
vector `t`, `ψ_t` (`planeWaveHom t`) sends `i` to `−t`, so `ψ_t(f(⟨x⃗, t⟩ + i x₀))` is the paper's
`f₁(⟨x⃗, t⟩, x₀) − t f₂(⟨x⃗, t⟩, x₀)`; an inner spherical monogenic `Pₖ` of degree `k` is a
homogeneous monogenic polynomial `M` (`homogeneousMonogenicSubmodule n k`), restricted to the
sphere by `sphereRestrictCoord n M`.  On `R^{m+1}_±` the branch `p^α_{±π/2}(t, x)` is
`ψ_t((⟨x⃗, t⟩ + i x₀)^α)` with the principal power, the two branches agreeing off `x₀ = 0`, so the
paper's `𝒞^±_α(Pₖ)` (Definition 2, p. 106) is `planeWaveIntegral n (fun z => z ^ α)
(sphereRestrictCoord n M)` on `±x₀ > 0` and `𝒮^±_α(Pₖ)` the same with the weight `t Pₖ(t)`
(`sphereMulWeight`).  The constants: `ω_{m−1} C_k(α) = λ_k(Re t^α)` and
`ω_{m−1} S_k(α) = λ_{k+1}(Im t^α)`, the Funk–Hecke coefficients
(`funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ α).re)`, …), `ω_{m−1} = σ(S^{n−2})`
(`(sphereMeasure (n - 1)).real univ`); at negative integers the entire continuations `C_k`, `S_k`
are `planeWaveConstRe n k` and `planeWaveConstIm n (k + 1)`.  The Cauchy integrals of
Definition 1 (iii): `ω_{m+1} Λ^+_{η,k} Pₖ` is `generalizedPowerIntegral η k M`,
`ω_{m+1} Λ^−_{η,k} Pₖ` is `generalizedPowerIntegralNeg η k M`, and
`ω_{m+1} σ_{m,k}(η) = betaHalf η ((n + 1)/2 + k)`.  In Lemma 1 the Legendre polynomial `P_{k,m}`
in `m ≥ 3` dimensions is `C_k^{(m−2)/2}(t)/C_k^{(m−2)/2}(1)` (`gegenbauerPolynomial`), in `m = 2`
dimensions the Chebyshev polynomial `T_k`, with `ω₁ = 2`.

Where the formal statement departs from the paper:

* `α` is real, the paper's complex `α`; the results on constants are for `n ≥ 2`, where `ω_{m−1}`
  is defined;
* in Lemma 1, `g` is real-valued and continuous, the paper's `g` complex-valued;
* Proposition 2 is stated at `x⃗ = ρξ`, `ρ > 0`, the restriction to `R^m` being the value at
  `(0, x⃗)`; there `p^α_{π/2}(t, x⃗)` is `ψ_t(⟨x⃗, t⟩^α)` with the principal power and
  `p^α_{−π/2}(t, x⃗)` is `ψ_t(\overline{⟨x⃗, t⟩^α})`, the library's `lowerPow α` on the real axis, so
  `𝒞^−_α(Pₖ)` and `𝒮^−_α(Pₖ)` are the plane-wave integrals of `lowerPow α`; Proposition 4 in the
  library's form: `ω_{m−1} C_k(k + 2s) = λ_k(t^{k+2s})` and
  `p_{k+2s,k,m}(x) Pₖ(ξ) = (−1)ˢ CK(x^{2s} Pₖ)`, the CK extension of its value `ρ^{k+2s} Pₖ(ξ)` on
  `x₀ = 0`, for `k + 2s > 0`, and `q_{k+2s+1,k,m}(x) Pₖ(ξ) = (−1)ˢ CK(x^{2s+1} Pₖ)`;
* the entireness of `C_k`, `S_k` (p. 109) is stated as the existence of entire `C`, `S` with
  `ω_{m−1} C(α) = λ_k(Re t^α)` and `ω_{m−1} S(α) = λ_{k+1}(Im t^α)` for real `α > −1`;
* the vanishing of Proposition 4 is stated on all of `R^{m+1}`, the plane-wave integrals of `zˡ`
  being entire in `x`, the same on `R^{m+1}_±`;
* the remark before Proposition 4 that `C_k(l) = 0` for `l < k` is stated without the paper's
  `k + l` even;
* Theorem 1 is solved for the plane-wave integral; on `R^{m+1}_−` it carries a minus sign: with
  `Λ^−_{η,k}` as printed in Definition 1 (iii), its scalar part at `k = 0`, `x₀ → 0⁻` is
  `−∫₀^∞ t^{η+1}/(t² + ρ²)^{(m+1)/2} dt / ω_{m+1} < 0`, while `𝒞^−_α(1)` tends to
  `ω_{m−1} C_0(α) ρ^α > 0` (Proposition 2), so the paper's lower sign holds only with the factor
  `−1/ω_{m+1}` in `Λ^−`, as [DSS92, III.4.3] defines it (README errata);
* Theorem 2 is stated as `D 𝒞_{α+1} = (α + 1) 𝒮_α` and `D 𝒮_{α+1} = −(α + 1) 𝒞_α`, off `x₀ = 0`,
  for every continuous weight `h` in place of `Pₖ`;
* the Gamma forms of `C_k(α)`, `S_k(α)` on p. 109 are stated for `α > k − 1`, where no Gamma
  argument is a pole, and the ratio `C_k(α)/S_k(α)` there as `σ(η + 1) S_k(α) = σ(η) C_k(α)` for
  `k − 1 < α < k`; the identity of p. 108 for the range of Theorem 1, `−1 < α < 0`;
* Lemma 2 (i) is stated for every `l ∈ ℕ`;
* Theorem 3 is stated for every `n ≥ 2`: the paper states (i) for `m` even and (ii) for `m` odd.
  Its `q_{−l,k,m} Pₖ(ξ)` is `planeWaveOuterNeg n s M`, `−J[(−1)ˢ CK(x^{2s} Pₖ)]`, and its
  `p_{−l−1,k,m} Pₖ(ξ)` is `planeWaveInnerNeg n s M`, `J[(−1)ˢ CK(x^{2s+1} Pₖ)]`; the second formula
  of (i) carries the sign `±`, which the paper does not print (README errata);
* Corollary 1 of p. 111 is stated off `x₀ = 0` in both parts: in (ii) the paper writes `R^{m+1}`,
  where at `x₀ = 0` the integrand is not integrable; `ω_{m+1} = σ(S^m)`
  (`(sphereMeasure (n + 1)).real univ`), the weight `t` is `sphereMulWeight 1`;
* not restated, because the library cannot yet express them in the paper's terms: the
  hyperfunction boundary values of p. 104, which need hyperfunctions; Definition 1 (i)–(ii) and
  Propositions 1 and 3 (pp. 106–107), the axial monogenics `p_{α,k,m}`, `q_{α,k,m}` on the half
  spaces `R^{m+1}_±` (the library has the generalized powers on the cones `{0 < ±x₀ < |x⃗|}` only),
  and with them the formulas of Proposition 4 in `p_{α,k,m}`, `q_{α,k,m}` (stated in the library's
  form above); the holomorphy of `𝒞^±_α(Pₖ)`, `𝒮^±_α(Pₖ)` in `α` (p. 109), which needs complex `α`
  and Clifford-valued functions holomorphic in it; §3 (pp. 111–113), the boundary values of the
  Cauchy integrals, Propositions 5 and 6 and the Hilbert–Riesz transforms, which need the
  plane-wave distributions `δ^{(l)}(⟨x⃗, t⟩)` and boundary values of monogenic functions as
  distributions; and the basis of the inner spherical monogenics after Proposition 4, which the
  paper quotes from its reference [13].

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25); the README's errors found in the
sources lists them with the corrected forms.

This file is [Som88]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Complex Set

namespace CliffordAnalysis.Som88

/-! ### §1: basic plane wave decompositions -/

/-- **[Som88, Lemma 1 (i)], p. 103**, `m ≥ 3`: for `x⃗ = ρξ ≠ 0`,
`∫ g(⟨x⃗, u⃗⟩) Pₖ(u⃗) dS_u = ω_{m−1} (∫_{−1}^{1} g(ρt) P_{k,m}(t) (1 − t²)^{(m−3)/2} dt) Pₖ(ξ)`. -/
theorem lemma_1_i {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (hg : Continuous g) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sphereIntegral (fun u : unitSphere n =>
        g (inner ℝ x (u : EuclideanSpace ℝ (Fin n))) • sphereRestrict n M u) =
      ((sphereMeasure (n - 1)).real univ *
          ∫ t in (-1 : ℝ)..1, g (‖x‖ * t) *
            ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
              (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) •
        sphereRestrict n M (unitSphereNormalize hx) := by
  rw [← funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn hn (by fun_prop),
    ← sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic (by fun_prop) hM]
  congr! 3; simp [unitSphereNormalize, inner_smul_right, real_inner_comm, norm_ne_zero_iff.2 hx]

/-- **[Som88, Lemma 1 (ii)], p. 103**, `m ≥ 3`: for `x⃗ = ρξ ≠ 0`,
`∫ g(⟨x⃗, u⃗⟩) u⃗ Pₖ(u⃗) dS_u = ω_{m−1} (∫_{−1}^{1} g(ρt) P_{k+1,m}(t) (1 − t²)^{(m−3)/2} dt) ξ Pₖ(ξ)`. -/
theorem lemma_1_ii {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (hg : Continuous g) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sphereIntegral (fun u : unitSphere n =>
        g (inner ℝ x (u : EuclideanSpace ℝ (Fin n))) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n u) *
            sphereRestrict n M u)) =
      ((sphereMeasure (n - 1)).real univ *
          ∫ t in (-1 : ℝ)..1, g (‖x‖ * t) *
            ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) (k + 1)).eval t /
              (gegenbauerPolynomial (((n : ℝ) - 2) / 2) (k + 1)).eval 1) *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n)
            (euclideanSpaceEquiv n (unitSphereNormalize hx)) *
          sphereRestrict n M (unitSphereNormalize hx)) := by
  rw [← funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn hn (by fun_prop),
    ← sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic (by fun_prop) hM]
  congr! 4; simp [unitSphereNormalize, inner_smul_right, real_inner_comm, norm_ne_zero_iff.2 hx]

/-- **[Som88, Lemma 1 (i)], p. 103**, `m = 2`: for `x⃗ = ρξ ≠ 0`,
`∫ g(⟨x⃗, u⃗⟩) Pₖ(u⃗) dS_u = 2 (∫_{−1}^{1} g(ρt) T_k(t) (1 − t²)^{−1/2} dt) Pₖ(ξ)`. -/
theorem lemma_1_i_two {g : ℝ → ℝ} (hg : Continuous g) {k : ℕ} {M : CliffordPolynomial 2}
    (hM : M ∈ homogeneousMonogenicSubmodule 2 k) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    sphereIntegral (fun u : unitSphere 2 =>
        g (inner ℝ x (u : EuclideanSpace ℝ (Fin 2))) • sphereRestrict 2 M u) =
      (2 * ∫ t in (-1 : ℝ)..1, g (‖x‖ * t) * (Polynomial.Chebyshev.T ℝ k).eval t *
          (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) •
        sphereRestrict 2 M (unitSphereNormalize hx) := by
  rw [← funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn (by fun_prop),
    ← sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic (by fun_prop) hM]
  congr! 3; simp [unitSphereNormalize, inner_smul_right, real_inner_comm, norm_ne_zero_iff.2 hx]

/-- **[Som88, Lemma 1 (ii)], p. 103**, `m = 2`: for `x⃗ = ρξ ≠ 0`,
`∫ g(⟨x⃗, u⃗⟩) u⃗ Pₖ(u⃗) dS_u = 2 (∫_{−1}^{1} g(ρt) T_{k+1}(t) (1 − t²)^{−1/2} dt) ξ Pₖ(ξ)`. -/
theorem lemma_1_ii_two {g : ℝ → ℝ} (hg : Continuous g) {k : ℕ} {M : CliffordPolynomial 2}
    (hM : M ∈ homogeneousMonogenicSubmodule 2 k) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    sphereIntegral (fun u : unitSphere 2 =>
        g (inner ℝ x (u : EuclideanSpace ℝ (Fin 2))) •
          (CliffordAlgebra.ι (euclideanQuadraticForm 2) (euclideanSpaceEquiv 2 u) *
            sphereRestrict 2 M u)) =
      (2 * ∫ t in (-1 : ℝ)..1, g (‖x‖ * t) * (Polynomial.Chebyshev.T ℝ (k + 1)).eval t *
          (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) •
        (CliffordAlgebra.ι (euclideanQuadraticForm 2)
            (euclideanSpaceEquiv 2 (unitSphereNormalize hx)) *
          sphereRestrict 2 M (unitSphereNormalize hx)) := by
  rw [← Nat.cast_succ, ← funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn (by fun_prop),
    ← sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic (by fun_prop) hM]
  congr! 4; simp [unitSphereNormalize, inner_smul_right, real_inner_comm, norm_ne_zero_iff.2 hx]

/-- **[Som88, §1], pp. 103–104**: for `g₁ + i g₂` holomorphic and every `t ∈ R^m`, `t ≠ 0`, the plane
wave `g₁(⟨x⃗, t⟩, x₀|t|) − (t/|t|) g₂(⟨x⃗, t⟩, x₀|t|)` is left monogenic (p. 103) and right
monogenic (p. 104). -/
theorem plane_wave_monogenic {n : ℕ} {t : EuclideanSpace ℝ (Fin n)} (ht : t ≠ 0) {f : ℂ → ℂ}
    {p : ℝ × EuclideanPoint n}
    (hf : DifferentiableAt ℂ f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p)) :
    smoothCKDirac (fun q => planeWaveHom (unitSphereNormalize ht)
        (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q))) p = 0 ∧
      smoothCKRightDirac (fun q => planeWaveHom (unitSphereNormalize ht)
        (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q))) p = 0 :=
  ⟨smoothCKDirac_monogenicPlaneWave_of_ne_zero ht hf,
    smoothCKRightDirac_monogenicPlaneWave_of_ne_zero ht hf⟩

/-- **[Som88, §1], p. 105**: the plane wave generalized power `p^α_θ(t, x)`, for `α ∉ ℤ`, is left and
right monogenic off its cut `arg_θ(t, x) = θ − π`. -/
theorem plane_wave_power_monogenic {n : ℕ} {t : EuclideanSpace ℝ (Fin n)} (ht : t ≠ 0) (α : ℂ)
    (θ : ℝ) {p : ℝ × EuclideanPoint n}
    (hp : Complex.exp (-(θ * I)) * planeWaveArg ht p ∈ slitPlane) :
    smoothCKDirac (planeWavePow ht α θ) p = 0 ∧ smoothCKRightDirac (planeWavePow ht α θ) p = 0 :=
  smoothCKDirac_planeWavePow ht α θ hp

/-- **[Som88, §1], p. 105**: for integer `k`, `pᵏ(t, x) = p^k_θ(t, x) = (⟨x⃗, t⟩ − x₀ t)ᵏ`; here
`k ∈ ℕ`. -/
theorem plane_wave_power_natCast {n : ℕ} {t : EuclideanSpace ℝ (Fin n)} (ht : t ≠ 0) (k : ℕ)
    (θ : ℝ) (p : ℝ × EuclideanPoint n) :
    planeWavePow ht k θ p =
      (algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ j, p.2 j * euclideanSpaceEquiv n t j) -
        p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t)) ^ k :=
  planeWavePow_natCast ht k θ p

/-! ### §2: plane wave decompositions of generalized powers -/

/-- **[Som88, Proposition 2], p. 106**, `𝒞^+`: for `α > −1` and `x⃗ = ρξ`,
`𝒞^+_α(Pₖ)(x⃗) = ω_{m−1}(C_k(α) ρ^α − ξ S_k(α) ρ^α) Pₖ(ξ)`. -/
theorem proposition_2_C_upper {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M)
        (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • sphereRestrict n M ξ -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ)) := by
  simp only [planeWaveIntegral, sphereRestrictCoord_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply]
  exact sphereIntegral_planeWave_cpow_mul_sphereRestrict_of_neg_one_lt hn hα hM hρ ξ

/-- **[Som88, Proposition 2], p. 106**, `𝒮^+`: for `α > −1` and `x⃗ = ρξ`,
`𝒮^+_α(Pₖ)(x⃗) = ω_{m−1}(C_{k+1}(α) ξ ρ^α + S_{k−1}(α) ρ^α) Pₖ(ξ)`. -/
theorem proposition_2_S_upper {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M))
        (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ) +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • sphereRestrict n M ξ) :=
  planeWaveIntegral_cpow_sphereMulWeight_smul_sphere_of_neg_one_lt hn hα hM hρ ξ

/-- **[Som88, Proposition 2], p. 106**, `𝒞^−`: for `α > −1` and `x⃗ = ρξ`,
`𝒞^−_α(Pₖ)(x⃗) = ω_{m−1}(C_k(α) ρ^α + ξ S_k(α) ρ^α) Pₖ(ξ)`. -/
theorem proposition_2_C_lower {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M) (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • sphereRestrict n M ξ +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ)) :=
  planeWaveIntegral_lowerPow_smul_sphere_of_neg_one_lt hn hα hM hρ ξ

/-- **[Som88, Proposition 2], p. 106**, `𝒮^−`: for `α > −1` and `x⃗ = ρξ`,
`𝒮^−_α(Pₖ)(x⃗) = ω_{m−1}(C_{k+1}(α) ξ ρ^α − S_{k−1}(α) ρ^α) Pₖ(ξ)`. -/
theorem proposition_2_S_lower {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (lowerPow α) (sphereMulWeight (sphereRestrictCoord n M))
        (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ) -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • sphereRestrict n M ξ) :=
  planeWaveIntegral_lowerPow_sphereMulWeight_smul_sphere_of_neg_one_lt hn hα hM hρ ξ

/-- **[Som88, Theorem 1], p. 107**, on `R^{m+1}_+`: for `α = η − m + 1 − k` and
`m + k − 2 < η < m + k − 1`, that is `−1 < α < 0`,
`Λ^+_{η,k}(x) Pₖ(x⃗) = σ_{m,k}(η + 1)/(ω_{m−1} C_k(α)) ∫ p^α_{π/2}(t, x) Pₖ(t) dS_t`, solved for the
plane-wave integral. -/
theorem theorem_1_upper {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α) (hα0 : α < 0) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
        generalizedPowerIntegral (α + k + n - 1) k M p)
      {p | 0 < p.1} :=
  planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_neg hn hM hα hα0

/-- **[Som88, Theorem 1], p. 107**, on `R^{m+1}_−`: for `−1 < α < 0`, with `Λ^−_{η,k}` as printed in
Definition 1 (iii), `Λ^−_{η,k}(x) Pₖ(x⃗) = −σ_{m,k}(η + 1)/(ω_{m−1} C_k(α)) ∫ p^α_{−π/2}(t, x) Pₖ(t)
dS_t`, solved for the plane-wave integral; the paper prints no minus sign. -/
theorem theorem_1_lower {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α) (hα0 : α < 0) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
        generalizedPowerIntegralNeg (α + k + n - 1) k M p)
      {p | p.1 < 0} :=
  planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_of_neg hn hM hα hα0

/-- **[Som88, §2], p. 108**: the identity obtained with Theorem 1,
`σ_{m,k}(η + 1) S_k(α) = σ_{m,k}(η) C_k(α)`, `η = α + k + m − 1`, for `−1 < α < 0`. -/
theorem sigma_identity {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α) (hα0 : α < 0) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) :=
  betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg hn k hα hα0

/-- **[Som88, Theorem 2], p. 108**, first recurrence: `𝒮^±_α(Pₖ) = D 𝒞^±_{α+1}(Pₖ)/(α + 1)`, as
`D 𝒞^±_{α+1} = (α + 1) 𝒮^±_α` on `x₀ ≠ 0`. -/
theorem theorem_2_first {n : ℕ} (α : ℝ) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    smoothCKSpatialDirac (planeWaveIntegral n (fun z => z ^ ((α : ℂ) + 1)) h) p =
      (α + 1) • planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight h) p := by
  rw [smoothCKSpatialDirac_planeWaveIntegral_cpow α h hp, planeWaveIntegral_neg_I_mul]

/-- **[Som88, Theorem 2], p. 108**, second recurrence: `𝒞^±_α(Pₖ) = −D 𝒮^±_{α+1}(Pₖ)/(α + 1)`, as
`D 𝒮^±_{α+1} = −(α + 1) 𝒞^±_α` on `x₀ ≠ 0`. -/
theorem theorem_2_second {n : ℕ} (α : ℝ) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    smoothCKSpatialDirac (planeWaveIntegral n (fun z => z ^ ((α : ℂ) + 1)) (sphereMulWeight h)) p =
      -((α + 1) • planeWaveIntegral n (fun z => z ^ (α : ℂ)) h p) :=
  smoothCKSpatialDirac_planeWaveIntegral_cpow_sphereMulWeight α h hp

/-- **[Som88, Corollary 1], p. 108**: `C_{k+1}(α) = (α + 1 − k)/(α + 1) C_k(α + 1)` and
`S_{k−1}(α) = (α + k + m)/(α + 1) S_k(α + 1)`, for `α > −1`. -/
theorem corollary_1_recurrences {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (n + k + α) *
          funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) :=
  funkHecke_cpow_recurrence_re_succ_of_neg_one_lt hn hα k

/-- **[Som88, §2], p. 109**: `S_0(α) = −(sin πα/2) B(α/2 + 1, (m − 1)/2)`, for `α > −1`. -/
theorem S_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) :
    funkHeckeCoefficient n 1 (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      -((sphereMeasure (n - 1)).real univ * (Real.sin (Real.pi * α) *
        (Real.Gamma ((α + 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((α + n + 1) / 2))))) :=
  funkHeckeCoefficient_one_im_cpow_of_neg_one_lt hn hα

/-- **[Som88, §2], p. 109**: `C_0(α) = ((1 + cos πα)/2) B((α + 1)/2, (m − 1)/2)`, for `α > −1`. -/
theorem C_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ * ((1 + Real.cos (Real.pi * α)) *
        (Real.Gamma ((α + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((α + n) / 2)))) :=
  funkHeckeCoefficient_zero_re_cpow_of_neg_one_lt hn hα

/-- **[Som88, §2], p. 109**: the final formula for `C_k(α)`,
`(1 + cos π(α − k))/2^{k+1} · Γ(α + 1) Γ((α − k + 1)/2) Γ((m − 1)/2)/(Γ(α − k + 1) Γ((α + k + m)/2))`,
for `α > k − 1`. -/
theorem C_k_Gamma {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ *
        ((1 + Real.cos (Real.pi * (α - k))) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n) / 2)))) :=
  funkHeckeCoefficient_re_cpow_eq_Gamma_of_neg_one_lt hn k hα hαk

/-- **[Som88, §2], p. 109**: the final formula for `S_k(α)`,
`sin π(k − α)/2^{k+1} · Γ(α + 1) Γ((α − k)/2 + 1) Γ((m − 1)/2)/(Γ(α − k + 1) Γ((α + k + m + 1)/2))`,
for `α > k − 1`. -/
theorem S_k_Gamma {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) :
    funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ *
        (Real.sin (Real.pi * (k - α)) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k) / 2 + 1) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n + 1) / 2)))) :=
  funkHeckeCoefficient_im_cpow_eq_Gamma_of_neg_one_lt hn k hα hαk

/-- **[Som88, §2], p. 109**: the identity reobtained from the Gamma forms,
`C_k(α)/S_k(α) = σ_{m,k}(η + 1)/σ_{m,k}(η)`, `η = α + k + m − 1`, for `k − 1 < α < k`. -/
theorem ratio_identity {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk : (k : ℝ) - 1 < α)
    (hαk' : α < k) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) :=
  betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt hn k hα hαk hαk'

/-- **[Som88, §2], p. 109**: `C_k(α)` and `S_k(α)` are entire functions: there are entire `C`, `S`
with `ω_{m−1} C(α) = λ_k(Re t^α)` and `ω_{m−1} S(α) = λ_{k+1}(Im t^α)` for real `α > −1`. -/
theorem C_S_entire {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ C S : ℂ → ℂ, Differentiable ℂ C ∧ Differentiable ℂ S ∧
      ∀ α : ℝ, -1 < α →
        ((sphereMeasure (n - 1)).real univ : ℂ) * C α =
            (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) : ℂ) ∧
          ((sphereMeasure (n - 1)).real univ : ℂ) * S α =
            (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) : ℂ) :=
  exists_differentiable_funkHeckeCoefficient_cpow hn k

/-- **[Som88, §2], p. 110**: `S_k(l) = 0` for `l ∈ ℕ`. -/
theorem S_k_natCast {n : ℕ} (k l : ℕ) :
    funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((l : ℝ) : ℂ)).im) = 0 :=
  funkHeckeCoefficient_im_pow (k + 1) l

/-- **[Som88, §2], p. 110**: `C_k(l) = 0` for `l ∈ ℕ` and `k + l` odd. -/
theorem C_k_natCast_of_odd {n : ℕ} (hn : 2 ≤ n) {k l : ℕ} (h : Odd (k + l)) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((l : ℝ) : ℂ)).re) = 0 := by
  simpa only [re_ofReal_cpow_natCast] using funkHeckeCoefficient_pow_eq_zero_of_odd hn h

/-- **[Som88, §2], p. 110**: `C_k(l) = 0` for `l ∈ ℕ` and `l < k`, by the orthogonality of the
`P_{k,m}`; the paper adds `k + l` even, the odd case being the previous remark. -/
theorem C_k_natCast_of_lt {n : ℕ} {k l : ℕ} (h : l < k) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((l : ℝ) : ℂ)).re) = 0 := by
  simpa only [re_ofReal_cpow_natCast] using funkHeckeCoefficient_pow_eq_zero (n := n) h

/-- **[Som88, Proposition 4], p. 110**, for `l = k + 2s > 0`, in the library's form: on all of
`R^{m+1}`, `𝒞^±_l(Pₖ) = ∫ (⟨x⃗, t⟩ − x₀t)^{k+2s} Pₖ(t) dS_t = ω_{m−1} C_k(k + 2s) p_{k+2s,k,m}(x) Pₖ(ξ)`
with `ω_{m−1} C_k(k + 2s) = λ_k(t^{k+2s})` and `p_{k+2s,k,m}(x) Pₖ(ξ) = (−1)ˢ CK(x^{2s} Pₖ)`. -/
theorem proposition_4_C {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) (hks : 0 < k + 2 * s) :
    planeWaveIntegral n (fun z => z ^ (k + 2 * s)) (sphereRestrictCoord n M) = fun p =>
      ((-1 : ℝ) ^ s * funkHeckeCoefficient n k (fun t => t ^ (k + 2 * s))) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * s) M)) p :=
  planeWaveIntegral_pow_add_two_mul hn hM s hks

/-- **[Som88, Proposition 4], p. 110**, for `l = k + 2s + 1`, in the library's form: on all of
`R^{m+1}`, `𝒮^±_l(Pₖ) = ∫ (⟨x⃗, t⟩ − x₀t)^{k+2s+1} t Pₖ(t) dS_t
= ω_{m−1} C_{k+1}(k + 2s + 1) q_{k+2s+1,k,m}(x) Pₖ(ξ)` with
`ω_{m−1} C_{k+1}(k + 2s + 1) = λ_{k+1}(t^{k+2s+1})` and
`q_{k+2s+1,k,m}(x) Pₖ(ξ) = (−1)ˢ CK(x^{2s+1} Pₖ)`. -/
theorem proposition_4_S {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) :
    planeWaveIntegral n (fun z => z ^ (k + 2 * s + 1)) (sphereMulWeight (sphereRestrictCoord n M)) =
      fun p => ((-1 : ℝ) ^ s * funkHeckeCoefficient n (k + 1) (fun t => t ^ (k + 2 * s + 1))) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * s + 1) M)) p :=
  planeWaveIntegral_pow_sphereMulWeight_add_two_mul hn hM s

/-- **[Som88, Proposition 4], p. 110**, the vanishing: `𝒞^±_l(Pₖ) = 0` for every `l ∈ ℕ` not of the
form `k + 2s`, on all of `R^{m+1}`. -/
theorem proposition_4_C_eq_zero {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {l : ℕ} (hl : ∀ s : ℕ, l ≠ k + 2 * s) :
    planeWaveIntegral n (fun z => z ^ l) (sphereRestrictCoord n M) = 0 :=
  planeWaveIntegral_pow_eq_zero_of_ne hn hM hl

/-- **[Som88, Proposition 4], p. 110**, the vanishing: `𝒮^±_l(Pₖ) = 0` for every `l ∈ ℕ` not of the
form `k + 2s + 1`, on all of `R^{m+1}`. -/
theorem proposition_4_S_eq_zero {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {l : ℕ} (hl : ∀ s : ℕ, l ≠ k + 2 * s + 1) :
    planeWaveIntegral n (fun z => z ^ l) (sphereMulWeight (sphereRestrictCoord n M)) = 0 :=
  planeWaveIntegral_pow_sphereMulWeight_eq_zero_of_ne hn hM hl

/-- **[Som88, Lemma 2 (i)], p. 110**: for `k + l` odd, `S_k(−l) = 0` and `C_k(−l) = 0`. -/
theorem lemma_2_i (n k l : ℕ) (h : Odd (k + l)) :
    planeWaveConstIm n (k + 1) (-(l : ℝ)) = 0 ∧ planeWaveConstRe n k (-(l : ℝ)) = 0 :=
  planeWaveConst_neg_natCast_of_odd n k l h

/-- **[Som88, Lemma 2 (ii)], p. 110**: for `m` odd and `l > m + k`, `S_k(−l) = 0`. -/
theorem lemma_2_ii {n : ℕ} (k l : ℕ) (hn : Odd n) (hl : n + k < l) :
    planeWaveConstIm n (k + 1) (-(l : ℝ)) = 0 := by
  rcases Nat.even_or_odd (k + l) with h | h
  · exact planeWaveConstIm_neg_natCast_of_odd_dim k l h hn hl
  · exact (planeWaveConst_neg_natCast_of_odd n k l h).1

/-- **[Som88, Lemma 2 (iii)], p. 110**: for `m` even and `l ≥ m + k`, `C_k(−l) = 0`. -/
theorem lemma_2_iii {n : ℕ} (k l : ℕ) (hn : Even n) (hl : n + k ≤ l) :
    planeWaveConstRe n k (-(l : ℝ)) = 0 := by
  rcases Nat.even_or_odd (k + l) with h | h
  · exact planeWaveConstRe_neg_natCast_of_even_dim k l h hn hl
  · exact (planeWaveConst_neg_natCast_of_odd n k l h).2

/-- **[Som88, Theorem 3 (i)], p. 111**, first formula: for `l = k + m + 2s`,
`𝒞^±_{−l}(Pₖ) = ∓ω_{m−1} S_k(−l) q_{−l,k,m} Pₖ(ξ)`. -/
theorem theorem_3_i_C {n k : ℕ} {M : CliffordPolynomial n} (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereRestrictCoord n M))
        (fun p => (-((sphereMeasure (n - 1)).real univ * planeWaveConstIm n (k + 1) (-l))) •
          planeWaveOuterNeg n s M p) {p | 0 < p.1} ∧
      EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereRestrictCoord n M))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n (k + 1) (-l)) •
          planeWaveOuterNeg n s M p) {p | p.1 < 0} :=
  planeWaveIntegral_zpow_neg_eq hn hM s hl

/-- **[Som88, Theorem 3 (i)], p. 111**, second formula: for `l = k + m + 2s`,
`𝒮^±_{−l−1}(Pₖ) = ±ω_{m−1} S_{k−1}(−l − 1) p_{−l−1,k,m} Pₖ(ξ)`; the paper prints no sign. -/
theorem theorem_3_i_S {n k : ℕ} {M : CliffordPolynomial n} (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n k (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s M p) {p | 0 < p.1} ∧
      EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => (-((sphereMeasure (n - 1)).real univ * planeWaveConstIm n k (-(l + 1 : ℕ)))) •
          planeWaveInnerNeg n s M p) {p | p.1 < 0} :=
  planeWaveIntegral_zpow_neg_succ_sphereMulWeight_eq hn hM s hl

/-- **[Som88, Theorem 3 (ii)], p. 111**, first formula: for `l = k + m + 2s`,
`𝒮^±_{−l}(Pₖ) = ω_{m−1} C_{k+1}(−l) q_{−l,k,m} Pₖ(ξ)`. -/
theorem theorem_3_ii_S {n k : ℕ} {M : CliffordPolynomial n} (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n (k + 1) (-l)) •
          planeWaveOuterNeg n s M p) {p | p.1 ≠ 0} :=
  planeWaveIntegral_zpow_neg_sphereMulWeight_eq hn hM s hl

/-- **[Som88, Theorem 3 (ii)], p. 111**, second formula: for `l = k + m + 2s`,
`𝒞^±_{−l−1}(Pₖ) = ω_{m−1} C_k(−l − 1) p_{−l−1,k,m} Pₖ(ξ)`. -/
theorem theorem_3_ii_C {n k : ℕ} {M : CliffordPolynomial n} (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ))) (sphereRestrictCoord n M))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n k (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s M p) {p | p.1 ≠ 0} :=
  planeWaveIntegral_zpow_neg_succ_eq hn hM s hl

/-- **[Som88, Corollary 1 (i)], p. 111**: for `m` even, in `R^{m+1}_±`,
`(1/ω_{m+1}) (x₀ − x⃗)/|x₀ − x⃗|^{m+1} = ±((−1)^{m/2} (m − 1)!/(2(2π)^m)) ∫ (⟨x⃗, t⟩ − x₀ t)^{−m} dS_t`,
the plane wave decomposition of the fundamental solution of `∂/∂x₀ + D`. -/
theorem corollary_1_i {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≠ 0) :
    (1 / (sphereMeasure (n + 1)).real univ) • ckCauchyKernel n p =
      ((SignType.sign p.1 : ℝ) * (-1) ^ (n / 2) *
          ((n - 1).factorial / (2 * (2 * Real.pi) ^ n))) •
        planeWaveIntegral n (fun z => z ^ (-(n : ℤ)))
          (ContinuousMap.const _ (euclideanCliffordCoordinateEquiv n 1)) p :=
  smul_ckCauchyKernel_eq_planeWaveIntegral_of_even hn hn0 hp

/-- **[Som88, Corollary 1 (ii)], p. 111**: for `m` odd,
`(1/ω_{m+1}) (x₀ − x⃗)/|x₀ − x⃗|^{m+1} = ((−1)^{(m+1)/2} (m − 1)!/(2(2π)^m)) ∫ (⟨x⃗, t⟩ − x₀ t)^{−m} t
dS_t`, here off `x₀ = 0`. -/
theorem corollary_1_ii {n : ℕ} (hn : Odd n) {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    (1 / (sphereMeasure (n + 1)).real univ) • ckCauchyKernel n p =
      ((-1) ^ ((n + 1) / 2) * ((n - 1).factorial / (2 * (2 * Real.pi) ^ n))) •
        planeWaveIntegral n (fun z => z ^ (-(n : ℤ)))
          (sphereMulWeight (ContinuousMap.const _ (euclideanCliffordCoordinateEquiv n 1))) p :=
  smul_ckCauchyKernel_eq_planeWaveIntegral_of_odd hn hp

/-! ### Errata: the printed forms that fail -/

/-- **[Som88, Definition 1 (iii), p. 106; Theorem 1, p. 107]**, as printed: on `R^{m+1}_−`, with
`Λ^−_{η,k}` as printed, `Λ^−_{η,k}(x) Pₖ(x⃗) = σ_{m,k}(η + 1)/(ω_{m−1} C_k(α)) ∫ p^α_{−π/2}(t, x)
Pₖ(t) dS_t`, solved for the plane-wave integral, fails for `−1 < α < 0`, `k = 0`, `P₀ = 1`. -/
theorem theorem_1_lower_printed {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (hα0 : α < 0) :
    ¬ EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n 1))
      (fun p => (funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + n) (((n : ℝ) + 1) / 2)) •
        generalizedPowerIntegralNeg (α + n - 1) 0 1 p)
      {p | p.1 < 0} :=
  planeWaveIntegral_cpow_ne_printedGeneralizedPowerIntegralNeg hn hα hα0

/-- **[Som88, Theorem 3 (i)], p. 111**, as printed: for `m` even and `l = k + m + 2s`,
`𝒮^±_{−l−1}(Pₖ) = ω_{m−1} S_{k−1}(−l − 1) p_{−l−1,k,m} Pₖ(ξ)` on both half spaces fails on
`R^{m+1}_−` for `k = 0`, `P₀ = 1`. -/
theorem theorem_3_i_S_printed {n : ℕ} (hn : 2 ≤ n) (he : Even n) (s : ℕ) {l : ℕ}
    (hl : l = n + 2 * s) :
    ¬ EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n 1)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n 0 (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s 1 p) {p | p.1 < 0} :=
  planeWaveIntegral_zpow_neg_succ_sphereMulWeight_ne_printed hn he s hl

end CliffordAnalysis.Som88
