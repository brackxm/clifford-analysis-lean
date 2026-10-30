/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GaussianCKExtension
public import CliffordAnalysis.Transform.ExponentialExpansion
public import CliffordAnalysis.Transform.Laplace
public import CliffordAnalysis.FunctionTheory.CauchyKernelTerms

/-!
# The right Gaussian extensions and the bounded factors of the exponential function

Two complements to [BDS82, §15, pp. 115–123].

* **The right CK extensions of the Gaussians** [BDS82, 15.1, pp. 115–116]. The source denotes by
  `exp(±λ² zⱼ²)` the *left and right* entire CK extensions of `e^{±λ² xⱼ²}`, and calls
  `∏^⊙ⱼ exp(±λ² zⱼ²)` their *left and right* CK product. The library's `ckGaussianFactor c j` and
  `ckGaussian c` (`CKSmooth/GaussianCKExtension.lean`) are the left ones. Their values are fixed by
  the reversion (`reverse_ckGaussianFactor`, `reverse_ckGaussian`), since every term of their
  series is a Fueter polynomial `V_α = CK(x^α)`, a mean of products of the `zⱼ` over all
  orderings (`reverse_ckRealize_ckFueterMonomial_one`); so they are also right monogenic on
  `ℝ^{n+1}` (`smoothCKRightDirac_ckGaussianFactor`, `smoothCKRightDirac_ckGaussian`), and each is
  the only right monogenic function on `ℝ^{n+1}` with its restriction
  (`eq_ckGaussianFactor_of_right`, `eq_ckGaussian_of_right`): the left and right extensions agree.
  For the remark that the function generalizes `e^{±λ² z²}`, `z ∈ ℂ`: each factor is the complex
  Gaussian, `exp(c zⱼ²) = ψ_{eⱼ}(e^{c ζ²})` with `ζ = xⱼ + i x₀` and `ψ_{eⱼ}(a + i b) = a − b eⱼ`
  (`ckGaussianFactor_eq_planeWaveHom`).
* **The factors `A(t, x)` and `B(t, x)` of the parts of `E(t, x)`** [BDS82, 15.4, pp. 122–123].
  With `K = ∏ⱼ exp(tⱼ xⱼ eⱼ)` and `L = −D K` (`CKSmooth/Exponential.lean`),
  `B = ½ (K − L/|t|)` and `−A = ½ (K + L/|t|)` (`cliffordExpUpperFactor`,
  `cliffordExpLowerFactor`), so that `E₂ = B e^{−|t| x₀}`, `E₁ = A e^{|t| x₀}` and
  `E = B e^{−|t| x₀} − A e^{|t| x₀}` (`cliffordExpUpper_eq_smul`, `cliffordExpLower_eq_smul`,
  `cliffordExp_eq_factors`), with `B = ∑_S H_S B_S(t)` and `−A = ∑_S H_S A_S(t)`
  (`cliffordExpUpperFactor_eq_sum`, `neg_cliffordExpLowerFactor_eq_sum`). The source states that
  `A` and `B` *are bounded* in `(t, x)`: here one constant bounds both on all of
  `ℝⁿ × ℝⁿ` (`norm_cliffordExpUpperFactor_le`, `norm_cliffordExpLowerFactor_le`,
  `exists_bound_cliffordExpFactors`), from the bounds `‖K‖ ≤ B_K`, `‖D K‖ ≤ |t| B_D` of
  `Transform/Laplace.lean`. The derivatives in `x₀` [BDS82, 15.4, p. 123]:
  `∂_{x₀} E₁ = |t| E₁`, `∂_{x₀} E₂ = −|t| E₂` and
  `∂_{x₀} E = −|t| (E₁ + E₂) = −2|t| E₂ + |t| E = −2|t| E₁ − |t| E`
  (`smoothCKTimeDerivative_cliffordExpLower`, `smoothCKTimeDerivative_cliffordExpUpper`,
  `smoothCKTimeDerivative_cliffordExp`, `smoothCKTimeDerivative_cliffordExp_eq_upper`,
  `smoothCKTimeDerivative_cliffordExp_eq_lower`).

## Conventions

`|t| = √(∑ᵢ tᵢ²)`; at `t = 0` the library reads `|t|⁻¹` as `0`, so `A`, `B`, `E₁`, `E₂` are defined
and the identities and bounds hold for every `t`, the source's `t ∈ ℝⁿ ∖ {0}` included. Norms of
Clifford numbers are the sup norms of their coordinates in the basis `e_S`. The source prints the
domain of `A` and `B` as `(t, x) ∈ ℝ₀^{m+1} × ℝ^m`; the `x` of `A(t, x)`, `B(t, x)` is the
point of `ℝⁿ`, the two factors being free of `x₀`. Right monogenicity of `G` on `ℝ^{n+1}` is
`ContDiffAt ℝ ∞` of its coordinates and `(∂₀ + D_r) G = 0` at every point, with the operator
`smoothCKRightDirac` of `CKSmooth/Exponential.lean`. The source's `±λ²`, `λ ≠ 0`, is any real `c`,
and `n ≥ 1`. The remark of 15.1 is read for the factors `exp(c zⱼ²)`, which are plane waves; that
the CK product `∏^⊙ⱼ exp(c zⱼ²)` generalizes `e^{c z²}` is not formalized beyond them, nor is the
source's analyticity of `A` and `B`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators ContDiff

namespace CliffordAnalysis

/-! ## The right CK extensions of the Gaussians -/

section Gaussian

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **`V_α(x)` is fixed by the reversion**: `V_α = CK(x^α)` is the symmetrized product of the
`zⱼ`. -/
theorem reverse_ckRealize_ckFueterMonomial_one (α : Fin n →₀ ℕ) (p : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (ckRealize n (ckFueterMonomial 1 α) p) =
      ckRealize n (ckFueterMonomial 1 α) p := by
  rw [← ckFueterPolynomial_eq_ckFueterMonomial, ckFueterPolynomial,
    reverse_ckRealize_ckFueterSymmetrized]

/-- An exponential series of CK polynomials whose values are fixed by the reversion has values
fixed by the reversion. -/
theorem reverse_ckExpSeries {c M C : ℝ} {P : ℕ → CKPolynomial n} (hM : 0 ≤ M)
    (hB : ∀ k (p : ℝ × EuclideanPoint n), ‖𝔈 (ckRealize n (P k) p)‖ ≤ (M * ‖p‖ ^ 2) ^ k * C)
    (hP : ∀ k p, CliffordAlgebra.reverse (ckRealize n (P k) p) = ckRealize n (P k) p)
    (p : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (ckExpSeries c P p) = ckExpSeries c P p := by
  have h := hasSum_ckExpSeries (c := c) hM hB p
  have hR := h.mapL (cliffordCoordinateMap (CliffordAlgebra.reverse
    (Q := euclideanQuadraticForm n)))
  simp only [map_smul, cliffordCoordinateMap_apply, hP] at hR
  exact (𝔈).injective (hR.unique h)

/-- **The values of `exp(c zⱼ²)` are fixed by the reversion** [BDS82, 15.1, p. 115]. -/
theorem reverse_ckGaussianFactor (c : ℝ) (j : Fin n) (p : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (ckGaussianFactor c j p) = ckGaussianFactor c j p :=
  reverse_ckExpSeries (sq_nonneg _) (norm_ckRealize_ckFueterGeneratorPower_le j)
    (fun k q => by
      rw [ckFueterGeneratorPower_eq_monomial]
      exact reverse_ckRealize_ckFueterMonomial_one _ q) p

/-- **The values of `∏^⊙ⱼ exp(c zⱼ²)` are fixed by the reversion** [BDS82, 15.1, p. 116]. -/
theorem reverse_ckGaussian (c : ℝ) (p : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (ckGaussian (n := n) c p) = ckGaussian c p :=
  reverse_ckExpSeries (by positivity) norm_ckRealize_ckProductPow_ckSquareSum_le
    (fun k q => by
      rw [ckProductPow_ckSquareSum, map_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_smul, Pi.smul_apply, map_smul, reverse_ckRealize_ckFueterMonomial_one]) p

/-- A function monogenic at `p` with values fixed by the reversion is right monogenic at `p`. -/
theorem smoothCKRightDirac_eq_zero_of_reverse_eq
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : SmoothCKMonogenicAt F p) (hrev : ∀ q, CliffordAlgebra.reverse (F q) = F q) :
    smoothCKRightDirac F p = 0 :=
  smoothCKRightDirac_eq_zero_of_reverse (F := F) hF.1 (by simpa only [hrev] using hF)

/-- **`exp(c zⱼ²)` is right entire** [BDS82, 15.1, p. 115], `n ≥ 1`: right monogenic on
`ℝ^{n+1}`. -/
theorem smoothCKRightDirac_ckGaussianFactor (hn : n ≠ 0) (c : ℝ) (j : Fin n)
    (p : ℝ × EuclideanPoint n) : smoothCKRightDirac (ckGaussianFactor c j) p = 0 :=
  smoothCKRightDirac_eq_zero_of_reverse_eq
    (smoothCKMonogenicOnNhd_ckGaussianFactor hn c j p trivial) (reverse_ckGaussianFactor c j)

/-- **`∏^⊙ⱼ exp(c zⱼ²)` is right entire** [BDS82, 15.1, p. 116], `n ≥ 1`: right monogenic on
`ℝ^{n+1}`. -/
theorem smoothCKRightDirac_ckGaussian (hn : n ≠ 0) (c : ℝ) (p : ℝ × EuclideanPoint n) :
    smoothCKRightDirac (ckGaussian (n := n) c) p = 0 :=
  smoothCKRightDirac_eq_zero_of_reverse_eq (smoothCKMonogenicOnNhd_ckGaussian hn c p trivial)
    (reverse_ckGaussian c)

/-- The reversion of a right monogenic function on `ℝ^{n+1}` is monogenic there. -/
theorem smoothCKMonogenicOnNhd_reverse_of_right
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ∀ p, ContDiffAt ℝ ∞ (ckCoordinates G) p ∧ smoothCKRightDirac G p = 0) :
    SmoothCKMonogenicOnNhd (fun q => CliffordAlgebra.reverse (G q)) Set.univ := by
  intro p _
  have hc : ckCoordinates (fun q => CliffordAlgebra.reverse (G q)) =
      cliffordCoordinateMap (CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)) ∘
        ckCoordinates G := by
    funext q
    simp [ckCoordinates]
  refine ⟨hc ▸ (cliffordCoordinateMap _).contDiff.contDiffAt.comp p (hG p).1, ?_⟩
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => G (p.1, x)) p.2 := by
    have h1 : DifferentiableAt ℝ (ckCoordinates G) (p.1, p.2) := (hG p).1.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun x : EuclideanPoint n => (p.1, x)) p.2 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact h1.comp p.2 h2
  have h := smoothCKRightDirac_eq_reverse_smoothCKDirac hd
  rw [(hG p).2] at h
  rw [← CliffordAlgebra.reverse_reverse (smoothCKDirac _ p), ← h, map_zero]

/-- **`exp(c zⱼ²)` is the right CK extension of `e^{c xⱼ²}`** [BDS82, 15.1, p. 115], `n ≥ 1`: the
only right monogenic function on `ℝ^{n+1}` extending it; the left and right extensions agree. -/
theorem eq_ckGaussianFactor_of_right (hn : n ≠ 0) (c : ℝ) (j : Fin n)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ∀ p, ContDiffAt ℝ ∞ (ckCoordinates G) p ∧ smoothCKRightDirac G p = 0)
    (h0 : ∀ x : EuclideanPoint n,
      G (0, x) = algebraMap ℝ (EuclideanCliffordAlgebra n) (Real.exp (c * x j ^ 2))) :
    G = ckGaussianFactor c j := by
  have h := eq_ckGaussianFactor_of_zero_fst hn c j (smoothCKMonogenicOnNhd_reverse_of_right hG)
    (fun x => by rw [h0, CliffordAlgebra.reverse.commutes])
  funext p
  rw [← CliffordAlgebra.reverse_reverse (G p), ← reverse_ckGaussianFactor c j p, ← h]

/-- **`∏^⊙ⱼ exp(c zⱼ²)` is the right CK extension of `e^{c|x|²}`** [BDS82, 15.1, p. 116],
`n ≥ 1`: the only right monogenic function on `ℝ^{n+1}` extending `∏ⱼ e^{c xⱼ²}`; the left and
right CK products agree. -/
theorem eq_ckGaussian_of_right (hn : n ≠ 0) (c : ℝ)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ∀ p, ContDiffAt ℝ ∞ (ckCoordinates G) p ∧ smoothCKRightDirac G p = 0)
    (h0 : ∀ x : EuclideanPoint n,
      G (0, x) = (List.ofFn fun j => ckGaussianFactor c j (0, x)).prod) :
    G = ckGaussian c := by
  have h := eq_ckGaussian_of_zero_fst hn c (smoothCKMonogenicOnNhd_reverse_of_right hG)
    (fun x => by
      rw [h0, ← ckGaussian_zero_fst_eq_prod, ckGaussian_zero_fst,
        CliffordAlgebra.reverse.commutes])
  funext p
  rw [← CliffordAlgebra.reverse_reverse (G p), ← reverse_ckGaussian c p, ← h]

/-- The unit vector `eⱼ` as a point of the unit sphere. -/
def unitSphereBasisVector (j : Fin n) : unitSphere n :=
  ⟨EuclideanSpace.single j 1, by simp⟩

/-- `ψ_{eⱼ}(xⱼ + i x₀) = xⱼ − x₀ eⱼ = zⱼ`. -/
theorem planeWaveHom_planeWaveCoord_unitSphereBasisVector (j : Fin n)
    (p : ℝ × EuclideanPoint n) :
    planeWaveHom (unitSphereBasisVector j) (planeWaveCoord (unitSphereBasisVector j) p) =
      p.2 j • 1 - p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := by
  rw [planeWaveHom_apply, planeWaveCoord_apply]
  simp [unitSphereBasisVector, standardBasisVector, Algebra.algebraMap_eq_smul_one]

/-- **`exp(c zⱼ²)` is the complex Gaussian `e^{c ζ²}`** [BDS82, 15.1, p. 116, the remark, for each
factor]: `exp(c zⱼ²) = ψ_{eⱼ}(e^{c ζ²})` with `ζ = xⱼ + i x₀` and `ψ_{eⱼ}(a + i b) = a − b eⱼ`,
which sends `ζ` to `zⱼ = xⱼ − x₀ eⱼ`. -/
theorem ckGaussianFactor_eq_planeWaveHom (c : ℝ) (j : Fin n) (p : ℝ × EuclideanPoint n) :
    ckGaussianFactor c j p = planeWaveHom (unitSphereBasisVector j)
      (Complex.exp (c * planeWaveCoord (unitSphereBasisVector j) p ^ 2)) := by
  set η := unitSphereBasisVector j
  set ζ := planeWaveCoord η p
  have h := (NormedSpace.expSeries_div_hasSum_exp ((c : ℂ) * ζ ^ 2)).mapL (planeWaveHomCLM η)
  rw [← Complex.exp_eq_exp_ℂ, planeWaveHomCLM_apply] at h
  apply (𝔈).injective
  refine (hasSum_ckGaussianFactor c j p).unique (h.congr_fun fun k => ?_)
  have hk : ((c : ℂ) * ζ ^ 2) ^ k / (k.factorial : ℂ) =
      algebraMap ℝ ℂ (c ^ k / k.factorial) * ζ ^ (2 * k) := by
    rw [Complex.coe_algebraMap]
    push_cast
    ring
  rw [hk, planeWaveHomCLM_apply, map_mul (planeWaveHom η), AlgHom.commutes,
    map_pow (planeWaveHom η),
    show planeWaveHom η ζ = _ from planeWaveHom_planeWaveCoord_unitSphereBasisVector j p,
    ← Algebra.smul_def, map_smul]

end Gaussian

/-! ## The factors `A(t, x)` and `B(t, x)` -/

section Factors

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The factor `B(t, x) = ½ (K − L/|t|)`** of the upper part [BDS82, 15.4, p. 122], `L = −D K`:
`½ (K + |t|⁻¹ D K)`. -/
def cliffordExpUpperFactor (t x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (1 / 2 : ℝ) • (cliffordExpBoundary t x +
    (√(∑ i, t i ^ 2))⁻¹ • smoothDirac (cliffordExpBoundary t) x)

/-- **The factor `A(t, x)`, `−A = ½ (K + L/|t|)`,** of the lower part [BDS82, 15.4, p. 122],
`L = −D K`: `−½ (K − |t|⁻¹ D K)`. -/
def cliffordExpLowerFactor (t x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (-(1 / 2) : ℝ) • (cliffordExpBoundary t x -
    (√(∑ i, t i ^ 2))⁻¹ • smoothDirac (cliffordExpBoundary t) x)

/-- **`E₂(t, x) = B(t, x) e^{−|t| x₀}`** [BDS82, 15.4, p. 123]. -/
theorem cliffordExpUpper_eq_smul (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExpUpper t p = Real.exp (-(√(∑ i, t i ^ 2) * p.1)) • cliffordExpUpperFactor t p.2 :=
  rfl

/-- **`E₁(t, x) = A(t, x) e^{|t| x₀}`** [BDS82, 15.4, p. 123]. -/
theorem cliffordExpLower_eq_smul (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExpLower t p = Real.exp (√(∑ i, t i ^ 2) * p.1) • cliffordExpLowerFactor t p.2 :=
  rfl

/-- **`E(t, x) = B(t, x) e^{−|t| x₀} − A(t, x) e^{|t| x₀}`** [BDS82, 15.4, p. 122]. -/
theorem cliffordExp_eq_factors (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExp t p = Real.exp (-(√(∑ i, t i ^ 2) * p.1)) • cliffordExpUpperFactor t p.2 -
      Real.exp (√(∑ i, t i ^ 2) * p.1) • cliffordExpLowerFactor t p.2 :=
  cliffordExp_eq_sub t p

/-- **`B(t, x) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) B_{s₁…sₙ}(t)`** [BDS82, 15.4, p. 122]. -/
theorem cliffordExpUpperFactor_eq_sum (t x : EuclideanPoint n) :
    cliffordExpUpperFactor t x = ∑ S, cliffordExpCoeff t x S • cliffordExpUpperCoeff t S := by
  have h := cliffordExpUpper_eq_sum t 0 x
  rwa [cliffordExpUpper_eq_smul, mul_zero, neg_zero, Real.exp_zero, one_smul, one_smul] at h

/-- **`−A(t, x) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) A_{s₁…sₙ}(t)`** [BDS82, 15.4, p. 122]. -/
theorem neg_cliffordExpLowerFactor_eq_sum (t x : EuclideanPoint n) :
    -cliffordExpLowerFactor t x = ∑ S, cliffordExpCoeff t x S • cliffordExpLowerCoeff t S := by
  have h := cliffordExpLower_eq_sum t 0 x
  rw [cliffordExpLower_eq_smul, mul_zero, Real.exp_zero, one_smul, one_smul] at h
  rw [h, neg_neg]

/-- The bound of `A` and `B`: `½ (B_K + n B_F · n B_K)`, `B_K = |1| (‖𝕄‖ B_F)ⁿ` the bound of
`K` and `B_F` that of the factors `exp(tⱼ xⱼ eⱼ)` (`Transform/Laplace.lean`). -/
def cliffordExpFactorsBound (n : ℕ) : ℝ :=
  (1 / 2) * (‖euclideanCliffordCoordinateEquiv n 1‖ *
      (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n +
    n * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) * (n *
      (‖euclideanCliffordCoordinateEquiv n 1‖ *
        (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n)))

/-- **`B(t, x)` is bounded** [BDS82, 15.4, p. 122]: `‖B(t, x)‖ ≤ C` for all `t` and `x`. -/
theorem norm_cliffordExpUpperFactor_le (t x : EuclideanPoint n) :
    ‖𝔈 (cliffordExpUpperFactor t x)‖ ≤ cliffordExpFactorsBound n := by
  have h := norm_half_cliffordExpBoundary_add_le t x 1 (by norm_num)
  rwa [one_mul] at h

/-- **`A(t, x)` is bounded** [BDS82, 15.4, p. 122]: `‖A(t, x)‖ ≤ C` for all `t` and `x`. -/
theorem norm_cliffordExpLowerFactor_le (t x : EuclideanPoint n) :
    ‖𝔈 (cliffordExpLowerFactor t x)‖ ≤ cliffordExpFactorsBound n := by
  have h := norm_half_cliffordExpBoundary_add_le t x (-1) (by norm_num)
  have he : cliffordExpLowerFactor t x =
      -((1 / 2 : ℝ) • (cliffordExpBoundary t x + (-1 * (√(∑ i, t i ^ 2))⁻¹) •
        smoothDirac (cliffordExpBoundary t) x)) := by
    simp only [cliffordExpLowerFactor, neg_one_mul, neg_smul, smul_add, smul_sub, smul_neg]
    abel
  rwa [he, map_neg, norm_neg]

/-- **`A` and `B` are bounded functions of `(t, x)`** [BDS82, 15.4, p. 122]. -/
theorem exists_bound_cliffordExpFactors :
    ∃ C : ℝ, ∀ t x : EuclideanPoint n,
      ‖𝔈 (cliffordExpUpperFactor t x)‖ ≤ C ∧ ‖𝔈 (cliffordExpLowerFactor t x)‖ ≤ C :=
  ⟨cliffordExpFactorsBound n, fun t x =>
    ⟨norm_cliffordExpUpperFactor_le t x, norm_cliffordExpLowerFactor_le t x⟩⟩

/-! ## The derivatives in `x₀` -/

/-- `∂₀ (e^{b x₀} g(x) + e^{c x₀} h(x)) = b e^{b x₀} g(x) + c e^{c x₀} h(x)`. -/
theorem smoothCKTimeDerivative_exp_smul_add (b c : ℝ)
    (g h : EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (fun q : ℝ × EuclideanPoint n =>
        Real.exp (b * q.1) • g q.2 + Real.exp (c * q.1) • h q.2) p =
      (b * Real.exp (b * p.1)) • g p.2 + (c * Real.exp (c * p.1)) • h p.2 := by
  apply (𝔈).injective
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  funext s
  have hb : HasDerivAt (fun r : ℝ => Real.exp (b * r)) (Real.exp (b * p.1) * b) p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul b).exp
  have hc : HasDerivAt (fun r : ℝ => Real.exp (c * r)) (Real.exp (c * p.1) * c) p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul c).exp
  have hs : HasDerivAt (fun r => Real.exp (b * r) * 𝔈 (g p.2) s + Real.exp (c * r) * 𝔈 (h p.2) s)
      (Real.exp (b * p.1) * b * 𝔈 (g p.2) s + Real.exp (c * p.1) * c * 𝔈 (h p.2) s) p.1 :=
    (hb.mul_const _).add (hc.mul_const _)
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hs.deriv]
  ring

/-- **`∂_{x₀} E₂ = −|t| E₂`** [BDS82, 15.4, p. 123]. -/
theorem smoothCKTimeDerivative_cliffordExpUpper (t : EuclideanPoint n)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (cliffordExpUpper t) p = (-√(∑ i, t i ^ 2)) • cliffordExpUpper t p := by
  have he : cliffordExpUpper t = fun q : ℝ × EuclideanPoint n =>
      Real.exp (-√(∑ i, t i ^ 2) * q.1) • cliffordExpUpperFactor t q.2 +
        Real.exp (0 * q.1) • (fun _ => (0 : EuclideanCliffordAlgebra n)) q.2 := by
    funext q
    rw [cliffordExpUpper_eq_smul, smul_zero, add_zero, neg_mul]
  conv_lhs => rw [he]
  rw [smoothCKTimeDerivative_exp_smul_add _ _ (cliffordExpUpperFactor t) (fun _ => 0),
    cliffordExpUpper_eq_smul, smul_zero, add_zero, smul_smul]
  simp only [neg_mul]

/-- **`∂_{x₀} E₁ = |t| E₁`** [BDS82, 15.4, p. 123]. -/
theorem smoothCKTimeDerivative_cliffordExpLower (t : EuclideanPoint n)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (cliffordExpLower t) p = √(∑ i, t i ^ 2) • cliffordExpLower t p := by
  have he : cliffordExpLower t = fun q : ℝ × EuclideanPoint n =>
      Real.exp (√(∑ i, t i ^ 2) * q.1) • cliffordExpLowerFactor t q.2 +
        Real.exp (0 * q.1) • (fun _ => (0 : EuclideanCliffordAlgebra n)) q.2 := by
    funext q
    rw [cliffordExpLower_eq_smul, smul_zero, add_zero]
  conv_lhs => rw [he]
  rw [smoothCKTimeDerivative_exp_smul_add _ _ (cliffordExpLowerFactor t) (fun _ => 0),
    cliffordExpLower_eq_smul, smul_zero, add_zero, smul_smul]

/-- **`∂_{x₀} E = −|t| (E₁ + E₂)`** [BDS82, 15.4, p. 123]. -/
theorem smoothCKTimeDerivative_cliffordExp (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (cliffordExp t) p =
      (-√(∑ i, t i ^ 2)) • (cliffordExpLower t p + cliffordExpUpper t p) := by
  have he : cliffordExp t = fun q : ℝ × EuclideanPoint n =>
      Real.exp (-√(∑ i, t i ^ 2) * q.1) • cliffordExpUpperFactor t q.2 +
        Real.exp (√(∑ i, t i ^ 2) * q.1) • (fun x => -cliffordExpLowerFactor t x) q.2 := by
    funext q
    rw [cliffordExp_eq_factors, neg_mul, smul_neg, sub_eq_add_neg]
  conv_lhs => rw [he]
  rw [smoothCKTimeDerivative_exp_smul_add _ _ (cliffordExpUpperFactor t)
    (fun x => -cliffordExpLowerFactor t x), cliffordExpLower_eq_smul, cliffordExpUpper_eq_smul]
  simp only [neg_mul, smul_neg, smul_add, smul_smul]
  module

/-- **`∂_{x₀} E = −2|t| E₂ + |t| E`** [BDS82, 15.4, p. 123]. -/
theorem smoothCKTimeDerivative_cliffordExp_eq_upper (t : EuclideanPoint n)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (cliffordExp t) p =
      (-(2 * √(∑ i, t i ^ 2))) • cliffordExpUpper t p + √(∑ i, t i ^ 2) • cliffordExp t p := by
  rw [smoothCKTimeDerivative_cliffordExp, cliffordExp_eq_sub]
  module

/-- **`∂_{x₀} E = −2|t| E₁ − |t| E`** [BDS82, 15.4, p. 123]. -/
theorem smoothCKTimeDerivative_cliffordExp_eq_lower (t : EuclideanPoint n)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (cliffordExp t) p =
      (-(2 * √(∑ i, t i ^ 2))) • cliffordExpLower t p - √(∑ i, t i ^ 2) • cliffordExp t p := by
  rw [smoothCKTimeDerivative_cliffordExp, cliffordExp_eq_sub]
  module

end Factors

end CliffordAnalysis
