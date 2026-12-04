/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBorelCoefficients
public import CliffordAnalysis.FunctionTheory.LaurentExponentialKernelEstimate
public import CliffordAnalysis.FunctionTheory.LaurentSingularPoints

/-!
# The outer terms `Q_k f` as fluxes against the zonal kernels

[BDS82, 12.1.3–12.1.4, pp. 86–88], in the model `ℝ^{n+1}` with `Cl_{0,n+1}`, `n ≥ 1`.

The source expands the Cauchy kernel in `|y| < |x|` as
`E(x − y) = ∑ₖ ω_{m+1}⁻¹ C(k+m−1, k+1) |x|^{−(m+k)} K_{k,m+1,x}(y)` [BDS82, (11.8), p. 78], the
`k`-th term an inner spherical monogenic of order `k` in `y` and an outer one of order `k` in
`x` [BDS82, 11.4.3, p. 79]. Here that term is `outerKernel n k x y`, the `k`-th Taylor term in `y`
of `E(x − y)`: `E = −σ⁻¹ K` the fundamental solution (`fundamentalSolution`), `K(z) = z/|z|^{n+1}`
and `σ` the area of `Sⁿ`, so that `outerKernel n k x y = −σ⁻¹ qₖ(y, x)` with the kernels
`qₖ(u, y)` of `Harmonic/LaurentKernel.lean`.

* `hasSum_outerKernel` — **the expansion (11.8)**: `E(x − y) = ∑ₖ outerKernel n k x y` for
  `|y| < |x|`.
* `outerPart` — **the outer terms by (12.5)** [BDS82, 12.1.4 (ii), p. 87]:
  `Q_k f(x) = ∫_{∂B(0,R')} outerKernel n k x (y) dσ_y f(y)`, in coordinates.
* `outerPart_eq_of_lt` — **the radius may be chosen arbitrarily** [BDS82, 12.1.4 (i), pp. 86–87]:
  for `f` monogenic in `|y| > R`, `Q_k f(x)` is the same for every `R' > R`; the kernel is right
  monogenic in `y` (`exists_outerKernel_eq_realize`).
* `hasSum_outerPart` — **the expansion of Theorem 12.1.3 with the terms (12.5)** [BDS82, 12.1.3,
  p. 86]: `f(x) = λ + ∑ₖ Q_k f(x)` for `f` monogenic in `|y| > R` with limit `λ` at infinity and
  `|x| > R`, for every `R' > R`.
* `norm_outerPart_le` — **the Cauchy estimate (12.6)** [BDS82, 12.1.4 (ii), p. 87], `n ≥ 2`:
  `|Q_k f(x)| ≤ C (k + 1)ⁿ (R'/|x|)^{n+k} sup_{|y|=R'} |f(y)|`, `C` depending only on `n`;
  `norm_outerPart_le_choose` — the same with the source's factor `C(k+n−1, k+1)(1 + k²)`.
* `outerPart_eq_ite_of_isOuterSphericalMonogenic` — `Q_k` reproduces the outer spherical
  monogenics of order `k` and annihilates those of other orders: the argument of
  [BDS82, 12.1.4 (iii), pp. 87–88].
* `outerPart_outerKernel_eq_ite` — **the orthogonality relation** [BDS82, 12.1.4 (iii), p. 88]:
  `∫_{∂B(0,R)} outerKernel n k x (y) dσ_y outerKernel n l y (u) = δ_{kl} outerKernel n k x (u)`,
  for every `R > 0`, `x ≠ 0` and `u`.

## The argument

(11.8) is `hasSum_laurentKernel`, the Taylor series of `K` at `x`. For (12.5), Cauchy's formula
outside a ball [BDS82, 9.8] (`cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto`) gives
`f(x) = λ − ∫ E(y − x) dσ_y f(y)` on a sphere `R < |y| = ρ < |x|`; the series (11.8) is integrated
termwise there (`hasSum_ballFluxMul_of_hasSum`), dominated by `|qₖ(y, x)| ≤ M (ρ/ρ')ᵏ`,
`ρ < ρ' < |x|` (`exists_norm_laurentKernel_le`), and the sphere is moved to `R'` by (i). The
estimate (12.6) is the kernel bound `|qₖ(u, y)| ≤ C bₖ |u|ᵏ/|y|^{k+n}`, `bₖ ≤ (2n − 1)(k + 1)ⁿ`
(`exists_norm_laurentKernel_le_uniform`, `gegenbauerBound_le_pow`), integrated over the sphere.
For (iii), the source substitutes the outer spherical monogenic `y ↦ outerKernel n l y (u)` for
`f` in (12.4)–(12.5): by homogeneity, `Q_k f(t x) = t^{−(k+n)} Q_k f(x)` and
`f(t x) = t^{−(l+n)} f(x)`, so the expansion at `t x`, `t > 0`, is a power series in `1/t`
whose coefficients are read off by `eq_of_hasSum_pow_smul`.

## Deviations

The source's `K_{k,m+1,x}(y) = (m − 1)⁻¹ D̄_y(|y|^{k+1} L_{k+1,m+1}(⟨y/|y|, x/|x|⟩))`, built from
the Legendre polynomials [BDS82, p. 78], is not constructed: `outerKernel` is the `k`-th term of
(11.8) itself, the source's `ω_{m+1}⁻¹ C(k+m−1, k+1) |x|^{−(m+k)} K_{k,m+1,x}(y)` as a whole, and
the identity (12.5) between this flux and the source's (12.4) through the `W_{l₁…lₖ}`, `V_{l₁…lₖ}`
is not stated, the `V_{l₁…lₖ}` not being built in this model. The source's `ℝ^{m+1}` is `ℝ^{n+1}`
here, `m = n`, with `Cl_{0,n+1}` in place of its `A = ℝ_{0,m}`. The estimate (12.6) is proved with
the growth factor `(k + 1)ⁿ` (`norm_outerPart_le`) and, through `(k + 1)^{m+2} ≤ 2 m! C(k+m+1,
k+1)(1 + k²)`, with the source's `C(k+m−1, k+1)(1 + k²)` (`norm_outerPart_le_choose`); the bound
`bₖ` takes the place of the source's (11.12), which is `FunctionTheory/CauchyKernelTerms.lean`.
Norms are those of the coordinates, equivalent to the source's `|·|₀`. The relation (iii) is stated
for the terms of (11.8) as wholes: it is the source's relation multiplied by `ω_{m+1}⁻¹ C(l+m−1,
l+1)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The kernel and the expansion (11.8) -/

/-- **The `k`-th term of the expansion (11.8) of the Cauchy kernel** [BDS82, (11.8), p. 78;
11.4.3, p. 79]: `outerKernel n k x y = −σ⁻¹ qₖ(y, x)`, the `k`-th Taylor term in `y` of
`E(x − y)`, the source's `ω_{m+1}⁻¹ C(k+m−1, k+1) |x|^{−(m+k)} K_{k,m+1,x}(y)`. -/
def outerKernel (n k : ℕ) (x y : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  -((sphereMeasure (n + 1)).real univ)⁻¹ •
    (euclideanCliffordCoordinateEquiv (n + 1)).symm
      (laurentKernel (n + 1) k ((euclideanSpaceEquiv (n + 1)).symm y)
        ((euclideanSpaceEquiv (n + 1)).symm x))

/-- `outerKernel` in coordinates. -/
theorem euclideanCliffordCoordinateEquiv_outerKernel (k : ℕ) (x y : EuclideanPoint (n + 1)) :
    𝔈 (outerKernel n k x y) = -((sphereMeasure (n + 1)).real univ)⁻¹ •
      laurentKernel (n + 1) k ((𝔢).symm y) ((𝔢).symm x) := by
  simp [outerKernel]

/-- **The expansion (11.8) of the Cauchy kernel** [BDS82, (11.8), p. 78]:
`E(x − y) = ∑ₖ outerKernel n k x y` for `|y| < |x|`, in coordinates. -/
theorem hasSum_outerKernel (hn : 1 ≤ n) {x y : EuclideanPoint (n + 1)}
    (hxy : euclideanNorm y < euclideanNorm x) :
    HasSum (fun k => 𝔈 (outerKernel n k x y)) (𝔈 (fundamentalSolution (n + 1) (x - y))) := by
  have h := (hasSum_laurentKernel (n := n + 1) (by omega) (u := (𝔢).symm y) (y := (𝔢).symm x)
    (by rw [norm_euclideanSpaceEquiv_symm, norm_euclideanSpaceEquiv_symm]; exact hxy)).const_smul
    (-((sphereMeasure (n + 1)).real univ)⁻¹)
  convert h using 1
  · funext k
    exact euclideanCliffordCoordinateEquiv_outerKernel k x y
  · simp [fundamentalSolution, cliffordCoordinatesL2, cliffordCoordinates_apply, map_sub]

/-- **The kernel is an inner spherical monogenic in `y`, left and right** [BDS82, 11.4.3, p. 79]:
for `x ≠ 0`, `outerKernel n k x = −σ⁻¹ Q` with `Q` homogeneous monogenic of degree `k`, left and
right monogenic in `ℝ^{n+1}`. -/
theorem exists_outerKernel_eq_realize (hn : 1 ≤ n) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0)
    (k : ℕ) :
    ∃ Q ∈ homogeneousMonogenicSubmodule (n + 1) k,
      outerKernel n k x = (fun y => -((sphereMeasure (n + 1)).real univ)⁻¹ •
        cliffordPolynomialRealize (n + 1) Q y) ∧
      SmoothMonogenic (cliffordPolynomialRealize (n + 1) Q) ∧
      SmoothRightMonogenicOnNhd (cliffordPolynomialRealize (n + 1) Q) univ := by
  have hX : (𝔢).symm x ≠ 0 := fun h => hx (by simpa using congrArg (𝔢) h)
  obtain ⟨Q, hQ, hQu, hm, hr⟩ := laurentKernel_smoothRightMonogenic (n := n + 1) (by omega) hX k
  refine ⟨Q, hQ, ?_, hm, hr⟩
  funext y
  simp [outerKernel, hQu, cliffordCoordinatesL2, cliffordCoordinates_apply]

/-- `outerKernel n k (t x) = t^{−(k+n)} outerKernel n k x` for `t > 0`. -/
theorem outerKernel_smul (hn : 1 ≤ n) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) (k : ℕ) (y : EuclideanPoint (n + 1)) :
    outerKernel n k (t • x) y = t ^ (-((k : ℝ) + n)) • outerKernel n k x y := by
  have hX : (𝔢).symm x ≠ 0 := fun h => hx (by simpa using congrArg (𝔢) h)
  have h := laurentKernel_smul_right (n := n + 1) (by omega) hX ht k ((𝔢).symm y)
  rw [show -((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) = -((k : ℝ) + n) by push_cast; ring] at h
  simp only [outerKernel, map_smul, h, smul_comm (t ^ (-((k : ℝ) + n)))]

/-! ## Fluxes -/

/-- The flux is real linear in `f`. -/
theorem ballFluxMul_smul_right (c : EuclideanPoint (n + 1)) (R r : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c R g (fun y => r • f y) = r • ballFluxMul c R g f := by
  simp only [ballFluxMul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, mul_smul_comm, map_smul, smul_comm r]

/-- `‖ι(ω)‖ ≤ ‖ι‖` on the unit sphere, in coordinates. -/
theorem norm_cliffordVectorCoord_unitSphere_le (u : unitSphere (n + 1)) :
    ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ ≤ ‖cliffordVectorCoord (n + 1)‖ := by
  refine ((cliffordVectorCoord (n + 1)).le_opNorm _).trans ?_
  have h1 : ‖𝔢 (u : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ 1 := by
    refine (norm_le_euclideanNorm _).trans (le_of_eq ?_)
    rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 u.2]
  calc ‖cliffordVectorCoord (n + 1)‖ * ‖𝔢 (u : EuclideanSpace ℝ (Fin (n + 1)))‖
      ≤ ‖cliffordVectorCoord (n + 1)‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := mul_one _

/-- **The flux is bounded by the data**: `‖∫_{|y−c|=R} g dσ f‖ ≤ |R|ⁿ σ ‖𝕄‖² ‖ι‖ G F` for bounds
`G`, `F` of `g`, `f` on the sphere. -/
theorem norm_ballFluxMul_le_mul {c : EuclideanPoint (n + 1)} {R : ℝ}
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {G F : ℝ}
    (hG : ∀ u : unitSphere (n + 1), ‖cliffordCoordinates g (c + R • 𝔢 u)‖ ≤ G)
    (hF : ∀ u : unitSphere (n + 1), ‖cliffordCoordinates f (c + R • 𝔢 u)‖ ≤ F) :
    ‖ballFluxMul c R g f‖ ≤ |R| ^ n * (sphereMeasure (n + 1)).real univ *
      (‖𝕄‖ ^ 2 * ‖cliffordVectorCoord (n + 1)‖) * G * F := by
  refine (norm_ballFluxMul_le (M := ‖𝕄‖ * (‖𝕄‖ * G * ‖cliffordVectorCoord (n + 1)‖) * F)
    fun u => ?_).trans (le_of_eq (by rw [norm_pow, Real.norm_eq_abs]; ring))
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG u)
  have h1 : ‖𝕄 (cliffordCoordinates g (c + R • 𝔢 u)) (cliffordVectorCoord (n + 1) (𝔢 u))‖ ≤
      ‖𝕄‖ * G * ‖cliffordVectorCoord (n + 1)‖ :=
    ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hG u) (by positivity))
      (norm_cliffordVectorCoord_unitSphere_le u) (by positivity)
      (mul_nonneg (by positivity) hG0))
  exact ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
    (hF u) (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hG0) (by positivity))))

/-! ## The outer terms (12.5) -/

/-- **The outer term `Q_k f(x)` by (12.5)** [BDS82, 12.1.4 (ii), (12.5), p. 87]:
`Q_k f(x) = ∫_{∂B(0,R)} outerKernel n k x (y) dσ_y f(y)`, in coordinates. -/
def outerPart (n : ℕ) (R : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (k : ℕ) (x : EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  ballFluxMul 0 R (outerKernel n k x) f

/-- **The radius may be chosen arbitrarily** [BDS82, 12.1.4 (i), pp. 86–87]: for `f` monogenic in
`|y| > R` and `x ≠ 0`, `Q_k f(x) = ∫_{∂B(0,R')} outerKernel n k x dσ f` is the same for all
`R' > R`, the kernel being right monogenic in `y`. -/
theorem outerPart_eq_of_lt (hn : 1 ≤ n) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R R₁ R₂ : ℝ} (hR : 0 ≤ R)
    (h1 : R < R₁) (h2 : R < R₂) (hf : CliffordContDiffOn 1 f {y | R < euclideanNorm y})
    (hD : EqOn (smoothDirac f) 0 {y | R < euclideanNorm y}) (k : ℕ) :
    outerPart n R₁ f k x = outerPart n R₂ f k x := by
  obtain ⟨Q, -, hQ, hm, hr⟩ := exists_outerKernel_eq_realize hn hx k
  simp only [outerPart, hQ, ballFluxMul_smul_left]
  rw [ballFluxMul_eq_of_exterior hR h1 h2 ((cliffordSmoothOn_univ.2 hm.1).cliffordContDiffOn 1)
    (fun y _ => (hr y (mem_univ _)).2) hf hD]

/-- `Q_k f(t x) = t^{−(k+n)} Q_k f(x)` for `t > 0`: `Q_k f` is homogeneous of degree `−(k+n)`. -/
theorem outerPart_smul (hn : 1 ≤ n) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) (R : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (k : ℕ) : outerPart n R f k (t • x) = t ^ (-((k : ℝ) + n)) • outerPart n R f k x := by
  simp only [outerPart]
  rw [show outerKernel n k (t • x) = fun y => t ^ (-((k : ℝ) + n)) • outerKernel n k x y from
    funext (outerKernel_smul hn hx ht k), ballFluxMul_smul_left]

/-- **The expansion of Theorem 12.1.3 with the terms (12.5)** [BDS82, 12.1.3, p. 86; 12.1.4 (i),
(12.5), pp. 86–87]: for `f` monogenic of class `C¹` in `|y| > R` with limit `λ` at infinity,
`f(x) = λ + ∑ₖ Q_k f(x)` for `|x| > R`, `Q_k f(x) = ∫_{∂B(0,R')} outerKernel n k x dσ f` for any
`R' > R`. -/
theorem hasSum_outerPart (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R R' : ℝ} (hR : 0 ≤ R)
    (hf : CliffordContDiffOn 1 f {y | R < euclideanNorm y})
    (hD : EqOn (smoothDirac f) 0 {y | R < euclideanNorm y}) {A : EuclideanCliffordAlgebra (n + 1)}
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 (𝔈 A))) (hRR' : R < R')
    {x : EuclideanPoint (n + 1)} (hx : R < euclideanNorm x) :
    HasSum (fun k => outerPart n R' f k x) (𝔈 (f x) - 𝔈 A) := by
  set d := euclideanNorm x with hd
  have hx0 : x ≠ 0 := fun h => by
    rw [hd, h, ← norm_euclideanSpaceEquiv_symm, map_zero, norm_zero] at hx; linarith
  set X := (𝔢).symm x with hXdef
  have hX0 : X ≠ 0 := fun h => hx0 (by rw [hXdef] at h; simpa using congrArg (𝔢) h)
  have hXd : ‖X‖ = d := norm_euclideanSpaceEquiv_symm x
  set ρ := (R + d) / 2 with hρdef
  have hRρ : R < ρ := by rw [hρdef]; linarith
  have hρd : ρ < d := by rw [hρdef]; linarith
  have hρ0 : 0 < ρ := hR.trans_lt hRρ
  set ρ' := (ρ + d) / 2 with hρ'def
  have hρρ' : ρ < ρ' := by rw [hρ'def]; linarith
  have hρ'd : ρ' < d := by rw [hρ'def]; linarith
  have hρ'0 : 0 < ρ' := hρ0.trans hρρ'
  set U := {y : EuclideanPoint (n + 1) | R < euclideanNorm y} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const continuous_euclideanNorm
  -- Cauchy's formula outside `|y| = ρ`
  have hcf := cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto (c := 0) (x := x) hρ0
    (by rw [sub_zero]; exact hρd) hU (fun y hy => by
      have h : ρ ≤ euclideanNorm (y - 0) := hy
      rw [sub_zero] at h
      show R < euclideanNorm y
      linarith) hf hD hlim
  -- the kernel on the sphere `|y| = ρ`
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le (n := n + 1) (by omega) hX0 hρ'0
    (by rw [hXd]; exact hρ'd)
  have hsph : ∀ u : unitSphere (n + 1),
      euclideanNorm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 u) = ρ := fun u => by
    rw [zero_add, euclideanNorm_smul_euclideanSpaceEquiv hρ0.le]
  have hsphU : {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = ρ} ⊆ U := fun y hy => by
    have h : euclideanNorm (y - 0) = ρ := hy
    rw [sub_zero] at h
    show R < euclideanNorm y
    linarith
  have hkc : ∀ k, ContinuousOn (cliffordCoordinates (outerKernel n k x))
      {y | euclideanNorm (y - 0) = ρ} := fun k => by
    obtain ⟨Q, -, hQ, hm, -⟩ := exists_outerKernel_eq_realize hn hx0 k
    have he : cliffordCoordinates (outerKernel n k x) =
        fun y => (-σ⁻¹) • cliffordCoordinates (cliffordPolynomialRealize (n + 1) Q) y := by
      funext y; simp [hQ, cliffordCoordinates_apply, hσdef]
    rw [he]
    exact ((show ContDiff ℝ ∞ (cliffordCoordinates (cliffordPolynomialRealize (n + 1) Q))
      from hm.1).continuous.const_smul (-σ⁻¹)).continuousOn
  have hsum := hasSum_ballFluxMul_of_hasSum (ρ := ρ) (f := f) hρ0.le
    (G := fun k => outerKernel n k x)
    (g := fun y => (-1 : ℝ) • fundamentalSolution (n + 1) (y - x)) hkc
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn.mono hsphU)
    (fun u => by
      have h := hasSum_outerKernel hn (x := x) (y := 0 + ρ • 𝔢 u) (by rw [hsph u]; exact hρd)
      simp only [cliffordCoordinates_apply]
      convert h using 2
      simp only [fundamentalSolution]
      rw [show x - (0 + ρ • 𝔢 u) = -(0 + ρ • 𝔢 u - x) by abel, cauchyKernel_neg, smul_neg,
        neg_one_smul])
    (m := fun k => |σ⁻¹| * (M * (ρ / ρ') ^ k))
    (((summable_geometric_of_lt_one (div_nonneg hρ0.le hρ'0.le)
      ((div_lt_one hρ'0).2 hρρ')).mul_left M).mul_left _)
    (fun k u => by
      rw [cliffordCoordinates_apply, euclideanCliffordCoordinateEquiv_outerKernel, norm_smul,
        norm_neg, Real.norm_eq_abs, ← hσdef, ← hXdef]
      refine mul_le_mul_of_nonneg_left ((hM k _).trans (le_of_eq ?_)) (abs_nonneg _)
      rw [norm_euclideanSpaceEquiv_symm, hsph u])
  rw [ballFluxMul_smul_left] at hsum
  have hval : 𝔈 (f x) - 𝔈 A =
      (-1 : ℝ) • ballFluxMul 0 ρ (fun y => fundamentalSolution (n + 1) (y - x)) f := by
    have h := hcf
    rw [cliffordCoordinates_apply] at h
    rw [h, neg_one_smul]
    abel
  rw [hval]
  exact hsum.congr_fun fun k => outerPart_eq_of_lt hn hx0 hR hRR' hRρ hf hD k

/-! ## The Cauchy estimate (12.6) -/

/-- **The Cauchy estimate (12.6)** [BDS82, 12.1.4 (ii), (12.6), p. 87], `n ≥ 2`: there is a
constant `C` depending only on `n` such that
`|Q_k f(x)| ≤ C (k + 1)ⁿ (R'/|x|)^{n+k} sup_{|y|=R'} |f(y)|` for every `R' > 0`, `x ≠ 0` and `f`,
`Q_k f(x) = ∫_{∂B(0,R')} outerKernel n k x dσ f`. The source's factor `C(k+m−1, k+1)(1 + k²)`,
`m = n`, is of the same order `kⁿ`. -/
theorem norm_outerPart_le (hn : 2 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) {R : ℝ}, 0 < R →
      ∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (M : ℝ),
      (∀ u : unitSphere (n + 1), ‖𝔈 (f (R • 𝔢 u))‖ ≤ M) →
      ∀ x : EuclideanPoint (n + 1), x ≠ 0 →
        ‖outerPart n R f k x‖ ≤ C * ((k : ℝ) + 1) ^ n * (R / euclideanNorm x) ^ (k + n) * M := by
  obtain ⟨C₀, hC₀, hq⟩ := exists_norm_laurentKernel_le_uniform (n := n + 1) (by omega)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ sphereMeasure_real_univ_pos (by omega)
  have h23 : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) - 3 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  refine ⟨‖𝕄‖ ^ 2 * ‖cliffordVectorCoord (n + 1)‖ * C₀ * (2 * ((n + 1 : ℕ) : ℝ) - 3),
    mul_nonneg (mul_nonneg (by positivity) hC₀) h23, fun k R hR f M hfM x hx => ?_⟩
  obtain ⟨X, hXdef⟩ : ∃ X, X = (𝔢).symm x := ⟨_, rfl⟩
  have hX0 : X ≠ 0 := fun h => hx (by simpa [hXdef] using congrArg (𝔢) h)
  obtain ⟨d, hd⟩ : ∃ d, d = euclideanNorm x := ⟨_, rfl⟩
  have hXd : ‖X‖ = d := by rw [hXdef, hd, norm_euclideanSpaceEquiv_symm]
  have hd0 : 0 < d := hXd ▸ norm_pos_iff.2 hX0
  have hb := gegenbauerBound_le_pow (n := n + 1) (by omega) k
  rw [Nat.add_sub_cancel] at hb
  -- the kernel on the sphere
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = σ⁻¹ * (C₀ * ((2 * ((n + 1 : ℕ) : ℝ) - 3) * ((k : ℝ) + 1) ^ n) *
      (R ^ k * (d ^ (k + n))⁻¹)) := ⟨_, rfl⟩
  have hG : ∀ u : unitSphere (n + 1),
      ‖cliffordCoordinates (outerKernel n k x) (0 + R • 𝔢 u)‖ ≤ G := fun u => by
    rw [cliffordCoordinates_apply, euclideanCliffordCoordinateEquiv_outerKernel, norm_smul,
      norm_neg, Real.norm_eq_abs, ← hσdef, abs_of_pos (inv_pos.2 hσ), hGdef, ← hXdef]
    refine mul_le_mul_of_nonneg_left ((hq k _ X hX0).trans ?_) (inv_pos.2 hσ).le
    have hu : ‖(𝔢).symm (0 + R • 𝔢 u)‖ = R := by
      rw [norm_euclideanSpaceEquiv_symm, zero_add, euclideanNorm_smul_euclideanSpaceEquiv hR.le]
    have hpow : ‖X‖ ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1)) = (d ^ (k + n))⁻¹ := by
      rw [hXd, show -((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) = -((k + n : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hd0.le, Real.rpow_natCast]
    rw [hu, hpow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC₀)
      (mul_nonneg (pow_nonneg hR.le _) (inv_nonneg.2 (pow_nonneg hd0.le _)))
  have hF : ∀ u : unitSphere (n + 1), ‖cliffordCoordinates f (0 + R • 𝔢 u)‖ ≤ M := fun u => by
    rw [cliffordCoordinates_apply, zero_add]; exact hfM u
  refine (norm_ballFluxMul_le_mul hG hF).trans (le_of_eq ?_)
  rw [← hσdef, hGdef, ← hd, abs_of_pos hR, div_pow, pow_add R]
  field_simp

/-- `(k + 1)^{m+2} ≤ 2 m! C(k + m + 1, k + 1)(1 + k²)`: the growth factor of `norm_outerPart_le`
against the source's, from `C(k + m + 1, m) ≥ (k + 2)^m/m!` (`Nat.pow_le_choose`). -/
theorem pow_le_two_mul_factorial_mul_choose (m k : ℕ) :
    ((k : ℝ) + 1) ^ (m + 2) ≤
      2 * m.factorial * ((k + (m + 2) - 1).choose (k + 1) : ℝ) * (1 + (k : ℝ) ^ 2) := by
  rw [show k + (m + 2) - 1 = (k + 1) + m by omega, Nat.choose_symm_add]
  have h2 := Nat.pow_le_choose (α := ℝ) m (k + 1 + m)
  rw [show k + 1 + m + 1 - m = k + 2 by omega] at h2
  simp only [Nat.cast_add, Nat.cast_ofNat] at h2
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : ((k : ℝ) + 1) ^ m ≤ ((k : ℝ) + 2) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have h4 : ((k : ℝ) + 1) ^ 2 ≤ 2 * (1 + (k : ℝ) ^ 2) := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
  calc ((k : ℝ) + 1) ^ (m + 2) = ((k : ℝ) + 1) ^ m * ((k : ℝ) + 1) ^ 2 := pow_add _ _ _
    _ ≤ ((k : ℝ) + 2) ^ m * (2 * (1 + (k : ℝ) ^ 2)) :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
    _ ≤ ((k + 1 + m).choose m * m.factorial) * (2 * (1 + (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- **The Cauchy estimate (12.6) with the source's growth factor** [BDS82, 12.1.4 (ii), (12.6),
p. 87], `n ≥ 2`, `m = n`: `|Q_k f(x)| ≤ C C(k+m−1, k+1)(1 + k²)(R'/|x|)^{m+k} sup_{|y|=R'} |f(y)|`,
`C` depending only on `n`. -/
theorem norm_outerPart_le_choose (hn : 2 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) {R : ℝ}, 0 < R →
      ∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (M : ℝ),
      (∀ u : unitSphere (n + 1), ‖𝔈 (f (R • 𝔢 u))‖ ≤ M) →
      ∀ x : EuclideanPoint (n + 1), x ≠ 0 →
        ‖outerPart n R f k x‖ ≤ C * ((k + n - 1).choose (k + 1) : ℝ) * (1 + (k : ℝ) ^ 2) *
          (R / euclideanNorm x) ^ (k + n) * M := by
  obtain ⟨C, hC, h⟩ := norm_outerPart_le hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨C * (2 * m.factorial), mul_nonneg hC (by positivity),
    fun k R hR f M hfM x hx => (h k hR f M hfM x hx).trans ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hfM ⟨EuclideanSpace.single 0 1, by simp⟩)
  have hq : 0 ≤ (R / euclideanNorm x) ^ (k + (m + 2)) :=
    pow_nonneg (div_nonneg hR.le (euclideanNorm_nonneg _)) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_two_mul_factorial_mul_choose m k) hC) hq) hM).trans (le_of_eq ?_)
  ring

/-! ## The orthogonality relation of 12.1.4 (iii) -/

/-- **`Q_k` on an outer spherical monogenic** [BDS82, 12.1.4 (iii), pp. 87–88; 12.1.5, p. 88]:
for `F` an outer spherical monogenic of order `l`, `R > 0` and `x ≠ 0`,
`∫_{∂B(0,R)} outerKernel n k x dσ F = δ_{kl} F(x)`. The expansion of 12.1.3 at `t x`, `t > 0`,
is a power series in `1/t` (`outerPart_smul` and the homogeneity of `F`). -/
theorem outerPart_eq_ite_of_isOuterSphericalMonogenic (hn : 1 ≤ n) {l : ℕ}
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : IsOuterSphericalMonogenic l F) {R : ℝ} (hR : 0 < R) {x : EuclideanPoint (n + 1)}
    (hx : x ≠ 0) (k : ℕ) :
    outerPart n R F k x = if k = l then 𝔈 (F x) else 0 := by
  obtain ⟨hsm, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 hF.1
  have hsub : {y : EuclideanPoint (n + 1) | 0 < euclideanNorm y} ⊆ {0}ᶜ := fun y hy h0 => by
    have h : 0 < euclideanNorm y := hy
    rw [show y = 0 from h0, ← norm_euclideanSpaceEquiv_symm, map_zero, norm_zero] at h
    exact lt_irrefl _ h
  have hf1 : CliffordContDiffOn 1 F {y | 0 < euclideanNorm y} :=
    ((hsm.cliffordContDiffOn 1 : ContDiffOn ℝ 1 (cliffordCoordinates F) {0}ᶜ).mono hsub)
  have hD1 : EqOn (smoothDirac F) 0 {y | 0 < euclideanNorm y} := hD.mono hsub
  have hlim : Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 (𝔈 0)) := by
    rw [map_zero]; exact tendsto_cliffordCoordinates_cocompact_of_isOuterSphericalMonogenic hn hF
  have hX0 : (𝔢).symm x ≠ 0 := fun h => hx (by simpa using congrArg (𝔢) h)
  -- the geometric bound of the coefficients
  have hp : Continuous fun u : unitSphere (n + 1) => (0 : EuclideanPoint (n + 1)) + R • 𝔢 u := by
    fun_prop
  have hne : ∀ u : unitSphere (n + 1), (0 : EuclideanPoint (n + 1)) + R • 𝔢 u ≠ 0 := fun u h => by
    have h1 : euclideanNorm ((0 : EuclideanPoint (n + 1)) + R • 𝔢 u) = R := by
      rw [zero_add, euclideanNorm_smul_euclideanSpaceEquiv hR.le]
    rw [h, ← norm_euclideanSpaceEquiv_symm, map_zero, norm_zero] at h1
    exact hR.ne h1
  have hFc : Continuous fun u : unitSphere (n + 1) =>
      cliffordCoordinates F ((0 : EuclideanPoint (n + 1)) + R • 𝔢 u) :=
    continuous_iff_continuousAt.2 fun u =>
      ((cliffordSmoothAt_iff.1 (hF.1 _ (hne u)).1).continuousAt).comp
        (f := fun u : unitSphere (n + 1) => (0 : EuclideanPoint (n + 1)) + R • 𝔢 u)
        hp.continuousAt
  obtain ⟨Fb, hFb⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le (n := n + 1) (by omega) hX0
    (half_pos (norm_pos_iff.2 hX0)) (half_lt_self (norm_pos_iff.2 hX0))
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = R / (‖(𝔢).symm x‖ / 2) := ⟨_, rfl⟩
  have hr : 0 ≤ r := by rw [hrdef]; exact div_nonneg hR.le (by positivity)
  have hcoef : ∀ j, ‖outerPart n R F j x‖ ≤
      (|R| ^ n * σ * (‖𝕄‖ ^ 2 * ‖cliffordVectorCoord (n + 1)‖) * (|σ⁻¹| * M) * Fb) * r ^ j := by
    intro j
    have hG : ∀ u : unitSphere (n + 1),
        ‖cliffordCoordinates (outerKernel n j x) (0 + R • 𝔢 u)‖ ≤ |σ⁻¹| * M * r ^ j := fun u => by
      rw [cliffordCoordinates_apply, euclideanCliffordCoordinateEquiv_outerKernel, norm_smul,
        norm_neg, Real.norm_eq_abs, ← hσdef, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hM j _).trans (le_of_eq ?_)) (abs_nonneg _)
      rw [norm_euclideanSpaceEquiv_symm (0 + R • 𝔢 u), zero_add,
        euclideanNorm_smul_euclideanSpaceEquiv hR.le, hrdef]
    have h := norm_ballFluxMul_le_mul (g := outerKernel n j x) (f := F) hG
      (fun u => hFb u (mem_univ _))
    rw [← hσdef] at h
    refine h.trans (le_of_eq ?_)
    ring
  -- the expansion at `t x`
  have hexp : ∀ s : ℝ, 0 < s → s < 1 →
      HasSum (fun j => s ^ j • outerPart n R F j x) (s ^ l • 𝔈 (F x)) := by
    intro s hs _
    have ht : 0 < s⁻¹ := inv_pos.2 hs
    have hpow : ∀ j : ℕ, (s⁻¹) ^ (-((j : ℝ) + n)) = s ^ n * s ^ j := fun j => by
      rw [Real.inv_rpow hs.le, Real.rpow_neg hs.le, inv_inv,
        show (j : ℝ) + n = ((j + n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_add,
        mul_comm]
    have hxt : 0 < euclideanNorm (s⁻¹ • x) := by
      rw [← norm_euclideanSpaceEquiv_symm, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_pos ht (norm_pos_iff.2 hX0)
    have h := hasSum_outerPart hn le_rfl hf1 hD1 hlim hR hxt
    rw [map_zero, sub_zero, hF.2 _ ht, map_smul,
      show -((l : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) = -((l : ℝ) + n) by push_cast; ring, hpow] at h
    have h' : HasSum (fun j => (s ^ n * s ^ j) • outerPart n R F j x)
        ((s ^ n * s ^ l) • 𝔈 (F x)) :=
      h.congr_fun fun j => by rw [outerPart_smul hn hx ht, hpow]
    have h2 := h'.const_smul ((s ^ n)⁻¹)
    have hsn : (s ^ n)⁻¹ * s ^ n = 1 := inv_mul_cancel₀ (pow_ne_zero _ hs.ne')
    simpa only [smul_smul, ← mul_assoc, hsn, one_mul] using h2
  exact eq_of_hasSum_pow_smul one_pos hr hcoef hexp k

/-- **The orthogonality relation** [BDS82, 12.1.4 (iii), pp. 87–88]: for `R > 0`, `x ≠ 0` and any
`u`, `∫_{∂B(0,R)} outerKernel n k x (y) dσ_y outerKernel n l y (u) = δ_{kl} outerKernel n k x (u)`,
in coordinates: the source's
`δ K_{k,m+1,x}(u)/|x|^{m+k} = ω_{m+1}⁻¹ C(k+m−1, k+1) ∫_{∂B(0,R)} K_{k,m+1,x}(y)/|x|^{m+k} dσ_y
K_{l,m+1,y}(u)/|y|^{m+l}` multiplied by `ω_{m+1}⁻¹ C(l+m−1, l+1)`, the constant of the `l`-th
term of (11.8). -/
theorem outerPart_outerKernel_eq_ite (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) (u : EuclideanPoint (n + 1)) (k l : ℕ) :
    outerPart n R (fun y => outerKernel n l y u) k x =
      if k = l then 𝔈 (outerKernel n k x u) else 0 := by
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U, U = (𝔢).symm u := ⟨_, rfl⟩
  have hF := isOuterSphericalMonogenic_laurentKernelFun (n := n + 1) (by omega) l U
  have hcongr : outerPart n R (fun y => outerKernel n l y u) k x =
      outerPart n R (fun y => (-σ⁻¹) • laurentKernelFun (n + 1) l U y) k x := by
    refine ballFluxMul_congr fun w => ⟨rfl, ?_⟩
    have hne : (0 : EuclideanPoint (n + 1)) + R • 𝔢 w ≠ 0 := fun h => by
      have h1 : euclideanNorm ((0 : EuclideanPoint (n + 1)) + R • 𝔢 w) = R := by
        rw [zero_add, euclideanNorm_smul_euclideanSpaceEquiv hR.le]
      rw [h, ← norm_euclideanSpaceEquiv_symm, map_zero, norm_zero] at h1
      exact hR.ne h1
    simp only [laurentKernelFun, hne, ↓reduceIte, outerKernel, hσdef, hUdef]
  rw [hcongr, outerPart, ballFluxMul_smul_right, ← outerPart,
    outerPart_eq_ite_of_isOuterSphericalMonogenic hn hF hR hx k]
  split_ifs with hkl
  · subst hkl
    simp [outerKernel, laurentKernelFun, hx, hσdef, hUdef]
  · simp

end CliffordAnalysis
