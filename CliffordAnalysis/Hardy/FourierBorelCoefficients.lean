/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.FourierBorelGrowth
import CliffordAnalysis.Hardy.MultipleTaylor

/-!
# The Laurent coefficients of the Fourier–Borel transform `σ(T)`

[BDS82, 32.18, pp. 279–280], `n + 1 ≥ 3`, at the level of functions. With `σ(T) = σ₊(T) − σ₋(T)`
of `Hardy/FourierBorelGrowth.lean` (`fourierBorel`), `σ₊(T)(y) = ∫_{|u|=ρ₂} H(u, y) dσ_u T(u)`,
`σ₋(T)(y) = ∫_{|u|=ρ₁} H(y, u) dσ_u T(u)`, `H = ∑ₖ qₖ/k!`, we prove the term-by-term computation
in the proof of Theorem 32.18 [BDS82, p. 280]:

* **the inner terms**: for `T` left monogenic of class `C¹` near the closed ball `|u| ≤ ρ` with
  Taylor series `T = ∑ Aₖ` on `|u| < ρ`, `Aₖ` homogeneous monogenic of degree `k`,
  `∫_{|u|=ρ} qₖ(y, u) dσ_u T(u) = −σ(Sⁿ) Aₖ(y)` for every `y ∈ ℝ^{n+1}`
  (`fourierBorelMinusTerm_eq`), hence `σ₋(T) = −σ(Sⁿ) ∑ₖ Aₖ/k!` on `ℝ^{n+1}`
  (`hasSum_fourierBorelMinus`, `hasSum_fourierBorel_sub_fourierBorelPlus`);
* **the outer terms**: for `T` left monogenic of class `C¹` near `|u| ≥ ρ`, `T → 0` at infinity,
  with Laurent series `T = ∑ x Bₖ(x)/|x|^{n+1+2k}` on `|x| > ρ`,
  `∫_{|u|=ρ} qₖ(u, y) dσ_u T(u) = −σ(Sⁿ) y Bₖ(y)/|y|^{n+1+2k}` for every `y ≠ 0`
  (`fourierBorelPlusTerm_eq`), hence `σ₊(T)(y) = −σ(Sⁿ) ∑ₖ y Bₖ(y)/(k! |y|^{n+1+2k})`
  (`hasSum_fourierBorelPlus`);
* **the Laurent coefficients of `σ(T)`** (`hasSum_laurent_fourierBorel`): for `T` of both kinds
  (`T ∈ M_(r)(R₁, R₂)`, `R₁ ≤ R₂`, `ρ₁ < R₁`, `ρ₂ > R₂`),
  `σ(T)(y) = ∑ₖ (σ(Sⁿ)/k!) Aₖ(y) − ∑ₖ (σ(Sⁿ)/k!) y Bₖ(y)/|y|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}`: the
  source's `Pₖ f(ω) = −(ω_{m+1}/k!) Pₖ T(ω)` and `Qₖ f(ω) = (ω_{m+1}/k!) Qₖ T(ω)`, up to the sign
  convention of the kernel (see Deviations);
* **Theorem 32.18 (ii), "only if", for the coefficients of `σ(T)`**
  (`exists_laurent_coeff_le_fourierBorel_lt`): for `T` a germ of `M̄_(r)(R₁, R₂)` as in Theorem
  32.17 (ii), `σ(T)` has a Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}`
  with `‖Aₖ|_S‖ ≤ K (1 − δ)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1 − δ) R₂)ᵏ/k!` for some
  `0 < δ < 1`, through 32.17 (ii) (`fourierBorel_exp_type_lt`) and 32.12.2–32.12.3
  (`exists_laurent_coeff_le_of_exp_type_lt`), as `exists_laurent_coeff_le_fourierBorel` obtains
  the "only if" half of 32.18 (i).

## The argument

On `|u| = ρ`, `|qₖ(y, u)| ≤ C (2|y|/ρ)ᵏ` (`exists_norm_laurentKernel_sphere_le`) and
`|qₖ(u, y)| ≤ C |y|^{−n} (2ρ/|y|)ᵏ` (`exists_norm_laurentKernel_le_outer`), from
`exists_norm_laurentKernel_le_uniform` and the Gegenbauer bound `bₖ ≤ M 2ᵏ`; so the fluxes are
taken term by term (`hasSum_ballFluxMul_of_hasSum`, through `hasSum_integral_of_tsum_norm_le` of
`Hardy/MultipleTaylor.lean`). For `2|y| < ρ` the same bound sums `∑ₖ qₖ(y, u) = E(u − y)`
(`hasSum_laurentKernel`) under the flux, and the Cauchy integral formula
(`ballFluxMul_fundamentalSolution_sub`) gives `∑ₖ ∫ qₖ(y, u) dσ_u T(u) = −σ(Sⁿ) T(y)`
(`hasSum_fourierBorelMinusTerm_cauchy`); for `|y| > 2ρ`, `∑ₖ qₖ(u, y) = E(y − u)` and the
Cauchy formula outside a ball (`cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto`) give
`∑ₖ ∫ qₖ(u, y) dσ_u T(u) = −σ(Sⁿ) T(y)` (`hasSum_fourierBorelPlusTerm_cauchy`). The terms are
homogeneous of degree `k`, resp. `−(n + k)`, in `y` (`fourierBorelMinusTerm_smul`,
`fourierBorelPlusTerm_smul`, `outerLaurentTerm_smul`), so along each ray the two expansions of
`−σ(Sⁿ) T` are power series in one real variable (in `1/t` for the outer ones), whose coefficients
agree (`eq_of_hasSum_pow_smul`).

## Deviations

The kernel of the library is `E = x/|x|^{n+1}` (`cauchyKernel`), the negative of the source's
`x̄/|x|^{m+1}` [BDS82, 15.8.1, p. 132], so `qₖ`, `H` and `σ` are the negatives of the source's: the
source's `∫ qₖ(y, u) dσ_u T(u) = ω_{m+1} Pₖ T(y)` reads `−σ(Sⁿ) Aₖ(y)` here, and its
`Pₖ f = −(ω_{m+1}/k!) Pₖ T`, `Qₖ f = (ω_{m+1}/k!) Qₖ T` read `+σ(Sⁿ)/k!`, `−σ(Sⁿ)/k!`. The
expansions of `T` are hypotheses, and the sequence representation `(Pₖ f(ω), Qₖ f(ω))` is the
Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}`. Only the case `R₁ ≤ R₂` of
`M_(r)(R₁, R₂)` is treated term by term (the source: "the cases ... are treated along the same
lines"). The "if" halves of 32.18 (i)–(ii) and Theorem 32.19 (`σ(M_(r)(R₁, R₂)) =
Exp_(r)(R₁, R₂)` and `σ(M̄_(r)(R₁, R₂)) = \overline{Exp}_(r)(R₁, R₂)` as topological isomorphisms)
are not formalized: the modules, their sequence spaces `S_(r)(R₁, R₂)` and their topologies are not
formed, and the converse needs a `T` assembled from given coefficient sequences, with an exterior
part vanishing at infinity; at the level of functions, the "if" halves of 32.18 and 32.19 are
`Hardy/FourierBorelConverse.lean` (`R₁ ≤ R₂`) and `Hardy/FourierBorelAnnulus.lean`. Values are in
coordinates, as for `ballFluxMul`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set Real
open scoped Nat

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## Fluxes term by term -/

/-- **A flux term by term**: if `∑ₖ Gₖ = g` on the sphere `|u| = ρ`, the terms continuous there
and dominated by a summable `mₖ`, then `∑ₖ ∫_{|u|=ρ} Gₖ dσ_u f(u) = ∫_{|u|=ρ} g dσ_u f(u)` for `f`
continuous on the sphere. -/
theorem hasSum_ballFluxMul_of_hasSum {ρ : ℝ} (hρ : 0 ≤ ρ)
    {G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : ∀ k, ContinuousOn (cliffordCoordinates (G k)) {y | euclideanNorm (y - 0) = ρ})
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - 0) = ρ})
    (hsum : ∀ w : unitSphere (n + 1),
      HasSum (fun k => cliffordCoordinates (G k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
        (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)))
    {m : ℕ → ℝ} (hm : Summable m)
    (hGm : ∀ k (w : unitSphere (n + 1)),
      ‖cliffordCoordinates (G k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ ≤ m k) :
    HasSum (fun k => ballFluxMul 0 ρ (G k) f) (ballFluxMul 0 ρ g f) := by
  have hv : Continuous fun w : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 w) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨BV, hBV⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hp : Continuous fun w : unitSphere (n + 1) => (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w := by
    fun_prop
  have hpS : ∀ w : unitSphere (n + 1),
      (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w ∈ {y | euclideanNorm (y - 0) = ρ} := fun w =>
    show euclideanNorm _ = ρ by
      rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hρ]
  obtain ⟨BF, hBF⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hf.comp_continuous hp hpS).continuousOn
  obtain ⟨K, hKdef⟩ : ∃ K, K = ‖ρ ^ n‖ * (‖𝕄‖ * (‖𝕄‖ * max BV 0) * max BF 0) := ⟨_, rfl⟩
  have hFm : ∀ k (w : unitSphere (n + 1)),
      ‖ρ ^ n • 𝕄 (𝕄 (cliffordCoordinates (G k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
        (cliffordVectorCoord (n + 1) (𝔢 w)))
          (cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))‖ ≤ K * m k :=
      fun k w => by
    set a := cliffordCoordinates (G k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)
    set b := cliffordVectorCoord (n + 1) (𝔢 w)
    set c := cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)
    have h1 := (𝕄).le_opNorm₂ (𝕄 a b) c
    have h2 := (𝕄).le_opNorm₂ a b
    have h3 : ‖a‖ ≤ m k := hGm k w
    have h4 : ‖b‖ ≤ max BV 0 := (hBV w (mem_univ _)).trans (le_max_left _ _)
    have h5 : ‖c‖ ≤ max BF 0 := (hBF w (mem_univ _)).trans (le_max_left _ _)
    have h0 : 0 ≤ m k := (norm_nonneg a).trans h3
    have h2' : ‖𝕄 a b‖ ≤ ‖𝕄‖ * m k * max BV 0 :=
      h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h4 (by positivity)
        (mul_nonneg (by positivity) h0))
    have h6 : ‖𝕄 (𝕄 a b) c‖ ≤ ‖𝕄‖ * (‖𝕄‖ * m k * max BV 0) * max BF 0 :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2' (by positivity)) h5 (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) h0)
          (le_max_right _ _))))
    rw [norm_smul, hKdef]
    calc ‖ρ ^ n‖ * ‖𝕄 (𝕄 a b) c‖
        ≤ ‖ρ ^ n‖ * (‖𝕄‖ * (‖𝕄‖ * m k * max BV 0) * max BF 0) :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = ‖ρ ^ n‖ * (‖𝕄‖ * (‖𝕄‖ * max BV 0) * max BF 0) * m k := by ring
  have hsn : ∀ w : unitSphere (n + 1), Summable fun k =>
      ‖ρ ^ n • 𝕄 (𝕄 (cliffordCoordinates (G k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
        (cliffordVectorCoord (n + 1) (𝔢 w)))
          (cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))‖ := fun w =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hFm k w) (hm.mul_left K)
  unfold ballFluxMul
  simp only [ballFluxMul_integrand_eq]
  refine (hasSum_integral_of_tsum_norm_le (fun k => ?_) (fun w => ?_) hsn
    (B := ∑' k, K * m k) (fun w => ?_)).1
  · simpa only [ballFluxMul_integrand_eq] using continuous_ballFluxMul_integrand hρ (hG k) hf
  · have h := ((hsum w).mapL (((𝕄).flip
      (cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))).comp
        ((𝕄).flip (cliffordVectorCoord (n + 1) (𝔢 w))))).const_smul (ρ ^ n)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using h
  · exact (hsn w).tsum_le_tsum (fun k => hFm k w) (hm.mul_left K)

/-! ## The kernels `qₖ(y, u)` on a sphere -/

/-- `u ↦ qₖ(y, u)` on the sphere `|u| = ρ`, in coordinates. -/
theorem cliffordCoordinates_laurentKernelFun_sphere {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ)
    (Y : EuclideanSpace ℝ (Fin (n + 1))) (w : unitSphere (n + 1)) :
    cliffordCoordinates (laurentKernelFun (n + 1) k Y) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) =
      laurentKernel (n + 1) k Y ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) := by
  have hne : (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w ≠ 0 := by
    rw [zero_add]; exact smul_euclideanSpaceEquiv_ne_zero hρ w
  simp only [cliffordCoordinates_apply, laurentKernelFun, hne, ite_false,
    LinearEquiv.apply_symm_apply]

/-- `u ↦ qₖ(y, u)` is continuous on the sphere `|u| = ρ`, `ρ > 0`. -/
theorem continuousOn_laurentKernelFun_sphere {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ)
    (Y : EuclideanSpace ℝ (Fin (n + 1))) :
    ContinuousOn (cliffordCoordinates (laurentKernelFun (n + 1) k Y))
      {u | euclideanNorm (u - 0) = ρ} := by
  have h := continuousOn_laurentKernel (N := n + 1) k
  refine (h.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun u : EuclideanPoint (n + 1) => (Y, (𝔢).symm u))) fun u hu =>
        ⟨mem_univ _, ?_⟩).congr fun u hu => ?_
  · have hu' : euclideanNorm u = ρ := by simpa using hu
    show (𝔢).symm u ≠ 0
    intro h0
    rw [← norm_euclideanSpaceEquiv_symm, h0, norm_zero] at hu'
    exact hρ.ne' hu'.symm
  · have hu' : euclideanNorm u = ρ := by simpa using hu
    have hne : u ≠ 0 := ne_zero_of_euclideanNorm_pos (hu' ▸ hρ)
    simp [cliffordCoordinates_apply, laurentKernelFun, hne]

/-- **The bound of `qₖ(y, u)` on a sphere** [BDS82, 15.8.1, p. 133, in this form], `n + 1 ≥ 3`:
`|qₖ(y, u)| ≤ C (2|y|/ρ)ᵏ` for `|u| = ρ`, from `|qₖ(y, u)| ≤ C bₖ |y|ᵏ/|u|^{k+n}` and
`bₖ ≤ M 2ᵏ`. -/
theorem exists_norm_laurentKernel_sphere_le (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (Y : EuclideanSpace ℝ (Fin (n + 1))) (w : unitSphere (n + 1)),
      ‖laurentKernel (n + 1) k Y ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))‖ ≤
        C * (2 * ‖Y‖ / ρ) ^ k := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_le_uniform (n := n + 1) (by omega)
  obtain ⟨M, hM⟩ := exists_gegenbauerBound_le_one_add_pow (n + 1) one_pos
  refine ⟨C * max M 0 * (ρ ^ n)⁻¹, by positivity, fun k Y w => ?_⟩
  have hnorm := norm_euclideanSpaceEquiv_symm_sphere_point hρ.le w
  have hne : (𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact hρ.ne' hnorm.symm
  have h := hq k Y _ hne
  rw [hnorm] at h
  have hyk : ρ ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1)) = (ρ ^ n)⁻¹ * (ρ ^ k)⁻¹ := by
    rw [show -((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) = -(((n + k : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hρ.le, Real.rpow_natCast, pow_add, mul_inv]
  refine h.trans ?_
  calc C * (((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 2) *
          (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2) k).eval 1 +
          (Polynomial.derivative (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2) k)).eval 1) *
        (‖Y‖ ^ k * ρ ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1)))
      ≤ C * (max M 0 * (1 + 1) ^ k) * (‖Y‖ ^ k * ρ ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1))) := by
        gcongr
        exact (hM k).trans (by gcongr; exact le_max_left _ _)
    _ = C * max M 0 * (ρ ^ n)⁻¹ * (2 * ‖Y‖ / ρ) ^ k := by
        rw [hyk]; ring

/-! ## `σ₋(T)` term by term -/

/-- **The `k`-th term of `σ₋(T)`** [BDS82, 32.18, proof, p. 280]:
`∫_{|u|=ρ} qₖ(y, u) dσ_u T(u)`, in coordinates. -/
def fourierBorelMinusTerm (ρ : ℝ) (k : ℕ)
    (T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (y : EuclideanPoint (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  ballFluxMul 0 ρ (laurentKernelFun (n + 1) k ((𝔢).symm y)) T

/-- **`σ₋(T)` term by term** [BDS82, 32.18, proof, p. 280], `n + 1 ≥ 3`:
`∫_{|u|=ρ} H(y, u) dσ_u T(u) = ∑ₖ (1/k!) ∫_{|u|=ρ} qₖ(y, u) dσ_u T(u)` for every `y`, `T`
continuous on the sphere `|u| = ρ`. -/
theorem hasSum_fourierBorelMinusTerm (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ})
    (y : EuclideanPoint (n + 1)) :
    HasSum (fun k => ((k ! : ℝ))⁻¹ • fourierBorelMinusTerm ρ k T y) (fourierBorelMinus ρ T y) := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_sphere_le hn hρ
  have hS : {u : EuclideanPoint (n + 1) | euclideanNorm (u - 0) = ρ} =
      {u | euclideanNorm u = ρ} := by simp
  have hcoord : ∀ k (w : unitSphere (n + 1)),
      cliffordCoordinates (fun u => ((k ! : ℝ))⁻¹ • laurentKernelFun (n + 1) k ((𝔢).symm y) u)
        ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) =
      ((k ! : ℝ))⁻¹ • laurentKernel (n + 1) k ((𝔢).symm y)
        ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) := fun k w => by
    rw [← cliffordCoordinates_laurentKernelFun_sphere hρ k]
    simp only [cliffordCoordinates_apply, map_smul]
  have h := hasSum_ballFluxMul_of_hasSum hρ.le
    (G := fun k u => ((k ! : ℝ))⁻¹ • laurentKernelFun (n + 1) k ((𝔢).symm y) u)
    (g := laurentExpKernelFun (n + 1) ((𝔢).symm y)) (f := T)
    (fun k => ?_) (hS ▸ hT) (fun w => ?_)
    (m := fun k => C * ((2 * ‖(𝔢).symm y‖ / ρ) ^ k / k !))
    ((Real.summable_pow_div_factorial _).mul_left C) (fun k w => ?_)
  · simpa only [fourierBorelMinusTerm, fourierBorelMinus, ballFluxMul_smul_left] using h
  · have hc := continuousOn_laurentKernelFun_sphere hρ k ((𝔢).symm y)
    have he : cliffordCoordinates
        (fun u => ((k ! : ℝ))⁻¹ • laurentKernelFun (n + 1) k ((𝔢).symm y) u) =
        fun u => ((k ! : ℝ))⁻¹ •
          cliffordCoordinates (laurentKernelFun (n + 1) k ((𝔢).symm y)) u := by
      funext u; simp only [cliffordCoordinates_apply, map_smul]
    rw [he]
    exact hc.const_smul ((k ! : ℝ))⁻¹
  · have hne : (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w ≠ 0 := by
      rw [zero_add]; exact smul_euclideanSpaceEquiv_ne_zero hρ w
    have hne' : (𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) ≠ 0 := fun h0 =>
      hne ((𝔢).symm.map_eq_zero_iff.1 h0)
    have he : cliffordCoordinates (laurentExpKernelFun (n + 1) ((𝔢).symm y))
        ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) =
        laurentExpKernel (n + 1) ((𝔢).symm y) ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) :=
      by simp only [cliffordCoordinates_apply, laurentExpKernelFun, hne, ite_false,
        LinearEquiv.apply_symm_apply]
    simp only [hcoord, he]
    exact (summable_laurentKernel_div_factorial (by omega) hne' _).hasSum
  · rw [hcoord, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm, div_eq_mul_inv,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq k _ w) (by positivity)

/-- **The Cauchy integral formula term by term** [BDS82, 32.18, proof, p. 280], `n + 1 ≥ 3`: for `T`
left monogenic of class `C¹` near the closed ball `|u| ≤ ρ` and `2|y| < ρ`,
`∑ₖ ∫_{|u|=ρ} qₖ(y, u) dσ_u T(u) = ∫_{|u|=ρ} (u − y)/|u − y|^{n+1} dσ_u T(u) = −σ(Sⁿ) T(y)`. -/
theorem hasSum_fourierBorelMinusTerm_cauchy (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall 0 ρ ⊆ U)
    (hT : CliffordContDiffOn 1 T U) (hD : EqOn (smoothDirac T) 0 U)
    {y : EuclideanPoint (n + 1)} (hy : 2 * euclideanNorm y < ρ) :
    HasSum (fun k => fourierBorelMinusTerm ρ k T y)
      (-(sphereMeasure (n + 1)).real univ • cliffordCoordinates T y) := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_sphere_le hn hρ
  have hy0 := euclideanNorm_nonneg y
  have hyB : y ∈ euclideanBall 0 ρ := by
    show euclideanNorm (y - 0) < ρ
    rw [sub_zero]; linarith
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hCF := ballFluxMul_fundamentalSolution_sub hyB hU hsub hT hD
  have hfs : (fun u => fundamentalSolution (n + 1) (u - y)) =
      fun u => (-((sphereMeasure (n + 1)).real univ)⁻¹) • cauchyKernel (n + 1) (u - y) := by
    funext u; rfl
  rw [hfs, ballFluxMul_smul_left] at hCF
  have hCK : ballFluxMul 0 ρ (fun u => cauchyKernel (n + 1) (u - y)) T =
      -(sphereMeasure (n + 1)).real univ • cliffordCoordinates T y := by
    rw [← hCF, smul_smul, neg_mul_neg, mul_inv_cancel₀ hσ.ne', one_smul]
  rw [← hCK]
  have hYn : ‖(𝔢).symm y‖ = euclideanNorm y := norm_euclideanSpaceEquiv_symm y
  have hr0 : 0 ≤ 2 * ‖(𝔢).symm y‖ / ρ := by positivity
  have hr1 : 2 * ‖(𝔢).symm y‖ / ρ < 1 := by rw [hYn, div_lt_one hρ]; exact hy
  refine hasSum_ballFluxMul_of_hasSum hρ.le
    (fun k => continuousOn_laurentKernelFun_sphere hρ k ((𝔢).symm y))
    (hT.continuousOn.mono fun u (hu : euclideanNorm (u - 0) = ρ) => hsub (by
      show euclideanNorm (u - 0) ≤ ρ
      exact hu.le)) (fun w => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C) (fun k w => ?_)
  · rw [funext fun k => cliffordCoordinates_laurentKernelFun_sphere hρ k ((𝔢).symm y) w]
    have hlt : ‖(𝔢).symm y‖ < ‖(𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ := by
      rw [norm_euclideanSpaceEquiv_symm_sphere_point hρ.le, hYn]; linarith
    have h := hasSum_laurentKernel (n := n + 1) (by omega) hlt
    have he : cliffordCoordinatesL2 (cauchyKernel (n + 1))
        ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) - (𝔢).symm y) =
        cliffordCoordinates (fun u => cauchyKernel (n + 1) (u - y))
          ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) := by
      simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
    rwa [he] at h
  · rw [cliffordCoordinates_laurentKernelFun_sphere hρ k]
    exact hq k _ w

/-- `y ↦ ∫_{|u|=ρ} qₖ(y, u) dσ_u T(u)` is homogeneous of degree `k`, `qₖ(·, u)` being so
(`laurentKernel_smul`). -/
theorem fourierBorelMinusTerm_smul (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ)
    (T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (t : ℝ)
    (y : EuclideanPoint (n + 1)) :
    fourierBorelMinusTerm ρ k T (t • y) = t ^ k • fourierBorelMinusTerm ρ k T y := by
  unfold fourierBorelMinusTerm
  rw [← ballFluxMul_smul_left]
  refine ballFluxMul_congr fun w => ⟨?_, rfl⟩
  have hne : (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w ≠ 0 := by
    rw [zero_add]; exact smul_euclideanSpaceEquiv_ne_zero hρ w
  have hne' : (𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) ≠ 0 := fun h0 =>
    hne ((𝔢).symm.map_eq_zero_iff.1 h0)
  simp only [laurentKernelFun, hne, ite_false]
  rw [map_smul, laurentKernel_smul (by omega) hne' k t, map_smul]

/-- **`∫_{|u|=ρ} qₖ(y, u) dσ_u T(u) = −σ(Sⁿ) Aₖ(y)`** [BDS82, 32.18, proof, p. 280], `n + 1 ≥ 3`,
for every `y ∈ ℝ^{n+1}`: for `T` left monogenic of class `C¹` near the closed ball `|u| ≤ ρ` with
Taylor series `T = ∑ Aₖ` on `|u| < ρ`, `Aₖ` homogeneous monogenic of degree `k`; the source's
`∫ qₖ(y, u) dσ_u T(u) = ω_{m+1} Pₖ T(y)` with its kernel `x̄/|x|^{m+1}`. -/
theorem fourierBorelMinusTerm_eq (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall 0 ρ ⊆ U)
    (hT : CliffordContDiffOn 1 T U) (hD : EqOn (smoothDirac T) 0 U)
    {A : ℕ → CliffordPolynomial (n + 1)} (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hTA : ∀ y, euclideanNorm y < ρ →
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) y)) (cliffordCoordinates T y))
    (k : ℕ) (y : EuclideanPoint (n + 1)) :
    fourierBorelMinusTerm ρ k T y =
      -(sphereMeasure (n + 1)).real univ • 𝔈 (cliffordPolynomialRealize (n + 1) (A k) y) := by
  obtain ⟨area, hareadef⟩ : ∃ s, s = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  rw [← hareadef]
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → EuclideanCliffordCoordinates (n + 1), a = fun j =>
      fourierBorelMinusTerm ρ j T y + area • 𝔈 (cliffordPolynomialRealize (n + 1) (A j) y) :=
    ⟨_, rfl⟩
  have hy0 := euclideanNorm_nonneg y
  obtain ⟨r, hrdef⟩ : ∃ r, r = ρ / (2 * (euclideanNorm y + 1)) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hray : ∀ R, 0 < R → R < r → HasSum (fun j => R ^ j • a j) 0 := by
    intro R hR hRr
    have hRy : 2 * euclideanNorm (R • y) < ρ := by
      rw [euclideanNorm_smul, abs_of_pos hR]
      have h1 : R * (2 * (euclideanNorm y + 1)) < ρ := by
        rw [hrdef, lt_div_iff₀ (by positivity)] at hRr; exact hRr
      nlinarith
    have h1 := hasSum_fourierBorelMinusTerm_cauchy hn hρ hU hsub hT hD hRy
    have h2 := (hTA (R • y) (by nlinarith [euclideanNorm_nonneg (R • y)])).const_smul area
    have h3 := h1.add h2
    rw [← hareadef, neg_smul, neg_add_cancel] at h3
    convert h3 using 1
    funext j
    have hhom := cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 (hA j)).1 R y
    rw [hadef, fourierBorelMinusTerm_smul hn hρ, hhom, map_smul, smul_add, smul_comm (R ^ j) area]
  have hsm := (hray (r / 2) (by positivity) (by linarith)).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at hsm
  obtain ⟨K, hK⟩ := hsm.bddAbove_range
  have hC : ∀ j, ‖a j‖ ≤ K * (r / 2)⁻¹ ^ j := fun j => by
    have h : ‖(r / 2) ^ j • a j‖ ≤ K := hK ⟨j, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h
    have hp : 0 < (r / 2) ^ j := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact h
  have h0 := eq_of_hasSum_pow_smul (k := 0) (b := 0) hr (by positivity) hC
    (fun R hR hRr => by simpa using hray R hR hRr) k
  simp only [ite_self, hadef] at h0
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h0

/-- **The Taylor coefficients of `σ₋(T)`** [BDS82, 32.18, proof, p. 280], `n + 1 ≥ 3`: for `T` as in
`fourierBorelMinusTerm_eq`, `σ₋(T)(y) = ∫_{|u|=ρ} H(y, u) dσ_u T(u) = −σ(Sⁿ) ∑ₖ Aₖ(y)/k!` for every
`y ∈ ℝ^{n+1}`. -/
theorem hasSum_fourierBorelMinus (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall 0 ρ ⊆ U)
    (hT : CliffordContDiffOn 1 T U) (hD : EqOn (smoothDirac T) 0 U)
    {A : ℕ → CliffordPolynomial (n + 1)} (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hTA : ∀ y, euclideanNorm y < ρ →
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) y)) (cliffordCoordinates T y))
    (y : EuclideanPoint (n + 1)) :
    HasSum (fun k => (-((sphereMeasure (n + 1)).real univ / k !)) •
      𝔈 (cliffordPolynomialRealize (n + 1) (A k) y)) (fourierBorelMinus ρ T y) := by
  have hTc : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ} :=
    hT.continuousOn.mono fun u (hu : euclideanNorm u = ρ) => hsub (by
      show euclideanNorm (u - 0) ≤ ρ
      rw [sub_zero]; exact hu.le)
  have h := hasSum_fourierBorelMinusTerm hn hρ hTc y
  simp only [fourierBorelMinusTerm_eq hn hρ hU hsub hT hD hA hTA, smul_smul] at h
  convert h using 3 with k
  ring

/-- **The entire part of `σ(T)`** [BDS82, 32.18, proof, p. 280], `n + 1 ≥ 3`: for `T` left monogenic
of class `C¹` near the closed ball `|u| ≤ ρ₁` with Taylor series `T = ∑ Aₖ` on `|u| < ρ₁`,
`σ(T)(y) = σ₊(T)(y) + σ(Sⁿ) ∑ₖ Aₖ(y)/k!`: the Taylor coefficients of `σ(T)` are `σ(Sⁿ)/k!`
times those of `T`, the source's `Pₖ f(ω) = −(ω_{m+1}/k!) Pₖ T(ω)` with its kernel
`x̄/|x|^{m+1}`. -/
theorem hasSum_fourierBorel_sub_fourierBorelPlus (hn : 2 ≤ n) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (ρ₂ : ℝ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall 0 ρ₁ ⊆ U)
    (hT : CliffordContDiffOn 1 T U) (hD : EqOn (smoothDirac T) 0 U)
    {A : ℕ → CliffordPolynomial (n + 1)} (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hTA : ∀ y, euclideanNorm y < ρ₁ →
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) y)) (cliffordCoordinates T y))
    (y : EuclideanPoint (n + 1)) :
    HasSum (fun k => ((sphereMeasure (n + 1)).real univ / k !) •
      𝔈 (cliffordPolynomialRealize (n + 1) (A k) y))
      (fourierBorel ρ₁ ρ₂ T y - fourierBorelPlus ρ₂ T y) := by
  have h := (hasSum_fourierBorelMinus hn hρ₁ hU hsub hT hD hA hTA y).neg
  simp only [neg_smul, neg_neg] at h
  convert h using 1
  simp only [fourierBorel]
  abel

/-! ## `σ₊(T)` term by term -/

/-- **The bound of `qₖ(u, y)` in `y`** [BDS82, 15.8.1, p. 133, in this form], `n + 1 ≥ 3`:
`|qₖ(u, y)| ≤ C |y|^{−n} (2|u|/|y|)ᵏ` for `y ≠ 0`. -/
theorem exists_norm_laurentKernel_le_outer (hn : 2 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (U Y : EuclideanSpace ℝ (Fin (n + 1))), Y ≠ 0 →
      ‖laurentKernel (n + 1) k U Y‖ ≤ C * (‖Y‖ ^ n)⁻¹ * (2 * ‖U‖ / ‖Y‖) ^ k := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_le_uniform (n := n + 1) (by omega)
  obtain ⟨M, hM⟩ := exists_gegenbauerBound_le_one_add_pow (n + 1) one_pos
  refine ⟨C * max M 0, by positivity, fun k U Y hY => ?_⟩
  have hY0 : 0 < ‖Y‖ := norm_pos_iff.2 hY
  have hyk : ‖Y‖ ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1)) = (‖Y‖ ^ n)⁻¹ * (‖Y‖ ^ k)⁻¹ := by
    rw [show -((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) = -(((n + k : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hY0.le, Real.rpow_natCast, pow_add, mul_inv]
  refine (hq k U Y hY).trans ?_
  calc _ ≤ C * (max M 0 * (1 + 1) ^ k) *
        (‖U‖ ^ k * ‖Y‖ ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1))) := by
        gcongr
        exact (hM k).trans (by gcongr; exact le_max_left _ _)
    _ = C * max M 0 * (‖Y‖ ^ n)⁻¹ * (2 * ‖U‖ / ‖Y‖) ^ k := by
        rw [hyk]; ring

/-- **The `k`-th term of `σ₊(T)`** [BDS82, 32.18, proof, p. 280]:
`∫_{|u|=ρ} qₖ(u, y) dσ_u T(u)`, in coordinates. -/
def fourierBorelPlusTerm (ρ : ℝ) (k : ℕ)
    (T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (y : EuclideanPoint (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  ballFluxMul 0 ρ (fun u => laurentKernelFun (n + 1) k ((𝔢).symm u) y) T

/-- `u ↦ qₖ(u, y)` in coordinates, `y ≠ 0`. -/
theorem cliffordCoordinates_laurentKernelFun_left {y : EuclideanPoint (n + 1)} (hy : y ≠ 0)
    (k : ℕ) :
    cliffordCoordinates (fun u => laurentKernelFun (n + 1) k ((𝔢).symm u) y) =
      fun u => laurentKernel (n + 1) k ((𝔢).symm u) ((𝔢).symm y) := by
  funext u
  simp only [cliffordCoordinates_apply, laurentKernelFun, hy, ite_false,
    LinearEquiv.apply_symm_apply]

/-- `u ↦ qₖ(u, y)` is continuous, `y ≠ 0`. -/
theorem continuous_laurentKernel_left {Y : EuclideanSpace ℝ (Fin (n + 1))} (hY : Y ≠ 0) (k : ℕ) :
    Continuous fun u : EuclideanPoint (n + 1) => laurentKernel (n + 1) k ((𝔢).symm u) Y := by
  have h := continuousOn_laurentKernel (N := n + 1) k
  have hc : Continuous fun u : EuclideanPoint (n + 1) => ((𝔢).symm u, Y) :=
    ((𝔢).symm.continuous).prodMk continuous_const
  have h2 := h.comp_continuous hc fun _ => ⟨mem_univ _, hY⟩
  simp only [Function.comp_def] at h2
  exact h2

/-- **`σ₊(T)` term by term** [BDS82, 32.18, proof, p. 280], `n + 1 ≥ 3`:
`∫_{|u|=ρ} H(u, y) dσ_u T(u) = ∑ₖ (1/k!) ∫_{|u|=ρ} qₖ(u, y) dσ_u T(u)` for `y ≠ 0`, `T` continuous
on the sphere `|u| = ρ`. -/
theorem hasSum_fourierBorelPlusTerm (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ})
    {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    HasSum (fun k => ((k ! : ℝ))⁻¹ • fourierBorelPlusTerm ρ k T y) (fourierBorelPlus ρ T y) := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_le_outer hn
  have hY : (𝔢).symm y ≠ 0 := fun h0 => hy ((𝔢).symm.map_eq_zero_iff.1 h0)
  have hS : {u : EuclideanPoint (n + 1) | euclideanNorm (u - 0) = ρ} =
      {u | euclideanNorm u = ρ} := by simp
  have hcoord : ∀ k, cliffordCoordinates
      (fun u => ((k ! : ℝ))⁻¹ • laurentKernelFun (n + 1) k ((𝔢).symm u) y) =
      fun u => ((k ! : ℝ))⁻¹ • laurentKernel (n + 1) k ((𝔢).symm u) ((𝔢).symm y) := fun k => by
    funext u
    simp only [cliffordCoordinates_apply, map_smul, laurentKernelFun, hy, ite_false,
      LinearEquiv.apply_symm_apply]
  have h := hasSum_ballFluxMul_of_hasSum hρ.le
    (G := fun k u => ((k ! : ℝ))⁻¹ • laurentKernelFun (n + 1) k ((𝔢).symm u) y)
    (g := fun u => laurentExpKernelFun (n + 1) ((𝔢).symm u) y) (f := T)
    (fun k => ?_) (hS ▸ hT) (fun w => ?_)
    (m := fun k => C * (‖(𝔢).symm y‖ ^ n)⁻¹ * ((2 * ρ / ‖(𝔢).symm y‖) ^ k / k !))
    ((Real.summable_pow_div_factorial _).mul_left _) (fun k w => ?_)
  · simpa only [fourierBorelPlusTerm, fourierBorelPlus, ballFluxMul_smul_left] using h
  · rw [hcoord k]
    exact ((continuous_laurentKernel_left hY k).const_smul ((k ! : ℝ))⁻¹).continuousOn
  · have he : cliffordCoordinates (fun u => laurentExpKernelFun (n + 1) ((𝔢).symm u) y) =
        fun u => laurentExpKernel (n + 1) ((𝔢).symm u) ((𝔢).symm y) := by
      funext u
      simp only [cliffordCoordinates_apply, laurentExpKernelFun, hy, ite_false,
        LinearEquiv.apply_symm_apply]
    simp only [hcoord, he]
    exact (summable_laurentKernel_div_factorial (by omega) hY _).hasSum
  · simp only [hcoord]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hb := hq k ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) _ hY
    rw [norm_euclideanSpaceEquiv_symm_sphere_point hρ.le] at hb
    calc ((k ! : ℝ))⁻¹ * ‖laurentKernel (n + 1) k
          ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) ((𝔢).symm y)‖
        ≤ ((k ! : ℝ))⁻¹ * (C * (‖(𝔢).symm y‖ ^ n)⁻¹ * (2 * ρ / ‖(𝔢).symm y‖) ^ k) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (‖(𝔢).symm y‖ ^ n)⁻¹ * ((2 * ρ / ‖(𝔢).symm y‖) ^ k / k !) := by ring

/-- **The Cauchy integral formula outside a ball term by term** [BDS82, 32.18, proof, p. 280],
`n + 1 ≥ 3`: for `T` left monogenic of class `C¹` near `|u| ≥ ρ`, `T → 0` at infinity, and
`|y| > 2ρ`, `∑ₖ ∫_{|u|=ρ} qₖ(u, y) dσ_u T(u) = ∫_{|u|=ρ} (y − u)/|y − u|^{n+1} dσ_u T(u)
= −σ(Sⁿ) T(y)`. -/
theorem hasSum_fourierBorelPlusTerm_cauchy (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : {u | ρ ≤ euclideanNorm (u - 0)} ⊆ U) (hT : CliffordContDiffOn 1 T U)
    (hD : EqOn (smoothDirac T) 0 U) (hlim : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0))
    {y : EuclideanPoint (n + 1)} (hy : 2 * ρ < euclideanNorm y) :
    HasSum (fun k => fourierBorelPlusTerm ρ k T y)
      (-(sphereMeasure (n + 1)).real univ • cliffordCoordinates T y) := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_le_outer hn
  have hyρ : ρ < euclideanNorm (y - 0) := by rw [sub_zero]; linarith
  have hy0 : y ≠ 0 := ne_zero_of_euclideanNorm_pos (by linarith)
  have hY : (𝔢).symm y ≠ 0 := fun h0 => hy0 ((𝔢).symm.map_eq_zero_iff.1 h0)
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hCF := cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto hρ hyρ hU hsub hT hD
    (A := 0) (by rwa [map_zero])
  rw [map_zero, zero_sub] at hCF
  have hfs : (fun u => cauchyKernel (n + 1) (y - u)) =
      fun u => (sphereMeasure (n + 1)).real univ • fundamentalSolution (n + 1) (u - y) := by
    funext u
    rw [fundamentalSolution, smul_smul, mul_neg, mul_inv_cancel₀ hσ.ne', neg_one_smul,
      ← cauchyKernel_neg, neg_sub]
  have hCK : ballFluxMul 0 ρ (fun u => cauchyKernel (n + 1) (y - u)) T =
      -(sphereMeasure (n + 1)).real univ • cliffordCoordinates T y := by
    rw [hfs, ballFluxMul_smul_left, hCF, neg_smul_neg]
  rw [← hCK]
  have hYn : ‖(𝔢).symm y‖ = euclideanNorm y := norm_euclideanSpaceEquiv_symm y
  have hYp : 0 < ‖(𝔢).symm y‖ := norm_pos_iff.2 hY
  have hr0 : 0 ≤ 2 * ρ / ‖(𝔢).symm y‖ := by positivity
  have hr1 : 2 * ρ / ‖(𝔢).symm y‖ < 1 := by rw [div_lt_one hYp, hYn]; exact hy
  refine hasSum_ballFluxMul_of_hasSum hρ.le
    (G := fun k u => laurentKernelFun (n + 1) k ((𝔢).symm u) y) (fun k => ?_)
    (hT.continuousOn.mono fun u (hu : euclideanNorm (u - 0) = ρ) => hsub (by
      show ρ ≤ euclideanNorm (u - 0)
      exact hu.ge)) (fun w => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * (‖(𝔢).symm y‖ ^ n)⁻¹)) (fun k w => ?_)
  · rw [cliffordCoordinates_laurentKernelFun_left hy0 k]
    exact (continuous_laurentKernel_left hY k).continuousOn
  · simp only [cliffordCoordinates_laurentKernelFun_left hy0]
    have hlt : ‖(𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ < ‖(𝔢).symm y‖ := by
      rw [norm_euclideanSpaceEquiv_symm_sphere_point hρ.le, hYn]; linarith
    have h := hasSum_laurentKernel (n := n + 1) (by omega) hlt
    have he : cliffordCoordinatesL2 (cauchyKernel (n + 1))
        ((𝔢).symm y - (𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) =
        cliffordCoordinates (fun u => cauchyKernel (n + 1) (y - u))
          ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) := by
      simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
    rwa [he] at h
  · simp only [cliffordCoordinates_laurentKernelFun_left hy0]
    have hb := hq k ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) _ hY
    rwa [norm_euclideanSpaceEquiv_symm_sphere_point hρ.le] at hb

/-- `y ↦ ∫_{|u|=ρ} qₖ(u, y) dσ_u T(u)` is homogeneous of degree `−(n + k)` on `ℝ^{n+1} ∖ {0}`,
`qₖ(u, ·)` being so (`laurentKernel_smul_right`). -/
theorem fourierBorelPlusTerm_smul (hn : 2 ≤ n) {ρ : ℝ} {t : ℝ} (ht : 0 < t) (k : ℕ)
    (T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) {y : EuclideanPoint (n + 1)}
    (hy : y ≠ 0) :
    fourierBorelPlusTerm ρ k T (t • y) = (t ^ (n + k))⁻¹ • fourierBorelPlusTerm ρ k T y := by
  have hY : (𝔢).symm y ≠ 0 := fun h0 => hy ((𝔢).symm.map_eq_zero_iff.1 h0)
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  have hpow : t ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1)) = (t ^ (n + k))⁻¹ := by
    rw [show -((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) = -(((n + k : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg ht.le, Real.rpow_natCast]
  unfold fourierBorelPlusTerm
  rw [← ballFluxMul_smul_left]
  refine ballFluxMul_congr fun w => ⟨?_, rfl⟩
  simp only [laurentKernelFun, hty, hy, ite_false]
  rw [map_smul, laurentKernel_smul_right (by omega) hY ht, hpow, map_smul]

/-- The outer Laurent terms are homogeneous of degree `−(n + k)`:
`(t x) Bₖ(t x)/|t x|^{n+1+2k} = t^{−(n+k)} x Bₖ(x)/|x|^{n+1+2k}`, `t > 0`. -/
theorem outerLaurentTerm_smul {k : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ homogeneousCliffordSubmodule (n + 1) k) {t : ℝ} (ht : 0 < t)
    {x : EuclideanPoint (n + 1)} (hx : 0 < euclideanNorm x) :
    (euclideanNorm (t • x) ^ (n + 1 + 2 * k))⁻¹ •
      (ι (t • x) * cliffordPolynomialRealize (n + 1) B (t • x)) =
      (t ^ (n + k))⁻¹ • ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) B x)) := by
  rw [euclideanNorm_smul, abs_of_pos ht, cliffordPolynomialRealize_smul_of_mem_homogeneous hB,
    map_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have h1 := hx.ne'
  have h2 := ht.ne'
  field_simp
  ring

/-- **`∫_{|u|=ρ} qₖ(u, y) dσ_u T(u) = −σ(Sⁿ) y Bₖ(y)/|y|^{n+1+2k}`** [BDS82, 32.18, proof,
p. 280], `n + 1 ≥ 3`, for every `y ≠ 0`: for `T` left monogenic of class `C¹` near `|u| ≥ ρ`,
`T → 0` at infinity, with Laurent series `T = ∑ x Bₖ(x)/|x|^{n+1+2k}` on `|x| > ρ`, `Bₖ`
homogeneous monogenic of degree `k`; the source's `∫ qₖ(u, y) dσ_u T(u) = ω_{m+1} Qₖ T(y)` with its
kernel `x̄/|x|^{m+1}`. -/
theorem fourierBorelPlusTerm_eq (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : {u | ρ ≤ euclideanNorm (u - 0)} ⊆ U) (hT : CliffordContDiffOn 1 T U)
    (hD : EqOn (smoothDirac T) 0 U) (hlim : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0))
    {B : ℕ → CliffordPolynomial (n + 1)} (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hTB : ∀ x, ρ < euclideanNorm x →
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) (cliffordCoordinates T x))
    (k : ℕ) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    fourierBorelPlusTerm ρ k T y = -(sphereMeasure (n + 1)).real univ •
      𝔈 ((euclideanNorm y ^ (n + 1 + 2 * k))⁻¹ •
        (ι y * cliffordPolynomialRealize (n + 1) (B k) y)) := by
  obtain ⟨area, hareadef⟩ : ∃ s, s = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  rw [← hareadef]
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → EuclideanCliffordCoordinates (n + 1), a = fun j =>
      fourierBorelPlusTerm ρ j T y + area • 𝔈 ((euclideanNorm y ^ (n + 1 + 2 * j))⁻¹ •
        (ι y * cliffordPolynomialRealize (n + 1) (B j) y)) := ⟨_, rfl⟩
  have hyn : 0 < euclideanNorm y := by
    have h := norm_euclideanSpaceEquiv_symm y
    have hY : (𝔢).symm y ≠ 0 := fun h0 => hy ((𝔢).symm.map_eq_zero_iff.1 h0)
    rw [← h]; exact norm_pos_iff.2 hY
  obtain ⟨r, hrdef⟩ : ∃ r, r = euclideanNorm y / (2 * ρ) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hray : ∀ s, 0 < s → s < r → HasSum (fun j => s ^ j • a j) 0 := by
    intro s hs hsr
    have hxn : euclideanNorm (s⁻¹ • y) = s⁻¹ * euclideanNorm y := by
      rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hs)]
    have h2s : 2 * ρ * s < euclideanNorm y := by
      rw [hrdef, lt_div_iff₀ (by positivity)] at hsr; linarith
    have hx2 : 2 * ρ < euclideanNorm (s⁻¹ • y) := by
      rw [hxn, ← div_eq_inv_mul, lt_div_iff₀ hs]; exact h2s
    have h1 := hasSum_fourierBorelPlusTerm_cauchy hn hρ hU hsub hT hD hlim hx2
    have h2 := (hTB (s⁻¹ • y) (by linarith)).const_smul area
    have h3 := h1.add h2
    rw [← hareadef, neg_smul, neg_add_cancel] at h3
    have h4 := h3.const_smul ((s ^ n)⁻¹)
    rw [smul_zero] at h4
    convert h4 using 1
    funext j
    have hsc : (s ^ n)⁻¹ * ((s⁻¹ ^ (n + j))⁻¹) = s ^ j := by
      rw [inv_pow, inv_inv, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
    simp only [hadef]
    rw [fourierBorelPlusTerm_smul hn (inv_pos.2 hs) j T hy,
      outerLaurentTerm_smul ((mem_homogeneousMonogenicSubmodule _).1 (hB j)).1 (inv_pos.2 hs) hyn,
      map_smul (𝔈) ((s⁻¹ ^ (n + j))⁻¹), smul_comm area, ← smul_add, smul_smul, hsc]
  have hsm := (hray (r / 2) (by positivity) (by linarith)).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at hsm
  obtain ⟨K, hK⟩ := hsm.bddAbove_range
  have hC : ∀ j, ‖a j‖ ≤ K * (r / 2)⁻¹ ^ j := fun j => by
    have h : ‖(r / 2) ^ j • a j‖ ≤ K := hK ⟨j, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h
    have hp : 0 < (r / 2) ^ j := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact h
  have h0 := eq_of_hasSum_pow_smul (k := 0) (b := 0) hr (by positivity) hC
    (fun R hR hRr => by simpa using hray R hR hRr) k
  simp only [ite_self, hadef] at h0
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h0

/-- **The Laurent coefficients of `σ₊(T)`** [BDS82, 32.18, proof, p. 280], `n + 1 ≥ 3`: for `T` as
in `fourierBorelPlusTerm_eq`, `σ₊(T)(y) = ∫_{|u|=ρ} H(u, y) dσ_u T(u)
= −σ(Sⁿ) ∑ₖ (1/k!) y Bₖ(y)/|y|^{n+1+2k}` for every `y ≠ 0`. -/
theorem hasSum_fourierBorelPlus (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : {u | ρ ≤ euclideanNorm (u - 0)} ⊆ U) (hT : CliffordContDiffOn 1 T U)
    (hD : EqOn (smoothDirac T) 0 U) (hlim : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0))
    {B : ℕ → CliffordPolynomial (n + 1)} (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hTB : ∀ x, ρ < euclideanNorm x →
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) (cliffordCoordinates T x))
    {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    HasSum (fun k => (-((sphereMeasure (n + 1)).real univ / k !)) •
      𝔈 ((euclideanNorm y ^ (n + 1 + 2 * k))⁻¹ •
        (ι y * cliffordPolynomialRealize (n + 1) (B k) y)))
      (fourierBorelPlus ρ T y) := by
  have hTc : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ} :=
    hT.continuousOn.mono fun u (hu : euclideanNorm u = ρ) => hsub (by
      show ρ ≤ euclideanNorm (u - 0)
      rw [sub_zero]; exact hu.ge)
  have h := hasSum_fourierBorelPlusTerm hn hρ hTc hy
  simp only [fourierBorelPlusTerm_eq hn hρ hU hsub hT hD hlim hB hTB _ hy, smul_smul] at h
  convert h using 3 with k
  ring

/-! ## The Laurent coefficients of `σ(T)` -/

/-- **The Laurent coefficients of `σ(T)`** [BDS82, 32.18, proof, p. 280], `n + 1 ≥ 3`: for `T` left
monogenic of class `C¹` near the closed ball `|u| ≤ ρ₁`, with Taylor series `T = ∑ Aₖ` on
`|u| < ρ₁`, and near `|u| ≥ ρ₂`, with `T → 0` at infinity and Laurent series
`T = ∑ x Bₖ(x)/|x|^{n+1+2k}` on `|x| > ρ₂` (`T ∈ M_(r)(R₁, R₂)`, `R₁ ≤ R₂`, `ρ₁ < R₁`, `ρ₂ > R₂`),
`σ(T)(y) = ∑ₖ (σ(Sⁿ)/k!) Aₖ(y) − ∑ₖ (σ(Sⁿ)/k!) y Bₖ(y)/|y|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}`: the
source's `Pₖ f = −(ω_{m+1}/k!) Pₖ T`, `Qₖ f = (ω_{m+1}/k!) Qₖ T`, with the opposite signs of the
library's kernel. -/
theorem hasSum_laurent_fourierBorel (hn : 2 ≤ n) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U₁ U₂ : Set (EuclideanPoint (n + 1))} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : euclideanClosedBall 0 ρ₁ ⊆ U₁) (hsub₂ : {u | ρ₂ ≤ euclideanNorm (u - 0)} ⊆ U₂)
    (hT₁ : CliffordContDiffOn 1 T U₁) (hD₁ : EqOn (smoothDirac T) 0 U₁)
    (hT₂ : CliffordContDiffOn 1 T U₂) (hD₂ : EqOn (smoothDirac T) 0 U₂)
    (hlim : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0))
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hTA : ∀ y, euclideanNorm y < ρ₁ →
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) y)) (cliffordCoordinates T y))
    (hTB : ∀ x, ρ₂ < euclideanNorm x →
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) (cliffordCoordinates T x))
    {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    ∃ a b, HasSum (fun k => ((sphereMeasure (n + 1)).real univ / k !) •
        𝔈 (cliffordPolynomialRealize (n + 1) (A k) y)) a ∧
      HasSum (fun k => (-((sphereMeasure (n + 1)).real univ / k !)) •
        𝔈 ((euclideanNorm y ^ (n + 1 + 2 * k))⁻¹ •
          (ι y * cliffordPolynomialRealize (n + 1) (B k) y))) b ∧
      a + b = fourierBorel ρ₁ ρ₂ T y := by
  refine ⟨_, _, hasSum_fourierBorel_sub_fourierBorelPlus hn hρ₁ ρ₂ hU₁ hsub₁ hT₁ hD₁ hA hTA y,
    hasSum_fourierBorelPlus hn hρ₂ hU₂ hsub₂ hT₂ hD₂ hlim hB hTB hy, ?_⟩
  abel

/-! ## Theorem 32.18 (ii) -/

/-- **The Laurent coefficients of `σ(T)`, strict version** [BDS82, 32.18 (ii), p. 280, "only if"],
`n + 1 ≥ 3`: for `T` as in Theorem 32.17 (ii) (a germ of `M̄_(r)(R₁, R₂)`), `σ(T)` has a Laurent
expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}` [BDS82, 32.10.3] with, for some
`0 < δ < 1`, `‖Aₖ|_S‖ ≤ K (1 − δ)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1 − δ) R₂)ᵏ/k!`: Theorem 32.17
(ii) (`fourierBorel_exp_type_lt`) and the coefficient bounds of 32.12.2–32.12.3
(`exists_laurent_coeff_le_of_exp_type_lt`). -/
theorem exists_laurent_coeff_le_fourierBorel_lt (hn : 2 ≤ n) {R₁ R₂ κ ρ₁ ρ₂ : ℝ} (hR₁ : 0 < R₁)
    (hκ : 0 < κ) (hκR : κ < R₂) (hρ₁ : 0 < ρ₁) (h1 : ρ₁ < R₁ + κ) (h2 : R₂ - κ < ρ₂)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U₁ U₂ : Set (EuclideanPoint (n + 1))} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : {u | ρ₁ ≤ euclideanNorm u ∧ euclideanNorm u < R₁ + κ} ⊆ U₁)
    (hsub₂ : {u | R₂ - κ < euclideanNorm u ∧ euclideanNorm u ≤ ρ₂} ⊆ U₂)
    (hT₁ : CliffordContDiffOn 1 T U₁) (hD₁ : EqOn (smoothDirac T) 0 U₁)
    (hT₂ : CliffordContDiffOn 1 T U₂) (hD₂ : EqOn (smoothDirac T) 0 U₂) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ x, 0 < euclideanNorm x → ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = fourierBorel ρ₁ ρ₂ T x) ∧
      ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ K, ∀ k,
        ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 - δ) ^ k / (k ! * R₁ ^ k) ∧
        ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 - δ) * R₂) ^ k / k ! := by
  have hR₂ : 0 < R₂ := hκ.trans hκR
  have hρ₂ : 0 < ρ₂ := (sub_pos.2 hκR).trans h2
  have hc₁ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ₁} :=
    hT₁.continuousOn.mono fun u (hu : euclideanNorm u = ρ₁) => hsub₁ (by
      show ρ₁ ≤ euclideanNorm u ∧ euclideanNorm u < R₁ + κ
      rw [hu]; exact ⟨le_rfl, h1⟩)
  have hc₂ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ₂} :=
    hT₂.continuousOn.mono fun u (hu : euclideanNorm u = ρ₂) => hsub₂ (by
      show R₂ - κ < euclideanNorm u ∧ euclideanNorm u ≤ ρ₂
      rw [hu]; exact ⟨h2, le_rfl⟩)
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => (𝔈).symm (fourierBorel ρ₁ ρ₂ T y) with hfdef
  have hcf : ∀ x, cliffordCoordinates f x = fourierBorel ρ₁ ρ₂ T x := fun x => by
    rw [cliffordCoordinates_apply, hfdef]
    simp only [LinearEquiv.apply_symm_apply]
  have hΩ : IsOpen {x : EuclideanPoint (n + 1) | 0 < euclideanNorm x} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hm : SmoothMonogenicOnNhd f {x | 0 < euclideanNorm x} :=
    (smoothMonogenicOnNhd_fourierBorel hn hρ₁ hρ₂ hc₁ hc₂).mono fun x hx =>
      ne_zero_of_euclideanNorm_pos hx
  have hm' := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hm
  have hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x} := hm'.1.cliffordContDiffOn 1
  obtain ⟨A, B, hAB, hbd, hsum⟩ := exists_hasSum_laurent_punctured hn hf hm'.2
  obtain ⟨δ, hδ0, hδ1, C, hC⟩ := fourierBorel_exp_type_lt hn hR₁ hκ hκR hρ₁ h1 h2 hU₁ hU₂ hsub₁
    hsub₂ hT₁ hD₁ hT₂ hD₂
  refine ⟨A, B, hAB, fun x hx => ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
    exact ⟨a, b, ha, hb, hab.trans (hcf x)⟩
  · exact exists_laurent_coeff_le_of_exp_type_lt hn hf hm'.2 hAB hbd hsum hR₁ hR₂ hδ0 hδ1
      (fun x hx => (hcf x).symm ▸ hC x hx)

end CliffordAnalysis
