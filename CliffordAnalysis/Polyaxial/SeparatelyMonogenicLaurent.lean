/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicTaylor
public import CliffordAnalysis.FunctionTheory.MultipleLaurentUnique
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# The Laurent series of a separately monogenic function on a product of shells

# The Laurent series of a separately monogenic function on a product of shells

[BP86, §3, pp. 46–50] obtains the Laurent series of a biregular function on a bi-annulus from the
Cauchy formula on `∂G_m' × ∂G_k'` by expanding each Cauchy kernel inside and outside the spheres.
This file proves that theorem for functions separately monogenic for two actions `ρ₁`, `ρ₂` of
`Cl_{0,a+1}`, `Cl_{0,b+1}` on a finite-dimensional real normed space `W`, on a product of shells
`A = {r₁ < |x₁| < R₁} × {r₂ < |x₂| < R₂}`, `0 < rⱼ`, along the paper's route; the biregular case is
`FunctionTheory/CK/CKBiregularLaurent.lean`.

* **The Cauchy formula on an annulus for `W`-valued functions**
  (`actFlux_sub_actFlux_fundamentalSolution_sub`):
  `f(x) = ∫_{|y|=R} E(y − x) dσ_y f(y) − ∫_{|y|=r} E(y − x) dσ_y f(y)`, from the Cauchy–Pompeiu formula on
  the annulus (`ballFluxMul_sub_ballFluxMul_eq_add_integral`) applied to the scalar coordinates of `f`,
  as for the ball (`actFlux_fundamentalSolution_sub`); on a product of annuli it gives
  `f = I(R₁, R₂) − I(R₁, r₂) − I(r₁, R₂) + I(r₁, r₂)` with the iterated fluxes `I` through the four
  products of spheres (`eq_actFlux_actFlux_annulus`), the paper's `f₁ + f₂ + f₃ + f₄`.
* **The outer kernel** `λₖ(x, y) = −κₖ(y, x) = σ⁻¹ qₖ(y, x)` (`laurentOuterKernel`), with
  `E(y − x) = ∑ₖ λₖ(x, y)` for `|y| < |x|` (`hasSum_laurentOuterKernel`), homogeneous of degree
  `−(n − 1 + k)` in `x` (`laurentOuterKernel_smul`) and bounded by `C (|y|/(θ|x|))ᵏ |x|^{1−n}`
  (`exists_norm_laurentOuterKernel_le`). Its flux `x ↦ ∫_{|y|=R} λₖ(x, y) dσ_y h(y)` is `−Φ(κ(x))`,
  `κ(x) = taylorKernelCMM k x` and `Φ` a continuous linear functional on the (finite-dimensional)
  multilinear maps (`exists_outerFlux_clm`, `actFlux_laurentOuterKernel_eq`); so it is `C¹` off the
  origin and the Dirac operator passes under the integral: it is monogenic there
  (`contDiffOn_actFlux_laurentOuterKernel`), `x ↦ qₖ(y, x)` being monogenic
  (`laurentKernel_monogenic_right`).
* **The terms** (`sepLaurentTerm`): `±∫_{|y₁|=ρ₁} K₁(x₁, y₁) dσ ∫_{|y₂|=ρ₂} K₂(x₂, y₂) dσ f(y)`, `Kⱼ` the
  inner kernel `κ` through the outer sphere (`εⱼ = true`) or the outer kernel `λ` through the inner
  sphere (`εⱼ = false`, `shellKernel`); the four choices of `(ε₁, ε₂)` are the paper's `P`, `R`, `S`,
  `Q`. Each iterated Cauchy flux is the double series of its terms
  (`hasSum_actFlux_actFlux_of_kernel`, by dominated convergence and `hasSum_prod_of_hasSum_of_norm_le`),
  so `f = ∑_{ε₁, ε₂} ∑_{(k,l)} T_{ε₁ε₂}(k, l)` at every point between the spheres
  (`hasSum_sepLaurentTerm`), the terms bounded by `C q₁ᵏ q₂ˡ`, `qⱼ < 1`, on every closed sub-product
  (`exists_norm_sepLaurentTerm_le`); they are homogeneous of degree `(d₁(ε₁, k), d₂(ε₂, l))`,
  `d(true, k) = k`, `d(false, k) = −(m + k)` (`sepLaurentTerm_smul_fst`, `sepLaurentTerm_smul_snd`), and
  monogenic in the outer variable `x₁` (`sepLaurentTerm_fst`).
* **Uniqueness** (`eq_zero_of_shell_expansion`, `eq_of_shell_expansions`): along `(t₁ x₁, t₂ x₂)` a
  shell expansion is a double Laurent series in `(t₁, t₂)` with exponents `(d₁, d₂)`, all distinct for
  `mⱼ ≥ 1`; summed in `t₂` and then in `t₁`, its coefficients vanish when it vanishes on a box, by
  Laurent uniqueness in one real variable (`laurent_coeff_eq_zero_of_Ioo`). Hence the terms do not
  depend on the radii of the spheres (`sepLaurentTerm_radius_eq`), the paper's "after having proved
  that all coefficients λ, π, μ and ν are independent of the chosen radii" (p. 50), nor on the order of
  the blocks (`sepLaurentTerm_eq_swap`), which gives monogenicity in `x₂`.
* **The theorem** (`sepLaurentShellTerm_spec`): for `f` separately monogenic and continuous on `A`,
  the terms through fixed spheres (`sepLaurentShellTerm`) are separately monogenic on
  `shellDom ε₁ × shellDom ε₂` (everywhere in a block where `εⱼ = true`, off its origin otherwise),
  dominated on every compact subset of `A` by a summable bound, and `f = ∑_{ε₁, ε₂} ∑_{(k,l)} T_{ε₁ε₂}(k, l)`
  on `A`.

Deviations from the source: two blocks of dimension at least `2`, as in
`Polyaxial/SeparatelyMonogenicTaylor.lean`; `f` is assumed continuous on `A` as well as `C¹` in each
block; the terms are the iterated fluxes, not the paper's formulas (3.1)–(3.5) in the polynomials
`V_{(l)}`, `W_{(h)}` and the derivatives `X_{(l)}`, `Y_{(h)}` of `E`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The Cauchy integral formula on an annulus, for `W`-valued functions -/

section Annulus

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The Cauchy–Pompeiu formula on an annulus** [BDS82, 9.5, p. 53]:
`∫_{|y−c|=R₂} E(y − x) dσ_y f(y) − ∫_{|y−c|=R₁} E(y − x) dσ_y f(y) = f(x) + ∫ E(y − x) D f(y) dy`, the
volume integral over the annulus `R₁ < |y − c| < R₂`, for `x` in the annulus and `f` of class `C¹`
near the closed annulus. -/
theorem ballFluxMul_sub_ballFluxMul_eq_add_integral {c x : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U) (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul c R₂ (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ballFluxMul c R₁ (fun y => fundamentalSolution (n + 1) (y - x)) f =
      cliffordCoordinates f x + ∫ y in euclideanAnnulus c R₁ R₂,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  have h12 : R₁ < R₂ := hx.1.trans hx.2
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  have hsph : ∀ R, R = R₁ ∨ R = R₂ → {y | euclideanNorm (y - c) = R} ⊆ U := fun R hR y hy => by
    refine hsub ?_
    show R₁ ≤ _ ∧ _ ≤ R₂
    rw [show euclideanNorm (y - c) = R from hy]
    rcases hR with rfl | rfl
    · exact ⟨le_rfl, h12.le⟩
    · exact ⟨h12.le, le_rfl⟩
  have hP := cauchyPompeiu_of_stokes (isOpen_euclideanAnnulus c R₁ R₂)
    (isCompact_euclideanClosedAnnulus c R₁ R₂) (euclideanAnnulus_subset c R₁ R₂) hU hsub hx hf
    (fun g => ballFluxMul c R₂ g f - ballFluxMul c R₁ g f)
    (fun g hg => ballFluxMul_sub_ballFluxMul_eq_integral h1 h12 hU hsub hg hf)
    ((continuous_ballFluxMul_regularizedCauchyKernel (h1.trans h12).le (ne_of_lt hx.2)
      (hfc.mono (hsph R₂ (Or.inr rfl)))).sub
      (continuous_ballFluxMul_regularizedCauchyKernel h1.le (ne_of_gt hx.1)
        (hfc.mono (hsph R₁ (Or.inl rfl)))))
  have h : (fun y => fundamentalSolution (n + 1) (y - x)) =
      fun y => (-σ⁻¹) • cauchyKernel (n + 1) (y - x) := by
    funext y; rfl
  rw [integral_fundamentalSolution_sub_mul, h, ballFluxMul_smul_left, ballFluxMul_smul_left,
    ← smul_sub]
  rw [hP, smul_add, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hσ.ne', neg_smul, one_smul,
    neg_neg]

/-- **The Cauchy integral formula on an annulus for `W`-valued functions** [BDS82, 9.6, p. 54]:
`f(x) = ∫_{|y−c|=R₂} E(y − x) dσ_y f(y) − ∫_{|y−c|=R₁} E(y − x) dσ_y f(y)` for `x` in the annulus
`R₁ < |x − c| < R₂` and `f` of class `C¹` near the closed annulus with `∂_x f = 0`, `Cl_{0,n+1}` acting
on `W` through `ρ`; from the Cauchy–Pompeiu formula on the annulus
(`ballFluxMul_sub_ballFluxMul_eq_add_integral`) applied to the scalar coordinates of `f`, as for the
ball (`actFlux_fundamentalSolution_sub`). -/
theorem actFlux_sub_actFlux_fundamentalSolution_sub [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {c x : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂) {f : EuclideanPoint (n + 1) → W}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hD : ∀ y ∈ U, actDirac ρ f y = 0) :
    actFlux ρ c R₂ (fun y => fundamentalSolution (n + 1) (y - x)) f -
      actFlux ρ c R₁ (fun y => fundamentalSolution (n + 1) (y - x)) f = f x := by
  classical
  have h12 : R₁ < R₂ := hx.1.trans hx.2
  let b := Module.finBasis ℝ W
  let L : Fin (Module.finrank ℝ W) → W →L[ℝ] ℝ := fun k =>
    LinearMap.toContinuousLinearMap (b.coord k)
  let u : Fin (Module.finrank ℝ W) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun k y => algebraMap ℝ _ (L k (f y))
  let T : Fin (Module.finrank ℝ W) → EuclideanCliffordCoordinates (n + 1) →L[ℝ] W := fun k =>
    LinearMap.toContinuousLinearMap ((LinearMap.applyₗ (b k)) ∘ₗ ρ.toLinearMap ∘ₗ
      (euclideanCliffordCoordinateEquiv (n + 1)).symm.toLinearMap)
  have hT : ∀ k a, T k (euclideanCliffordCoordinateEquiv (n + 1) a) = ρ a (b k) := by
    intro k a; simp [T]
  have hsum : ∀ w : W, ∑ k, L k w • b k = w := fun w => by
    simp [L, b.sum_repr w]
  have hρalg : ∀ (r : ℝ) (w : W), ρ (algebraMap ℝ _ r) w = r • w := fun r w => by
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  have hcoordu : ∀ k, cliffordCoordinates (u k) =
      fun y => L k (f y) • euclideanCliffordCoordinateEquiv (n + 1) 1 := fun k => by
    funext y; simp [u, cliffordCoordinates_apply, Algebra.algebraMap_eq_smul_one]
  have huC : ∀ k, CliffordContDiffOn 1 (u k) U := fun k => by
    show ContDiffOn ℝ 1 (cliffordCoordinates (u k)) U
    rw [hcoordu]
    exact ((L k).contDiff.comp_contDiffOn hf).smul contDiffOn_const
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have hsph : ∀ R, R = R₁ ∨ R = R₂ → {y | euclideanNorm (y - c) = R} ⊆ U := fun R hR y hy => by
    refine hsub ?_
    show R₁ ≤ _ ∧ _ ≤ R₂
    rw [show euclideanNorm (y - c) = R from hy]
    rcases hR with rfl | rfl
    · exact ⟨le_rfl, h12.le⟩
    · exact ⟨h12.le, le_rfl⟩
  have hflux : ∀ R, R = R₁ ∨ R = R₂ →
      ∑ k, T k (ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) (u k)) =
        actFlux ρ c R (fun y => fundamentalSolution (n + 1) (y - x)) f := by
    intro R hR
    have hR0 : 0 ≤ R := by rcases hR with rfl | rfl <;> linarith
    have hsphx : {y | euclideanNorm (y - c) = R} ⊆ {y | y ≠ x} := by
      rintro y hy rfl
      rcases hR with rfl | rfl
      · exact (ne_of_gt hx.1) hy
      · exact (ne_of_lt hx.2) hy
    have hint : ∀ k, Integrable (fun u' : unitSphere (n + 1) => R ^ n • cliffordCoordinates
        (fun y => fundamentalSolution (n + 1) (y - x) *
          CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u') * u k y)
        (c + R • 𝔢 u')) (sphereMeasure (n + 1)) := fun k =>
      integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR0
        ((continuousOn_fundamentalSolution_sub x).mono hsphx)
        ((show ContDiffOn ℝ 1 (cliffordCoordinates (u k)) U from huC k).continuousOn.mono
          (hsph R hR)))
    simp only [ballFluxMul]
    rw [Finset.sum_congr rfl fun k _ => ((T k).integral_comp_comm (hint k)).symm,
      ← integral_finsetSum _ fun k _ => (T k).integrable_comp (hint k)]
    unfold actFlux
    refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
    simp only [map_smul, cliffordCoordinates_apply, hT, u]
    rw [← Finset.smul_sum]
    congr 1
    simp only [← Algebra.commutes, ← Algebra.smul_def, map_smul, LinearMap.smul_apply]
    conv_rhs => rw [← hsum (f (c + R • 𝔢 u'))]
    simp only [map_sum, map_smul]
  have hvol : ∑ k, T k (∫ y in euclideanAnnulus c R₁ R₂, cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac (u k) y) y) = 0 := by
    have hiv : ∀ k, IntegrableOn (fun y => cliffordCoordinates
        (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac (u k) y) y)
        (euclideanAnnulus c R₁ R₂) := fun k =>
      (integrableOn_fundamentalSolution_sub_mul (isCompact_euclideanClosedAnnulus c R₁ R₂)
        ((continuousOn_cliffordCoordinates_smoothDirac hU (huC k)).mono hsub)).mono_set
        (euclideanAnnulus_subset c R₁ R₂)
    rw [Finset.sum_congr rfl fun k _ => ((T k).integral_comp_comm (hiv k)).symm,
      ← integral_finsetSum _ fun k _ => (T k).integrable_comp (hiv k)]
    refine (setIntegral_congr_fun (isOpen_euclideanAnnulus c R₁ R₂).measurableSet
      (g := fun _ => 0) fun y hy => ?_).trans (by simp)
    have hyU := hsub (euclideanAnnulus_subset c R₁ R₂ hy)
    simp only [cliffordCoordinates_apply, hT]
    have hDu : ∀ k, smoothDirac (u k) y = ∑ i, coordPartial i (fun z => L k (f z)) y •
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) := fun k => by
      simp only [smoothDirac, u]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smoothPartial_algebraMap (g := fun z => L k (f z)) i
        (differentiableAt_comp_update (f := fun z => L k (f z))
          ((L k).differentiableAt.comp y (hdiff y hyU)) i),
        smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]
    simp only [hDu, coordPartial_clm_comp _ (hdiff y hyU), Finset.mul_sum, mul_smul_comm, map_sum,
      map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
      mul_apply_eq_comp]
    rw [Finset.sum_comm]
    have h0 := hD y hyU
    unfold actDirac at h0
    calc _ = ρ (fundamentalSolution (n + 1) (y - x))
          (∑ i, ρ (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i))
            (coordPartial i f y)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [← hsum (coordPartial i f y)]
          simp [map_sum, map_smul]
      _ = 0 := by rw [h0, map_zero]
  have h1' : f x = ∑ k, T k (cliffordCoordinates (u k) x) := by
    simp only [cliffordCoordinates_apply, hT, u, hρalg]
    exact (hsum (f x)).symm
  have hCP := fun k => ballFluxMul_sub_ballFluxMul_eq_add_integral h1 hx hU hsub (huC k)
  rw [← hflux R₂ (Or.inr rfl), ← hflux R₁ (Or.inl rfl), ← Finset.sum_sub_distrib]
  simp only [← map_sub, hCP, map_add, Finset.sum_add_distrib, hvol, add_zero]
  exact h1'.symm

end Annulus

/-! ## The outer kernel -/

section LaurentOuterKernel

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n

/-- **The outer kernel** `λₖ(x, y) = −κₖ(y, x) = σ⁻¹ qₖ(y, x)`, homogeneous of degree `−(n − 1 + k)` in
`x` and of degree `k` in `y`, with `E(y − x) = ∑ₖ λₖ(x, y)` for `|y| < |x|` (`hasSum_laurentOuterKernel`). -/
def laurentOuterKernel (n k : ℕ) (x y : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  -taylorKernel n k y x

theorem coord_laurentOuterKernel (k : ℕ) (x y : EuclideanPoint n) :
    𝔈 (laurentOuterKernel n k x y) =
      ((sphereMeasure n).real univ)⁻¹ • laurentKernel n k ((𝔢).symm y) ((𝔢).symm x) := by
  rw [laurentOuterKernel, map_neg, coord_taylorKernel, neg_smul, neg_neg]

theorem coord_laurentOuterKernel_eq_neg (k : ℕ) (x y : EuclideanPoint n) :
    𝔈 (laurentOuterKernel n k x y) = -taylorKernelCMM n k x fun _ => y := by
  simp [laurentOuterKernel, taylorKernel]

/-- `E(y − x) = ∑ₖ λₖ(x, y)` for `|y| < |x|`, `n ≥ 2`, in coordinates. -/
theorem hasSum_laurentOuterKernel (hn : 2 ≤ n) {x y : EuclideanPoint n}
    (hyx : euclideanNorm y < euclideanNorm x) :
    HasSum (fun k => 𝔈 (laurentOuterKernel n k x y)) (𝔈 (fundamentalSolution n (y - x))) := by
  simpa only [coord_laurentOuterKernel] using (hasSum_fundamentalSolution_sub_laurentKernel_outer hn hyx).1

/-- **The uniform bound** `|λₖ(x, y)| ≤ C (|y|/(θ|x|))ᵏ |x|^{1−n}`, `n ≥ 2`, for every `θ ∈ (0, 1)`. -/
theorem exists_norm_laurentOuterKernel_le (hn : 2 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (x y : EuclideanPoint n), x ≠ 0 →
      ‖𝔈 (laurentOuterKernel n k x y)‖ ≤
        C * (euclideanNorm y / (θ * euclideanNorm x)) ^ k * euclideanNorm x ^ (1 - (n : ℝ)) := by
  obtain ⟨C, hC, hK⟩ := exists_norm_taylorKernelCMM_le (n := n) hn hθ0 hθ1
  exact ⟨C, hC, fun k x y hx => by rw [coord_laurentOuterKernel_eq_neg, norm_neg]; exact hK k y x hx⟩

/-- `λₖ(t x, y) = t^{−(n − 1 + k)} λₖ(x, y)`, `t > 0`, `x ≠ 0`. -/
theorem laurentOuterKernel_smul (hn : 2 ≤ n) (k : ℕ) {t : ℝ} (ht : 0 < t) {x : EuclideanPoint n}
    (hx : x ≠ 0) (y : EuclideanPoint n) :
    laurentOuterKernel n k (t • x) y = t ^ (-((k : ℝ) + n - 1)) • laurentOuterKernel n k x y := by
  have hx' : (𝔢).symm x ≠ 0 := by simpa using hx
  apply (𝔈).injective
  rw [map_smul, coord_laurentOuterKernel, coord_laurentOuterKernel, map_smul,
    laurentKernel_smul_right hn hx' ht, smul_comm]

/-- `y ↦ λₖ(x, y)` is continuous. -/
theorem continuous_coord_laurentOuterKernel (k : ℕ) (x : EuclideanPoint n) :
    Continuous fun y => 𝔈 (laurentOuterKernel n k x y) := by
  simp only [coord_laurentOuterKernel_eq_neg]
  exact ((taylorKernelCMM n k x).coe_continuous.comp (continuous_pi fun _ => continuous_id)).neg

/-- **`λₖ(·, y)` is monogenic off the origin**, `n ≥ 2`, in coordinates: the partials of
`x ↦ κₖ(y, x)` satisfy `∑ᵢ eᵢ ∂ᵢ = 0` (`laurentKernel_monogenic_right`). -/
theorem sum_cliffordCoordinateMulι_coordPartial_taylorKernelCMM (k : ℕ) {x : EuclideanPoint n}
    (hx : x ≠ 0) (y : EuclideanPoint n) :
    ∑ i, cliffordCoordinateMulι i
      (coordPartial i (fun x => taylorKernelCMM n k x fun _ => y) x) = 0 := by
  set c : ℝ := -((sphereMeasure n).real univ)⁻¹
  set g := fun z => laurentKernel n k ((𝔢).symm y) z
  have hx' : (𝔢).symm x ≠ 0 := by simpa using hx
  obtain ⟨hc, hD⟩ := laurentKernel_monogenic_right (n := n) k ((𝔢).symm y)
  have hfun : (fun x => taylorKernelCMM n k x fun _ => y) = fun x => c • g ((𝔢).symm x) := by
    funext z
    have h := coord_taylorKernel (n := n) k y z
    simp only [taylorKernel, LinearEquiv.apply_symm_apply] at h
    exact h
  have hgd : DifferentiableAt ℝ g ((𝔢).symm x) :=
    ((hc.contDiffAt (isOpen_ne.mem_nhds hx')).differentiableAt (by simp))
  have hd : HasFDerivAt (fun x => c • g ((𝔢).symm x))
      (c • (fderiv ℝ g ((𝔢).symm x)).comp ((𝔢).symm : EuclideanPoint n →L[ℝ] _)) x :=
    (hgd.hasFDerivAt.comp x (𝔢).symm.hasFDerivAt).const_smul c
  have hpart : ∀ i, coordPartial i (fun x => taylorKernelCMM n k x fun _ => y) x =
      c • fderiv ℝ g ((𝔢).symm x) ((𝔢).symm (standardBasisVector i)) := fun i => by
    rw [hfun]
    have hd' : HasFDerivAt (fun x => c • g ((𝔢).symm x))
        (c • (fderiv ℝ g ((𝔢).symm x)).comp ((𝔢).symm : EuclideanPoint n →L[ℝ] _))
        (Function.update x i (x i)) := by rw [Function.update_eq_self]; exact hd
    exact (hd'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv
  have h0 := hD hx'
  simp only [diracCoord, Pi.zero_apply] at h0
  simp only [hpart, map_smul, ← Finset.smul_sum]
  rw [show g = fun z => laurentKernel n k ((𝔢).symm y) z from rfl, h0, smul_zero]

/-- `y ↦ κₖ(·, y)` is `C¹` off the origin, as a map into the multilinear maps. -/
theorem contDiffAt_taylorKernelCMM (k : ℕ) {y : EuclideanPoint n} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (taylorKernelCMM n k) y := by
  have hy' : (𝔢).symm y ≠ 0 := by simpa using hy
  have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel n)))
      ((𝔢).symm y) :=
    (contDiffAt_cliffordCoordinatesL2_cauchyKernel hy').iteratedFDeriv_right
      (by exact_mod_cast le_top)
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := EuclideanCliffordCoordinates n)
    fun _ : Fin k => ((𝔢).symm : EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n))
  exact ((L.contDiff.contDiffAt.comp _ (h1.comp _ (𝔢).symm.contDiff.contDiffAt)).const_smul
    (-((sphereMeasure n).real univ)⁻¹ * ((k.factorial : ℝ))⁻¹ * (-1) ^ k))

end LaurentOuterKernel

/-! ## The flux of the outer kernel -/

section OuterFlux

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- The continuous multilinear maps between finite-dimensional spaces form a finite-dimensional
space. -/
theorem finiteDimensional_continuousMultilinearMap (k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates (n + 1))) :=
  FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- The integrand of the outer flux against a multilinear map `M`:
`Rⁿ ρ(M(Rω, …, Rω) ω) h(Rω)`. -/
def outerFluxIntegrand (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {k : ℕ} (R : ℝ)
    (h : EuclideanPoint (n + 1) → W)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates (n + 1))) (u : unitSphere (n + 1)) : W :=
  R ^ n • actCoordCLM ρ (cliffordMulCoord (n + 1) (M fun _ => 0 + R • 𝔢 u)
    (cliffordVectorCoord (n + 1) (𝔢 u))) (h (0 + R • 𝔢 u))

theorem continuous_outerFluxIntegrand (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    {k : ℕ} (R : ℝ) {h : EuclideanPoint (n + 1) → W}
    (hh : Continuous fun u : unitSphere (n + 1) => h (0 + R • 𝔢 u))
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates (n + 1))) :
    Continuous (outerFluxIntegrand ρ R h M) := by
  have hp : Continuous fun u : unitSphere (n + 1) => (0 : EuclideanPoint (n + 1)) + R • 𝔢 u :=
    continuous_const.add (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hM : Continuous fun u : unitSphere (n + 1) => M fun _ => 0 + R • 𝔢 u :=
    M.coe_continuous.comp (continuous_pi fun _ => hp)
  have h1 : Continuous fun u : unitSphere (n + 1) => cliffordMulCoord (n + 1)
      (M fun _ => 0 + R • 𝔢 u) (cliffordVectorCoord (n + 1) (𝔢 u)) :=
    ((cliffordMulCoord (n + 1)).continuous.comp hM).clm_apply hv
  exact (((actCoordCLM ρ).continuous.comp h1).clm_apply hh).const_smul (R ^ n)

/-- **The outer flux functional**: `M ↦ ∫ Rⁿ ρ(M(Rω, …, Rω) ω) h(Rω) dσ(ω)` is a continuous linear
map on the multilinear maps, a finite-dimensional space. -/
theorem exists_outerFlux_clm (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (k : ℕ) (R : ℝ) {h : EuclideanPoint (n + 1) → W}
    (hh : Continuous fun u : unitSphere (n + 1) => h (0 + R • 𝔢 u)) :
    ∃ Φ : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
        (EuclideanCliffordCoordinates (n + 1)) →L[ℝ] W,
      ∀ M, Φ M = ∫ u, outerFluxIntegrand ρ R h M u ∂sphereMeasure (n + 1) := by
  have := finiteDimensional_continuousMultilinearMap (n := n) k
  have hint : ∀ M : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates (n + 1)),
      Integrable (outerFluxIntegrand ρ R h M) (sphereMeasure (n + 1)) := fun M =>
    integrable_sphereMeasure_of_continuous (continuous_outerFluxIntegrand ρ R hh M)
  let Φ : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates (n + 1)) →ₗ[ℝ] W :=
    { toFun := fun M => ∫ u, outerFluxIntegrand ρ R h M u ∂sphereMeasure (n + 1)
      map_add' := fun M M' => by
        rw [← integral_add (hint M) (hint M')]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [outerFluxIntegrand, add_apply, map_add, smul_add]
      map_smul' := fun c M => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [outerFluxIntegrand, smul_apply, map_smul, smul_comm c] }
  exact ⟨LinearMap.toContinuousLinearMap Φ, fun M => rfl⟩

/-- **The outer flux through the multilinear structure**: `∫_{|y|=R} λₖ(x, y) dσ_y h(y) = −Φ(κ(x))`
for the functional `Φ` of `exists_outerFlux_clm` and `κ(x) = taylorKernelCMM k x`. -/
theorem actFlux_laurentOuterKernel_eq (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    {k : ℕ} (R : ℝ) {h : EuclideanPoint (n + 1) → W}
    {Φ : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
        (EuclideanCliffordCoordinates (n + 1)) →L[ℝ] W}
    (hΦ : ∀ M, Φ M = ∫ u, outerFluxIntegrand ρ R h M u ∂sphereMeasure (n + 1))
    (x : EuclideanPoint (n + 1)) :
    actFlux ρ 0 R (fun y => laurentOuterKernel (n + 1) k x y) h = -Φ (taylorKernelCMM (n + 1) k x) := by
  rw [hΦ, ← integral_neg]
  unfold actFlux
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [outerFluxIntegrand, act_mul_ι_eq, coord_laurentOuterKernel_eq_neg, map_neg,
    neg_apply, smul_neg]

/-- **The flux of `λₖ` is monogenic off the origin**: for `h` continuous on the sphere of radius `R`,
`x ↦ ∫_{|y|=R} λₖ(x, y) dσ_y h(y)` is `C¹` off the origin, and its block Dirac operator vanishes
there; through `actFlux_laurentOuterKernel_eq` the Dirac operator passes under the integral by linearity,
and each `x ↦ λₖ(x, Rω)` is monogenic (`sum_cliffordCoordinateMulι_coordPartial_taylorKernelCMM`). -/
theorem contDiffOn_actFlux_laurentOuterKernel (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (k : ℕ) (R : ℝ) {h : EuclideanPoint (n + 1) → W}
    (hh : Continuous fun u : unitSphere (n + 1) => h (0 + R • 𝔢 u)) :
    ContDiffOn ℝ 1 (fun x => actFlux ρ 0 R (fun y => laurentOuterKernel (n + 1) k x y) h) {x | x ≠ 0} ∧
      ∀ x, x ≠ 0 →
        actDirac ρ (fun x => actFlux ρ 0 R (fun y => laurentOuterKernel (n + 1) k x y) h) x = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_outerFlux_clm ρ k R hh
  have hfun : (fun x => actFlux ρ 0 R (fun y => laurentOuterKernel (n + 1) k x y) h) =
      fun x => (-Φ) (taylorKernelCMM (n + 1) k x) := funext (actFlux_laurentOuterKernel_eq ρ R hΦ)
  rw [hfun]
  refine ⟨fun x hx => ((-Φ).contDiff.contDiffAt.comp x
    (contDiffAt_taylorKernelCMM k hx)).contDiffWithinAt, fun x hx => ?_⟩
  have hd : DifferentiableAt ℝ (taylorKernelCMM (n + 1) k) x :=
    (contDiffAt_taylorKernelCMM k hx).differentiableAt one_ne_zero
  unfold actDirac
  simp only [coordPartial_clm_comp (-Φ) hd]
  have happ : ∀ (i : Fin (n + 1)) (y : EuclideanPoint (n + 1)),
      coordPartial i (taylorKernelCMM (n + 1) k) x (fun _ => y) =
        coordPartial i (fun x => taylorKernelCMM (n + 1) k x fun _ => y) x := fun i y =>
    (coordPartial_clm_comp (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin k => EuclideanPoint (n + 1)) (EuclideanCliffordCoordinates (n + 1))
        fun _ => y) hd i).symm
  have hint : ∀ M : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates (n + 1)),
      Integrable (outerFluxIntegrand ρ R h M) (sphereMeasure (n + 1)) := fun M =>
    integrable_sphereMeasure_of_continuous (continuous_outerFluxIntegrand ρ R hh M)
  have hρ : ∀ i (g : unitSphere (n + 1) → W), Integrable g (sphereMeasure (n + 1)) →
      ρ (ι (standardBasisVector i)) (∫ u, g u ∂sphereMeasure (n + 1)) =
        ∫ u, ρ (ι (standardBasisVector i)) (g u) ∂sphereMeasure (n + 1) := fun i g hg =>
    ((LinearMap.toContinuousLinearMap (ρ (ι (standardBasisVector i)))).integral_comp_comm hg).symm
  simp only [neg_apply, map_neg, Finset.sum_neg_distrib, neg_eq_zero, hΦ]
  simp only [fun i => hρ i _ (hint (coordPartial i (taylorKernelCMM (n + 1) k) x))]
  rw [← integral_finsetSum _ fun i _ => ?_]
  swap
  · exact (LinearMap.toContinuousLinearMap (ρ (ι (standardBasisVector i)))).integrable_comp
      (hint _)
  refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans (integral_zero _ _)
  have hmul : ∀ (i : Fin (n + 1)) (a v : EuclideanCliffordCoordinates (n + 1)),
      cliffordCoordinateMulι i (cliffordMulCoord (n + 1) a v) =
        cliffordMulCoord (n + 1) (cliffordCoordinateMulι i a) v := fun i a v => by
    obtain ⟨A, rfl⟩ := (𝔈).surjective a
    obtain ⟨V, rfl⟩ := (𝔈).surjective v
    simp [cliffordMulCoord_apply, cliffordCoordinateMulι, mul_assoc]
  simp only [outerFluxIntegrand, map_smul, act_ι_actCoordCLM, happ, hmul, ← Finset.smul_sum]
  simp only [← sum_apply, ← map_sum,
    sum_cliffordCoordinateMulι_coordPartial_taylorKernelCMM k hx, map_zero,
    zero_apply, smul_zero]

end OuterFlux


/-! ## Fluxes against kernel families -/

section KernelSeries

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- The operator constant of a flux: `‖ρ‖ ‖·‖ ‖ω ↦ ω‖ σ(Sⁿ)`. -/
def actFluxConst (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) : ℝ :=
  ‖actCoordCLM ρ‖ * ‖cliffordMulCoord (n + 1)‖ *
    (‖cliffordVectorCoord (n + 1)‖ * ‖(𝔢).toContinuousLinearMap‖)

theorem actFluxConst_nonneg (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) :
    0 ≤ actFluxConst ρ := by
  unfold actFluxConst; positivity

/-- The integrand of a flux, bounded: `|Rⁿ ρ(A ω) w| ≤ Rⁿ K |A| |w|`. -/
theorem norm_actFlux_integrand_le (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : ℝ} (hR : 0 ≤ R) (A : EuclideanCliffordAlgebra (n + 1)) (u : unitSphere (n + 1)) (w : W) :
    ‖R ^ n • ρ (A * ι (𝔢 u)) w‖ ≤ R ^ n * actFluxConst ρ * ‖𝔈 A‖ * ‖w‖ := by
  have hv : ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ ≤
      ‖cliffordVectorCoord (n + 1)‖ * ‖(𝔢).toContinuousLinearMap‖ := by
    refine ((cliffordVectorCoord (n + 1)).le_opNorm _).trans ?_
    gcongr
    refine ((𝔢).toContinuousLinearMap.le_opNorm _).trans ?_
    rw [norm_eq_of_mem_sphere u, mul_one]
  rw [act_mul_ι_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := (actCoordCLM ρ).le_opNorm₂ (cliffordMulCoord (n + 1) (𝔈 A)
    (cliffordVectorCoord (n + 1) (𝔢 u))) w
  have h2 := (cliffordMulCoord (n + 1)).le_opNorm₂ (𝔈 A) (cliffordVectorCoord (n + 1) (𝔢 u))
  calc R ^ n * ‖actCoordCLM ρ (cliffordMulCoord (n + 1) (𝔈 A)
        (cliffordVectorCoord (n + 1) (𝔢 u))) w‖
      ≤ R ^ n * (‖actCoordCLM ρ‖ * (‖cliffordMulCoord (n + 1)‖ * ‖𝔈 A‖ *
          (‖cliffordVectorCoord (n + 1)‖ * ‖(𝔢).toContinuousLinearMap‖)) * ‖w‖) := by
        gcongr
        refine h1.trans ?_
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by unfold actFluxConst; ring

/-- **A flux, bounded**: `|∫_{|y|=R} g dσ_y h| ≤ K Rⁿ G H σ(Sⁿ)` for `|g| ≤ G`, `|h| ≤ H` on the sphere. -/
theorem norm_actFlux_le (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {R : ℝ}
    (hR : 0 ≤ R) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {h : EuclideanPoint (n + 1) → W} {G H : ℝ}
    (hg : ∀ u : unitSphere (n + 1), ‖𝔈 (g (0 + R • 𝔢 u))‖ ≤ G)
    (hh : ∀ u : unitSphere (n + 1), ‖h (0 + R • 𝔢 u)‖ ≤ H) :
    ‖actFlux ρ 0 R g h‖ ≤
      R ^ n * actFluxConst ρ * G * H * (sphereMeasure (n + 1)).real univ := by
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => ?_)).trans_eq
    (by rw [measureReal_def, mul_comm])
  refine (norm_actFlux_integrand_le ρ hR _ u _).trans ?_
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg u)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hg u)
    (mul_nonneg (pow_nonneg hR _) (actFluxConst_nonneg ρ))) (hh u) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (pow_nonneg hR _) (actFluxConst_nonneg ρ)) hG)

/-- **The Cauchy flux as a series of fluxes of a kernel family**: if the kernels `Kₖ` are continuous on
the sphere of radius `R`, bounded there by `C qᵏ`, `q < 1`, and sum to `E(y − x)` there, then
`∫_{|y|=R} E(y − x) dσ_y h(y) = ∑ₖ ∫_{|y|=R} Kₖ(y) dσ_y h(y)` for `h` continuous on the sphere. -/
theorem hasSum_actFlux_of_kernel (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : ℝ} (hR : 0 ≤ R) {x : EuclideanPoint (n + 1)}
    {K : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {C q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hKc : ∀ k, Continuous fun u : unitSphere (n + 1) => 𝔈 (K k (0 + R • 𝔢 u)))
    (hKb : ∀ k (u : unitSphere (n + 1)), ‖𝔈 (K k (0 + R • 𝔢 u))‖ ≤ C * q ^ k)
    (hKs : ∀ u : unitSphere (n + 1), HasSum (fun k => 𝔈 (K k (0 + R • 𝔢 u)))
      (𝔈 (fundamentalSolution (n + 1) (0 + R • 𝔢 u - x))))
    {h : EuclideanPoint (n + 1) → W} (hh : Continuous fun u : unitSphere (n + 1) => h (0 + R • 𝔢 u)) :
    HasSum (fun k => actFlux ρ 0 R (K k) h)
      (actFlux ρ 0 R (fun y => fundamentalSolution (n + 1) (y - x)) h) := by
  obtain ⟨H, hH⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  unfold actFlux
  refine hasSum_integral_of_dominated_convergence
    (fun k _ => R ^ n * actFluxConst ρ * (C * q ^ k) * H)
    (fun k => ?_) (fun k => Eventually.of_forall fun u => ?_)
    (Eventually.of_forall fun _ => ?_) (integrable_const _) (Eventually.of_forall fun u => ?_)
  · simp only [act_mul_ι_eq]
    have h1 : Continuous fun u : unitSphere (n + 1) => cliffordMulCoord (n + 1)
        (𝔈 (K k (0 + R • 𝔢 u))) (cliffordVectorCoord (n + 1) (𝔢 u)) :=
      ((cliffordMulCoord (n + 1)).continuous.comp (hKc k)).clm_apply hv
    have h2 : Continuous fun u : unitSphere (n + 1) => actCoordCLM ρ (cliffordMulCoord (n + 1)
        (𝔈 (K k (0 + R • 𝔢 u))) (cliffordVectorCoord (n + 1) (𝔢 u))) (h (0 + R • 𝔢 u)) :=
      ((actCoordCLM ρ).continuous.comp h1).clm_apply hh
    exact (h2.const_smul (R ^ n)).aestronglyMeasurable
  · refine (norm_actFlux_integrand_le ρ hR _ u _).trans ?_
    have hG : 0 ≤ C * q ^ k := (norm_nonneg _).trans (hKb k u)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hKb k u)
      (mul_nonneg (pow_nonneg hR _) (actFluxConst_nonneg ρ))) (hH u trivial) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hR _) (actFluxConst_nonneg ρ)) hG)
  · exact (((summable_geometric_of_lt_one hq0 hq1).mul_left C).mul_left _).mul_right H
  · set L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] W := R ^ n •
      (ContinuousLinearMap.apply ℝ W (h (0 + R • 𝔢 u))).comp
        ((actCoordCLM ρ).comp ((cliffordMulCoord (n + 1)).flip (cliffordVectorCoord (n + 1) (𝔢 u))))
    simp only [act_mul_ι_eq]
    exact (hKs u).mapL L

omit [FiniteDimensional ℝ W] in
/-- The flux depends only on the values on the sphere. -/
theorem actFlux_congr_sphere (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {R : ℝ}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {h₁ h₂ : EuclideanPoint (n + 1) → W}
    (h : ∀ u : unitSphere (n + 1), h₁ (0 + R • 𝔢 u) = h₂ (0 + R • 𝔢 u)) :
    actFlux ρ 0 R g h₁ = actFlux ρ 0 R g h₂ := by
  unfold actFlux
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [h u])

omit [FiniteDimensional ℝ W] in
/-- The flux is linear in the function, for data continuous on the sphere. -/
theorem actFlux_sub_fun [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) (R : ℝ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : Continuous fun u : unitSphere (n + 1) => 𝔈 (g (0 + R • 𝔢 u)))
    {h₁ h₂ : EuclideanPoint (n + 1) → W}
    (hh₁ : Continuous fun u : unitSphere (n + 1) => h₁ (0 + R • 𝔢 u))
    (hh₂ : Continuous fun u : unitSphere (n + 1) => h₂ (0 + R • 𝔢 u)) :
    actFlux ρ 0 R g (fun y => h₁ y - h₂ y) = actFlux ρ 0 R g h₁ - actFlux ρ 0 R g h₂ := by
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hint : ∀ h' : EuclideanPoint (n + 1) → W,
      Continuous (fun u : unitSphere (n + 1) => h' (0 + R • 𝔢 u)) →
      Integrable (fun u : unitSphere (n + 1) => R ^ n • ρ (g (0 + R • 𝔢 u) * ι (𝔢 u))
        (h' (0 + R • 𝔢 u))) (sphereMeasure (n + 1)) := fun h' hc => by
    simp only [act_mul_ι_eq]
    have h1 : Continuous fun u : unitSphere (n + 1) => cliffordMulCoord (n + 1)
        (𝔈 (g (0 + R • 𝔢 u))) (cliffordVectorCoord (n + 1) (𝔢 u)) :=
      ((cliffordMulCoord (n + 1)).continuous.comp hg).clm_apply hv
    have h2 : Continuous fun u : unitSphere (n + 1) => actCoordCLM ρ (cliffordMulCoord (n + 1)
        (𝔈 (g (0 + R • 𝔢 u))) (cliffordVectorCoord (n + 1) (𝔢 u))) (h' (0 + R • 𝔢 u)) :=
      ((actCoordCLM ρ).continuous.comp h1).clm_apply hc
    exact integrable_sphereMeasure_of_continuous (h2.const_smul (R ^ n))
  unfold actFlux
  rw [← integral_sub (hint _ hh₁) (hint _ hh₂)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [map_sub, smul_sub]

end KernelSeries

/-! ## The kernels of the shell expansion -/

section ShellKernel

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- The kernel of the expansion through the sphere `|y| = R` at a point `x` inside (`ε = true`, the
inner kernel `κₖ(x, y)`) or outside it (`ε = false`, the outer kernel `λₖ(x, y)`). -/
def shellKernel (n : ℕ) (ε : Bool) (k : ℕ) (x y : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  if ε then taylorKernel n k x y else laurentOuterKernel n k x y

/-- The sign of the flux through the inner (`ε = false`) or the outer (`ε = true`) sphere in the
Cauchy formula on an annulus. -/
def shellSign (ε : Bool) : ℝ := if ε then 1 else -1

/-- The degree of homogeneity of the terms in a block `ℝ^{n+1}`: `k` inside, `−(n + k)` outside. -/
def shellDeg (n : ℕ) (ε : Bool) (k : ℕ) : ℤ := if ε then k else -((n : ℤ) + k)

theorem continuous_shellKernel_sphere (ε : Bool) (k : ℕ) {R : ℝ} (hR : 0 < R)
    (x : EuclideanPoint (n + 1)) :
    Continuous fun u : unitSphere (n + 1) => 𝔈 (shellKernel (n + 1) ε k x (0 + R • 𝔢 u)) := by
  have hp : Continuous fun u : unitSphere (n + 1) => (0 : EuclideanPoint (n + 1)) + R • 𝔢 u :=
    continuous_const.add (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  cases ε
  · exact (continuous_coord_laurentOuterKernel k x).comp hp
  · have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
        (EuclideanCliffordCoordinates (n + 1)) fun _ => x).continuous.comp
        (continuous_taylorKernelCMM_sphere k hR)
    refine h1.congr fun u => ?_
    simp [shellKernel, taylorKernel]

/-- **The kernels sum to the Cauchy kernel** on the sphere `|y| = R`, for `|x| < R` (`ε = true`) or
`|x| > R` (`ε = false`). -/
theorem hasSum_shellKernel (hn : 2 ≤ n + 1) (ε : Bool) {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanPoint (n + 1)}
    (hx : if ε then euclideanNorm x < R else R < euclideanNorm x) (u : unitSphere (n + 1)) :
    HasSum (fun k => 𝔈 (shellKernel (n + 1) ε k x (0 + R • 𝔢 u)))
      (𝔈 (fundamentalSolution (n + 1) (0 + R • 𝔢 u - x))) := by
  have hy := euclideanNorm_zero_add_sphere hR u
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx
    simpa [shellKernel] using hasSum_laurentOuterKernel hn (hy.trans_lt hx)
  · simp only [↓reduceIte] at hx
    simpa [shellKernel] using hasSum_taylorKernel hn (hx.trans_eq hy.symm)

/-- **The kernels, bounded uniformly** on the sphere `|y| = R` by `C qᵏ`, `q < 1`, for `|x| ≤ s < R`
(`ε = true`) or `|x| ≥ s > R` (`ε = false`). -/
theorem exists_norm_shellKernel_le (hn : 2 ≤ n + 1) (ε : Bool) {R s : ℝ} (hR : 0 < R)
    (hs : 0 ≤ s) (hsR : if ε then s < R else R < s) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (k : ℕ) (x : EuclideanPoint (n + 1)),
      (if ε then euclideanNorm x ≤ s else s ≤ euclideanNorm x) → ∀ u : unitSphere (n + 1),
        ‖𝔈 (shellKernel (n + 1) ε k x (0 + R • 𝔢 u))‖ ≤ C * q ^ k := by
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsR ⊢
    have hs0 : 0 < s := hR.trans hsR
    obtain ⟨hθ0, hθ1, hq0, hq1⟩ := taylorRatio_lt_one hR.le hsR
    obtain ⟨C, hC, hK⟩ := exists_norm_laurentOuterKernel_le (n := n + 1) hn hθ0 hθ1
    set θ := (1 + R / s) / 2
    refine ⟨C * s ^ (1 - ((n + 1 : ℕ) : ℝ)), R / (θ * s), by positivity, hq0, hq1,
      fun k x hx u => ?_⟩
    have hx0 : x ≠ 0 := by
      intro h; rw [h] at hx; simp [euclideanNorm, euclideanNormSq] at hx; linarith
    have hxpos : 0 < euclideanNorm x := hs0.trans_le hx
    have hy := euclideanNorm_zero_add_sphere hR.le u
    refine (hK k x _ hx0).trans ?_
    rw [hy]
    have h1 : (R / (θ * euclideanNorm x)) ^ k ≤ (R / (θ * s)) ^ k := by
      gcongr
    have h2 : euclideanNorm x ^ (1 - ((n + 1 : ℕ) : ℝ)) ≤ s ^ (1 - ((n + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs0 hx (by push_cast; linarith)
    calc C * (R / (θ * euclideanNorm x)) ^ k * euclideanNorm x ^ (1 - ((n + 1 : ℕ) : ℝ))
        ≤ C * (R / (θ * s)) ^ k * s ^ (1 - ((n + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  · simp only [↓reduceIte] at hsR ⊢
    obtain ⟨hθ0, hθ1, hq0, hq1⟩ := taylorRatio_lt_one hs hsR
    obtain ⟨C, hC, hK⟩ := exists_norm_taylorKernelCMM_le (n := n + 1) hn hθ0 hθ1
    set θ := (1 + s / R) / 2
    refine ⟨C * R ^ (1 - ((n + 1 : ℕ) : ℝ)), s / (θ * R), by positivity, hq0, hq1,
      fun k x hx u => ?_⟩
    have hy := euclideanNorm_zero_add_sphere hR.le u
    have h := hK k x _ (zero_add_sphere_ne_zero hR u)
    rw [hy] at h
    simp only [shellKernel, ↓reduceIte, taylorKernel, LinearEquiv.apply_symm_apply]
    refine h.trans ?_
    have h1 : (euclideanNorm x / (θ * R)) ^ k ≤ (s / (θ * R)) ^ k := by
      have := euclideanNorm_nonneg x
      gcongr
    calc C * (euclideanNorm x / (θ * R)) ^ k * R ^ (1 - ((n + 1 : ℕ) : ℝ))
        ≤ C * (s / (θ * R)) ^ k * R ^ (1 - ((n + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring

/-- **Homogeneity of the kernels in `x`**: `K(t x, y) = t^{d} K(x, y)`, `d = k` inside, `−(n + k)`
outside, `t > 0`, `x ≠ 0` outside. -/
theorem shellKernel_smul (hn : 2 ≤ n + 1) (ε : Bool) (k : ℕ) {t : ℝ} (ht : 0 < t)
    {x : EuclideanPoint (n + 1)} (hx : ε = false → x ≠ 0) (y : EuclideanPoint (n + 1)) :
    shellKernel (n + 1) ε k (t • x) y = t ^ shellDeg n ε k • shellKernel (n + 1) ε k x y := by
  cases ε
  · simp only [shellKernel, shellDeg, Bool.false_eq_true, ↓reduceIte]
    rw [laurentOuterKernel_smul hn k ht (hx rfl)]
    congr 1
    rw [← Real.rpow_intCast]
    congr 1
    push_cast; ring
  · simp only [shellKernel, shellDeg, ↓reduceIte, zpow_natCast]
    exact taylorKernel_smul k t x y

end ShellKernel

/-! ## Two blocks -/

section TwoBlocks

variable {a b : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "𝔢₁" => euclideanSpaceEquiv (a + 1)
local notation "𝔢₂" => euclideanSpaceEquiv (b + 1)
local notation "𝔈₁" => euclideanCliffordCoordinateEquiv (a + 1)
local notation "𝔈₂" => euclideanCliffordCoordinateEquiv (b + 1)

/-- The iterated flux `∫_{|y₁|=R₁} g₁(y₁) dσ_{y₁} ∫_{|y₂|=R₂} g₂(y₂) dσ_{y₂} f(y₁, y₂)`. -/
def actFluxPair (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (R₁ R₂ : ℝ)
    (g₁ : EuclideanPoint (a + 1) → EuclideanCliffordAlgebra (a + 1))
    (g₂ : EuclideanPoint (b + 1) → EuclideanCliffordAlgebra (b + 1))
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) : W :=
  actFlux ρ₁ 0 R₁ g₁ fun y₁ => actFlux ρ₂ 0 R₂ g₂ fun y₂ => f (y₁, y₂)

/-- The inner flux `y₁ ↦ ∫_{|y₂|=R₂} g(y₂) dσ_{y₂} f(y₁, y₂)` is continuous on the sphere `|y₁| = R₁`
for `g` continuous on the sphere `|y₂| = R₂` and `f` continuous on the product of the spheres. -/
theorem continuous_inner_actFlux (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {R₁ R₂ : ℝ} {g : EuclideanPoint (b + 1) → EuclideanCliffordAlgebra (b + 1)}
    (hg : Continuous fun u : unitSphere (b + 1) => 𝔈₂ (g (0 + R₂ • 𝔢₂ u)))
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hF : Continuous fun q : unitSphere (a + 1) × unitSphere (b + 1) =>
      f (0 + R₁ • 𝔢₁ q.1, 0 + R₂ • 𝔢₂ q.2)) :
    Continuous fun u : unitSphere (a + 1) =>
      actFlux ρ₂ 0 R₂ g fun y₂ => f (0 + R₁ • 𝔢₁ u, y₂) := by
  have hv : Continuous fun u : unitSphere (b + 1) => cliffordVectorCoord (b + 1) (𝔢₂ u) :=
    (cliffordVectorCoord (b + 1)).continuous.comp ((𝔢₂).continuous.comp continuous_subtype_val)
  have h1 : Continuous fun u : unitSphere (b + 1) => cliffordMulCoord (b + 1)
      (𝔈₂ (g (0 + R₂ • 𝔢₂ u))) (cliffordVectorCoord (b + 1) (𝔢₂ u)) :=
    ((cliffordMulCoord (b + 1)).continuous.comp hg).clm_apply hv
  have h2 : Continuous fun u : unitSphere (b + 1) => actCoordCLM ρ₂ (cliffordMulCoord (b + 1)
      (𝔈₂ (g (0 + R₂ • 𝔢₂ u))) (cliffordVectorCoord (b + 1) (𝔢₂ u))) :=
    (actCoordCLM ρ₂).continuous.comp h1
  have hK : Continuous fun u : unitSphere (b + 1) => R₂ ^ b • actCoordCLM ρ₂
      (cliffordMulCoord (b + 1) (𝔈₂ (g (0 + R₂ • 𝔢₂ u))) (cliffordVectorCoord (b + 1) (𝔢₂ u))) :=
    (h2.const_smul (R₂ ^ b)).congr fun u => rfl
  have hG : Continuous (Function.uncurry fun (u₁ : unitSphere (a + 1)) (u₂ : unitSphere (b + 1)) =>
      (R₂ ^ b • actCoordCLM ρ₂ (cliffordMulCoord (b + 1) (𝔈₂ (g (0 + R₂ • 𝔢₂ u₂)))
        (cliffordVectorCoord (b + 1) (𝔢₂ u₂))))
      (f (0 + R₁ • 𝔢₁ u₁, 0 + R₂ • 𝔢₂ u₂))) :=
    (hK.comp continuous_snd).clm_apply hF
  have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure (b + 1)) hG
    isCompact_univ
  simp only [Measure.restrict_univ] at h
  refine h.congr fun u => ?_
  unfold actFlux
  refine integral_congr_ae (Eventually.of_forall fun u₂ => ?_)
  simp only [smul_apply, act_mul_ι_eq]

/-- **The iterated flux, bounded**: `|∫∫ g₁ dσ g₂ dσ f| ≤ (R₁ᵃ K₁ G₁ σ₁) (R₂ᵇ K₂ G₂ S σ₂)`. -/
theorem norm_actFlux_actFlux_le (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 ≤ R₂) {g₁ : EuclideanPoint (a + 1) → EuclideanCliffordAlgebra (a + 1)}
    {g₂ : EuclideanPoint (b + 1) → EuclideanCliffordAlgebra (b + 1)}
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W} {G₁ G₂ S : ℝ}
    (hg₁ : ∀ u : unitSphere (a + 1), ‖𝔈₁ (g₁ (0 + R₁ • 𝔢₁ u))‖ ≤ G₁)
    (hg₂ : ∀ u : unitSphere (b + 1), ‖𝔈₂ (g₂ (0 + R₂ • 𝔢₂ u))‖ ≤ G₂)
    (hf : ∀ (u₁ : unitSphere (a + 1)) (u₂ : unitSphere (b + 1)),
      ‖f (0 + R₁ • 𝔢₁ u₁, 0 + R₂ • 𝔢₂ u₂)‖ ≤ S) :
    ‖actFlux ρ₁ 0 R₁ g₁ fun y₁ => actFlux ρ₂ 0 R₂ g₂ fun y₂ => f (y₁, y₂)‖ ≤
      (R₁ ^ a * actFluxConst ρ₁ * G₁ * (sphereMeasure (a + 1)).real univ) *
        (R₂ ^ b * actFluxConst ρ₂ * G₂ * S * (sphereMeasure (b + 1)).real univ) := by
  refine (norm_actFlux_le ρ₁ hR₁ hg₁ fun u₁ => norm_actFlux_le ρ₂ hR₂ hg₂ (hf u₁)).trans_eq ?_
  ring

/-- **The iterated Cauchy flux as a double series of fluxes of kernel families**: if `K₁`, `K₂` are
kernel families on the spheres `|y₁| = R₁`, `|y₂| = R₂` as in `hasSum_actFlux_of_kernel`, then
`∫∫ E₁(y₁ − x₁) dσ E₂(y₂ − x₂) dσ f = ∑_{(k,l)} ∫∫ K₁ₖ dσ K₂ₗ dσ f` for `f` continuous on the product of
the spheres, `|x₁| ≠ R₁`: the inner series under the outer integral by dominated convergence, and the
double series from its iterated sums (`hasSum_prod_of_hasSum_of_norm_le`). -/
theorem hasSum_actFlux_actFlux_of_kernel (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {x₁ : EuclideanPoint (a + 1)} {x₂ : EuclideanPoint (b + 1)}
    (hx₁ : euclideanNorm x₁ ≠ R₁)
    {K₁ : ℕ → EuclideanPoint (a + 1) → EuclideanCliffordAlgebra (a + 1)}
    {K₂ : ℕ → EuclideanPoint (b + 1) → EuclideanCliffordAlgebra (b + 1)} {C₁ q₁ C₂ q₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ < 1)
    (hK₁c : ∀ k, Continuous fun u : unitSphere (a + 1) => 𝔈₁ (K₁ k (0 + R₁ • 𝔢₁ u)))
    (hK₁b : ∀ k (u : unitSphere (a + 1)), ‖𝔈₁ (K₁ k (0 + R₁ • 𝔢₁ u))‖ ≤ C₁ * q₁ ^ k)
    (hK₁s : ∀ u : unitSphere (a + 1), HasSum (fun k => 𝔈₁ (K₁ k (0 + R₁ • 𝔢₁ u)))
      (𝔈₁ (fundamentalSolution (a + 1) (0 + R₁ • 𝔢₁ u - x₁))))
    (hK₂c : ∀ l, Continuous fun u : unitSphere (b + 1) => 𝔈₂ (K₂ l (0 + R₂ • 𝔢₂ u)))
    (hK₂b : ∀ l (u : unitSphere (b + 1)), ‖𝔈₂ (K₂ l (0 + R₂ • 𝔢₂ u))‖ ≤ C₂ * q₂ ^ l)
    (hK₂s : ∀ u : unitSphere (b + 1), HasSum (fun l => 𝔈₂ (K₂ l (0 + R₂ • 𝔢₂ u)))
      (𝔈₂ (fundamentalSolution (b + 1) (0 + R₂ • 𝔢₂ u - x₂))))
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hF : Continuous fun q : unitSphere (a + 1) × unitSphere (b + 1) =>
      f (0 + R₁ • 𝔢₁ q.1, 0 + R₂ • 𝔢₂ q.2)) :
    HasSum (fun p : ℕ × ℕ =>
        actFlux ρ₁ 0 R₁ (K₁ p.1) fun y₁ => actFlux ρ₂ 0 R₂ (K₂ p.2) fun y₂ => f (y₁, y₂))
      (actFlux ρ₁ 0 R₁ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) fun y₁ =>
        actFlux ρ₂ 0 R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) fun y₂ => f (y₁, y₂)) := by
  obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  set S' := max S 0
  have hS' : ∀ (u₁ : unitSphere (a + 1)) (u₂ : unitSphere (b + 1)),
      ‖f (0 + R₁ • 𝔢₁ u₁, 0 + R₂ • 𝔢₂ u₂)‖ ≤ S' := fun u₁ u₂ =>
    (hS (u₁, u₂) trivial).trans (le_max_left _ _)
  set c₂ := R₂ ^ b * actFluxConst ρ₂ * C₂ * S' * (sphereMeasure (b + 1)).real univ
  have hc₂ : 0 ≤ c₂ := by
    have := actFluxConst_nonneg ρ₂
    have : 0 ≤ S' := le_max_right _ _
    have := hR₂.le
    positivity
  set g : ℕ → EuclideanPoint (a + 1) → W := fun l y₁ =>
    actFlux ρ₂ 0 R₂ (K₂ l) fun y₂ => f (y₁, y₂) with hgdef
  set G : EuclideanPoint (a + 1) → W := fun y₁ =>
    actFlux ρ₂ 0 R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) fun y₂ => f (y₁, y₂)
    with hGdef
  have hg : ∀ l (u : unitSphere (a + 1)), ‖g l (0 + R₁ • 𝔢₁ u)‖ ≤ c₂ * q₂ ^ l := fun l u =>
    (norm_actFlux_le ρ₂ hR₂.le (hK₂b l) (hS' u)).trans_eq (by simp only [c₂]; ring)
  have hgc : ∀ l, Continuous fun u : unitSphere (a + 1) => g l (0 + R₁ • 𝔢₁ u) := fun l =>
    continuous_inner_actFlux ρ₂ (hK₂c l) hF
  -- the outer Cauchy kernel
  have hx₁ne : euclideanNorm (x₁ - 0) ≠ R₁ := by rw [sub_zero]; exact hx₁
  have hK := continuous_cauchyFlux_kernel ρ₁ hR₁.le hx₁ne
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hKw : ∀ (u : unitSphere (a + 1)) (w : W),
      R₁ ^ a • ρ₁ (fundamentalSolution (a + 1) (0 + R₁ • 𝔢₁ u - x₁) *
        CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (𝔢₁ u)) w =
      (R₁ ^ a • actCoordCLM ρ₁ (𝔈₁ (fundamentalSolution (a + 1) (0 + R₁ • 𝔢₁ u - x₁) *
        CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (𝔢₁ u)))) w :=
    fun u w => by rw [smul_apply, actCoordCLM_apply]
  have hstep1 : HasSum (fun l => actFlux ρ₁ 0 R₁
      (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) (g l))
      (actFlux ρ₁ 0 R₁ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) G) := by
    unfold actFlux
    simp only [hKw]
    refine hasSum_integral_of_dominated_convergence (fun l _ => max B 0 * (c₂ * q₂ ^ l))
      (fun l => (hK.clm_apply (hgc l)).aestronglyMeasurable)
      (fun l => Eventually.of_forall fun u => ?_)
      (Eventually.of_forall fun _ =>
        ((summable_geometric_of_lt_one hq₂0 hq₂1).mul_left c₂).mul_left _)
      (integrable_const _) (Eventually.of_forall fun u => ?_)
    · refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      exact mul_le_mul ((hB u trivial).trans (le_max_left _ _)) (hg l u) (norm_nonneg _)
        (le_max_right _ _)
    · have hcont : Continuous fun u₂ : unitSphere (b + 1) =>
          f (0 + R₁ • 𝔢₁ u, 0 + R₂ • 𝔢₂ u₂) :=
        hF.comp (continuous_const.prodMk continuous_id)
      exact (hasSum_actFlux_of_kernel ρ₂ hR₂.le hq₂0 hq₂1 hK₂c hK₂b hK₂s hcont).mapL _
  have hstep2 : ∀ l, HasSum (fun k => actFlux ρ₁ 0 R₁ (K₁ k) (g l))
      (actFlux ρ₁ 0 R₁ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) (g l)) := fun l =>
    hasSum_actFlux_of_kernel ρ₁ hR₁.le hq₁0 hq₁1 hK₁c hK₁b hK₁s (hgc l)
  refine hasSum_prod_of_hasSum_of_norm_le
    (T := fun k l => actFlux ρ₁ 0 R₁ (K₁ k) (g l))
    (u := fun k => R₁ ^ a * actFluxConst ρ₁ * C₁ * (sphereMeasure (a + 1)).real univ * q₁ ^ k)
    (v := fun l => c₂ * q₂ ^ l)
    ((summable_geometric_of_lt_one hq₁0 hq₁1).mul_left _)
    ((summable_geometric_of_lt_one hq₂0 hq₂1).mul_left _)
    (fun k => by have := actFluxConst_nonneg ρ₁; have := hR₁.le; positivity)
    (fun l => by positivity) (fun k l => ?_) hstep2 hstep1
  exact (norm_actFlux_le ρ₁ hR₁.le (hK₁b k) (hg l)).trans_eq (by ring)

/-- **Cauchy's integral formula on a product of annuli**: for `f` separately monogenic near the
closed product `{r₁ ≤ |y₁| ≤ R₁} × {r₂ ≤ |y₂| ≤ R₂}` and continuous there, and `x` in the open product,
`f(x) = I(R₁, R₂) − I(R₁, r₂) − I(r₁, R₂) + I(r₁, r₂)`,
`I(ρ₁, ρ₂) = ∫_{|y₁|=ρ₁} E₁(y₁ − x₁) dσ ∫_{|y₂|=ρ₂} E₂(y₂ − x₂) dσ f(y₁, y₂)`: the formula on an annulus
(`actFlux_sub_actFlux_fundamentalSolution_sub`) in `x₁`, and in `x₂` at every point of the spheres. -/
theorem eq_actFlux_actFlux_annulus (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {r₁ R₁ r₂ R₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) {x₁ : EuclideanPoint (a + 1)} {x₂ : EuclideanPoint (b + 1)}
    (hx₁ : x₁ ∈ euclideanAnnulus 0 r₁ R₁) (hx₂ : x₂ ∈ euclideanAnnulus 0 r₂ R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedAnnulus 0 r₁ R₁ ×ˢ euclideanClosedAnnulus 0 r₂ R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω)
    (hc : ContinuousOn f (euclideanClosedAnnulus 0 r₁ R₁ ×ˢ euclideanClosedAnnulus 0 r₂ R₂)) :
    f (x₁, x₂) = actFluxPair ρ₁ ρ₂ R₁ R₂ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁))
        (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) f -
      actFluxPair ρ₁ ρ₂ R₁ r₂ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁))
        (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) f -
      actFluxPair ρ₁ ρ₂ r₁ R₂ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁))
        (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) f +
      actFluxPair ρ₁ ρ₂ r₁ r₂ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁))
        (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) f := by
  have h12₁ : r₁ < R₁ := hx₁.1.trans hx₁.2
  have h12₂ : r₂ < R₂ := hx₂.1.trans hx₂.2
  have hx₁' : r₁ < euclideanNorm x₁ ∧ euclideanNorm x₁ < R₁ := by
    simpa [euclideanAnnulus] using hx₁
  have hx₂' : r₂ < euclideanNorm x₂ ∧ euclideanNorm x₂ < R₂ := by
    simpa [euclideanAnnulus] using hx₂
  obtain ⟨U₁, U₂, hU₁, hU₂, hs₁, hs₂, hUΩ⟩ := generalized_tube_lemma
    (isCompact_euclideanClosedAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁)
    (isCompact_euclideanClosedAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂) hΩ hsub
  obtain ⟨hC₁, hC₂, hD₁, hD₂⟩ := hf
  have hx₂U : x₂ ∈ U₂ := hs₂ (euclideanAnnulus_subset _ _ _ hx₂)
  -- the sphere points lie in the closed annuli
  have hsph₁ : ∀ ρ, ρ = r₁ ∨ ρ = R₁ → ∀ u : unitSphere (a + 1),
      0 + ρ • 𝔢₁ u ∈ euclideanClosedAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ := fun ρ hρ u => by
    have hρ0 : 0 ≤ ρ := by rcases hρ with rfl | rfl <;> linarith
    show r₁ ≤ euclideanNorm (0 + ρ • 𝔢₁ u - 0) ∧ euclideanNorm (0 + ρ • 𝔢₁ u - 0) ≤ R₁
    rw [sub_zero, euclideanNorm_zero_add_sphere hρ0]
    rcases hρ with rfl | rfl
    · exact ⟨le_rfl, h12₁.le⟩
    · exact ⟨h12₁.le, le_rfl⟩
  have hsph₂ : ∀ ρ, ρ = r₂ ∨ ρ = R₂ → ∀ u : unitSphere (b + 1),
      0 + ρ • 𝔢₂ u ∈ euclideanClosedAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂ := fun ρ hρ u => by
    have hρ0 : 0 ≤ ρ := by rcases hρ with rfl | rfl <;> linarith
    show r₂ ≤ euclideanNorm (0 + ρ • 𝔢₂ u - 0) ∧ euclideanNorm (0 + ρ • 𝔢₂ u - 0) ≤ R₂
    rw [sub_zero, euclideanNorm_zero_add_sphere hρ0]
    rcases hρ with rfl | rfl
    · exact ⟨le_rfl, h12₂.le⟩
    · exact ⟨h12₂.le, le_rfl⟩
  -- the formula in `x₂` at the points of `U₁`
  have hin : ∀ y₁ ∈ U₁, f (y₁, x₂) =
      actFlux ρ₂ 0 R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) (fun y₂ => f (y₁, y₂)) -
        actFlux ρ₂ 0 r₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) (fun y₂ => f (y₁, y₂)) :=
    fun y₁ hy₁ => (actFlux_sub_actFlux_fundamentalSolution_sub ρ₂ h₂ hx₂ hU₂ hs₂
      ((hC₂ y₁).mono fun y₂ hy₂ => hUΩ ⟨hy₁, hy₂⟩)
      fun y₂ hy₂ => hD₂ (y₁, y₂) (hUΩ ⟨hy₁, hy₂⟩)).symm
  have hout := actFlux_sub_actFlux_fundamentalSolution_sub ρ₁ h₁ hx₁ hU₁ hs₁
    ((hC₁ x₂).mono fun y₁ hy₁ => hUΩ ⟨hy₁, hx₂U⟩) fun y₁ hy₁ => hD₁ (y₁, x₂) (hUΩ ⟨hy₁, hx₂U⟩)
  -- continuity on the spheres
  have hF : ∀ ρ₁' ρ₂', (ρ₁' = r₁ ∨ ρ₁' = R₁) → (ρ₂' = r₂ ∨ ρ₂' = R₂) →
      Continuous fun q : unitSphere (a + 1) × unitSphere (b + 1) =>
        f (0 + ρ₁' • 𝔢₁ q.1, 0 + ρ₂' • 𝔢₂ q.2) := fun ρ₁' ρ₂' h1 h2 => by
    have hp₁ : Continuous fun u : unitSphere (a + 1) => (0 : EuclideanPoint (a + 1)) + ρ₁' • 𝔢₁ u :=
      continuous_const.add (((𝔢₁).continuous.comp continuous_subtype_val).const_smul ρ₁')
    have hp₂ : Continuous fun u : unitSphere (b + 1) => (0 : EuclideanPoint (b + 1)) + ρ₂' • 𝔢₂ u :=
      continuous_const.add (((𝔢₂).continuous.comp continuous_subtype_val).const_smul ρ₂')
    exact hc.comp_continuous ((hp₁.comp continuous_fst).prodMk (hp₂.comp continuous_snd))
      fun q => ⟨hsph₁ ρ₁' h1 q.1, hsph₂ ρ₂' h2 q.2⟩
  have hE₂ : ∀ ρ₂', (ρ₂' = r₂ ∨ ρ₂' = R₂) → Continuous fun u : unitSphere (b + 1) =>
      𝔈₂ (fundamentalSolution (b + 1) (0 + ρ₂' • 𝔢₂ u - x₂)) := fun ρ₂' h2 => by
    have hρ0 : 0 ≤ ρ₂' := by rcases h2 with rfl | rfl <;> linarith
    have hne : euclideanNorm (x₂ - 0) ≠ ρ₂' := by
      rw [sub_zero]; rcases h2 with rfl | rfl
      · exact hx₂'.1.ne'
      · exact hx₂'.2.ne
    have hp : Continuous fun u : unitSphere (b + 1) => (0 : EuclideanPoint (b + 1)) + ρ₂' • 𝔢₂ u :=
      continuous_const.add (((𝔢₂).continuous.comp continuous_subtype_val).const_smul ρ₂')
    have hG := (continuousOn_fundamentalSolution_sub x₂).comp_continuous hp
      fun u => sub_ne_zero.1 (sphere_point_sub_ne_zero hρ0 hne u)
    refine hG.congr fun u => ?_
    simp [cliffordCoordinates_apply]
  have hE₁ : ∀ ρ₁', (ρ₁' = r₁ ∨ ρ₁' = R₁) → Continuous fun u : unitSphere (a + 1) =>
      𝔈₁ (fundamentalSolution (a + 1) (0 + ρ₁' • 𝔢₁ u - x₁)) := fun ρ₁' h1 => by
    have hρ0 : 0 ≤ ρ₁' := by rcases h1 with rfl | rfl <;> linarith
    have hne : euclideanNorm (x₁ - 0) ≠ ρ₁' := by
      rw [sub_zero]; rcases h1 with rfl | rfl
      · exact hx₁'.1.ne'
      · exact hx₁'.2.ne
    have hp : Continuous fun u : unitSphere (a + 1) => (0 : EuclideanPoint (a + 1)) + ρ₁' • 𝔢₁ u :=
      continuous_const.add (((𝔢₁).continuous.comp continuous_subtype_val).const_smul ρ₁')
    have hG := (continuousOn_fundamentalSolution_sub x₁).comp_continuous hp
      fun u => sub_ne_zero.1 (sphere_point_sub_ne_zero hρ0 hne u)
    refine hG.congr fun u => ?_
    simp [cliffordCoordinates_apply]
  have hside : ∀ ρ₁', (ρ₁' = r₁ ∨ ρ₁' = R₁) →
      actFlux ρ₁ 0 ρ₁' (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) (fun y₁ => f (y₁, x₂)) =
        actFluxPair ρ₁ ρ₂ ρ₁' R₂ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁))
            (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) f -
          actFluxPair ρ₁ ρ₂ ρ₁' r₂ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁))
            (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) f := fun ρ₁' h1 => by
    rw [actFlux_congr_sphere ρ₁ (h₁ := fun y₁ => f (y₁, x₂)) (h₂ := fun y₁ =>
      actFlux ρ₂ 0 R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) (fun y₂ => f (y₁, y₂)) -
        actFlux ρ₂ 0 r₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) (fun y₂ => f (y₁, y₂)))
      fun u => hin _ (hs₁ (hsph₁ ρ₁' h1 u))]
    have c₁ : Continuous fun u : unitSphere (a + 1) =>
        actFlux ρ₂ 0 R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
          (fun y₂ => f (0 + ρ₁' • 𝔢₁ u, y₂)) :=
      continuous_inner_actFlux ρ₂ (g := fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
        (hE₂ R₂ (Or.inr rfl)) (hF ρ₁' R₂ h1 (Or.inr rfl))
    have c₂ : Continuous fun u : unitSphere (a + 1) =>
        actFlux ρ₂ 0 r₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
          (fun y₂ => f (0 + ρ₁' • 𝔢₁ u, y₂)) :=
      continuous_inner_actFlux ρ₂ (g := fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
        (hE₂ r₂ (Or.inl rfl)) (hF ρ₁' r₂ h1 (Or.inl rfl))
    exact actFlux_sub_fun ρ₁ ρ₁' (g := fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁))
      (h₁ := fun y₁ => actFlux ρ₂ 0 R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
        (fun y₂ => f (y₁, y₂)))
      (h₂ := fun y₁ => actFlux ρ₂ 0 r₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
        (fun y₂ => f (y₁, y₂))) (hE₁ ρ₁' h1) c₁ c₂
  rw [← hout, hside R₁ (Or.inr rfl), hside r₁ (Or.inl rfl)]
  abel

end TwoBlocks

/-! ## Uniqueness of the coefficients -/

section Unique

theorem zpow_shellDeg_true (m k : ℕ) (t : ℝ) : t ^ shellDeg m true k = t ^ k := by
  simp [shellDeg]

theorem zpow_shellDeg_false (m k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    t ^ shellDeg m false k = (t ^ m)⁻¹ * t⁻¹ ^ k := by
  simp only [shellDeg, Bool.false_eq_true, ↓reduceIte]
  rw [zpow_neg, zpow_add₀ ht, zpow_natCast, zpow_natCast, mul_inv, inv_pow]

/-- **Laurent coefficients from an interval**, in the form `∑_ε ∑ₖ t^{d(ε, k)} c(ε, k) = 0`,
`d(true, k) = k`, `d(false, k) = −(m + k)` (`laurent_coeff_eq_zero_of_Ioo`). -/
theorem eq_zero_of_sum_tsum_zpow_shellDeg {m : ℕ} (hm : 0 < m) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {c : Bool → ℕ → ℝ}
    (hs : ∀ t ∈ Ioo a b, ∀ ε, Summable fun k => |t ^ shellDeg m ε k * c ε k|)
    (h : ∀ t ∈ Ioo a b, ∑ ε, ∑' k, t ^ shellDeg m ε k * c ε k = 0) : ∀ ε k, c ε k = 0 := by
  have hpos : ∀ t ∈ Ioo a b, 0 < t := fun t ht => ha.trans ht.1
  have hk := laurent_coeff_eq_zero_of_Ioo (p := c true) (q := c false) hm ha hab
    (fun t ht => by
      refine (hs t ht true).congr fun k => ?_
      rw [zpow_shellDeg_true, abs_mul, abs_of_pos (pow_pos (hpos t ht) _), mul_comm])
    (fun t ht => by
      have h1 := (hs t ht false).mul_left (t ^ m)
      refine h1.congr fun k => ?_
      have ht0 := hpos t ht
      rw [zpow_shellDeg_false m k ht0.ne', abs_mul, abs_of_pos (by positivity), ← mul_assoc,
        ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm])
    (fun t ht => by
      have h1 := h t ht
      have ht0 := hpos t ht
      rw [Fintype.sum_bool] at h1
      simp only [zpow_shellDeg_true, zpow_shellDeg_false m _ ht0.ne', mul_assoc] at h1
      rw [tsum_mul_left] at h1
      simpa only [mul_comm] using h1)
  intro ε k
  cases ε
  · exact (hk k).2
  · exact (hk k).1

/-- **Uniqueness of double Laurent coefficients**: if
`∑_{ε₁, ε₂} ∑_{(k,l)} t₁^{d₁(ε₁, k)} t₂^{d₂(ε₂, l)} c(ε₁, ε₂, k, l) = 0` for `(t₁, t₂)` in a box
`(a₁, b₁) × (a₂, b₂)`, `0 < aⱼ`, the terms dominated there by a summable `M`, then every
`c(ε₁, ε₂, k, l)` vanishes; `dⱼ(true, k) = k`, `dⱼ(false, k) = −(mⱼ + k)`, `mⱼ ≥ 1`. The double series
is summed in `l`, then in `k`, and the coefficients of the two one-variable Laurent series vanish
(`eq_zero_of_sum_tsum_zpow_shellDeg`), after a functional. -/
theorem eq_zero_of_shell_expansion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂)
    {c : Bool → Bool → ℕ → ℕ → V} {M : ℕ × ℕ → ℝ} (hM : Summable M)
    (hb : ∀ t₁ ∈ Ioo a₁ b₁, ∀ t₂ ∈ Ioo a₂ b₂, ∀ ε₁ ε₂ (p : ℕ × ℕ),
      ‖(t₁ ^ shellDeg m₁ ε₁ p.1 * t₂ ^ shellDeg m₂ ε₂ p.2) • c ε₁ ε₂ p.1 p.2‖ ≤ M p)
    (h0 : ∀ t₁ ∈ Ioo a₁ b₁, ∀ t₂ ∈ Ioo a₂ b₂, ∑ ε₁, ∑ ε₂, ∑' p : ℕ × ℕ,
      (t₁ ^ shellDeg m₁ ε₁ p.1 * t₂ ^ shellDeg m₂ ε₂ p.2) • c ε₁ ε₂ p.1 p.2 = 0) :
    ∀ ε₁ ε₂ k l, c ε₁ ε₂ k l = 0 := by
  intro ε₁ ε₂ k l
  set B := Module.finBasis ℝ V
  refine B.forall_coord_eq_zero_iff.1 fun i => ?_
  set φ : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.coord i)
  suffices hφ : ∀ ε₁ ε₂ k l, φ (c ε₁ ε₂ k l) = 0 from hφ ε₁ ε₂ k l
  set d : Bool → Bool → ℕ → ℕ → ℝ := fun ε₁ ε₂ k l => φ (c ε₁ ε₂ k l)
  have hM0 : ∀ p, 0 ≤ M p := fun p => (norm_nonneg _).trans
    (hb ((a₁ + b₁) / 2) ⟨by linarith, by linarith⟩ ((a₂ + b₂) / 2) ⟨by linarith, by linarith⟩
      true true p)
  -- the scalar terms and their bound
  have hF : ∀ t₁ ∈ Ioo a₁ b₁, ∀ t₂ ∈ Ioo a₂ b₂, ∀ ε₁ ε₂ (p : ℕ × ℕ),
      |t₁ ^ shellDeg m₁ ε₁ p.1 * (t₂ ^ shellDeg m₂ ε₂ p.2 * d ε₁ ε₂ p.1 p.2)| ≤ ‖φ‖ * M p := by
    intro t₁ ht₁ t₂ ht₂ ε₁ ε₂ p
    have h1 := φ.le_opNorm ((t₁ ^ shellDeg m₁ ε₁ p.1 * t₂ ^ shellDeg m₂ ε₂ p.2) • c ε₁ ε₂ p.1 p.2)
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs] at h1
    rw [← mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (hb t₁ ht₁ t₂ ht₂ ε₁ ε₂ p) (norm_nonneg _))
  have hFs : ∀ t₁ ∈ Ioo a₁ b₁, ∀ t₂ ∈ Ioo a₂ b₂, ∀ ε₁ ε₂, Summable fun p : ℕ × ℕ =>
      t₁ ^ shellDeg m₁ ε₁ p.1 * (t₂ ^ shellDeg m₂ ε₂ p.2 * d ε₁ ε₂ p.1 p.2) :=
    fun t₁ ht₁ t₂ ht₂ ε₁ ε₂ => Summable.of_norm_bounded (hM.mul_left ‖φ‖) fun p => by
      rw [Real.norm_eq_abs]; exact hF t₁ ht₁ t₂ ht₂ ε₁ ε₂ p
  -- the equation, scalar
  have hE : ∀ t₁ ∈ Ioo a₁ b₁, ∀ t₂ ∈ Ioo a₂ b₂, ∑ ε₁, ∑ ε₂, ∑' p : ℕ × ℕ,
      t₁ ^ shellDeg m₁ ε₁ p.1 * (t₂ ^ shellDeg m₂ ε₂ p.2 * d ε₁ ε₂ p.1 p.2) = 0 := by
    intro t₁ ht₁ t₂ ht₂
    have h := congrArg φ (h0 t₁ ht₁ t₂ ht₂)
    have hVs : ∀ ε₁ ε₂, Summable fun p : ℕ × ℕ =>
        (t₁ ^ shellDeg m₁ ε₁ p.1 * t₂ ^ shellDeg m₂ ε₂ p.2) • c ε₁ ε₂ p.1 p.2 := fun ε₁ ε₂ =>
      Summable.of_norm_bounded hM fun p => hb t₁ ht₁ t₂ ht₂ ε₁ ε₂ p
    simp only [map_sum, φ.map_tsum (hVs _ _), map_smul, smul_eq_mul, map_zero, mul_assoc] at h
    exact h
  -- step 1: the sums in `l`
  have hα : ∀ t₂ ∈ Ioo a₂ b₂, ∀ ε₁ k,
      ∑ ε₂, ∑' l, t₂ ^ shellDeg m₂ ε₂ l * d ε₁ ε₂ k l = 0 := by
    intro t₂ ht₂
    refine eq_zero_of_sum_tsum_zpow_shellDeg hm₁ ha₁ hab₁ (fun t₁ ht₁ ε₁ => ?_) (fun t₁ ht₁ => ?_)
    · -- summability in `k`
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
        ((((hM.prod).mul_left ‖φ‖)).mul_left 2)
      rw [Finset.mul_sum, Fintype.sum_bool]
      have hk : ∀ ε₂, |t₁ ^ shellDeg m₁ ε₁ k * ∑' l, t₂ ^ shellDeg m₂ ε₂ l * d ε₁ ε₂ k l| ≤
          ‖φ‖ * ∑' l, M (k, l) := fun ε₂ => by
        have hsum : Summable fun l =>
            ‖t₁ ^ shellDeg m₁ ε₁ k * (t₂ ^ shellDeg m₂ ε₂ l * d ε₁ ε₂ k l)‖ :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
            rw [Real.norm_eq_abs]; exact hF t₁ ht₁ t₂ ht₂ ε₁ ε₂ (k, l))
            ((hM.prod_factor k).mul_left ‖φ‖)
        rw [← tsum_mul_left, ← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hsum).trans ?_
        rw [← tsum_mul_left]
        exact Summable.tsum_le_tsum (fun l => by
          rw [Real.norm_eq_abs]; exact hF t₁ ht₁ t₂ ht₂ ε₁ ε₂ (k, l)) hsum
          ((hM.prod_factor k).mul_left ‖φ‖)
      exact (abs_add_le _ _).trans (by linarith [hk true, hk false])
    · -- the equation in `t₁`
      have h := hE t₁ ht₁ t₂ ht₂
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun ε₁ _ => ?_
      have hfib : ∀ ε₂, ∑' p : ℕ × ℕ, t₁ ^ shellDeg m₁ ε₁ p.1 *
          (t₂ ^ shellDeg m₂ ε₂ p.2 * d ε₁ ε₂ p.1 p.2) =
          ∑' k, t₁ ^ shellDeg m₁ ε₁ k * ∑' l, t₂ ^ shellDeg m₂ ε₂ l * d ε₁ ε₂ k l := fun ε₂ => by
        rw [(hFs t₁ ht₁ t₂ ht₂ ε₁ ε₂).tsum_prod' fun k => (hFs t₁ ht₁ t₂ ht₂ ε₁ ε₂).prod_factor k]
        exact tsum_congr fun k => by dsimp only; exact tsum_mul_left
      simp only [hfib, Finset.mul_sum]
      rw [← Summable.tsum_finsetSum]
      intro ε₂ _
      refine ((hFs t₁ ht₁ t₂ ht₂ ε₁ ε₂).prod).congr fun k => ?_
      dsimp only
      exact tsum_mul_left
  -- step 2: the coefficients
  intro ε₁ ε₂ k l
  set t₁ := (a₁ + b₁) / 2
  have ht₁ : t₁ ∈ Ioo a₁ b₁ := ⟨by simp only [t₁]; linarith, by simp only [t₁]; linarith⟩
  have ht₁0 : 0 < t₁ := ha₁.trans ht₁.1
  have hz := eq_zero_of_sum_tsum_zpow_shellDeg (c := fun ε₂ l => d ε₁ ε₂ k l) hm₂ ha₂ hab₂
    (fun t₂ ht₂ ε₂ => by
      have hne : t₁ ^ shellDeg m₁ ε₁ k ≠ 0 := zpow_ne_zero _ ht₁0.ne'
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun l => ?_)
        ((hM.prod_factor k).mul_left (|t₁ ^ shellDeg m₁ ε₁ k|⁻¹ * ‖φ‖))
      have h := hF t₁ ht₁ t₂ ht₂ ε₁ ε₂ (k, l)
      rw [abs_mul] at h
      have hpos := abs_pos.2 hne
      calc |t₂ ^ shellDeg m₂ ε₂ l * d ε₁ ε₂ k l|
          = |t₁ ^ shellDeg m₁ ε₁ k|⁻¹ *
              (|t₁ ^ shellDeg m₁ ε₁ k| * |t₂ ^ shellDeg m₂ ε₂ l * d ε₁ ε₂ k l|) := by
            field_simp
        _ ≤ |t₁ ^ shellDeg m₁ ε₁ k|⁻¹ * (‖φ‖ * M (k, l)) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.2 hpos.le)
        _ = _ := by ring)
    (fun t₂ ht₂ => hα t₂ ht₂ ε₁ k)
  exact hz ε₂ l

end Unique

/-! ## The terms of the Laurent series -/

section Terms

variable {a b : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "𝔢₁" => euclideanSpaceEquiv (a + 1)
local notation "𝔢₂" => euclideanSpaceEquiv (b + 1)
local notation "𝔈₁" => euclideanCliffordCoordinateEquiv (a + 1)
local notation "𝔈₂" => euclideanCliffordCoordinateEquiv (b + 1)

/-- The radius of the sphere carrying the kernel: the outer sphere `R` inside (`ε = true`), the inner
sphere `r` outside (`ε = false`). -/
def shellRad (ε : Bool) (r R : ℝ) : ℝ := if ε then R else r

/-- Where the terms of a block live: everywhere (`ε = true`), off the origin (`ε = false`). -/
def shellDom (n : ℕ) (ε : Bool) : Set (EuclideanPoint n) := if ε then univ else {x | x ≠ 0}

theorem isOpen_shellDom (n : ℕ) (ε : Bool) : IsOpen (shellDom n ε) := by
  cases ε
  · exact isOpen_ne
  · exact isOpen_univ

theorem mem_shellDom {n : ℕ} {ε : Bool} {x : EuclideanPoint n} :
    x ∈ shellDom n ε ↔ (ε = false → x ≠ 0) := by
  cases ε <;> simp [shellDom]

/-- **The terms of the Laurent series** of `f` through the spheres of radii `R₁`, `R₂` [BP86, (3.1),
(3.3)–(3.5)]: `±∫_{|y₁|=R₁} K₁(x₁, y₁) dσ ∫_{|y₂|=R₂} K₂(x₂, y₂) dσ f(y₁, y₂)`, `Kⱼ` the inner kernel
`κ` (`εⱼ = true`) or the outer kernel `λ` (`εⱼ = false`), with the sign of the Cauchy formula on the
product of annuli. -/
def sepLaurentTerm (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (ε₁ ε₂ : Bool) (R₁ R₂ : ℝ)
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) (k l : ℕ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) : W :=
  (shellSign ε₁ * shellSign ε₂) • actFluxPair ρ₁ ρ₂ R₁ R₂
    (fun y₁ => shellKernel (a + 1) ε₁ k x.1 y₁) (fun y₂ => shellKernel (b + 1) ε₂ l x.2 y₂) f

theorem shellKernel_smul' {n : ℕ} (hn : 2 ≤ n + 1) (ε : Bool) (k : ℕ) {t : ℝ}
    {x : EuclideanPoint (n + 1)} (h : ε = false → 0 < t ∧ x ≠ 0) (y : EuclideanPoint (n + 1)) :
    shellKernel (n + 1) ε k (t • x) y = t ^ shellDeg n ε k • shellKernel (n + 1) ε k x y := by
  cases ε
  · exact shellKernel_smul hn false k (h rfl).1 (fun _ => (h rfl).2) y
  · simp only [shellKernel, shellDeg, ↓reduceIte, zpow_natCast]
    exact taylorKernel_smul k t x y

omit [FiniteDimensional ℝ W] in
/-- **Homogeneity in `x₁`**: `T(t x₁, x₂) = t^{d₁} T(x₁, x₂)`, any `t` inside, `t > 0`, `x₁ ≠ 0`
outside. -/
theorem sepLaurentTerm_smul_fst (ha : 2 ≤ a + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (ε₁ ε₂ : Bool) (R₁ R₂ : ℝ)
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) (k l : ℕ) {t : ℝ}
    {x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)} (h : ε₁ = false → 0 < t ∧ x.1 ≠ 0) :
    sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l (t • x.1, x.2) =
      t ^ shellDeg a ε₁ k • sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l x := by
  simp only [sepLaurentTerm, actFluxPair, shellKernel_smul' ha ε₁ k h, actFlux_smul_kernel,
    smul_comm (t ^ shellDeg a ε₁ k)]

omit [FiniteDimensional ℝ W] in
/-- **Homogeneity in `x₂`**: `T(x₁, t x₂) = t^{d₂} T(x₁, x₂)`. -/
theorem sepLaurentTerm_smul_snd (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (ε₁ ε₂ : Bool) (R₁ R₂ : ℝ)
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) (k l : ℕ) {t : ℝ}
    {x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)} (h : ε₂ = false → 0 < t ∧ x.2 ≠ 0) :
    sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l (x.1, t • x.2) =
      t ^ shellDeg b ε₂ l • sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l x := by
  simp only [sepLaurentTerm, actFluxPair, shellKernel_smul' hb ε₂ l h, actFlux_smul_kernel,
    actFlux_smul_fun, smul_comm (t ^ shellDeg b ε₂ l)]

/-- **The terms are monogenic in `x₁`**: `C¹` on `shellDom ε₁` and annihilated there by the block
Dirac operator, for `f` continuous on the product of the spheres
(`exists_actFlux_taylorKernel_eq_diag`, `contDiffOn_actFlux_laurentOuterKernel`). -/
theorem sepLaurentTerm_fst (ha : 2 ≤ a + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (ε₁ ε₂ : Bool) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hF : Continuous fun q : unitSphere (a + 1) × unitSphere (b + 1) =>
      f (0 + R₁ • 𝔢₁ q.1, 0 + R₂ • 𝔢₂ q.2)) (k l : ℕ) (x₂ : EuclideanPoint (b + 1)) :
    ContDiffOn ℝ 1 (fun x₁ => sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l (x₁, x₂)) (shellDom (a + 1) ε₁) ∧
      ∀ x₁ ∈ shellDom (a + 1) ε₁,
        actDirac ρ₁ (fun x₁ => sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l (x₁, x₂)) x₁ = 0 := by
  set h : EuclideanPoint (a + 1) → W := fun y₁ => (shellSign ε₁ * shellSign ε₂) •
    actFlux ρ₂ 0 R₂ (fun y₂ => shellKernel (b + 1) ε₂ l x₂ y₂) fun y₂ => f (y₁, y₂)
  have hh : Continuous fun u : unitSphere (a + 1) => h (0 + R₁ • 𝔢₁ u) :=
    (continuous_inner_actFlux ρ₂ (continuous_shellKernel_sphere ε₂ l hR₂ x₂) hF).const_smul _
  have hfun : (fun x₁ => sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l (x₁, x₂)) =
      fun x₁ => actFlux ρ₁ 0 R₁ (fun y₁ => shellKernel (a + 1) ε₁ k x₁ y₁) h := by
    funext x₁
    simp only [sepLaurentTerm, actFluxPair, h, actFlux_smul_fun]
  rw [hfun]
  cases ε₁
  · exact ⟨contDiffOn_actFlux_laurentOuterKernel ρ₁ k R₁ hh |>.1,
      fun x₁ hx₁ => (contDiffOn_actFlux_laurentOuterKernel ρ₁ k R₁ hh).2 x₁ hx₁⟩
  · obtain ⟨N, hN, hD⟩ := exists_actFlux_taylorKernel_eq_diag ha ρ₁ k hR₁ hh
    have hfun' : (fun x₁ => actFlux ρ₁ 0 R₁ (fun y₁ => shellKernel (a + 1) true k x₁ y₁) h) =
        fun x₁ => N fun _ => x₁ := funext hN
    rw [hfun']
    exact ⟨(N.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)).contDiffOn,
      fun x₁ _ => hD x₁⟩

theorem shellRad_pos {ε : Bool} {r R : ℝ} (hr : 0 < r) (hrR : r < R) : 0 < shellRad ε r R := by
  cases ε
  · exact hr
  · exact hr.trans hrR

theorem shellRad_le {ε : Bool} {r R : ℝ} (hrR : r < R) : shellRad ε r R ≤ R := by
  cases ε
  · exact hrR.le
  · exact le_rfl

/-- **The kernels of one block, bounded uniformly** on the spheres `|y| = r` and `|y| = R` for
`s ≤ |x| ≤ S`, `r < s ≤ S < R`. -/
theorem exists_norm_shellKernel_le_shell {n : ℕ} (hn : 2 ≤ n + 1) {r R s S : ℝ} (hr : 0 < r)
    (hrs : r < s) (hsS : s ≤ S) (hSR : S < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (ε : Bool) (k : ℕ) (x : EuclideanPoint (n + 1)),
      s ≤ euclideanNorm x → euclideanNorm x ≤ S → ∀ u : unitSphere (n + 1),
        ‖euclideanCliffordCoordinateEquiv (n + 1)
          (shellKernel (n + 1) ε k x (0 + shellRad ε r R • euclideanSpaceEquiv (n + 1) u))‖ ≤
          C * q ^ k := by
  obtain ⟨C₀, q₀, hC₀, hq₀, hq₀1, hb₀⟩ := exists_norm_shellKernel_le hn false hr
    (hr.trans hrs).le (by simpa using hrs)
  obtain ⟨C₁, q₁, hC₁, hq₁, hq₁1, hb₁⟩ := exists_norm_shellKernel_le hn true (hr.trans (hrs.trans_le
    (hsS.trans hSR.le))) ((hr.trans hrs).le.trans hsS) (by simpa using hSR)
  refine ⟨max C₀ C₁, max q₀ q₁, le_max_of_le_left hC₀, le_max_of_le_left hq₀, max_lt hq₀1 hq₁1,
    fun ε k x hx hX u => ?_⟩
  cases ε
  · refine (hb₀ k x (by simpa using hx) u).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  · refine (hb₁ k x (by simpa using hX) u).trans ?_
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _

theorem sphere_mem_euclideanClosedAnnulus {n : ℕ} {ε : Bool} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (u : unitSphere (n + 1)) :
    0 + shellRad ε r R • euclideanSpaceEquiv (n + 1) u ∈
      euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) r R := by
  show r ≤ euclideanNorm (_ - 0) ∧ euclideanNorm (_ - 0) ≤ R
  rw [sub_zero, euclideanNorm_zero_add_sphere (shellRad_pos hr hrR).le]
  cases ε
  · exact ⟨le_rfl, hrR.le⟩
  · exact ⟨hrR.le, le_rfl⟩

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- `f`, continuous on the closed product of the annuli, is continuous on each product of their
boundary spheres. -/
theorem continuous_sphere_prod_shell {ε₁ ε₂ : Bool} {r₁ R₁ r₂ R₂ : ℝ} (h₁ : 0 < r₁) (h₁' : r₁ < R₁)
    (h₂ : 0 < r₂) (h₂' : r₂ < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hc : ContinuousOn f (euclideanClosedAnnulus 0 r₁ R₁ ×ˢ euclideanClosedAnnulus 0 r₂ R₂)) :
    Continuous fun q : unitSphere (a + 1) × unitSphere (b + 1) =>
      f (0 + shellRad ε₁ r₁ R₁ • 𝔢₁ q.1, 0 + shellRad ε₂ r₂ R₂ • 𝔢₂ q.2) := by
  have hp₁ : Continuous fun u : unitSphere (a + 1) =>
      (0 : EuclideanPoint (a + 1)) + shellRad ε₁ r₁ R₁ • 𝔢₁ u :=
    continuous_const.add (((𝔢₁).continuous.comp continuous_subtype_val).const_smul
      (shellRad ε₁ r₁ R₁))
  have hp₂ : Continuous fun u : unitSphere (b + 1) =>
      (0 : EuclideanPoint (b + 1)) + shellRad ε₂ r₂ R₂ • 𝔢₂ u :=
    continuous_const.add (((𝔢₂).continuous.comp continuous_subtype_val).const_smul
      (shellRad ε₂ r₂ R₂))
  exact hc.comp_continuous ((hp₁.comp continuous_fst).prodMk (hp₂.comp continuous_snd))
    fun q => ⟨sphere_mem_euclideanClosedAnnulus h₁ h₁' q.1, sphere_mem_euclideanClosedAnnulus h₂ h₂' q.2⟩

/-- **The normal bound** [BP86, p. 48]: on `{s₁ ≤ |x₁| ≤ S₁} × {s₂ ≤ |x₂| ≤ S₂}`, `rⱼ < sⱼ ≤ Sⱼ < Rⱼ`,
the terms through the spheres of radii `rⱼ`, `Rⱼ` are bounded by `C q₁ᵏ q₂ˡ`, `qⱼ < 1`. -/
theorem exists_norm_sepLaurentTerm_le (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {r₁ R₁ r₂ R₂ s₁ S₁ s₂ S₂ : ℝ}
    (h₁ : 0 < r₁) (hs₁ : r₁ < s₁) (hS₁ : s₁ ≤ S₁) (hR₁ : S₁ < R₁) (h₂ : 0 < r₂) (hs₂ : r₂ < s₂)
    (hS₂ : s₂ ≤ S₂) (hR₂ : S₂ < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hc : ContinuousOn f (euclideanClosedAnnulus 0 r₁ R₁ ×ˢ euclideanClosedAnnulus 0 r₂ R₂)) :
    ∃ C q₁ q₂ : ℝ, 0 ≤ C ∧ 0 ≤ q₁ ∧ q₁ < 1 ∧ 0 ≤ q₂ ∧ q₂ < 1 ∧
      ∀ (ε₁ ε₂ : Bool) (k l : ℕ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
        s₁ ≤ euclideanNorm x.1 → euclideanNorm x.1 ≤ S₁ → s₂ ≤ euclideanNorm x.2 →
          euclideanNorm x.2 ≤ S₂ →
          ‖sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ r₁ R₁) (shellRad ε₂ r₂ R₂) f k l x‖ ≤
            C * q₁ ^ k * q₂ ^ l := by
  have h₁' : r₁ < R₁ := hs₁.trans_le (hS₁.trans hR₁.le)
  have h₂' : r₂ < R₂ := hs₂.trans_le (hS₂.trans hR₂.le)
  obtain ⟨C₁, q₁, hC₁, hq₁, hq₁1, hb₁⟩ := exists_norm_shellKernel_le_shell ha h₁ hs₁ hS₁ hR₁
  obtain ⟨C₂, q₂, hC₂, hq₂, hq₂1, hb₂⟩ := exists_norm_shellKernel_le_shell hb h₂ hs₂ hS₂ hR₂
  obtain ⟨S, hS⟩ := ((isCompact_euclideanClosedAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁).prod
    (isCompact_euclideanClosedAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂)).exists_bound_of_continuousOn
    hc
  set S' := max S 0
  have hK₁ := actFluxConst_nonneg ρ₁
  have hK₂ := actFluxConst_nonneg ρ₂
  refine ⟨(R₁ ^ a * actFluxConst ρ₁ * C₁ * (sphereMeasure (a + 1)).real univ) *
      (R₂ ^ b * actFluxConst ρ₂ * C₂ * S' * (sphereMeasure (b + 1)).real univ),
    q₁, q₂, by have := h₁.trans h₁'; have := h₂.trans h₂'; positivity, hq₁, hq₁1, hq₂, hq₂1,
    fun ε₁ ε₂ k l x hx₁ hX₁ hx₂ hX₂ => ?_⟩
  have hr₁ := shellRad_pos (ε := ε₁) h₁ h₁'
  have hr₂ := shellRad_pos (ε := ε₂) h₂ h₂'
  have hsign : ‖shellSign ε₁ * shellSign ε₂‖ = 1 := by
    cases ε₁ <;> cases ε₂ <;> simp [shellSign]
  rw [sepLaurentTerm, norm_smul, hsign, one_mul, actFluxPair]
  have hfS : ∀ (u₁ : unitSphere (a + 1)) (u₂ : unitSphere (b + 1)),
      ‖f (0 + shellRad ε₁ r₁ R₁ • 𝔢₁ u₁, 0 + shellRad ε₂ r₂ R₂ • 𝔢₂ u₂)‖ ≤ S' := fun u₁ u₂ =>
    (hS (0 + shellRad ε₁ r₁ R₁ • 𝔢₁ u₁, 0 + shellRad ε₂ r₂ R₂ • 𝔢₂ u₂)
      ⟨sphere_mem_euclideanClosedAnnulus h₁ h₁' u₁,
        sphere_mem_euclideanClosedAnnulus h₂ h₂' u₂⟩).trans (le_max_left _ _)
  have hmain := norm_actFlux_actFlux_le ρ₁ ρ₂ hr₁.le hr₂.le
    (g₁ := fun y₁ => shellKernel (a + 1) ε₁ k x.1 y₁)
    (g₂ := fun y₂ => shellKernel (b + 1) ε₂ l x.2 y₂) (f := f)
    (hb₁ ε₁ k x.1 hx₁ hX₁) (hb₂ ε₂ l x.2 hx₂ hX₂) hfS
  refine hmain.trans ?_
  have hpa : shellRad ε₁ r₁ R₁ ^ a ≤ R₁ ^ a := pow_le_pow_left₀ hr₁.le (shellRad_le h₁') a
  have hpb : shellRad ε₂ r₂ R₂ ^ b ≤ R₂ ^ b := pow_le_pow_left₀ hr₂.le (shellRad_le h₂') b
  have hS0 : 0 ≤ S' := le_max_right _ _
  calc shellRad ε₁ r₁ R₁ ^ a * actFluxConst ρ₁ * (C₁ * q₁ ^ k) * (sphereMeasure (a + 1)).real univ *
        (shellRad ε₂ r₂ R₂ ^ b * actFluxConst ρ₂ * (C₂ * q₂ ^ l) * S' *
          (sphereMeasure (b + 1)).real univ)
      ≤ R₁ ^ a * actFluxConst ρ₁ * (C₁ * q₁ ^ k) * (sphereMeasure (a + 1)).real univ *
        (R₂ ^ b * actFluxConst ρ₂ * (C₂ * q₂ ^ l) * S' * (sphereMeasure (b + 1)).real univ) := by
        have hσ₁ := measureReal_nonneg (μ := sphereMeasure (a + 1)) (s := univ)
        have hσ₂ := measureReal_nonneg (μ := sphereMeasure (b + 1)) (s := univ)
        have hCq₁ : 0 ≤ C₁ * q₁ ^ k := by positivity
        have hCq₂ : 0 ≤ C₂ * q₂ ^ l := by positivity
        have hR₁0 := pow_nonneg (h₁.trans h₁').le a
        have hR₂0 := pow_nonneg (h₂.trans h₂').le b
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpa hK₁) hCq₁) hσ₁
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpb hK₂) hCq₂) hS0) hσ₂
    _ = _ := by ring

/-- **The Laurent series at a point** [BP86, pp. 47–50]: for `f` separately monogenic near the closed
product of the annuli `rⱼ ≤ |yⱼ| ≤ Rⱼ` and continuous there, and `x` in the open product, the four
double series of the terms through the spheres of radii `rⱼ`, `Rⱼ` converge, and
`f(x) = ∑_{ε₁, ε₂} ∑_{(k,l)} T_{ε₁ε₂}(k, l)(x)`: the Cauchy formula on the product of annuli
(`eq_actFlux_actFlux_annulus`), each iterated flux expanded (`hasSum_actFlux_actFlux_of_kernel`). -/
theorem hasSum_sepLaurentTerm (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {r₁ R₁ r₂ R₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) {x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)}
    (hx₁ : x.1 ∈ euclideanAnnulus 0 r₁ R₁) (hx₂ : x.2 ∈ euclideanAnnulus 0 r₂ R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedAnnulus 0 r₁ R₁ ×ˢ euclideanClosedAnnulus 0 r₂ R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω)
    (hc : ContinuousOn f (euclideanClosedAnnulus 0 r₁ R₁ ×ˢ euclideanClosedAnnulus 0 r₂ R₂)) :
    (∀ ε₁ ε₂, Summable fun p : ℕ × ℕ =>
      sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ r₁ R₁) (shellRad ε₂ r₂ R₂) f p.1 p.2 x) ∧
    f x = ∑ ε₁, ∑ ε₂, ∑' p : ℕ × ℕ,
      sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ r₁ R₁) (shellRad ε₂ r₂ R₂) f p.1 p.2 x := by
  have h₁' : r₁ < R₁ := hx₁.1.trans hx₁.2
  have h₂' : r₂ < R₂ := hx₂.1.trans hx₂.2
  have hx₁' : r₁ < euclideanNorm x.1 ∧ euclideanNorm x.1 < R₁ := by
    simpa [euclideanAnnulus] using hx₁
  have hx₂' : r₂ < euclideanNorm x.2 ∧ euclideanNorm x.2 < R₂ := by
    simpa [euclideanAnnulus] using hx₂
  have hside : ∀ {n : ℕ} (ε : Bool) {r R : ℝ} {y : EuclideanPoint (n + 1)},
      r < euclideanNorm y ∧ euclideanNorm y < R →
      (if ε then euclideanNorm y < shellRad ε r R else shellRad ε r R < euclideanNorm y) ∧
      (if ε then euclideanNorm y < shellRad ε r R else shellRad ε r R < euclideanNorm y) := by
    intro n ε r R y hy
    cases ε <;> simp [shellRad, hy.1, hy.2]
  have hsum : ∀ ε₁ ε₂, HasSum (fun p : ℕ × ℕ =>
      sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ r₁ R₁) (shellRad ε₂ r₂ R₂) f p.1 p.2 x)
      ((shellSign ε₁ * shellSign ε₂) • actFluxPair ρ₁ ρ₂ (shellRad ε₁ r₁ R₁) (shellRad ε₂ r₂ R₂)
        (fun y₁ => fundamentalSolution (a + 1) (y₁ - x.1))
        (fun y₂ => fundamentalSolution (b + 1) (y₂ - x.2)) f) := by
    intro ε₁ ε₂
    have hr₁ := shellRad_pos (ε := ε₁) h₁ h₁'
    have hr₂ := shellRad_pos (ε := ε₂) h₂ h₂'
    have hc₁ := (hside ε₁ hx₁').1
    have hc₂ := (hside ε₂ hx₂').1
    obtain ⟨C₁, q₁, hC₁, hq₁, hq₁1, hb₁⟩ := exists_norm_shellKernel_le ha ε₁ hr₁
      (euclideanNorm_nonneg x.1) hc₁
    obtain ⟨C₂, q₂, hC₂, hq₂, hq₂1, hb₂⟩ := exists_norm_shellKernel_le hb ε₂ hr₂
      (euclideanNorm_nonneg x.2) hc₂
    have hle : ∀ (ε : Bool) (t : ℝ), if ε then t ≤ t else t ≤ t := fun ε t => by
      cases ε <;> simp
    have hne₁ : euclideanNorm x.1 ≠ shellRad ε₁ r₁ R₁ := by
      cases ε₁
      · exact (show shellRad false r₁ R₁ < euclideanNorm x.1 by simpa using hc₁).ne'
      · exact (show euclideanNorm x.1 < shellRad true r₁ R₁ by simpa using hc₁).ne
    have h := hasSum_actFlux_actFlux_of_kernel ρ₁ ρ₂ hr₁ hr₂ hne₁
      (K₁ := fun k y₁ => shellKernel (a + 1) ε₁ k x.1 y₁)
      (K₂ := fun l y₂ => shellKernel (b + 1) ε₂ l x.2 y₂) hC₁ hC₂ hq₁ hq₁1 hq₂ hq₂1
      (fun k => continuous_shellKernel_sphere ε₁ k hr₁ x.1)
      (fun k u => hb₁ k x.1 (hle ε₁ _) u) (hasSum_shellKernel ha ε₁ hr₁.le hc₁)
      (fun l => continuous_shellKernel_sphere ε₂ l hr₂ x.2)
      (fun l u => hb₂ l x.2 (hle ε₂ _) u) (hasSum_shellKernel hb ε₂ hr₂.le hc₂)
      (continuous_sphere_prod_shell h₁ h₁' h₂ h₂' hc)
    exact h.const_smul _
  refine ⟨fun ε₁ ε₂ => (hsum ε₁ ε₂).summable, ?_⟩
  simp only [Fintype.sum_bool]
  rw [(hsum true true).tsum_eq, (hsum true false).tsum_eq, (hsum false true).tsum_eq,
    (hsum false false).tsum_eq]
  simp only [shellRad, shellSign, ↓reduceIte, Bool.false_eq_true]
  rw [eq_actFlux_actFlux_annulus ρ₁ ρ₂ h₁ h₂ hx₁ hx₂ hΩ hsub hf hc]
  simp only [mul_one, one_smul, mul_neg, neg_neg, neg_smul]
  abel

end Terms

/-! ## Uniqueness, the radii, the order of the blocks -/

section Independence

variable {a b : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Two shell expansions agree** [BP86, p. 50, "unique"]: if two families, homogeneous of the degrees
`(d₁(ε₁, k), d₂(ε₂, l))` off the coordinate planes, are dominated by summable bounds on the open
product `s₁ < |x₁| < S₁`, `s₂ < |x₂| < S₂`, and their sums `∑_{ε₁, ε₂} ∑_{(k,l)}` agree there, then the
families agree off `{x₁ = 0} ∪ {x₂ = 0}`: along `(t₁ x₁, t₂ x₂)` the difference is a double Laurent
series in `(t₁, t₂)` vanishing on a box (`eq_zero_of_shell_expansion`). -/
theorem eq_of_shell_expansions (ha : 1 ≤ a) (hb : 1 ≤ b)
    {T T' : Bool → Bool → ℕ → ℕ → EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {s₁ S₁ s₂ S₂ : ℝ} (hs₁ : 0 < s₁) (h₁ : s₁ < S₁) (hs₂ : 0 < s₂) (h₂ : s₂ < S₂)
    (hT : ∀ ε₁ ε₂ k l (t₁ t₂ : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      0 < t₁ → 0 < t₂ → x.1 ≠ 0 → x.2 ≠ 0 →
        T ε₁ ε₂ k l (t₁ • x.1, t₂ • x.2) = (t₁ ^ shellDeg a ε₁ k * t₂ ^ shellDeg b ε₂ l) •
          T ε₁ ε₂ k l x)
    (hT' : ∀ ε₁ ε₂ k l (t₁ t₂ : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      0 < t₁ → 0 < t₂ → x.1 ≠ 0 → x.2 ≠ 0 →
        T' ε₁ ε₂ k l (t₁ • x.1, t₂ • x.2) = (t₁ ^ shellDeg a ε₁ k * t₂ ^ shellDeg b ε₂ l) •
          T' ε₁ ε₂ k l x)
    {M M' : ℕ × ℕ → ℝ} (hM : Summable M) (hM' : Summable M')
    (hMb : ∀ ε₁ ε₂ (p : ℕ × ℕ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      s₁ < euclideanNorm x.1 → euclideanNorm x.1 < S₁ → s₂ < euclideanNorm x.2 →
        euclideanNorm x.2 < S₂ → ‖T ε₁ ε₂ p.1 p.2 x‖ ≤ M p)
    (hM'b : ∀ ε₁ ε₂ (p : ℕ × ℕ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      s₁ < euclideanNorm x.1 → euclideanNorm x.1 < S₁ → s₂ < euclideanNorm x.2 →
        euclideanNorm x.2 < S₂ → ‖T' ε₁ ε₂ p.1 p.2 x‖ ≤ M' p)
    (hs : ∀ x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1),
      s₁ < euclideanNorm x.1 → euclideanNorm x.1 < S₁ → s₂ < euclideanNorm x.2 →
        euclideanNorm x.2 < S₂ →
        ∑ ε₁, ∑ ε₂, ∑' p : ℕ × ℕ, T ε₁ ε₂ p.1 p.2 x = ∑ ε₁, ∑ ε₂, ∑' p : ℕ × ℕ, T' ε₁ ε₂ p.1 p.2 x) :
    ∀ ε₁ ε₂ k l (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)), x.1 ≠ 0 → x.2 ≠ 0 →
      T ε₁ ε₂ k l x = T' ε₁ ε₂ k l x := by
  intro ε₁ ε₂ k l z hz₁ hz₂
  have hn₁ := euclideanNorm_pos_of_ne_zero hz₁
  have hn₂ := euclideanNorm_pos_of_ne_zero hz₂
  have hbox : ∀ {s S n t : ℝ}, 0 < s → 0 < n → t ∈ Ioo (s / n) (S / n) →
      0 < t ∧ s < t * n ∧ t * n < S := fun {s S n t} hs hn ht => by
    have h1 := ht.1
    have h2 := ht.2
    rw [div_lt_iff₀ hn] at h1
    rw [lt_div_iff₀ hn] at h2
    exact ⟨(div_pos hs hn).trans ht.1, h1, h2⟩
  have hnorm : ∀ {m : ℕ} {t : ℝ} (y : EuclideanPoint (m + 1)), 0 < t →
      euclideanNorm (t • y) = t * euclideanNorm y := fun y ht => by
    rw [euclideanNorm_smul, abs_of_pos ht]
  have hz := eq_zero_of_shell_expansion (V := W) (m₁ := a) (m₂ := b) (by omega) (by omega)
    (a₁ := s₁ / euclideanNorm z.1) (b₁ := S₁ / euclideanNorm z.1)
    (a₂ := s₂ / euclideanNorm z.2) (b₂ := S₂ / euclideanNorm z.2)
    (div_pos hs₁ hn₁) (div_lt_div_of_pos_right h₁ hn₁) (div_pos hs₂ hn₂)
    (div_lt_div_of_pos_right h₂ hn₂)
    (c := fun ε₁ ε₂ k l => T ε₁ ε₂ k l z - T' ε₁ ε₂ k l z) (hM.add hM')
    (fun t₁ ht₁ t₂ ht₂ ε₁ ε₂ p => by
      obtain ⟨ht₁0, h1, h2⟩ := hbox hs₁ hn₁ ht₁
      obtain ⟨ht₂0, h3, h4⟩ := hbox hs₂ hn₂ ht₂
      rw [smul_sub, ← hT ε₁ ε₂ p.1 p.2 t₁ t₂ z ht₁0 ht₂0 hz₁ hz₂,
        ← hT' ε₁ ε₂ p.1 p.2 t₁ t₂ z ht₁0 ht₂0 hz₁ hz₂]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact hMb ε₁ ε₂ p _ (by rw [hnorm _ ht₁0]; exact h1) (by rw [hnorm _ ht₁0]; exact h2)
          (by rw [hnorm _ ht₂0]; exact h3) (by rw [hnorm _ ht₂0]; exact h4)
      · exact hM'b ε₁ ε₂ p _ (by rw [hnorm _ ht₁0]; exact h1) (by rw [hnorm _ ht₁0]; exact h2)
          (by rw [hnorm _ ht₂0]; exact h3) (by rw [hnorm _ ht₂0]; exact h4))
    (fun t₁ ht₁ t₂ ht₂ => by
      obtain ⟨ht₁0, h1, h2⟩ := hbox hs₁ hn₁ ht₁
      obtain ⟨ht₂0, h3, h4⟩ := hbox hs₂ hn₂ ht₂
      have hx1 : s₁ < euclideanNorm (t₁ • z.1) := by rw [hnorm _ ht₁0]; exact h1
      have hx2 : euclideanNorm (t₁ • z.1) < S₁ := by rw [hnorm _ ht₁0]; exact h2
      have hx3 : s₂ < euclideanNorm (t₂ • z.2) := by rw [hnorm _ ht₂0]; exact h3
      have hx4 : euclideanNorm (t₂ • z.2) < S₂ := by rw [hnorm _ ht₂0]; exact h4
      have hsT : ∀ ε₁ ε₂, Summable fun p : ℕ × ℕ => T ε₁ ε₂ p.1 p.2 (t₁ • z.1, t₂ • z.2) :=
        fun ε₁ ε₂ => Summable.of_norm_bounded hM fun p => hMb ε₁ ε₂ p _ hx1 hx2 hx3 hx4
      have hsT' : ∀ ε₁ ε₂, Summable fun p : ℕ × ℕ => T' ε₁ ε₂ p.1 p.2 (t₁ • z.1, t₂ • z.2) :=
        fun ε₁ ε₂ => Summable.of_norm_bounded hM' fun p => hM'b ε₁ ε₂ p _ hx1 hx2 hx3 hx4
      have hrw : ∀ ε₁ ε₂, (∑' p : ℕ × ℕ, (t₁ ^ shellDeg a ε₁ p.1 * t₂ ^ shellDeg b ε₂ p.2) •
          (T ε₁ ε₂ p.1 p.2 z - T' ε₁ ε₂ p.1 p.2 z)) =
          ∑' p : ℕ × ℕ, T ε₁ ε₂ p.1 p.2 (t₁ • z.1, t₂ • z.2) -
            ∑' p : ℕ × ℕ, T' ε₁ ε₂ p.1 p.2 (t₁ • z.1, t₂ • z.2) := fun ε₁ ε₂ => by
        rw [← (hsT ε₁ ε₂).tsum_sub (hsT' ε₁ ε₂)]
        refine tsum_congr fun p => ?_
        rw [smul_sub, hT ε₁ ε₂ p.1 p.2 t₁ t₂ z ht₁0 ht₂0 hz₁ hz₂,
          hT' ε₁ ε₂ p.1 p.2 t₁ t₂ z ht₁0 ht₂0 hz₁ hz₂]
      simp only [hrw, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 (hs _ hx1 hx2 hx3 hx4)) ε₁ ε₂ k l
  exact sub_eq_zero.1 hz

theorem euclideanClosedAnnulus_subset_euclideanAnnulus {n : ℕ} {r R u U : ℝ} (hru : r < u)
    (hUR : U < R) :
    euclideanClosedAnnulus (0 : EuclideanPoint n) u U ⊆ euclideanAnnulus 0 r R :=
  fun _ hx => ⟨hru.trans_le hx.1, hx.2.trans_lt hUR⟩

theorem mem_euclideanAnnulus_zero {n : ℕ} {r R : ℝ} {x : EuclideanPoint n} :
    x ∈ euclideanAnnulus 0 r R ↔ r < euclideanNorm x ∧ euclideanNorm x < R := by
  simp [euclideanAnnulus]

omit [FiniteDimensional ℝ W] in
/-- The homogeneity of the terms in the form `eq_of_shell_expansions` asks. -/
theorem sepLaurentTerm_smul (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (ε₁ ε₂ : Bool) (R₁ R₂ : ℝ)
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) (k l : ℕ) {t₁ t₂ : ℝ}
    {x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hx₁ : x.1 ≠ 0) (hx₂ : x.2 ≠ 0) :
    sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l (t₁ • x.1, t₂ • x.2) =
      (t₁ ^ shellDeg a ε₁ k * t₂ ^ shellDeg b ε₂ l) • sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l x := by
  have h1 := sepLaurentTerm_smul_fst ha ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l (t := t₁) (x := (x.1, t₂ • x.2))
    fun _ => ⟨ht₁, hx₁⟩
  have h2 := sepLaurentTerm_smul_snd hb ρ₁ ρ₂ ε₁ ε₂ R₁ R₂ f k l (t := t₂) (x := x)
    fun _ => ⟨ht₂, hx₂⟩
  simp only at h1
  rw [h1, h2, smul_smul]

/-- The terms with the blocks in the other order: `ρ₂` outside. -/
def sepLaurentTermSwap (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (ε₁ ε₂ : Bool) (R₁ R₂ : ℝ)
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) (k l : ℕ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) : W :=
  sepLaurentTerm ρ₂ ρ₁ ε₂ ε₁ R₂ R₁ (f ∘ Prod.swap) l k x.swap

/-- **The terms do not depend on the radii of the spheres** [BP86, p. 50]: for `f` separately
monogenic and continuous on the open product of the annuli `rⱼ < |xⱼ| < Rⱼ` and sphere radii
`rⱼ < uⱼ ≤ vⱼ < Vⱼ ≤ Uⱼ < Rⱼ`, the terms through the spheres of radii `uⱼ`, `Uⱼ` and of radii `vⱼ`, `Vⱼ`
agree off `{x₁ = 0} ∪ {x₂ = 0}`, both families expanding `f` on a sub-product (`eq_of_shell_expansions`).
The same holds for the terms with the blocks in the other order. -/
theorem sepLaurentTerm_radius_eq_of_le (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {r₁ R₁ r₂ R₂ u₁ U₁ u₂ U₂ v₁ V₁ v₂ V₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hu₁ : r₁ < u₁) (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ < V₁) (hVU₁ : V₁ ≤ U₁) (hU₁ : U₁ < R₁)
    (hu₂ : r₂ < u₂) (huv₂ : u₂ ≤ v₂) (hv₂ : v₂ < V₂) (hVU₂ : V₂ ≤ U₂) (hU₂ : U₂ < R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂))
    (hc : ContinuousOn f (euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂))
    (ε₁ ε₂ : Bool) (k l : ℕ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1))
    (hx₁ : x.1 ≠ 0) (hx₂ : x.2 ≠ 0) :
    sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ u₁ U₁) (shellRad ε₂ u₂ U₂) f k l x =
      sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ v₁ V₁) (shellRad ε₂ v₂ V₂) f k l x := by
  have hΩ := (isOpen_euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁).prod
    (isOpen_euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂)
  set s₁ := (2 * v₁ + V₁) / 3
  set S₁ := (v₁ + 2 * V₁) / 3
  set s₂ := (2 * v₂ + V₂) / 3
  set S₂ := (v₂ + 2 * V₂) / 3
  have hsub : ∀ {u U v V : ℝ}, r₁ < u → u ≤ v → V ≤ U → U < R₁ →
      euclideanClosedAnnulus (0 : EuclideanPoint (a + 1)) v V ⊆ euclideanAnnulus 0 r₁ R₁ :=
    fun hu huv hVU hU => euclideanClosedAnnulus_subset_euclideanAnnulus (hu.trans_le huv)
      (hVU.trans_lt hU)
  have hsub₂ : ∀ {u U v V : ℝ}, r₂ < u → u ≤ v → V ≤ U → U < R₂ →
      euclideanClosedAnnulus (0 : EuclideanPoint (b + 1)) v V ⊆ euclideanAnnulus 0 r₂ R₂ :=
    fun hu huv hVU hU => euclideanClosedAnnulus_subset_euclideanAnnulus (hu.trans_le huv)
      (hVU.trans_lt hU)
  have hA : euclideanClosedAnnulus 0 u₁ U₁ ×ˢ euclideanClosedAnnulus 0 u₂ U₂ ⊆
      euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
        euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂ :=
    prod_mono (hsub hu₁ le_rfl le_rfl hU₁) (hsub₂ hu₂ le_rfl le_rfl hU₂)
  have hB : euclideanClosedAnnulus 0 v₁ V₁ ×ˢ euclideanClosedAnnulus 0 v₂ V₂ ⊆
      euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
        euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂ :=
    prod_mono (hsub hu₁ huv₁ hVU₁ hU₁) (hsub₂ hu₂ huv₂ hVU₂ hU₂)
  have hv₁0 : 0 < v₁ := hr₁.trans (hu₁.trans_le huv₁)
  have hv₂0 : 0 < v₂ := hr₂.trans (hu₂.trans_le huv₂)
  obtain ⟨C, q₁, q₂, hC, hq₁, hq₁1, hq₂, hq₂1, hT⟩ := exists_norm_sepLaurentTerm_le ha hb ρ₁ ρ₂
    (hr₁.trans hu₁) (huv₁.trans_lt (show v₁ < s₁ by simp only [s₁]; linarith))
    (show s₁ ≤ S₁ by simp only [s₁, S₁]; linarith)
    ((show S₁ < V₁ by simp only [S₁]; linarith).trans_le hVU₁)
    (hr₂.trans hu₂) (huv₂.trans_lt (show v₂ < s₂ by simp only [s₂]; linarith))
    (show s₂ ≤ S₂ by simp only [s₂, S₂]; linarith)
    ((show S₂ < V₂ by simp only [S₂]; linarith).trans_le hVU₂) (hc.mono hA)
  obtain ⟨C', q₁', q₂', hC', hq₁', hq₁1', hq₂', hq₂1', hT'⟩ := exists_norm_sepLaurentTerm_le ha hb
    ρ₁ ρ₂ hv₁0 (show v₁ < s₁ by simp only [s₁]; linarith)
    (show s₁ ≤ S₁ by simp only [s₁, S₁]; linarith) (show S₁ < V₁ by simp only [S₁]; linarith)
    hv₂0 (show v₂ < s₂ by simp only [s₂]; linarith) (show s₂ ≤ S₂ by simp only [s₂, S₂]; linarith)
    (show S₂ < V₂ by simp only [S₂]; linarith) (hc.mono hB)
  have hsum : ∀ {C q₁ q₂ : ℝ}, 0 ≤ C → 0 ≤ q₁ → q₁ < 1 → 0 ≤ q₂ → q₂ < 1 →
      Summable fun p : ℕ × ℕ => C * q₁ ^ p.1 * q₂ ^ p.2 := fun hC hq₁ hq₁1 hq₂ hq₂1 =>
    ((summable_geometric_of_lt_one hq₁ hq₁1).mul_left _).mul_of_nonneg
      (summable_geometric_of_lt_one hq₂ hq₂1) (fun k => by positivity) fun l => by positivity
  have hs₁ : v₁ < s₁ := by simp only [s₁]; linarith
  have hS₁ : S₁ < V₁ := by simp only [S₁]; linarith
  have hs₂ : v₂ < s₂ := by simp only [s₂]; linarith
  have hS₂ : S₂ < V₂ := by simp only [S₂]; linarith
  refine eq_of_shell_expansions (by omega) (by omega)
    (T := fun ε₁ ε₂ => sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ u₁ U₁) (shellRad ε₂ u₂ U₂) f)
    (T' := fun ε₁ ε₂ => sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ v₁ V₁) (shellRad ε₂ v₂ V₂) f)
    (hv₁0.trans hs₁) (show s₁ < S₁ by simp only [s₁, S₁]; linarith) (hv₂0.trans hs₂)
    (show s₂ < S₂ by simp only [s₂, S₂]; linarith)
    (fun ε₁ ε₂ k l t₁ t₂ x ht₁ ht₂ hx₁ hx₂ => sepLaurentTerm_smul ha hb ρ₁ ρ₂ ε₁ ε₂ _ _ f k l ht₁ ht₂
      hx₁ hx₂)
    (fun ε₁ ε₂ k l t₁ t₂ x ht₁ ht₂ hx₁ hx₂ => sepLaurentTerm_smul ha hb ρ₁ ρ₂ ε₁ ε₂ _ _ f k l ht₁ ht₂
      hx₁ hx₂)
    (hsum hC hq₁ hq₁1 hq₂ hq₂1) (hsum hC' hq₁' hq₁1' hq₂' hq₂1')
    (fun ε₁ ε₂ p x h1 h2 h3 h4 => hT ε₁ ε₂ p.1 p.2 x h1.le h2.le h3.le h4.le)
    (fun ε₁ ε₂ p x h1 h2 h3 h4 => hT' ε₁ ε₂ p.1 p.2 x h1.le h2.le h3.le h4.le)
    (fun x h1 h2 h3 h4 => ?_) ε₁ ε₂ k l x hx₁ hx₂
  have hxu₁ : x.1 ∈ euclideanAnnulus 0 u₁ U₁ := mem_euclideanAnnulus_zero.2
    ⟨huv₁.trans_lt (hs₁.trans h1), h2.trans (hS₁.trans_le hVU₁)⟩
  have hxu₂ : x.2 ∈ euclideanAnnulus 0 u₂ U₂ := mem_euclideanAnnulus_zero.2
    ⟨huv₂.trans_lt (hs₂.trans h3), h4.trans (hS₂.trans_le hVU₂)⟩
  have hxv₁ : x.1 ∈ euclideanAnnulus 0 v₁ V₁ := mem_euclideanAnnulus_zero.2
    ⟨hs₁.trans h1, h2.trans hS₁⟩
  have hxv₂ : x.2 ∈ euclideanAnnulus 0 v₂ V₂ := mem_euclideanAnnulus_zero.2
    ⟨hs₂.trans h3, h4.trans hS₂⟩
  exact (hasSum_sepLaurentTerm ha hb ρ₁ ρ₂ (hr₁.trans hu₁) (hr₂.trans hu₂) hxu₁ hxu₂ hΩ hA hf
    (hc.mono hA)).2.symm.trans
    (hasSum_sepLaurentTerm ha hb ρ₁ ρ₂ hv₁0 hv₂0 hxv₁ hxv₂ hΩ hB hf (hc.mono hB)).2

/-- **The terms do not depend on the radii of the spheres**, for any radii `rⱼ < uⱼ < Uⱼ < Rⱼ`,
`rⱼ < vⱼ < Vⱼ < Rⱼ`: both families agree with the one through `min(uⱼ, vⱼ)`, `max(Uⱼ, Vⱼ)`
(`sepLaurentTerm_radius_eq_of_le`). -/
theorem sepLaurentTerm_radius_eq (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {r₁ R₁ r₂ R₂ u₁ U₁ u₂ U₂ v₁ V₁ v₂ V₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hu₁ : r₁ < u₁) (huU₁ : u₁ < U₁) (hU₁ : U₁ < R₁) (hv₁ : r₁ < v₁) (hvV₁ : v₁ < V₁)
    (hV₁ : V₁ < R₁) (hu₂ : r₂ < u₂) (huU₂ : u₂ < U₂) (hU₂ : U₂ < R₂) (hv₂ : r₂ < v₂)
    (hvV₂ : v₂ < V₂) (hV₂ : V₂ < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂))
    (hc : ContinuousOn f (euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂))
    (ε₁ ε₂ : Bool) (k l : ℕ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1))
    (hx₁ : x.1 ≠ 0) (hx₂ : x.2 ≠ 0) :
    sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ u₁ U₁) (shellRad ε₂ u₂ U₂) f k l x =
      sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ v₁ V₁) (shellRad ε₂ v₂ V₂) f k l x :=
  (sepLaurentTerm_radius_eq_of_le ha hb ρ₁ ρ₂ hr₁ hr₂ (lt_min hu₁ hv₁) (min_le_left _ _) huU₁
    (le_max_left _ _) (max_lt hU₁ hV₁) (lt_min hu₂ hv₂) (min_le_left _ _) huU₂ (le_max_left _ _)
    (max_lt hU₂ hV₂) hf hc ε₁ ε₂ k l x hx₁ hx₂).symm.trans
  (sepLaurentTerm_radius_eq_of_le ha hb ρ₁ ρ₂ hr₁ hr₂ (lt_min hu₁ hv₁) (min_le_right _ _) hvV₁
    (le_max_right _ _) (max_lt hU₁ hV₁) (lt_min hu₂ hv₂) (min_le_right _ _) hvV₂
    (le_max_right _ _) (max_lt hU₂ hV₂) hf hc ε₁ ε₂ k l x hx₁ hx₂)

/-- **The terms do not depend on the order of the blocks** off `{x₁ = 0} ∪ {x₂ = 0}`: the terms built
with the `x₂`-flux outside expand `f` too (`eq_of_shell_expansions`). -/
theorem sepLaurentTerm_eq_swap (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {r₁ R₁ r₂ R₂ u₁ U₁ u₂ U₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hu₁ : r₁ < u₁) (huU₁ : u₁ < U₁) (hU₁ : U₁ < R₁) (hu₂ : r₂ < u₂) (huU₂ : u₂ < U₂)
    (hU₂ : U₂ < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂))
    (hc : ContinuousOn f (euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂))
    (ε₁ ε₂ : Bool) (k l : ℕ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1))
    (hx₁ : x.1 ≠ 0) (hx₂ : x.2 ≠ 0) :
    sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ u₁ U₁) (shellRad ε₂ u₂ U₂) f k l x =
      sepLaurentTermSwap ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ u₁ U₁) (shellRad ε₂ u₂ U₂) f k l x := by
  have hΩ := (isOpen_euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁).prod
    (isOpen_euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂)
  have hΩ' : IsOpen (Prod.swap ⁻¹' (euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
      euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂)) := hΩ.preimage continuous_swap
  have hA : euclideanClosedAnnulus 0 u₁ U₁ ×ˢ euclideanClosedAnnulus 0 u₂ U₂ ⊆
      euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
        euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂ :=
    prod_mono (euclideanClosedAnnulus_subset_euclideanAnnulus hu₁ hU₁)
      (euclideanClosedAnnulus_subset_euclideanAnnulus hu₂ hU₂)
  have hA' : euclideanClosedAnnulus 0 u₂ U₂ ×ˢ euclideanClosedAnnulus 0 u₁ U₁ ⊆
      Prod.swap ⁻¹' (euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
        euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂) := fun y hy => hA ⟨hy.2, hy.1⟩
  have hf' := hf.swap
  have hc' : ContinuousOn (f ∘ Prod.swap) (Prod.swap ⁻¹' (euclideanAnnulus
      (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂)) :=
    hc.comp continuous_swap.continuousOn fun y hy => hy
  have hu₁0 : 0 < u₁ := hr₁.trans hu₁
  have hu₂0 : 0 < u₂ := hr₂.trans hu₂
  set s₁ := (2 * u₁ + U₁) / 3
  set S₁ := (u₁ + 2 * U₁) / 3
  set s₂ := (2 * u₂ + U₂) / 3
  set S₂ := (u₂ + 2 * U₂) / 3
  have hs₁ : u₁ < s₁ := by simp only [s₁]; linarith
  have hS₁ : S₁ < U₁ := by simp only [S₁]; linarith
  have hsS₁ : s₁ < S₁ := by simp only [s₁, S₁]; linarith
  have hs₂ : u₂ < s₂ := by simp only [s₂]; linarith
  have hS₂ : S₂ < U₂ := by simp only [S₂]; linarith
  have hsS₂ : s₂ < S₂ := by simp only [s₂, S₂]; linarith
  obtain ⟨C, q₁, q₂, hC, hq₁, hq₁1, hq₂, hq₂1, hT⟩ := exists_norm_sepLaurentTerm_le ha hb ρ₁ ρ₂
    hu₁0 hs₁ hsS₁.le hS₁ hu₂0 hs₂ hsS₂.le hS₂ (hc.mono hA)
  obtain ⟨C', q₂', q₁', hC', hq₂', hq₂1', hq₁', hq₁1', hT'⟩ := exists_norm_sepLaurentTerm_le hb ha ρ₂ ρ₁
    hu₂0 hs₂ hsS₂.le hS₂ hu₁0 hs₁ hsS₁.le hS₁ (hc'.mono hA')
  have hsum : ∀ {C q₁ q₂ : ℝ}, 0 ≤ C → 0 ≤ q₁ → q₁ < 1 → 0 ≤ q₂ → q₂ < 1 →
      Summable fun p : ℕ × ℕ => C * q₁ ^ p.1 * q₂ ^ p.2 := fun hC hq₁ hq₁1 hq₂ hq₂1 =>
    ((summable_geometric_of_lt_one hq₁ hq₁1).mul_left _).mul_of_nonneg
      (summable_geometric_of_lt_one hq₂ hq₂1) (fun k => by positivity) fun l => by positivity
  refine eq_of_shell_expansions (by omega) (by omega)
    (T := fun ε₁ ε₂ => sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ u₁ U₁) (shellRad ε₂ u₂ U₂) f)
    (T' := fun ε₁ ε₂ => sepLaurentTermSwap ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ u₁ U₁) (shellRad ε₂ u₂ U₂) f)
    (hu₁0.trans hs₁) hsS₁ (hu₂0.trans hs₂) hsS₂
    (fun ε₁ ε₂ k l t₁ t₂ x ht₁ ht₂ hx₁ hx₂ => sepLaurentTerm_smul ha hb ρ₁ ρ₂ ε₁ ε₂ _ _ f k l ht₁ ht₂
      hx₁ hx₂)
    (fun ε₁ ε₂ k l t₁ t₂ x ht₁ ht₂ hx₁ hx₂ => by
      have h := sepLaurentTerm_smul hb ha ρ₂ ρ₁ ε₂ ε₁ (shellRad ε₂ u₂ U₂) (shellRad ε₁ u₁ U₁)
        (f ∘ Prod.swap) l k (x := x.swap) ht₂ ht₁ hx₂ hx₁
      simp only [Prod.fst_swap, Prod.snd_swap] at h
      simp only [sepLaurentTermSwap, Prod.swap_prod_mk]
      rw [h, mul_comm])
    (hsum hC hq₁ hq₁1 hq₂ hq₂1) ((hsum hC' hq₂' hq₂1' hq₁' hq₁1').comp_injective
      (Equiv.prodComm ℕ ℕ).injective)
    (fun ε₁ ε₂ p x h1 h2 h3 h4 => hT ε₁ ε₂ p.1 p.2 x h1.le h2.le h3.le h4.le)
    (fun ε₁ ε₂ p x h1 h2 h3 h4 => hT' ε₂ ε₁ p.2 p.1 x.swap h3.le h4.le h1.le h2.le)
    (fun x h1 h2 h3 h4 => ?_) ε₁ ε₂ k l x hx₁ hx₂
  have hxu₁ : x.1 ∈ euclideanAnnulus 0 u₁ U₁ := mem_euclideanAnnulus_zero.2
    ⟨hs₁.trans h1, h2.trans hS₁⟩
  have hxu₂ : x.2 ∈ euclideanAnnulus 0 u₂ U₂ := mem_euclideanAnnulus_zero.2
    ⟨hs₂.trans h3, h4.trans hS₂⟩
  have e1 := (hasSum_sepLaurentTerm ha hb ρ₁ ρ₂ hu₁0 hu₂0 hxu₁ hxu₂ hΩ hA hf (hc.mono hA)).2
  have e2 := (hasSum_sepLaurentTerm hb ha ρ₂ ρ₁ hu₂0 hu₁0 (x := x.swap) hxu₂ hxu₁ hΩ' hA' hf'
    (hc'.mono hA')).2
  simp only [Function.comp_apply, Prod.swap_swap] at e2
  rw [← e1, e2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε₁ _ => Finset.sum_congr rfl fun ε₂ _ => ?_
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  rfl

end Independence

/-! ## The Laurent series on a product of shells -/

section Shell

variable {a b : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem coordPartial_congr_of_eventuallyEq {m : ℕ} {g g' : EuclideanPoint m → W}
    {x : EuclideanPoint m} (h : g =ᶠ[𝓝 x] g') (i : Fin m) :
    coordPartial i g x = coordPartial i g' x := by
  unfold coordPartial
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : Continuous fun t : ℝ => Function.update x i t := continuous_const.update i continuous_id
  have ht : Tendsto (fun t : ℝ => Function.update x i t) (𝓝 (x i)) (𝓝 x) := by
    simpa using hc.tendsto (x i)
  exact ht.eventually h

omit [FiniteDimensional ℝ W] in
theorem actDirac_congr_of_eventuallyEq {m : ℕ} (ρ : EuclideanCliffordAlgebra m →ₐ[ℝ] Module.End ℝ W)
    {g g' : EuclideanPoint m → W} {x : EuclideanPoint m} (h : g =ᶠ[𝓝 x] g') :
    actDirac ρ g x = actDirac ρ g' x := by
  unfold actDirac
  simp only [coordPartial_congr_of_eventuallyEq h]

theorem standardBasisVector_zero_ne_zero (n : ℕ) :
    (standardBasisVector 0 : EuclideanPoint (n + 1)) ≠ 0 := fun h => by
  simpa [standardBasisVector] using congrFun h 0

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- **From the cone to the domains of the terms**: two functions homogeneous in each block for all
real scalings where `ε = true`, equal off `{x₁ = 0} ∪ {x₂ = 0}`, are equal on
`shellDom ε₁ × shellDom ε₂`. -/
theorem eq_on_shellDom_of_eq {T T' : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {ε₁ ε₂ : Bool} {d₁ d₂ : ℤ} [Module ℝ W]
    (h₁ : ε₁ = true → ∀ (t : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      T (t • x.1, x.2) = t ^ d₁ • T x)
    (h₁' : ε₁ = true → ∀ (t : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      T' (t • x.1, x.2) = t ^ d₁ • T' x)
    (h₂ : ε₂ = true → ∀ (t : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      T (x.1, t • x.2) = t ^ d₂ • T x)
    (h₂' : ε₂ = true → ∀ (t : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      T' (x.1, t • x.2) = t ^ d₂ • T' x)
    (hcone : ∀ x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1), x.1 ≠ 0 → x.2 ≠ 0 →
      T x = T' x) :
    ∀ x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1), x.1 ∈ shellDom (a + 1) ε₁ →
      x.2 ∈ shellDom (b + 1) ε₂ → T x = T' x := by
  have hA : ∀ x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1), x.1 ∈ shellDom (a + 1) ε₁ →
      x.2 ≠ 0 → T x = T' x := by
    rintro ⟨x₁, x₂⟩ hx₁ hx₂
    by_cases h0 : x₁ = 0
    · have hε : ε₁ = true := by
        by_contra hε
        exact (mem_shellDom.1 hx₁) (by simpa using hε) h0
      have e := h₁ hε 0 (standardBasisVector 0, x₂)
      have e' := h₁' hε 0 (standardBasisVector 0, x₂)
      simp only [zero_smul] at e e'
      rw [h0, e, e', hcone (standardBasisVector 0, x₂) (standardBasisVector_zero_ne_zero a) hx₂]
    · exact hcone _ h0 hx₂
  rintro ⟨x₁, x₂⟩ hx₁ hx₂
  by_cases h0 : x₂ = 0
  · have hε : ε₂ = true := by
      by_contra hε
      exact (mem_shellDom.1 hx₂) (by simpa using hε) h0
    have e := h₂ hε 0 (x₁, standardBasisVector 0)
    have e' := h₂' hε 0 (x₁, standardBasisVector 0)
    simp only [zero_smul] at e e'
    rw [h0, e, e', hA (x₁, standardBasisVector 0) hx₁ (standardBasisVector_zero_ne_zero b)]
  · exact hA _ hx₁ h0

/-- The terms of the Laurent series on the product of the shells `rⱼ < |xⱼ| < Rⱼ`, through the spheres
of radii `(2rⱼ + Rⱼ)/3` (`ε = false`) and `(rⱼ + 2Rⱼ)/3` (`ε = true`); any radii in `(rⱼ, Rⱼ)` give the
same terms (`sepLaurentTerm_radius_eq`). -/
def sepLaurentShellTerm (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (r₁ R₁ r₂ R₂ : ℝ)
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) (ε₁ ε₂ : Bool) (k l : ℕ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) : W :=
  sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ ((2 * r₁ + R₁) / 3) ((r₁ + 2 * R₁) / 3))
    (shellRad ε₂ ((2 * r₂ + R₂) / 3) ((r₂ + 2 * R₂) / 3)) f k l x

/-- **The Laurent series of a separately monogenic function on a product of shells**
[BP86, Theorem 3.1, p. 50, for two actions], blocks of dimension at least `2`: for `f` separately
monogenic and continuous on `A = {r₁ < |x₁| < R₁} × {r₂ < |x₂| < R₂}`, `0 < rⱼ`, the terms
`T_{ε₁ε₂}(k, l)` (`sepLaurentShellTerm`) are separately monogenic on `shellDom ε₁ × shellDom ε₂`
(everywhere in a block with `εⱼ = true`, off its origin otherwise), homogeneous of degree
`(d₁(ε₁, k), d₂(ε₂, l))`, `dⱼ(true, k) = k`, `dⱼ(false, k) = −(mⱼ + k)`
(`sepLaurentTerm_smul_fst`, `sepLaurentTerm_smul_snd`), dominated on every compact subset of `A` by a
summable bound, and `f = ∑_{ε₁, ε₂} ∑_{(k,l)} T_{ε₁ε₂}(k, l)` on `A`. -/
theorem sepLaurentShellTerm_spec (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {r₁ R₁ r₂ R₂ : ℝ}
    (hr₁ : 0 < r₁) (h₁ : r₁ < R₁) (hr₂ : 0 < r₂) (h₂ : r₂ < R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂))
    (hc : ContinuousOn f (euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂)) :
    (∀ ε₁ ε₂ k l, IsSeparatelyMonogenicPairOn ρ₁ ρ₂ (sepLaurentShellTerm ρ₁ ρ₂ r₁ R₁ r₂ R₂ f ε₁ ε₂ k l)
      (shellDom (a + 1) ε₁ ×ˢ shellDom (b + 1) ε₂)) ∧
    (∀ K ⊆ euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂, IsCompact K →
      ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ ε₁ ε₂ (p : ℕ × ℕ), ∀ z ∈ K,
        ‖sepLaurentShellTerm ρ₁ ρ₂ r₁ R₁ r₂ R₂ f ε₁ ε₂ p.1 p.2 z‖ ≤ M p) ∧
    ∀ z ∈ euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂,
      (∀ ε₁ ε₂, Summable fun p : ℕ × ℕ => sepLaurentShellTerm ρ₁ ρ₂ r₁ R₁ r₂ R₂ f ε₁ ε₂ p.1 p.2 z) ∧
      f z = ∑ ε₁, ∑ ε₂, ∑' p : ℕ × ℕ, sepLaurentShellTerm ρ₁ ρ₂ r₁ R₁ r₂ R₂ f ε₁ ε₂ p.1 p.2 z := by
  have hΩ := (isOpen_euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁).prod
    (isOpen_euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂)
  set u₁ := (2 * r₁ + R₁) / 3
  set U₁ := (r₁ + 2 * R₁) / 3
  set u₂ := (2 * r₂ + R₂) / 3
  set U₂ := (r₂ + 2 * R₂) / 3
  have hu₁ : r₁ < u₁ := by simp only [u₁]; linarith
  have huU₁ : u₁ < U₁ := by simp only [u₁, U₁]; linarith
  have hU₁ : U₁ < R₁ := by simp only [U₁]; linarith
  have hu₂ : r₂ < u₂ := by simp only [u₂]; linarith
  have huU₂ : u₂ < U₂ := by simp only [u₂, U₂]; linarith
  have hU₂ : U₂ < R₂ := by simp only [U₂]; linarith
  have hA : euclideanClosedAnnulus 0 u₁ U₁ ×ˢ euclideanClosedAnnulus 0 u₂ U₂ ⊆
      euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
        euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂ :=
    prod_mono (euclideanClosedAnnulus_subset_euclideanAnnulus hu₁ hU₁)
      (euclideanClosedAnnulus_subset_euclideanAnnulus hu₂ hU₂)
  have hcone : ∀ z ∈ euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
      euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    rintro z ⟨hz₁, hz₂⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (mem_euclideanAnnulus_zero.1 hz₁).1
      rw [h] at this; simp [euclideanNorm, euclideanNormSq] at this; linarith
    · have := (mem_euclideanAnnulus_zero.1 hz₂).1
      rw [h] at this; simp [euclideanNorm, euclideanNormSq] at this; linarith
  refine ⟨fun ε₁ ε₂ k l => ?_, fun K hK hKc => ?_, fun z hz => ?_⟩
  · -- separately monogenic
    have hF := continuous_sphere_prod_shell (ε₁ := ε₁) (ε₂ := ε₂) (hr₁.trans hu₁) huU₁
      (hr₂.trans hu₂) huU₂ (hc.mono hA)
    have hFs : Continuous fun q : unitSphere (b + 1) × unitSphere (a + 1) =>
        (f ∘ Prod.swap) (0 + shellRad ε₂ u₂ U₂ • euclideanSpaceEquiv (b + 1) q.1,
          0 + shellRad ε₁ u₁ U₁ • euclideanSpaceEquiv (a + 1) q.2) :=
      hF.comp continuous_swap
    have hfst := sepLaurentTerm_fst ha ρ₁ ρ₂ ε₁ ε₂ (shellRad_pos (hr₁.trans hu₁) huU₁)
      (shellRad_pos (hr₂.trans hu₂) huU₂) hF k l
    have hsnd := fun y₁ => sepLaurentTerm_fst hb ρ₂ ρ₁ ε₂ ε₁
      (shellRad_pos (hr₂.trans hu₂) huU₂) (shellRad_pos (hr₁.trans hu₁) huU₁) hFs l k y₁
    have heq : ∀ x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1), x.1 ∈ shellDom (a + 1) ε₁ →
        x.2 ∈ shellDom (b + 1) ε₂ → sepLaurentShellTerm ρ₁ ρ₂ r₁ R₁ r₂ R₂ f ε₁ ε₂ k l x =
          sepLaurentTermSwap ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ u₁ U₁) (shellRad ε₂ u₂ U₂) f k l x := by
      refine eq_on_shellDom_of_eq (d₁ := shellDeg a ε₁ k) (d₂ := shellDeg b ε₂ l)
        (fun hε t x => sepLaurentTerm_smul_fst ha ρ₁ ρ₂ ε₁ ε₂ _ _ f k l (x := x)
          fun h => by simp [hε] at h)
        (fun hε t x => ?_)
        (fun hε t x => sepLaurentTerm_smul_snd hb ρ₁ ρ₂ ε₁ ε₂ _ _ f k l (x := x)
          fun h => by simp [hε] at h)
        (fun hε t x => ?_)
        (fun x hx₁ hx₂ => sepLaurentTerm_eq_swap ha hb ρ₁ ρ₂ hr₁ hr₂ hu₁ huU₁ hU₁ hu₂ huU₂ hU₂
          hf hc ε₁ ε₂ k l x hx₁ hx₂)
      · have h := sepLaurentTerm_smul_snd ha ρ₂ ρ₁ ε₂ ε₁ (shellRad ε₂ u₂ U₂) (shellRad ε₁ u₁ U₁)
          (f ∘ Prod.swap) l k (t := t) (x := x.swap) fun h => by simp [hε] at h
        simpa [sepLaurentTermSwap] using h
      · have h := sepLaurentTerm_smul_fst hb ρ₂ ρ₁ ε₂ ε₁ (shellRad ε₂ u₂ U₂) (shellRad ε₁ u₁ U₁)
          (f ∘ Prod.swap) l k (t := t) (x := x.swap) fun h => by simp [hε] at h
        simpa [sepLaurentTermSwap] using h
    refine ⟨fun y₂ => ?_, fun y₁ => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · exact (hfst y₂).1.mono fun y₁ hy₁ => hy₁.1
    · by_cases hy₁ : y₁ ∈ shellDom (a + 1) ε₁
      · refine ((hsnd y₁).1.congr fun y₂ hy₂ => ?_).mono fun y₂ hy₂ => hy₂.2
        exact heq (y₁, y₂) hy₁ hy₂
      · have he : {y₂ | (y₁, y₂) ∈ shellDom (a + 1) ε₁ ×ˢ shellDom (b + 1) ε₂} = ∅ :=
          eq_empty_of_forall_notMem fun y₂ hy₂ => hy₁ hy₂.1
        rw [he]
        exact contDiffOn_empty
    · exact (hfst y.2).2 y.1 hy.1
    · have hev : (fun y₂ => sepLaurentShellTerm ρ₁ ρ₂ r₁ R₁ r₂ R₂ f ε₁ ε₂ k l (y.1, y₂)) =ᶠ[𝓝 y.2]
          fun y₂ => sepLaurentTerm ρ₂ ρ₁ ε₂ ε₁ (shellRad ε₂ u₂ U₂) (shellRad ε₁ u₁ U₁)
            (f ∘ Prod.swap) l k (y₂, y.1) := by
        filter_upwards [(isOpen_shellDom (b + 1) ε₂).mem_nhds hy.2] with y₂ hy₂
        exact heq (y.1, y₂) hy.1 hy₂
      rw [actDirac_congr_of_eventuallyEq ρ₂ hev]
      exact (hsnd y.1).2 y.2 hy.2
  · -- normal convergence on compact sets
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, summable_zero, fun _ _ _ z hz => by rw [hKe] at hz; exact hz.elim⟩
    have hn₁ : ContinuousOn (fun z : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) =>
        euclideanNorm z.1) K := (continuous_euclideanNorm.comp continuous_fst).continuousOn
    have hn₂ : ContinuousOn (fun z : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) =>
        euclideanNorm z.2) K := (continuous_euclideanNorm.comp continuous_snd).continuousOn
    obtain ⟨z₁, hz₁K, hz₁⟩ := hKc.exists_isMinOn hKne hn₁
    obtain ⟨Z₁, hZ₁K, hZ₁⟩ := hKc.exists_isMaxOn hKne hn₁
    obtain ⟨z₂, hz₂K, hz₂⟩ := hKc.exists_isMinOn hKne hn₂
    obtain ⟨Z₂, hZ₂K, hZ₂⟩ := hKc.exists_isMaxOn hKne hn₂
    set s₁ := euclideanNorm z₁.1
    set S₁ := euclideanNorm Z₁.1
    set s₂ := euclideanNorm z₂.2
    set S₂ := euclideanNorm Z₂.2
    have hs₁ : r₁ < s₁ := (mem_euclideanAnnulus_zero.1 (hK hz₁K).1).1
    have hS₁ : S₁ < R₁ := (mem_euclideanAnnulus_zero.1 (hK hZ₁K).1).2
    have hs₂ : r₂ < s₂ := (mem_euclideanAnnulus_zero.1 (hK hz₂K).2).1
    have hS₂ : S₂ < R₂ := (mem_euclideanAnnulus_zero.1 (hK hZ₂K).2).2
    have hsS₁ : s₁ ≤ S₁ := hz₁ hZ₁K
    have hsS₂ : s₂ ≤ S₂ := hz₂ hZ₂K
    set v₁ := (r₁ + s₁) / 2
    set V₁ := (S₁ + R₁) / 2
    set v₂ := (r₂ + s₂) / 2
    set V₂ := (S₂ + R₂) / 2
    have hv₁ : r₁ < v₁ := by simp only [v₁]; linarith
    have hvs₁ : v₁ < s₁ := by simp only [v₁]; linarith
    have hSV₁ : S₁ < V₁ := by simp only [V₁]; linarith
    have hV₁ : V₁ < R₁ := by simp only [V₁]; linarith
    have hv₂ : r₂ < v₂ := by simp only [v₂]; linarith
    have hvs₂ : v₂ < s₂ := by simp only [v₂]; linarith
    have hSV₂ : S₂ < V₂ := by simp only [V₂]; linarith
    have hV₂ : V₂ < R₂ := by simp only [V₂]; linarith
    have hB : euclideanClosedAnnulus 0 v₁ V₁ ×ˢ euclideanClosedAnnulus 0 v₂ V₂ ⊆
        euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
          euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂ :=
      prod_mono (euclideanClosedAnnulus_subset_euclideanAnnulus hv₁ hV₁)
        (euclideanClosedAnnulus_subset_euclideanAnnulus hv₂ hV₂)
    obtain ⟨C, q₁, q₂, hC, hq₁, hq₁1, hq₂, hq₂1, hT⟩ := exists_norm_sepLaurentTerm_le ha hb ρ₁ ρ₂
      (hr₁.trans hv₁) hvs₁ hsS₁ (hSV₁) (hr₂.trans hv₂) hvs₂ hsS₂ hSV₂ (hc.mono hB)
    refine ⟨fun p => C * q₁ ^ p.1 * q₂ ^ p.2, ((summable_geometric_of_lt_one hq₁ hq₁1).mul_left _
      ).mul_of_nonneg (summable_geometric_of_lt_one hq₂ hq₂1) (fun k => by positivity)
      (fun l => by positivity), fun ε₁ ε₂ p z hz => ?_⟩
    obtain ⟨hz₁0, hz₂0⟩ := hcone z (hK hz)
    rw [sepLaurentShellTerm, sepLaurentTerm_radius_eq ha hb ρ₁ ρ₂ hr₁ hr₂ hu₁ huU₁ hU₁ hv₁
      (hvs₁.trans_le (hsS₁.trans hSV₁.le)) hV₁ hu₂ huU₂ hU₂ hv₂
      (hvs₂.trans_le (hsS₂.trans hSV₂.le)) hV₂ hf hc ε₁ ε₂ p.1 p.2 z hz₁0 hz₂0]
    exact hT ε₁ ε₂ p.1 p.2 z (hz₁ hz) (hZ₁ hz) (hz₂ hz) (hZ₂ hz)
  · -- the expansion
    obtain ⟨hz₁0, hz₂0⟩ := hcone z hz
    obtain ⟨hz₁r, hz₁R⟩ := mem_euclideanAnnulus_zero.1 hz.1
    obtain ⟨hz₂r, hz₂R⟩ := mem_euclideanAnnulus_zero.1 hz.2
    set v₁ := (r₁ + euclideanNorm z.1) / 2
    set V₁ := (euclideanNorm z.1 + R₁) / 2
    set v₂ := (r₂ + euclideanNorm z.2) / 2
    set V₂ := (euclideanNorm z.2 + R₂) / 2
    have hv₁ : r₁ < v₁ := by simp only [v₁]; linarith
    have hV₁ : V₁ < R₁ := by simp only [V₁]; linarith
    have hv₂ : r₂ < v₂ := by simp only [v₂]; linarith
    have hV₂ : V₂ < R₂ := by simp only [V₂]; linarith
    have hvV₁ : v₁ < V₁ := by simp only [v₁, V₁]; linarith
    have hvV₂ : v₂ < V₂ := by simp only [v₂, V₂]; linarith
    have hB : euclideanClosedAnnulus 0 v₁ V₁ ×ˢ euclideanClosedAnnulus 0 v₂ V₂ ⊆
        euclideanAnnulus (0 : EuclideanPoint (a + 1)) r₁ R₁ ×ˢ
          euclideanAnnulus (0 : EuclideanPoint (b + 1)) r₂ R₂ :=
      prod_mono (euclideanClosedAnnulus_subset_euclideanAnnulus hv₁ hV₁)
        (euclideanClosedAnnulus_subset_euclideanAnnulus hv₂ hV₂)
    have h := hasSum_sepLaurentTerm ha hb ρ₁ ρ₂ (hr₁.trans hv₁) (hr₂.trans hv₂) (x := z)
      (mem_euclideanAnnulus_zero.2 ⟨by simp only [v₁]; linarith, by simp only [V₁]; linarith⟩)
      (mem_euclideanAnnulus_zero.2 ⟨by simp only [v₂]; linarith, by simp only [V₂]; linarith⟩)
      hΩ hB hf (hc.mono hB)
    have hrw : ∀ ε₁ ε₂ (p : ℕ × ℕ), sepLaurentShellTerm ρ₁ ρ₂ r₁ R₁ r₂ R₂ f ε₁ ε₂ p.1 p.2 z =
        sepLaurentTerm ρ₁ ρ₂ ε₁ ε₂ (shellRad ε₁ v₁ V₁) (shellRad ε₂ v₂ V₂) f p.1 p.2 z :=
      fun ε₁ ε₂ p => sepLaurentTerm_radius_eq ha hb ρ₁ ρ₂ hr₁ hr₂ hu₁ huU₁ hU₁ hv₁ hvV₁ hV₁ hu₂
        huU₂ hU₂ hv₂ hvV₂ hV₂ hf hc ε₁ ε₂ p.1 p.2 z hz₁0 hz₂0
    simp only [hrw]
    exact h

end Shell

end CliffordAnalysis
