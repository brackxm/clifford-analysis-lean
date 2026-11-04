/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialODE
public import CliffordAnalysis.Hardy.DiracEigenHardy
public import CliffordAnalysis.Spherical.CauchyKernelSingularity
public import CliffordAnalysis.FunctionTheory.DiracEigenBergman

/-!
# Cauchy's formula for eigenfunctions of the Dirac operator

For real `μ`, Cauchy's formula for `D f = μ f` on `ℝ^{n+1}`, `n ≥ 1`, and the bounded point
evaluation on the Hardy module `H²_μ(B(1))` of [BVAbv], without Bessel functions.

* **The kernel.**  For `g` a solution of the radial Helmholtz equation `g'' + (n/r) g' + μ² g = 0`
  (`ClassicalAnalysis.exists_radial_singular`), the kernel `K(y) = (g'(r)/r) y − μ g(r)`, `r = |y|`
  (`eigenKernel`), satisfies `K D = −μ K` off the origin (`smoothRightDirac_eigenKernel`): the
  coefficients' derivatives form a symmetric matrix, whose contraction with `eⱼeᵢ` is `−` its trace
  `r φ' + (n + 1) φ = g'' + (n/r) g'`, `φ = g'/r`; and `K` is `C¹` where `g` solves
  (`cliffordContDiffOn_eigenKernel`).
* **Cauchy's formula** (`smul_cliffordCoordinates_eq_ballFluxMul_eigenKernel`):
  `σ f(t) = ∫_{|y−c|=R} K(y − t) dσ_y f(y)`, `σ` the area of the unit sphere.  The Stokes integrand
  `(K D) f + K (D f) = −μ K f + μ K f` vanishes off `t`, so the flux through `|y − c| = R` is the
  flux through any small sphere around `t` (`ballFluxMul_eq_ballFluxMul_of_stokes_eq_zero`, a
  smooth cutoff vanishing near `t`); there `K(ρω) ω = −g'(ρ) − μ g(ρ) ω`
  (`eigenKernel_smul_mul`), so the flux is `−ρⁿ g'(ρ) ∫ f(t + ρω) − μ ρⁿ g(ρ) ∫ ω f(t + ρω)`
  (`ballFluxMul_eigenKernel_sub`), which tends to `σ f(t)` with `ρⁿ g'(ρ) → −1`, `ρⁿ g(ρ) → 0`.
* **Point evaluation on `H²_μ`** (`exists_norm_le_diracEigenHardyNorm`, [BVAbv, Theorem 2.1,
  Corollary 2.1]): on the spheres `|y| = r → 1`, the kernel is bounded on the annulus
  `(1 − s)/2 ≤ |z| ≤ 1 + s` for `|t| ≤ s < 1`, and `∫ |f(rω)| ≤ √σ ‖f_r‖`, so
  `|f(t)| ≤ C ‖f_r‖ → C ‖f‖`.  For `m ≥ 2` in the paper's `ℝᵐ`
  (`exists_norm_le_diracEigenHardyNorm_of_mem_ball`, `exists_norm_le_diracEigenHardyNorm_of_isCompact`).

The paper's kernel is `E_λ`, built from Bessel functions of the second kind; here the radial
factor is the solution of the radial equation constructed in `ClassicalAnalysis/RadialODE.lean`.

The paper's own statements: `Literature/BrackxVanAcker1993BoundaryValues.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## The kernel -/

/-- The coefficients of the kernel: `−μ g(r)` on `1`, `(g'(r)/r) yⱼ` on `eⱼ`. -/
def eigenKernelCoef (μ : ℝ) (g g' : ℝ → ℝ) : Option (Fin (n + 1)) → EuclideanPoint (n + 1) → ℝ
  | none, y => -(μ * g (euclideanNorm y))
  | some j, y => g' (euclideanNorm y) / euclideanNorm y * y j

/-- The basis `1, e₀, …, eₙ` of the paravectors. -/
def eigenKernelBasis : Option (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)
  | none => 1
  | some j => ιₙ (standardBasisVector j)

/-- **The kernel** `K(y) = (g'(r)/r) y − μ g(r)`, `r = |y|`. -/
def eigenKernel (μ : ℝ) (g g' : ℝ → ℝ) (y : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  ∑ o, eigenKernelCoef μ g g' o y • eigenKernelBasis o

/-- `|y|` along the `i`-th coordinate line has derivative `yᵢ/|y|`. -/
theorem hasDerivAt_euclideanNorm_update {y : EuclideanPoint (n + 1)} (hy : y ≠ 0)
    (i : Fin (n + 1)) :
    HasDerivAt (fun t : ℝ => euclideanNorm (Function.update y i t)) (y i / euclideanNorm y)
      (y i) := by
  have h := (hasDerivAt_euclideanNormSq_update y i).sqrt (by
    rw [Function.update_eq_self]; exact euclideanNormSq_ne_zero hy)
  rw [Function.update_eq_self] at h
  have h' : HasDerivAt (fun t : ℝ => euclideanNorm (Function.update y i t))
      (2 * y i / (2 * Real.sqrt (euclideanNormSq y))) (y i) := h
  convert h' using 1
  show y i / Real.sqrt (euclideanNormSq y) = _
  have hs : Real.sqrt (euclideanNormSq y) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne (euclideanNormSq_nonneg y)
      (euclideanNormSq_ne_zero hy).symm)).ne'
  field_simp

theorem euclideanNorm_pos_of_ne {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) : 0 < euclideanNorm y :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (euclideanNormSq_nonneg y) (euclideanNormSq_ne_zero hy).symm)

theorem sum_sq_eq_euclideanNorm_sq (y : EuclideanPoint (n + 1)) :
    ∑ j, y j ^ 2 = euclideanNorm y ^ 2 := by
  rw [sq_euclideanNorm, euclideanNormSq]

/-- **`K D = −μ K`** off the origin, for `g'' + (n/r) g' + μ² g = 0` at `r = |y|`. -/
theorem smoothRightDirac_eigenKernel {μ : ℝ} {g g' : ℝ → ℝ} {y : EuclideanPoint (n + 1)}
    (hy : y ≠ 0) (hg : HasDerivAt g (g' (euclideanNorm y)) (euclideanNorm y))
    (hg' : HasDerivAt g' (-(n / euclideanNorm y) * g' (euclideanNorm y) -
      μ ^ 2 * g (euclideanNorm y)) (euclideanNorm y)) :
    smoothRightDirac (eigenKernel μ g g') y = -(μ • eigenKernel μ g g' y) := by
  set r := euclideanNorm y with hr
  have hr0 : 0 < r := euclideanNorm_pos_of_ne hy
  set g2 := -(n / r) * g' r - μ ^ 2 * g r with hg2
  -- `φ = g'/r` and its derivative
  set φ' := (g2 * r - g' r) / r ^ 2 with hφ'
  have hφ : HasDerivAt (fun s => g' s / s) φ' r := by
    refine (hg'.div (hasDerivAt_id' r) hr0.ne').congr_deriv ?_
    rw [hφ']; ring
  -- the line derivatives of the coefficients
  set c : Fin (n + 1) → Option (Fin (n + 1)) → ℝ := fun i o => match o with
    | none => -(μ * (g' r * (y i / r)))
    | some j => φ' * (y i / r) * y j + g' r / r * standardBasisVector i j with hc
  have hline : ∀ i o, HasDerivAt (fun t : ℝ => eigenKernelCoef μ g g' o (Function.update y i t))
      (c i o) (y i) := by
    intro i o
    have hN := hasDerivAt_euclideanNorm_update hy i
    have hN' : HasDerivAt (fun t : ℝ => euclideanNorm (Function.update y i t)) (y i / r) (y i) :=
      hN
    have hupd : euclideanNorm (Function.update y i (y i)) = r := by rw [Function.update_eq_self]
    cases o with
    | none =>
      have h := ((hg.comp_of_eq (y i) hN' hupd.symm).const_mul μ).neg
      exact h
    | some j =>
      have h1 := hφ.comp_of_eq (y i) hN' hupd.symm
      have h2 := h1.mul (hasDerivAt_update_apply y i j)
      exact h2.congr_deriv (by simp only [Function.comp_apply, Function.update_eq_self]; rfl)
  have hpart : ∀ i, smoothPartial i (eigenKernel μ g g') y = ∑ o, c i o • eigenKernelBasis o :=
    fun i => smoothPartial_sum_smul_apply i y (eigenKernelCoef μ g g') (c i) eigenKernelBasis
      (hline i)
  -- assemble
  set e : Fin (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun i => ιₙ (standardBasisVector i)
    with he
  have hsym := (standardCliffordFrame (n + 1)).sum_smul_mul_of_symm
    (fun j i => φ' * (y i / r) * y j + g' r / r * standardBasisVector i j) fun i j => by
      simp only [standardBasisVector, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; ring
      · simp [hij, Ne.symm hij]; ring
  have htrace : ∑ i, (φ' * (y i / r) * y i + g' r / r * standardBasisVector i i) =
      -(μ ^ 2 * g r) := by
    have h1 : ∑ i, φ' * (y i / r) * y i = φ' * r := by
      have : ∑ i, φ' * (y i / r) * y i = φ' / r * ∑ i, y i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [this, sum_sq_eq_euclideanNorm_sq, ← hr]
      field_simp
    have h2 : ∑ i : Fin (n + 1), g' r / r * standardBasisVector i i = (n + 1) * (g' r / r) := by
      simp [standardBasisVector, Finset.sum_const]
    rw [Finset.sum_add_distrib, h1, h2, hφ', hg2]
    field_simp
    ring
  have expand : smoothRightDirac (eigenKernel μ g g') y =
      (∑ i, c i none • e i) + ∑ j, ∑ i, c i (some j) • (e j * e i) := by
    unfold smoothRightDirac
    simp only [hpart, Fintype.sum_option, eigenKernelBasis, add_mul, Finset.sum_mul, smul_mul_assoc,
      one_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => c i (some j) • (e j * e i))]
  have hsym' : ∑ j, ∑ i, c i (some j) • (e j * e i) = (μ ^ 2 * g r) • 1 := by
    have h := hsym
    rw [htrace, map_neg, neg_neg, Algebra.algebraMap_eq_smul_one] at h
    exact h
  rw [expand, hsym']
  unfold eigenKernel
  simp only [Fintype.sum_option, eigenKernelCoef, eigenKernelBasis, ← hr]
  rw [smul_add, neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib,
    add_comm (∑ i, c i none • e i)]
  congr 1
  · rw [smul_smul, ← neg_smul]; congr 1; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc, he]
    rw [smul_smul, ← neg_smul]; congr 1; ring

/-! ## Translation and smoothness -/

theorem smoothRightDirac_comp_sub_const (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (a x : EuclideanPoint (n + 1)) :
    smoothRightDirac (fun y => f (y - a)) x = smoothRightDirac f (x - a) := by
  simp only [smoothRightDirac, smoothPartial_comp_sub_const]

theorem contDiffAt_euclideanNorm_of_ne {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k euclideanNorm y :=
  contDiff_euclideanNormSq.contDiffAt.sqrt (euclideanNormSq_ne_zero hy)

/-- A function with a derivative on an open interval that is differentiable there is `C¹`. -/
theorem contDiffOn_one_of_hasDerivAt {a b : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ r ∈ Ioo a b, HasDerivAt g (g' r) r) (hc : ContinuousOn g' (Ioo a b)) :
    ContDiffOn ℝ 1 g (Ioo a b) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun r hr => (hd r hr).differentiableAt.differentiableWithinAt, ?_⟩
  exact hc.congr fun r hr => by
    rw [derivWithin_of_isOpen isOpen_Ioo hr, (hd r hr).deriv]

/-- **The kernel is `C¹` on `0 < |y| < R`** when `g` solves the radial equation on `(0, R)`. -/
theorem cliffordContDiffOn_eigenKernel {μ R : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r ∧
      HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r) :
    CliffordContDiffOn 1 (eigenKernel (n := n) μ g g')
      {y : EuclideanPoint (n + 1) | y ≠ 0 ∧ euclideanNorm y < R} := by
  have hgc : ContDiffOn ℝ 1 g (Ioo 0 R) := contDiffOn_one_of_hasDerivAt (fun r hr => (hd r hr).1)
    fun r hr => (hd r hr).2.continuousAt.continuousWithinAt
  have hg'c : ContDiffOn ℝ 1 g' (Ioo 0 R) := contDiffOn_one_of_hasDerivAt (fun r hr => (hd r hr).2)
    (by
      intro r hr
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt g' r := (hd r hr).2.continuousAt
      have h2 : ContinuousAt g r := (hd r hr).1.continuousAt
      exact ((continuousAt_const.div continuousAt_id hr.1.ne').neg.mul h1).sub
        (continuousAt_const.mul h2))
  have hmaps : MapsTo euclideanNorm {y : EuclideanPoint (n + 1) | y ≠ 0 ∧ euclideanNorm y < R}
      (Ioo 0 R) := fun y hy => ⟨euclideanNorm_pos_of_ne hy.1, hy.2⟩
  have hN : ContDiffOn ℝ 1 euclideanNorm {y : EuclideanPoint (n + 1) | y ≠ 0 ∧ euclideanNorm y < R} :=
    fun y hy => (contDiffAt_euclideanNorm_of_ne hy.1).contDiffWithinAt
  unfold CliffordContDiffOn
  rw [Nat.cast_one]
  have hcc : cliffordCoordinates (eigenKernel μ g g') = fun y =>
      ∑ o, eigenKernelCoef μ g g' o y • euclideanCliffordCoordinateEquiv (n + 1) (eigenKernelBasis o) := by
    funext y
    simp [cliffordCoordinates_apply, eigenKernel, map_sum, map_smul]
  rw [hcc]
  refine ContDiffOn.sum fun o _ => ContDiffOn.smul_const ?_ _
  cases o with
  | none => exact ((hgc.comp hN hmaps).const_smul μ).neg
  | some j =>
    refine ((hg'c.comp hN hmaps).div hN fun y hy => (euclideanNorm_pos_of_ne hy.1).ne').mul ?_
    exact (contDiff_apply ℝ (fun _ => ℝ) j).contDiffOn

/-! ## The flux through a sphere around a single singular point -/

/-- The Stokes integrand of `χ g`, `χ f` is that of `g`, `f` where `χ = 1` nearby. -/
theorem cliffordCoordinates_stokesIntegrand_cutoff_eq {χ : EuclideanPoint (n + 1) → ℝ}
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {y : EuclideanPoint (n + 1)}
    (hχ : ∀ᶠ z in 𝓝 y, χ z = 1) :
    cliffordCoordinates (fun y => smoothRightDirac (fun y => χ y • g y) y * (χ y • f y) +
      (χ y • g y) * smoothDirac (fun y => χ y • f y) y) y =
    cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) y := by
  have hev_g : (fun y => χ y • g y) =ᶠ[𝓝 y] g := hχ.mono fun z hz => by simp [hz]
  have hev_f : (fun y => χ y • f y) =ᶠ[𝓝 y] f := hχ.mono fun z hz => by simp [hz]
  have h1 : smoothRightDirac (fun y => χ y • g y) y = smoothRightDirac g y := by
    simp only [smoothRightDirac]
    simp only [smoothPartial_congr_of_eventuallyEq _ hev_g]
  have h2 : smoothDirac (fun y => χ y • f y) y = smoothDirac f y :=
    smoothDirac_congr_of_eventuallyEq hev_f
  simp [cliffordCoordinates_apply, h1, h2, hχ.self_of_nhds]

/-- **The flux through a sphere around one singular point**: if the Stokes integrand of `g`, `f`
vanishes on a neighbourhood of `|y − c| ≤ R` minus `t`, the fluxes through `|y − c| = R` and through
`|y − t| = ρ` agree, `|y − t| ≤ ρ` inside the ball. -/
theorem ballFluxMul_eq_ballFluxMul_of_stokes_eq_zero {c t : EuclideanPoint (n + 1)} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hin : euclideanClosedBall t ρ ⊆ euclideanBall c R)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R \ {t} ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U)
    (hS : ∀ y ∈ U, smoothRightDirac g y * f y + g y * smoothDirac f y = 0) :
    ballFluxMul c R g f = ballFluxMul t ρ g f := by
  set ψ : EuclideanPoint (n + 1) → ℝ := ballCutoff t (ρ / 3) (2 * ρ / 3) with hψdef
  have hψs : ContDiff ℝ ∞ ψ := contDiff_ballCutoff _ _ _
  have hlt : ρ / 3 < 2 * ρ / 3 := by linarith
  have hnn : 0 ≤ ρ / 3 := by linarith
  set Far : Set (EuclideanPoint (n + 1)) := {y | 2 * ρ / 3 < euclideanNorm (y - t)}
  have hFar : IsOpen Far :=
    isOpen_lt continuous_const (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
  have hψ1 : ∀ y ∈ Far, ψ y = 1 := fun y hy => ballCutoff_eq_one hlt hnn (le_of_lt hy)
  have hψ0 : ∀ y ∈ euclideanBall t (ρ / 3), ψ y = 0 := fun y hy =>
    ballCutoff_eq_zero hlt hnn (le_of_lt hy)
  set W := U ∪ euclideanBall t (ρ / 3)
  have hW : IsOpen W := hU.union (isOpen_euclideanBall _ _)
  have hzero_t : euclideanNorm (t - t) = 0 := by
    rw [sub_self]; simp [euclideanNorm, euclideanNormSq]
  have hBW : euclideanClosedBall c R ⊆ W := fun y hy => by
    by_cases hyt : y = t
    · subst hyt
      refine Or.inr ?_
      show euclideanNorm (y - y) < ρ / 3
      rw [hzero_t]; linarith
    · exact Or.inl (hsub ⟨hy, hyt⟩)
  have hg' : CliffordContDiffOn 1 (fun y => ψ y • g y) W :=
    hg.cutoff_smul hψs hU (isOpen_euclideanBall _ _) hψ0
  have hf' : CliffordContDiffOn 1 (fun y => ψ y • f y) W :=
    hf.cutoff_smul hψs hU (isOpen_euclideanBall _ _) hψ0
  -- the Stokes integrand vanishes off the small ball
  have hzero : ∀ y ∈ euclideanBall c R \ euclideanBall t ρ,
      cliffordCoordinates (fun y => smoothRightDirac (fun y => ψ y • g y) y * (ψ y • f y) +
        (ψ y • g y) * smoothDirac (fun y => ψ y • f y) y) y = 0 := by
    intro y hy
    have hfar : ρ ≤ euclideanNorm (y - t) := not_lt.1 hy.2
    have hyFar : y ∈ Far := show 2 * ρ / 3 < _ by linarith
    have hyU : y ∈ U := hsub ⟨euclideanBall_subset_euclideanClosedBall c R hy.1, fun h => by
      rw [mem_singleton_iff.1 h, hzero_t] at hfar; linarith⟩
    rw [cliffordCoordinates_stokesIntegrand_cutoff_eq
      (Filter.mem_of_superset (hFar.mem_nhds hyFar) hψ1)]
    simp [cliffordCoordinates_apply, hS y hyU]
  have hsphere : ∀ (a : EuclideanPoint (n + 1)) (s : ℝ), 0 ≤ s → (∀ u : unitSphere (n + 1),
      a + s • euclideanSpaceEquiv (n + 1) u ∈ Far) →
      ballFluxMul a s g f = ballFluxMul a s (fun y => ψ y • g y) (fun y => ψ y • f y) := by
    intro a s _ h
    exact ballFluxMul_congr fun u => by simp [hψ1 _ (h u)]
  have hbig : ∀ u : unitSphere (n + 1), c + R • euclideanSpaceEquiv (n + 1) u ∈ Far := fun u => by
    show 2 * ρ / 3 < euclideanNorm (c + R • euclideanSpaceEquiv (n + 1) u - t)
    by_contra h'
    have hin' := hin (show euclideanNorm (c + R • euclideanSpaceEquiv (n + 1) u - t) ≤ ρ by linarith)
    have : euclideanNorm (c + R • euclideanSpaceEquiv (n + 1) u - c) < R := hin'
    rw [euclideanNorm_sphere_point hR.le] at this
    exact lt_irrefl R this
  have hsmall : ∀ u : unitSphere (n + 1), t + ρ • euclideanSpaceEquiv (n + 1) u ∈ Far := fun u => by
    show 2 * ρ / 3 < euclideanNorm (t + ρ • euclideanSpaceEquiv (n + 1) u - t)
    rw [euclideanNorm_sphere_point hρ.le]; linarith
  have hint : IntegrableOn (cliffordCoordinates
      (fun y => smoothRightDirac (fun y => ψ y • g y) y * (ψ y • f y) +
        (ψ y • g y) * smoothDirac (fun y => ψ y • f y) y)) (euclideanBall t ρ) :=
    (((continuousOn_stokesIntegrand hW hg' hf').mono (hin.trans
      ((euclideanBall_subset_euclideanClosedBall c R).trans hBW))).integrableOn_compact
      (isCompact_euclideanClosedBall _ _)).mono_set (euclideanBall_subset_euclideanClosedBall _ _)
  calc ballFluxMul c R g f
      = ballFluxMul c R (fun y => ψ y • g y) (fun y => ψ y • f y) := hsphere c R hR.le hbig
    _ = ∫ y in euclideanBall c R, cliffordCoordinates
          (fun y => smoothRightDirac (fun y => ψ y • g y) y * (ψ y • f y) +
            (ψ y • g y) * smoothDirac (fun y => ψ y • f y) y) y :=
        ballFluxMul_eq_integral hR hW hBW hg' hf'
    _ = ∫ y in euclideanBall t ρ, cliffordCoordinates
          (fun y => smoothRightDirac (fun y => ψ y • g y) y * (ψ y • f y) +
            (ψ y • g y) * smoothDirac (fun y => ψ y • f y) y) y :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_euclideanBall c R)
          ((euclideanBall_subset_euclideanClosedBall _ _).trans hin) hzero
    _ = ballFluxMul t ρ (fun y => ψ y • g y) (fun y => ψ y • f y) :=
        (ballFluxMul_eq_integral hρ hW (hin.trans
          ((euclideanBall_subset_euclideanClosedBall c R).trans hBW)) hg' hf').symm
    _ = ballFluxMul t ρ g f := (hsphere t ρ hρ.le hsmall).symm

/-! ## The kernel on a sphere -/

/-- On the sphere `|y| = ρ`, `K(ρω) = g'(ρ) ω − μ g(ρ)`. -/
theorem eigenKernel_smul {μ ρ : ℝ} (hρ : 0 < ρ) (g g' : ℝ → ℝ) (u : unitSphere (n + 1)) :
    eigenKernel μ g g' (ρ • euclideanSpaceEquiv (n + 1) u) =
      g' ρ • ιₙ (euclideanSpaceEquiv (n + 1) u) - (μ * g ρ) • 1 := by
  have hnorm : euclideanNorm (ρ • euclideanSpaceEquiv (n + 1) u) = ρ :=
    euclideanNorm_smul_euclideanSpaceEquiv hρ.le u
  unfold eigenKernel
  simp only [Fintype.sum_option, eigenKernelCoef, eigenKernelBasis, hnorm]
  rw [sub_eq_add_neg, ← neg_smul, add_comm (g' ρ • ιₙ (euclideanSpaceEquiv (n + 1) u))]
  congr 1
  have hv : euclideanSpaceEquiv (n + 1) u = ∑ j, euclideanSpaceEquiv (n + 1) u j •
      standardBasisVector j := by
    funext k
    simp [standardBasisVector, Pi.single_apply, Finset.sum_apply]
  conv_rhs => rw [hv, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  field_simp

/-- `K(ρω) ω = −g'(ρ) − μ g(ρ) ω`. -/
theorem eigenKernel_smul_mul {μ ρ : ℝ} (hρ : 0 < ρ) (g g' : ℝ → ℝ) (u : unitSphere (n + 1)) :
    eigenKernel μ g g' (ρ • euclideanSpaceEquiv (n + 1) u) * ιₙ (euclideanSpaceEquiv (n + 1) u) =
      -(g' ρ • 1) - (μ * g ρ) • ιₙ (euclideanSpaceEquiv (n + 1) u) := by
  have hu : euclideanNormSq (euclideanSpaceEquiv (n + 1) u) = 1 := by
    rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv, norm_eq_of_mem_sphere u, one_pow]
  rw [eigenKernel_smul hρ, sub_mul, smul_mul_assoc, ι_mul_ι_self, hu, smul_mul_assoc, one_mul,
    neg_one_smul, smul_neg]

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The flux of `K(· − t)` through `|y − t| = ρ`**:
`−ρⁿ g'(ρ) ∫ f(t + ρω) − μ ρⁿ g(ρ) ∫ ω f(t + ρω)`. -/
theorem ballFluxMul_eigenKernel_sub {μ ρ : ℝ} (hρ : 0 < ρ) (g g' : ℝ → ℝ)
    (t : EuclideanPoint (n + 1)) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hc : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (t + ρ • 𝔢 u)) :
    ballFluxMul t ρ (fun y => eigenKernel μ g g' (y - t)) f =
      -(ρ ^ n * g' ρ) • (∫ u, cliffordCoordinates f (t + ρ • 𝔢 u) ∂sphereMeasure (n + 1)) -
        (μ * (ρ ^ n * g ρ)) • ∫ u, 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) ∂sphereMeasure (n + 1) := by
  have hc2 : Continuous fun u : unitSphere (n + 1) => 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) := by
    have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
      (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
    have h := ((cliffordMulCoord (n + 1)).continuous.comp hv).clm_apply hc
    convert h using 1
    funext u
    simp [cliffordVectorCoord_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
  have hi1 : Integrable (fun u : unitSphere (n + 1) =>
      -(ρ ^ n * g' ρ) • cliffordCoordinates f (t + ρ • 𝔢 u)) (sphereMeasure (n + 1)) :=
    (hc.const_smul (-(ρ ^ n * g' ρ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u : unitSphere (n + 1) =>
      (μ * (ρ ^ n * g ρ)) • 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u))) (sphereMeasure (n + 1)) :=
    (hc2.const_smul (μ * (ρ ^ n * g ρ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_smul, ← integral_smul, ← integral_sub hi1 hi2, ballFluxMul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  simp only [cliffordCoordinates_apply, add_sub_cancel_left]
  rw [eigenKernel_smul_mul hρ, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_sub,
    map_neg, map_smul, map_smul]
  module

/-- **Cauchy's formula for eigenfunctions of the Dirac operator**: for `D f = μ f` near the closed
ball `|y − c| ≤ R` and `t` inside, `σ f(t) = ∫_{|y−c|=R} K(y − t) dσ_y f(y)`, `σ` the area of the
unit sphere, `K` the kernel of a solution `g` of the radial equation on `(0, R₀)` with
`r^n g'(r) → −1`, `r^n g(r) → 0`, `R₀` exceeding `|y − t|` on the ball. -/
theorem smul_cliffordCoordinates_eq_ballFluxMul_eigenKernel {μ R₀ : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ r ∈ Ioo 0 R₀, HasDerivAt g (g' r) r ∧
      HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0))
    {c t : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R) (ht : t ∈ euclideanBall c R)
    (hR₀ : ∀ y ∈ euclideanClosedBall c R, euclideanNorm (y - t) < R₀)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : ∀ y ∈ U, smoothDirac f y = μ • f y) :
    (sphereMeasure (n + 1)).real univ • cliffordCoordinates f t =
      ballFluxMul c R (fun y => eigenKernel μ g g' (y - t)) f := by
  set d := euclideanNorm (t - c) with hd'
  have hdR : d < R := ht
  set ρ₀ := (R - d) / 2 with hρ₀
  have hρ₀0 : 0 < ρ₀ := by rw [hρ₀]; linarith
  have hin : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → euclideanClosedBall t ρ ⊆ euclideanBall c R := fun ρ _ hρ y hy => by
    have h1 := euclideanNorm_add_le (y - t) (t - c)
    rw [sub_add_sub_cancel] at h1
    have h2 : euclideanNorm (y - t) ≤ ρ := hy
    show euclideanNorm (y - c) < R
    linarith
  set S : Set (EuclideanPoint (n + 1)) := {z | z ≠ 0 ∧ euclideanNorm z < R₀}
  have hSo : IsOpen S := isOpen_ne.inter (isOpen_lt continuous_euclideanNorm continuous_const)
  set U' := U ∩ (fun y => y - t) ⁻¹' S
  have hU' : IsOpen U' := hU.inter (hSo.preimage (continuous_id.sub continuous_const))
  have hK : CliffordContDiffOn 1 (fun y => eigenKernel μ g g' (y - t)) U' := by
    have h := cliffordContDiffOn_eigenKernel (n := n) hd
    unfold CliffordContDiffOn at h ⊢
    exact h.comp ((contDiff_id.sub contDiff_const).contDiffOn) fun y hy => hy.2
  have hf' : CliffordContDiffOn 1 f U' := ContDiffOn.mono hf inter_subset_left
  have hS : ∀ y ∈ U', smoothRightDirac (fun y => eigenKernel μ g g' (y - t)) y * f y +
      eigenKernel μ g g' (y - t) * smoothDirac f y = 0 := by
    intro y hy
    have hz : y - t ≠ 0 := hy.2.1
    have hr := hd (euclideanNorm (y - t)) ⟨euclideanNorm_pos_of_ne hz, hy.2.2⟩
    rw [smoothRightDirac_comp_sub_const, smoothRightDirac_eigenKernel hz hr.1 hr.2, hD y hy.1,
      mul_smul_comm, neg_mul, smul_mul_assoc, neg_add_cancel]
  have hsub' : euclideanClosedBall c R \ {t} ⊆ U' := fun y hy =>
    ⟨hsub hy.1, sub_ne_zero.2 hy.2, hR₀ y hy.1⟩
  -- continuity and bounds near `t`
  have hfc : ContinuousOn (cliffordCoordinates f) U := hf.continuousOn
  have hBt : euclideanClosedBall t ρ₀ ⊆ U :=
    (hin ρ₀ hρ₀0 le_rfl).trans ((euclideanBall_subset_euclideanClosedBall c R).trans hsub)
  obtain ⟨C, hC⟩ := (isCompact_euclideanClosedBall t ρ₀).exists_bound_of_continuousOn
    (hfc.mono hBt)
  have hpt : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u : unitSphere (n + 1), t + ρ • 𝔢 u ∈ euclideanClosedBall t ρ₀ :=
    fun ρ h0 h1 u => by
      show euclideanNorm (t + ρ • 𝔢 u - t) ≤ ρ₀
      rw [euclideanNorm_sphere_point h0]; exact h1
  have hcont : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ →
      Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (t + ρ • 𝔢 u) := by
    intro ρ h0 h1
    have hv : Continuous fun u : unitSphere (n + 1) => 𝔢 u := (𝔢).continuous.comp continuous_subtype_val
    exact (hfc.mono hBt).comp_continuous (continuous_const.add (hv.const_smul ρ))
      fun u => hpt ρ h0 h1 u
  -- the flux through the small spheres
  set A : ℝ → EuclideanCliffordCoordinates (n + 1) := fun ρ =>
    ∫ u, cliffordCoordinates f (t + ρ • 𝔢 u) ∂sphereMeasure (n + 1) with hA
  set B : ℝ → EuclideanCliffordCoordinates (n + 1) := fun ρ =>
    ∫ u, 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) ∂sphereMeasure (n + 1) with hB
  have hev : ∀ᶠ ρ in 𝓝[>] 0, ballFluxMul c R (fun y => eigenKernel μ g g' (y - t)) f =
      -(ρ ^ n * g' ρ) • A ρ - (μ * (ρ ^ n * g ρ)) • B ρ := by
    filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
    rw [ballFluxMul_eq_ballFluxMul_of_stokes_eq_zero hR hρ.1 (hin ρ hρ.1 hρ.2) hU' hsub' hK hf' hS,
      ballFluxMul_eigenKernel_sub hρ.1 g g' t (hcont ρ hρ.1.le hρ.2)]
  -- `A ρ → σ f(t)`
  have hAlim : Tendsto A (𝓝[>] 0) (𝓝 ((sphereMeasure (n + 1)).real univ • cliffordCoordinates f t)) := by
    rw [← integral_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
      exact (hcont ρ hρ.1.le hρ.2).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
      exact .of_forall fun u => hC _ (hpt ρ hρ.1.le hρ.2 u)
    · refine .of_forall fun u => ?_
      have htc : ContinuousAt (cliffordCoordinates f) t := by
        refine hfc.continuousAt (hU.mem_nhds (hsub ?_))
        exact euclideanBall_subset_euclideanClosedBall c R ht
      have hpath : Tendsto (fun ρ : ℝ => t + ρ • 𝔢 u) (𝓝[>] 0) (𝓝 t) := by
        have : Tendsto (fun ρ : ℝ => t + ρ • 𝔢 u) (𝓝 0) (𝓝 (t + (0 : ℝ) • 𝔢 u)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact htc.tendsto.comp hpath
  -- `B ρ` stays bounded
  have hBb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (Norm.norm ∘ B) := by
    refine ⟨‖cliffordMulCoord (n + 1)‖ * ‖cliffordVectorCoord (n + 1)‖ * C *
      (sphereMeasure (n + 1)).real univ, ?_⟩
    rw [eventually_map]
    filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
    refine norm_integral_le_of_norm_le_const (.of_forall fun u => ?_)
    have hu : ‖𝔢 u‖ ≤ 1 := (norm_le_euclideanNorm _).trans
      (by rw [euclideanNorm_euclideanSpaceEquiv, norm_eq_of_mem_sphere u])
    have h1 : 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) = cliffordMulCoord (n + 1)
        (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (t + ρ • 𝔢 u)) := by
      simp [cliffordVectorCoord_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
    rw [h1]
    calc ‖cliffordMulCoord (n + 1) (cliffordVectorCoord (n + 1) (𝔢 u))
          (cliffordCoordinates f (t + ρ • 𝔢 u))‖
        ≤ ‖cliffordMulCoord (n + 1)‖ * ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ *
            ‖cliffordCoordinates f (t + ρ • 𝔢 u)‖ := (cliffordMulCoord (n + 1)).le_opNorm₂ _ _
      _ ≤ ‖cliffordMulCoord (n + 1)‖ * (‖cliffordVectorCoord (n + 1)‖ * 1) * C := by
          gcongr
          · exact (cliffordVectorCoord (n + 1)).le_opNorm_of_le hu
          · exact hC _ (hpt ρ hρ.1.le hρ.2 u)
      _ = _ := by ring
  have hlimit : Tendsto (fun ρ => -(ρ ^ n * g' ρ) • A ρ - (μ * (ρ ^ n * g ρ)) • B ρ) (𝓝[>] 0)
      (𝓝 ((sphereMeasure (n + 1)).real univ • cliffordCoordinates f t)) := by
    have h1 := (hlim'.neg).smul hAlim
    have hμ : Tendsto (fun x => μ * (x ^ n * g x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim.const_mul μ
    have h2 := hμ.zero_smul_isBoundedUnder_le hBb
    have := h1.sub h2
    simpa using this
  exact tendsto_nhds_unique hlimit (tendsto_const_nhds.congr' hev) |>.symm ▸ rfl

/-! ## Point evaluation on `H²_λ` -/

theorem euclideanNormSq_lt_one_of_le {x : EuclideanPoint (n + 1)} {r : ℝ} (hr : r < 1)
    (hx : euclideanNorm x ≤ r) : euclideanNormSq x < 1 := by
  have h0 := euclideanNorm_nonneg x
  rw [← sq_euclideanNorm]
  nlinarith

/-- **Point evaluation is bounded on `H²_λ`**, uniformly on `|t| ≤ s < 1`, `n ≥ 1`
([BVAbv, Theorem 2.1, Corollary 2.1]): `|f(t)| ≤ C ‖f‖`.  Cauchy's formula
`σ f(t) = ∫_{|y|=r} K(y − t) dσ_y f(y)` on the spheres `r → 1`, the kernel bounded on
`(1 − s)/2 ≤ |z| ≤ 1 + s`, and `∫ |f(rω)| ≤ √σ ‖f_r‖`. -/
theorem exists_norm_le_diracEigenHardyNorm (hn : 1 ≤ n) (μ : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < 1) :
    ∃ C : ℝ, ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      IsDiracEigenHardy μ f → ∀ t : EuclideanPoint (n + 1), euclideanNorm t ≤ s →
        ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenHardyNorm f := by
  obtain ⟨g, g', hd, hlim', hlim⟩ := ClassicalAnalysis.exists_radial_singular n hn μ 2
  -- the kernel on the annulus `(1 − s)/2 ≤ |z| ≤ 1 + s`
  set Ann : Set (EuclideanPoint (n + 1)) :=
    {z | (1 - s) / 2 ≤ euclideanNorm z ∧ euclideanNorm z ≤ 1 + s} with hAnn
  have hAc : IsCompact Ann := by
    refine (isCompact_euclideanClosedBall (0 : EuclideanPoint (n + 1)) (1 + s)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_euclideanNorm).inter
        (isClosed_le continuous_euclideanNorm continuous_const)) fun z hz => ?_
    show euclideanNorm (z - 0) ≤ 1 + s
    rw [sub_zero]; exact hz.2
  have hAsub : Ann ⊆ {z : EuclideanPoint (n + 1) | z ≠ 0 ∧ euclideanNorm z < 2} := fun z hz => by
    refine ⟨fun h => ?_, by linarith [hz.2]⟩
    have := hz.1
    rw [h, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]] at this
    linarith
  obtain ⟨BK, hBK⟩ := hAc.exists_bound_of_continuousOn
    ((cliffordContDiffOn_eigenKernel (n := n) hd).continuousOn.mono hAsub)
  set σ := (sphereMeasure (n + 1)).real univ with hσ
  have hσ0 : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  set E := cliffordSelfCoordEquiv (n + 1)
  set Ep : EuclideanCliffordCoordinates (n + 1) →L[ℝ] CliffordSelf (n + 1) :=
    E.toContinuousLinearMap with hEp
  set Em : CliffordSelf (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    E.symm.toContinuousLinearMap with hEm
  set M := ‖cliffordMulCoord (n + 1)‖ * (‖cliffordMulCoord (n + 1)‖ * max BK 0 *
    ‖cliffordVectorCoord (n + 1)‖) with hM
  have hM0 : 0 ≤ M := by positivity
  set C := ‖Ep‖ * σ⁻¹ * (M * ‖Em‖ *
    √σ) with hC
  refine ⟨C, fun f hf t ht => ?_⟩
  obtain ⟨hfc, hfD, L, hL⟩ := hf
  set U : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1}
  have hU : IsOpen U := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hfU : CliffordContDiffOn 1 f U := hfc
  set r₀ := (1 + s) / 2 with hr₀
  -- the bound on each sphere `r ∈ (r₀, 1)`
  have hbound : ∀ r ∈ Ioo r₀ 1, ‖CliffordSelf.ofCl (f t)‖ ≤ C * √(ballSphereNormSq f r) := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hsub : euclideanClosedBall (0 : EuclideanPoint (n + 1)) r ⊆ U := fun x hx =>
      euclideanNormSq_lt_one_of_le hr.2 (by
        have : euclideanNorm (x - 0) ≤ r := hx
        rwa [sub_zero] at this)
    have ht' : t ∈ euclideanBall (0 : EuclideanPoint (n + 1)) r := by
      show euclideanNorm (t - 0) < r
      rw [sub_zero]; linarith [hr.1]
    have hR₀ : ∀ y ∈ euclideanClosedBall (0 : EuclideanPoint (n + 1)) r,
        euclideanNorm (y - t) < 2 := fun y hy => by
      have h1 := euclideanNorm_add_le y (-t)
      have hy' : euclideanNorm y ≤ r := by
        have : euclideanNorm (y - 0) ≤ r := hy
        rwa [sub_zero] at this
      have ht'' : euclideanNorm (-t) = euclideanNorm t := by
        simp [euclideanNorm, euclideanNormSq]
      rw [← sub_eq_add_neg, ht''] at h1
      linarith [hr.2]
    have hrep := smul_cliffordCoordinates_eq_ballFluxMul_eigenKernel hd hlim' hlim hr0 ht' hR₀ hU
      hsub hfU fun y hy => hfD hy
    -- the sphere points
    have hpt : ∀ u : unitSphere (n + 1), euclideanNorm (r • 𝔢 u) = r := fun u =>
      euclideanNorm_smul_euclideanSpaceEquiv hr0.le u
    have hfcont : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u) := by
      have hv : Continuous fun u : unitSphere (n + 1) => 𝔢 u :=
        (𝔢).continuous.comp continuous_subtype_val
      exact hfU.continuousOn.comp_continuous (hv.const_smul r) fun u =>
        euclideanNormSq_lt_one_of_le hr.2 (hpt u).le
    have hkb : ∀ u : unitSphere (n + 1),
        ‖cliffordCoordinates (eigenKernel μ g g') (r • 𝔢 u - t)‖ ≤ max BK 0 := fun u => by
      refine (hBK _ ⟨?_, ?_⟩).trans (le_max_left _ _)
      · have h1 := euclideanNorm_add_le (r • 𝔢 u - t) t
        rw [sub_add_cancel, hpt u] at h1
        linarith [hr.1]
      · have h1 := euclideanNorm_add_le (r • 𝔢 u) (-t)
        have ht'' : euclideanNorm (-t) = euclideanNorm t := by
          simp [euclideanNorm, euclideanNormSq]
        rw [← sub_eq_add_neg, ht'', hpt u] at h1
        linarith [hr.2]
    have hvc : ∀ u : unitSphere (n + 1), ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ ≤
        ‖cliffordVectorCoord (n + 1)‖ := fun u =>
      ((cliffordVectorCoord (n + 1)).le_opNorm_of_le ((norm_le_euclideanNorm _).trans
        (by rw [euclideanNorm_euclideanSpaceEquiv, norm_eq_of_mem_sphere u]))).trans_eq (mul_one _)
    -- `‖flux‖ ≤ M ∫ |f(rω)|`
    have hflux : ‖ballFluxMul 0 r (fun y => eigenKernel μ g g' (y - t)) f‖ ≤
        M * ∫ u, ‖cliffordCoordinates f (r • 𝔢 u)‖ ∂sphereMeasure (n + 1) := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hfcont.norm.const_mul M).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (.of_forall fun u => ?_)
      simp only [zero_add]
      have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr.2.le
      have h1 : cliffordCoordinates (fun y => eigenKernel μ g g' (y - t) * ιₙ (𝔢 u) * f y)
          (r • 𝔢 u) = cliffordMulCoord (n + 1) (cliffordMulCoord (n + 1)
            (cliffordCoordinates (eigenKernel μ g g') (r • 𝔢 u - t))
            (cliffordVectorCoord (n + 1) (𝔢 u))) (cliffordCoordinates f (r • 𝔢 u)) := by
        simp [cliffordVectorCoord_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
      rw [h1, norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le n)]
      calc r ^ n * ‖cliffordMulCoord (n + 1) (cliffordMulCoord (n + 1)
            (cliffordCoordinates (eigenKernel μ g g') (r • 𝔢 u - t))
            (cliffordVectorCoord (n + 1) (𝔢 u))) (cliffordCoordinates f (r • 𝔢 u))‖
          ≤ 1 * (‖cliffordMulCoord (n + 1)‖ * (‖cliffordMulCoord (n + 1)‖ * max BK 0 *
              ‖cliffordVectorCoord (n + 1)‖) * ‖cliffordCoordinates f (r • 𝔢 u)‖) := by
            refine mul_le_mul hrn (((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans ?_)
              (norm_nonneg _) zero_le_one
            gcongr
            refine ((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans ?_
            gcongr
            · exact hkb u
            · exact hvc u
        _ = M * ‖cliffordCoordinates f (r • 𝔢 u)‖ := by rw [one_mul]
    -- `∫ |f(rω)| ≤ ‖E⁻¹‖ √σ ‖f_r‖`
    have hofCl : ∀ u : unitSphere (n + 1), ‖cliffordCoordinates f (r • 𝔢 u)‖ ≤
        ‖Em‖ * ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖ := fun u => by
      have h := Em.le_opNorm (E (cliffordCoordinates f (r • 𝔢 u)))
      rw [show Em (E (cliffordCoordinates f (r • 𝔢 u))) = cliffordCoordinates f (r • 𝔢 u) from
        E.symm_apply_apply _] at h
      rw [ofCl_eq_cliffordSelfCoordEquiv]
      exact h
    have hgc : Continuous fun u : unitSphere (n + 1) => ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖ := by
      refine ((E.continuous.comp hfcont).norm).congr fun u => ?_
      simp only [Function.comp_apply]
      rw [ofCl_eq_cliffordSelfCoordEquiv]; rfl
    have hint : ∫ u, ‖cliffordCoordinates f (r • 𝔢 u)‖ ∂sphereMeasure (n + 1) ≤
        ‖Em‖ * (√σ * √(ballSphereNormSq f r)) := by
      calc ∫ u, ‖cliffordCoordinates f (r • 𝔢 u)‖ ∂sphereMeasure (n + 1)
          ≤ ∫ u, ‖Em‖ *
              ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖ ∂sphereMeasure (n + 1) :=
            integral_mono (hfcont.norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
              ((hgc.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              hofCl
        _ = ‖Em‖ *
              ∫ u, ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖ ∂sphereMeasure (n + 1) := integral_const_mul _ _
        _ ≤ _ := by
            gcongr
            exact integral_le_sqrt_mul_sqrt
              (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((hgc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    -- assemble
    have hft : ‖cliffordCoordinates f t‖ ≤
        σ⁻¹ * (M * (‖Em‖ * (√σ * √(ballSphereNormSq f r)))) := by
      have h1 : ‖σ • cliffordCoordinates f t‖ ≤ M * (‖Em‖ *
          (√σ * √(ballSphereNormSq f r))) := by
        rw [hrep]
        exact hflux.trans (mul_le_mul_of_nonneg_left hint hM0)
      rw [norm_smul, Real.norm_of_nonneg hσ0.le] at h1
      rw [le_inv_mul_iff₀ hσ0]
      exact h1
    have hE := Ep.le_opNorm (cliffordCoordinates f t)
    rw [show Ep (cliffordCoordinates f t) = CliffordSelf.ofCl (f t) by
      rw [ofCl_eq_cliffordSelfCoordEquiv]; rfl] at hE
    calc ‖CliffordSelf.ofCl (f t)‖ ≤ ‖Ep‖ * ‖cliffordCoordinates f t‖ :=
          hE
      _ ≤ ‖Ep‖ * (σ⁻¹ * (M *
            (‖Em‖ * (√σ * √(ballSphereNormSq f r))))) :=
          mul_le_mul_of_nonneg_left hft (norm_nonneg Ep)
      _ = C * √(ballSphereNormSq f r) := by rw [hC]; ring
  -- the limit `r → 1`
  have hnorm : diracEigenHardyNorm f = √L := by
    rw [diracEigenHardyNorm, hL.limUnder_eq]
  rw [hnorm]
  have hlimC : Tendsto (fun r => C * √(ballSphereNormSq f r)) (𝓝[<] 1) (𝓝 (C * √L)) :=
    ((Real.continuous_sqrt.tendsto L).comp hL).const_mul C
  refine ge_of_tendsto hlimC ?_
  filter_upwards [Ioo_mem_nhdsLT (show r₀ < 1 by rw [hr₀]; linarith)] with r hr
  exact hbound r hr

/-- **[BVAbv, Theorem 2.1]**, `m ≥ 2`: point evaluation at `t ∈ B_m(1)` is bounded on `H²_λ`. -/
theorem exists_norm_le_diracEigenHardyNorm_of_mem_ball {m : ℕ} (hm : 2 ≤ m) (μ : ℝ)
    {t : EuclideanPoint m} (ht : euclideanNormSq t < 1) :
    ∃ C : ℝ, ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
      ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenHardyNorm f := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hlt : euclideanNorm t < 1 := by
    rw [euclideanNorm, Real.sqrt_lt' one_pos]; simpa using ht
  obtain ⟨C, hC⟩ := exists_norm_le_diracEigenHardyNorm (n := k) (by omega) μ
    (euclideanNorm_nonneg t) hlt
  exact ⟨C, fun f hf => hC f hf t le_rfl⟩

/-- **[BVAbv, Corollary 2.1]**, `m ≥ 2`: point evaluation is bounded on `H²_λ` uniformly on each
compact subset of `B_m(1)`. -/
theorem exists_norm_le_diracEigenHardyNorm_of_isCompact {m : ℕ} (hm : 2 ≤ m) (μ : ℝ)
    {K : Set (EuclideanPoint m)} (hK : IsCompact K) (hKB : K ⊆ {x | euclideanNormSq x < 1}) :
    ∃ C : ℝ, ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenHardyNorm f := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨0, fun f _ t ht => by simp [hKe] at ht⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_euclideanNorm.continuousOn
  have hlt : euclideanNorm t₀ < 1 := by
    rw [euclideanNorm, Real.sqrt_lt' one_pos]; simpa using hKB ht₀
  obtain ⟨C, hC⟩ := exists_norm_le_diracEigenHardyNorm (n := k) (by omega) μ
    (euclideanNorm_nonneg t₀) hlt
  exact ⟨C, fun f hf t ht => hC f hf t (hmax ht)⟩

end CliffordAnalysis
