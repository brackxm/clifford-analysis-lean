/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenCauchy
public import CliffordAnalysis.Hardy.SphereFluxPairing
public import CliffordAnalysis.AnalyticFunctional.TracePairing
public import ClassicalAnalysis.ODE.RadialModes

/-!
# Boundary values of eigenfunctions of the Dirac operator, mode by mode

For real `μ` and `D f = μ f` in the unit ball of `ℝ^{n+1}`, the traces `f_r = f(r ·)` converge in
`L²(S^n; Cl_{0,n+1})` as `r → 1⁻` as soon as they are bounded there
(`exists_tendsto_hardySlice`), without Bessel functions.  So the Hardy module `H²_μ` of [BVAbv] is
the space of `C¹` eigenfunctions with bounded sphere norms (`isDiracEigenHardy_of_bound`), and its
traces converge (`IsDiracEigenHardy.exists_tendsto_hardySlice`).

* **The modes.**  The coefficient `A_q(ρ) = ∫_{S^n} [q̄(ω) f(ρω)]₀` of `f_ρ` on a Clifford polynomial
  `q` homogeneous of degree `d` (`sphereCoeff`) satisfies, by Stokes' formula for the pair
  `\overline{x q}`, `f` on `|y| ≤ R` (`sphereCoeff_stokes`),
  `R^{n+1+d} A_q(R) = ∫₀^R (−ρ^{n+d} A_{D(xq)} + μ ρ^{n+d+1} A_{xq})`.  For `P` homogeneous monogenic
  of degree `k`, `D(xP) = −(2k + n + 1) P`, `D(x²P) = −2xP` and `x²P = −P` on the sphere, so
  `a = A_P`, `b = A_{xP}` satisfy the two identities of `ClassicalAnalysis/ODE/RadialModes.lean` with
  `K = n + k` (`sphereCoeff_stokes_monogenic`, `sphereCoeff_stokes_position`): `a² + b²` grows for
  `k ≥ (2 + |μ|)²` (`monotoneOn_sphereCoeff_sq`), loses at most `e^{4(n+k)}` on `[1/2, 1)`, and has
  a limit at `1` when bounded (`exists_tendsto_sphereCoeff`).
* **The Hilbert sum.**  `M_k` has an orthonormal basis of restricted homogeneous monogenic
  polynomials, and `Q(k) = −Ω P(k) Ω`, so the energy `‖P(k) f_r‖² + ‖Q(k) f_r‖²` of the `k`-th
  summand of `L²(S^n) = ⨁̂_k (M_k ⊕ ω M_k)` is a finite sum of `A_P(r)² + A_{xP}(r)²`
  (`exists_modeBasis`, `exists_modeEnergy`).  Dominated convergence over `k`, with the bound
  `lim_r` of the energy for `k ≥ (2 + |μ|)²`, makes `f_r` Cauchy (`exists_tendsto_hardySlice`).
* **A uniform bound.**  `‖f_r‖² ≤ e^{4(n + k₀)} ‖G‖²` on `[1/2, 1)` for the limit `G`,
  `k₀ = ⌈(2 + |μ|)²⌉` (`norm_sq_hardySlice_le`).
* **The Hardy module through the traces.**  `‖f_r‖² = 2^{n+1} ‖f_r‖²_{L²}` (`ballSphereNormSq_eq`)
  and `(f_r, g_r)` is the Clifford-valued pairing of `L²(S^n)` (`ballSphereInner_eq`).

The paper takes these facts from the expansion of eigenfunctions in Bessel functions [BVAbv, §2],
"in a classical way"; here the radial behaviour of each mode comes from the two Stokes identities
alone.  The paper's own statements: `Literature/BrackxVanAcker1993BoundaryValues.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## Continuity in coordinates -/

theorem continuousOn_coord_mul {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b : X → EuclideanCliffordAlgebra (n + 1)} (ha : ContinuousOn (fun x => 𝔈 (a x)) s)
    (hb : ContinuousOn (fun x => 𝔈 (b x)) s) : ContinuousOn (fun x => 𝔈 (a x * b x)) s :=
  (((cliffordMulCoord (n + 1)).continuous.comp_continuousOn ha).clm_apply hb).congr
    fun _ _ => (cliffordMulCoord_apply _ _).symm

theorem continuousOn_coord_conj {X : Type*} [TopologicalSpace X] {s : Set X}
    {a : X → EuclideanCliffordAlgebra (n + 1)} (ha : ContinuousOn (fun x => 𝔈 (a x)) s) :
    ContinuousOn (fun x => 𝔈 (cliffordConj (a x))) s :=
  ((cliffordCoordinateMap cliffordConj).continuous.comp_continuousOn ha).congr
    fun _ _ => (cliffordCoordinateMap_apply _ _).symm

/-- `(D_r ḡ) = −\overline{D g}`: conjugation turns the left Dirac operator into minus the right one. -/
theorem smoothRightDirac_cliffordConj {m : ℕ} {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    smoothRightDirac (fun y => cliffordConj (h y)) x = -cliffordConj (smoothDirac h x) := by
  simp only [smoothRightDirac, smoothDirac]
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_comp_linearMap_apply i cliffordConj hh, smul_eq_mul, cliffordConj_mul]
  simp [standardBasisVector]

/-! ## Mode coefficients -/

/-- The coefficient `∫_{S^n} [q̄(ω) f(ρω)]₀ dσ(ω)` of the trace `f(ρ ·)` against the restriction of
the Clifford polynomial `q`. -/
def sphereCoeff (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (q : CliffordPolynomial (n + 1)) (ρ : ℝ) : ℝ :=
  ∫ u, cliffordScalarCoord (n + 1) (cliffordConj (cliffordPolynomialRealize (n + 1) q (𝔢 u)) *
    f (ρ • 𝔢 u)) ∂sphereMeasure (n + 1)

theorem sphereCoeff_neg (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (q : CliffordPolynomial (n + 1)) (ρ : ℝ) : sphereCoeff f (-q) ρ = -sphereCoeff f q ρ := by
  rw [sphereCoeff, sphereCoeff, ← integral_neg]
  congr 1
  funext u
  simp [map_neg, neg_mul]

theorem sphereCoeff_smul (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (c : ℝ) (q : CliffordPolynomial (n + 1)) (ρ : ℝ) :
    sphereCoeff f (c • q) ρ = c * sphereCoeff f q ρ := by
  rw [sphereCoeff, sphereCoeff, ← integral_const_mul]
  congr 1
  funext u
  simp [map_smul]

/-- The scalar part of a coordinatewise integral over a set. -/
theorem setIntegral_coord_empty {s : Set (EuclideanPoint (n + 1))}
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : IntegrableOn (fun x => 𝔈 (F x)) s) :
    (∫ x in s, 𝔈 (F x)) ∅ = ∫ x in s, cliffordScalarCoord (n + 1) (F x) :=
  eval_integral (integrable_pi_iff.1 hF) ∅

/-- The scalar part of a coordinatewise integral over the sphere, for continuous data. -/
theorem integral_coord_empty {F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : Continuous fun u => 𝔈 (F u)) :
    (∫ u, 𝔈 (F u) ∂sphereMeasure (n + 1)) ∅ =
      ∫ u, cliffordScalarCoord (n + 1) (F u) ∂sphereMeasure (n + 1) :=
  eval_integral (fun T => ((continuous_apply T).comp hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ∅

/-- The integrand of `sphereCoeff` is continuous where the trace is. -/
theorem continuous_sphereCoeff_integrand
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (q : CliffordPolynomial (n + 1))
    {ρ : ℝ} (hc : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (ρ • 𝔢 u)) :
    Continuous fun u : unitSphere (n + 1) => cliffordScalarCoord (n + 1)
      (cliffordConj (cliffordPolynomialRealize (n + 1) q (𝔢 u)) * f (ρ • 𝔢 u)) := by
  have hp : Continuous fun u : unitSphere (n + 1) => 𝔈 (cliffordPolynomialRealize (n + 1) q (𝔢 u)) :=
    (continuous_coord_realize q).comp ((𝔢).continuous.comp continuous_subtype_val)
  have h := continuousOn_coord_mul (s := univ) (continuousOn_coord_conj hp.continuousOn)
    hc.continuousOn
  exact (continuous_apply ∅).comp (continuousOn_univ.1 h)

/-- The traces of `f` continuous on the open unit ball are continuous, for `0 ≤ ρ < 1`. -/
theorem continuous_trace_of_continuousOn {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1}) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (ρ • 𝔢 u) :=
  hf.comp_continuous (((𝔢).continuous.comp continuous_subtype_val).const_smul ρ)
    fun u => euclideanNormSq_lt_one_of_le hρ1 (euclideanNorm_smul_euclideanSpaceEquiv hρ0 u).le

/-! ## Stokes' formula on the spheres `|y| = ρ` -/

/-- **Stokes' formula for the mode coefficients**: for `D f = μ f` in the unit ball and `q`
homogeneous of degree `d` with `D(x q)` homogeneous of degree `d`,
`R^{n+1+d} A_q(R) = ∫₀^R (−ρ^{n+d} A_{D(xq)}(ρ) + μ ρ^{n+d+1} A_{xq}(ρ)) dρ`, `A = sphereCoeff f`:
the flux of `\overline{x q}` and `f` through `|y| = R` against the integral of
`(\overline{x q} D) f + \overline{x q} (D f) = −\overline{D(x q)} f + μ \overline{x q} f`. -/
theorem sphereCoeff_stokes {μ : ℝ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1})
    {d : ℕ} {q : CliffordPolynomial (n + 1)} (hq : q ∈ homogeneousCliffordSubmodule (n + 1) d)
    (hr : polynomialDirac (polynomialPosition q) ∈ homogeneousCliffordSubmodule (n + 1) d)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    R ^ (n + 1 + d) * sphereCoeff f q R =
      ∫ ρ in Ioo 0 R, (-(ρ ^ (n + d) * sphereCoeff f (polynomialDirac (polynomialPosition q)) ρ) +
        μ * (ρ ^ (n + d + 1) * sphereCoeff f (polynomialPosition q) ρ)) := by
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1} with hBdef
  have hBo : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hfc : ContinuousOn (cliffordCoordinates f) B := hf.continuousOn
  set p := cliffordPolynomialRealize (n + 1) q with hp
  set r := polynomialDirac (polynomialPosition q) with hrdef
  set h := cliffordPolynomialRealize (n + 1) (polynomialPosition q) with hh
  have hxq : polynomialPosition q ∈ homogeneousCliffordSubmodule (n + 1) (d + 1) :=
    polynomialPositionPower_mem_homogeneous 1 hq
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => cliffordConj (h y) with hgdef
  have hgy : g = fun y => cliffordConj (p y) * cliffordConj (ι y) := funext fun y => by
    simp only [g, h, p, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
      cliffordConj_mul]
  -- the flux side
  have hc : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u) :=
    continuous_trace_of_continuousOn hfc hR0.le hR1
  have hflux : ballFluxMul 0 R g f ∅ = R ^ (n + 1 + d) * sphereCoeff f q R := by
    rw [hgy, ballFluxMul_conj_eq_smul_sphereInner, Pi.smul_apply, smul_eq_mul, sphereInner,
      euclideanCliffordCoordinateEquiv_sphereIntegral]
    have hcont : Continuous fun u : unitSphere (n + 1) =>
        𝔈 (cliffordConj (p (R • 𝔢 u)) * f (R • 𝔢 u)) := by
      have hp' : Continuous fun u : unitSphere (n + 1) => 𝔈 (p (R • 𝔢 u)) :=
        (continuous_coord_realize q).comp
          (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
      exact continuousOn_univ.1 (continuousOn_coord_mul (s := univ)
        (continuousOn_coord_conj hp'.continuousOn) hc.continuousOn)
    have e1 := integral_coord_empty hcont
    simp only [sphereCoordinates_apply]
    rw [e1, sphereCoeff, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext u
    rw [hp, cliffordPolynomialRealize_smul_of_mem_homogeneous hq, map_smul, smul_mul_assoc,
      map_smul, smul_eq_mul, pow_add]
    ring
  -- the volume side
  have hsub : euclideanClosedBall (0 : EuclideanPoint (n + 1)) R ⊆ B := fun x hx =>
    euclideanNormSq_lt_one_of_le hR1 (by simpa [euclideanClosedBall] using hx)
  have hgC : CliffordContDiffOn 1 g B := by
    have h1 : ContDiff ℝ 1 (cliffordCoordinates h) :=
      (cliffordPolynomialRealize_smooth (polynomialPosition q)).of_le (by exact_mod_cast le_top)
    have h2 : cliffordCoordinates g = fun x => cliffordCoordinateMap cliffordConj
        (cliffordCoordinates h x) := cliffordCoordinates_comp_linearMap cliffordConj h
    show ContDiffOn ℝ 1 (cliffordCoordinates g) B
    rw [h2]
    exact ((cliffordCoordinateMap cliffordConj).contDiff.comp h1).contDiffOn
  have hvol := ballFluxMul_eq_integral hR0 hBo hsub hgC hf
  set Ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y =>
    -(cliffordConj (cliffordPolynomialRealize (n + 1) r y) * f y) +
      μ • (cliffordConj (h y) * f y) with hΨ
  have hΨeq : ∀ y ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) y =
        𝔈 (Ψ y) := by
    intro y hy
    have hyB : y ∈ B := hsub (euclideanBall_subset_euclideanClosedBall _ _ hy)
    have hdh : DifferentiableAt ℝ (cliffordCoordinates h) y :=
      (cliffordPolynomialRealize_smooth (polynomialPosition q)).differentiable (by simp) y
    rw [cliffordCoordinates_apply, smoothRightDirac_cliffordConj hdh, hD hyB, hh,
      smoothDirac_cliffordPolynomialRealize]
    simp only [Ψ, hh, hgdef, neg_mul, mul_smul_comm, hrdef]
  have hΨc : ContinuousOn (fun y => 𝔈 (Ψ y)) B := by
    have h1 := continuousOn_coord_mul (continuousOn_coord_conj
      (continuous_coord_realize r).continuousOn) hfc
    have h2 := continuousOn_coord_mul (continuousOn_coord_conj
      (continuous_coord_realize (polynomialPosition q)).continuousOn) hfc
    refine ((h1.neg).add (h2.const_smul μ)).congr fun y _ => ?_
    simp only [Ψ, map_add, map_neg, map_smul, hh, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
  have hΨi : IntegrableOn (fun y => 𝔈 (Ψ y)) (euclideanBall (0 : EuclideanPoint (n + 1)) R) :=
    ((hΨc.mono hsub).integrableOn_compact (isCompact_euclideanClosedBall _ _)).mono_set
      (euclideanBall_subset_euclideanClosedBall _ _)
  have hvol' : ballFluxMul 0 R g f ∅ =
      ∫ y in euclideanBall (0 : EuclideanPoint (n + 1)) R, cliffordScalarCoord (n + 1) (Ψ y) := by
    rw [hvol, setIntegral_congr_fun (measurableSet_euclideanBall _ _) hΨeq,
      setIntegral_coord_empty hΨi]
  have hsc : IntegrableOn (fun y => cliffordScalarCoord (n + 1) (Ψ y))
      (euclideanBall (0 : EuclideanPoint (n + 1)) R) := by
    have := (integrable_pi_iff.1 hΨi) ∅
    exact this
  rw [← hflux, hvol', setIntegral_euclideanBall_of_integrableOn (by omega : 0 < n + 1) hsc]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  have hc1 : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (ρ • 𝔢 u) :=
    continuous_trace_of_continuousOn hfc hρ.1.le (hρ.2.trans hR1)
  have hr1 := (continuous_sphereCoeff_integrand r hc1).integrable_of_hasCompactSupport
    (μ := sphereMeasure (n + 1)) (HasCompactSupport.of_compactSpace _)
  have hr2 := (continuous_sphereCoeff_integrand (polynomialPosition q) hc1).integrable_of_hasCompactSupport
    (μ := sphereMeasure (n + 1)) (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ u : unitSphere (n + 1), cliffordScalarCoord (n + 1) (Ψ (0 + ρ • 𝔢 u)) =
      -(ρ ^ d * cliffordScalarCoord (n + 1)
        (cliffordConj (cliffordPolynomialRealize (n + 1) r (𝔢 u)) * f (ρ • 𝔢 u))) +
      μ * (ρ ^ (d + 1) * cliffordScalarCoord (n + 1)
        (cliffordConj (cliffordPolynomialRealize (n + 1) (polynomialPosition q) (𝔢 u)) *
          f (ρ • 𝔢 u))) := fun u => by
    simp only [Ψ, zero_add, hh, cliffordPolynomialRealize_smul_of_mem_homogeneous hr,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hxq, map_add, map_neg, map_smul,
      smul_mul_assoc, smul_eq_mul]
  have hI : ∫ u, cliffordScalarCoord (n + 1) (Ψ (0 + ρ • 𝔢 u)) ∂sphereMeasure (n + 1) =
      -(ρ ^ d * sphereCoeff f r ρ) + μ * (ρ ^ (d + 1) * sphereCoeff f (polynomialPosition q) ρ) := by
    have i1 : Integrable (fun u : unitSphere (n + 1) => -(ρ ^ d * cliffordScalarCoord (n + 1)
        (cliffordConj (cliffordPolynomialRealize (n + 1) r (𝔢 u)) * f (ρ • 𝔢 u))))
        (sphereMeasure (n + 1)) := (hr1.const_mul _).neg
    have i2 : Integrable (fun u : unitSphere (n + 1) => μ * (ρ ^ (d + 1) *
        cliffordScalarCoord (n + 1) (cliffordConj (cliffordPolynomialRealize (n + 1)
          (polynomialPosition q) (𝔢 u)) * f (ρ • 𝔢 u)))) (sphereMeasure (n + 1)) :=
      (hr2.const_mul _).const_mul _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i1 i2, integral_neg,
      integral_const_mul, integral_const_mul, integral_const_mul, sphereCoeff, sphereCoeff]
  rw [hI, Nat.add_sub_cancel, smul_eq_mul]
  ring

/-! ## One mode -/

/-- The mode coefficients are continuous on `[0, 1)`: on `[0, t]`, `t < 1`, they are integrals
over the sphere of a jointly continuous function. -/
theorem continuousOn_sphereCoeff {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1})
    (q : CliffordPolynomial (n + 1)) : ContinuousOn (sphereCoeff f q) (Ico 0 1) := by
  intro ρ0 hρ0
  set t := (ρ0 + 1) / 2 with ht
  have ht0 : 0 ≤ t := by linarith [hρ0.1]
  have ht1 : t < 1 := by linarith [hρ0.2]
  have hρt : ρ0 < t := by linarith [hρ0.2]
  set c : ℝ → ℝ := fun ρ => max 0 (min ρ t) with hcdef
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hc0 : ∀ ρ, 0 ≤ c ρ := fun ρ => le_max_left _ _
  have hct : ∀ ρ, c ρ ≤ t := fun ρ => max_le ht0 (min_le_right _ _)
  have hsph : Continuous fun p : ℝ × unitSphere (n + 1) =>
      𝔢 (p.2 : EuclideanSpace ℝ (Fin (n + 1))) :=
    (𝔢).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous fun p : ℝ × unitSphere (n + 1) => cliffordCoordinates f (c p.1 • 𝔢 p.2) :=
    hf.comp_continuous ((hc.comp continuous_fst).smul hsph) fun p =>
      euclideanNormSq_lt_one_of_le ht1 (by
        rw [euclideanNorm_smul_euclideanSpaceEquiv (hc0 _)]; exact hct _)
  have hP : Continuous fun p : ℝ × unitSphere (n + 1) =>
      𝔈 (cliffordPolynomialRealize (n + 1) q (𝔢 p.2)) := (continuous_coord_realize q).comp hsph
  have hG : Continuous fun p : ℝ × unitSphere (n + 1) => cliffordScalarCoord (n + 1)
      (cliffordConj (cliffordPolynomialRealize (n + 1) q (𝔢 p.2)) * f (c p.1 • 𝔢 p.2)) :=
    (continuous_apply ∅).comp (continuousOn_univ.1
      (continuousOn_coord_mul (s := univ) (continuousOn_coord_conj hP.continuousOn)
        hF.continuousOn))
  have hI : Continuous fun ρ => ∫ u, cliffordScalarCoord (n + 1)
      (cliffordConj (cliffordPolynomialRealize (n + 1) q (𝔢 u)) * f (c ρ • 𝔢 u))
        ∂sphereMeasure (n + 1) := by
    have := continuous_parametric_integral_of_continuous (μ := sphereMeasure (n + 1))
      (f := fun ρ (u : unitSphere (n + 1)) => cliffordScalarCoord (n + 1)
        (cliffordConj (cliffordPolynomialRealize (n + 1) q (𝔢 u)) * f (c ρ • 𝔢 u))) hG
      isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have hcρ : ∀ ρ ∈ Ico (0 : ℝ) 1, ρ < t → c ρ = ρ := fun ρ hρ hρt' => by
    simp only [c, min_eq_left hρt'.le, max_eq_right hρ.1]
  refine (hI.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hρt)] with ρ hρ hρt'
    simp only [sphereCoeff, hcρ ρ hρ hρt']
  · simp only [sphereCoeff, hcρ ρ0 hρ0 hρt]

/-- `x² P = −P` on the unit sphere. -/
theorem cliffordPolynomialRealize_polynomialPosition_polynomialPosition
    (P : CliffordPolynomial (n + 1)) (u : unitSphere (n + 1)) :
    cliffordPolynomialRealize (n + 1) (polynomialPosition (polynomialPosition P)) (𝔢 u) =
      -cliffordPolynomialRealize (n + 1) P (𝔢 u) := by
  have hu : euclideanNorm (𝔢 u) = 1 := by
    rw [euclideanNorm_euclideanSpaceEquiv]
    exact mem_unitSphere_iff.1 u.2
  have hsq : ι (𝔢 u) * ι (𝔢 u) =
      -(euclideanNorm (𝔢 u) ^ 2) • (1 : EuclideanCliffordAlgebra (n + 1)) := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, sq_euclideanNorm,
      euclideanNormSq, Algebra.algebraMap_eq_smul_one]
  rw [cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    cliffordPolynomialRealize_polynomialPosition, smoothPosition, ← mul_assoc, hsq, hu]
  simp

theorem sphereCoeff_polynomialPosition_polynomialPosition
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (P : CliffordPolynomial (n + 1))
    (ρ : ℝ) :
    sphereCoeff f (polynomialPosition (polynomialPosition P)) ρ = -sphereCoeff f P ρ := by
  rw [sphereCoeff, sphereCoeff, ← integral_neg]
  congr 1
  funext u
  rw [cliffordPolynomialRealize_polynomialPosition_polynomialPosition, map_neg, neg_mul, map_neg]

/-- **The first Stokes identity of a mode**: for `P` homogeneous monogenic of degree `k`,
`a = A_P`, `b = A_{xP}`, `K = n + k`: `R^{K+1} a(R) = ∫₀^R ((K + k + 1) ρ^K a + μ ρ^{K+1} b)`, from
`D(x P) = −(2k + n + 1) P`. -/
theorem sphereCoeff_stokes_monogenic {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {k : ℕ}
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) {R : ℝ}
    (hR : R ∈ Ioo (0 : ℝ) 1) :
    R ^ (n + k + 1) * sphereCoeff f P R = ∫ ρ in (0 : ℝ)..R,
      (((n + k : ℕ) + k + 1 : ℝ) * (ρ ^ (n + k) * sphereCoeff f P ρ) +
        μ * (ρ ^ (n + k + 1) * sphereCoeff f (polynomialPosition P) ρ)) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hDx := polynomialDirac_polynomialPosition_of_homogeneous_monogenic hPh hPm
  have hr : polynomialDirac (polynomialPosition P) ∈ homogeneousCliffordSubmodule (n + 1) k := by
    rw [hDx]
    exact neg_mem (nsmul_mem hPh _)
  have h := sphereCoeff_stokes hf hD hPh hr hR.1 hR.2
  rw [show n + 1 + k = n + k + 1 by ring] at h
  rw [intervalIntegral.integral_of_le hR.1.le, integral_Ioc_eq_integral_Ioo, h]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
  rw [hDx, sphereCoeff_neg, ← Nat.cast_smul_eq_nsmul ℝ, sphereCoeff_smul]
  push_cast
  ring

/-- **The second Stokes identity of a mode**:
`R^{K+2} b(R) = ∫₀^R (2 ρ^{K+1} b − μ ρ^{K+2} a)`, from `D(x² P) = −2 x P` and `x² P = −P` on the
sphere. -/
theorem sphereCoeff_stokes_position {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {k : ℕ}
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) {R : ℝ}
    (hR : R ∈ Ioo (0 : ℝ) 1) :
    R ^ (n + k + 2) * sphereCoeff f (polynomialPosition P) R = ∫ ρ in (0 : ℝ)..R,
      (2 * (ρ ^ (n + k + 1) * sphereCoeff f (polynomialPosition P) ρ) -
        μ * (ρ ^ (n + k + 2) * sphereCoeff f P ρ)) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hxP : polynomialPosition P ∈ homogeneousCliffordSubmodule (n + 1) (k + 1) :=
    polynomialPositionPower_mem_homogeneous 1 hPh
  have hD2 : polynomialDirac (polynomialPosition (polynomialPosition P)) =
      -((2 : ℝ) • polynomialPosition P) := by
    have := polynomialDirac_polynomialPositionPower_even hPh hPm 0
    simpa using this
  have hr : polynomialDirac (polynomialPosition (polynomialPosition P)) ∈
      homogeneousCliffordSubmodule (n + 1) (k + 1) := by
    rw [hD2]
    exact neg_mem (Submodule.smul_of_tower_mem _ _ hxP)
  have h := sphereCoeff_stokes hf hD hxP hr hR.1 hR.2
  rw [show n + 1 + (k + 1) = n + k + 2 by ring] at h
  rw [intervalIntegral.integral_of_le hR.1.le, integral_Ioc_eq_integral_Ioo, h]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
  rw [hD2, sphereCoeff_neg, sphereCoeff_smul, sphereCoeff_polynomialPosition_polynomialPosition,
    show n + (k + 1) = n + k + 1 by ring, show n + k + 1 + 1 = n + k + 2 by ring]
  ring

/-- **The energy of a high mode grows**: for `P` homogeneous monogenic of degree
`k ≥ (2 + |μ|)²`, `A_P(r)² + A_{xP}(r)²` is nondecreasing on `[0, 1)`
(`ClassicalAnalysis.monotoneOn_sq_add_sq`). -/
theorem monotoneOn_sphereCoeff_sq {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {k : ℕ}
    (hk : (2 + |μ|) ^ 2 ≤ k) {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) :
    MonotoneOn (fun r => sphereCoeff f P r ^ 2 + sphereCoeff f (polynomialPosition P) r ^ 2)
      (Ico 0 1) :=
  ClassicalAnalysis.monotoneOn_sq_add_sq (K := n + k) hk (by omega)
    (continuousOn_sphereCoeff hf.continuousOn P)
    (continuousOn_sphereCoeff hf.continuousOn _)
    (fun _ hR => sphereCoeff_stokes_monogenic hf hD hP hR)
    (fun _ hR => sphereCoeff_stokes_position hf hD hP hR)

theorem abs_pow_mul_le {ρ x : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (j : ℕ) : |ρ ^ j * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hρ.1 j)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hρ.1 hρ.2.le)

/-- **Each mode has boundary values**: if `A_P`, `A_{xP}` are bounded on `[0, 1)`, they converge
as `r → 1⁻` (`ClassicalAnalysis.exists_tendsto_of_pow_mul_eq_integral`). -/
theorem exists_tendsto_sphereCoeff {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {k : ℕ}
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) {C : ℝ}
    (hC : ∀ r ∈ Ico (0 : ℝ) 1,
      |sphereCoeff f P r| ≤ C ∧ |sphereCoeff f (polynomialPosition P) r| ≤ C) :
    (∃ A, Tendsto (sphereCoeff f P) (𝓝[<] 1) (𝓝 A)) ∧
      ∃ B, Tendsto (sphereCoeff f (polynomialPosition P)) (𝓝[<] 1) (𝓝 B) := by
  have ha := continuousOn_sphereCoeff hf.continuousOn P
  have hb := continuousOn_sphereCoeff hf.continuousOn (polynomialPosition P)
  refine ⟨ClassicalAnalysis.exists_tendsto_of_pow_mul_eq_integral (m := n + k)
    ((continuousOn_const.mul ((continuousOn_pow _).mul ha)).add
      (continuousOn_const.mul ((continuousOn_pow _).mul hb)))
    (M := ((n + k : ℕ) + k + 1 : ℝ) * C + |μ| * C) (fun ρ hρ => ?_)
    (fun _ hR => sphereCoeff_stokes_monogenic hf hD hP hR),
    ClassicalAnalysis.exists_tendsto_of_pow_mul_eq_integral (m := n + k + 1)
    ((continuousOn_const.mul ((continuousOn_pow _).mul hb)).sub
      (continuousOn_const.mul ((continuousOn_pow _).mul ha)))
    (M := 2 * C + |μ| * C) (fun ρ hρ => ?_)
    (fun _ hR => sphereCoeff_stokes_position hf hD hP hR)⟩
  · obtain ⟨h1, h2⟩ := hC ρ hρ
    have e1 := (abs_pow_mul_le hρ (n + k) (x := sphereCoeff f P ρ)).trans h1
    have e2 := (abs_pow_mul_le hρ (n + k + 1) (x := sphereCoeff f (polynomialPosition P) ρ)).trans h2
    refine (abs_add_le _ _).trans ?_
    simp only [Pi.mul_apply]
    rw [abs_mul _ (ρ ^ (n + k) * _), abs_mul μ,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + k : ℕ) + k + 1 : ℝ))]
    exact add_le_add (mul_le_mul_of_nonneg_left e1 (by positivity))
      (mul_le_mul_of_nonneg_left e2 (abs_nonneg μ))
  · obtain ⟨h1, h2⟩ := hC ρ hρ
    have e1 := (abs_pow_mul_le hρ (n + k + 2) (x := sphereCoeff f P ρ)).trans h1
    have e2 := (abs_pow_mul_le hρ (n + k + 1) (x := sphereCoeff f (polynomialPosition P) ρ)).trans h2
    refine (abs_sub _ _).trans ?_
    simp only [Pi.mul_apply]
    rw [abs_mul (2 : ℝ), abs_mul μ, abs_two]
    exact add_le_add (mul_le_mul_of_nonneg_left e2 (by positivity))
      (mul_le_mul_of_nonneg_left e1 (abs_nonneg μ))

/-! ## The traces in `L²(S^n)` -/

/-- The trace `ω ↦ f(rω)` as a class of `L²(S^n; Cl_{0,n+1})`, `0` where it is not continuous. -/
def hardySlice (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (r : ℝ) :
    CliffordSphereL2 (n + 1) := by
  classical
  exact if h : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u) then
    sphereDataL2 h else 0

theorem hardySlice_of_continuous {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {r : ℝ} (h : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u)) :
    hardySlice f r = sphereDataL2 h := by
  simp only [hardySlice, h, ↓reduceDIte]

/-- The mode coefficients are inner products with the trace. -/
theorem inner_sphereRestrictL2_hardySlice
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1})
    (q : CliffordPolynomial (n + 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    inner ℝ (sphereRestrictL2 (n + 1) q) (hardySlice f r) = sphereCoeff f q r := by
  rw [hardySlice_of_continuous (continuous_trace_of_continuousOn hf hr0 hr1)]
  exact inner_sphereContinuousL2 (continuous_sphereCoordinates_sphereRestrict q)
    (f := sphereRestrict (n + 1) q) (g := fun u => f (r • 𝔢 u))
    (continuous_trace_of_continuousOn hf hr0 hr1)

/-- `‖P_K x‖² = ∑ᵢ ⟪eᵢ, x⟫²` for an orthonormal basis `e` of `K`. -/
theorem norm_sq_starProjection_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Submodule ℝ E} [K.HasOrthogonalProjection] {J : Type*} [Fintype J]
    (e : OrthonormalBasis J ℝ K) (x : E) :
    ‖K.starProjection x‖ ^ 2 = ∑ i, inner ℝ (e i : E) x ^ 2 := by
  rw [Submodule.starProjection_apply, show ‖(K.orthogonalProjectionOnto x : E)‖ =
    ‖K.orthogonalProjectionOnto x‖ from rfl, ← e.sum_sq_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_inner, ← Submodule.starProjection_apply,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (e i).2]

/-- **The `k`-th mode in coordinates**: `M_k` has an orthonormal basis of restricted homogeneous
monogenic polynomials `P_i`, so `‖P(k) y‖² = ∑ᵢ ⟪P_i, y⟫²` and, by `Q(k) = −Ω P(k) Ω` and the
skew-adjointness of `Ω`, `‖Q(k) y‖² = ∑ᵢ ⟪x P_i, y⟫²`. -/
theorem exists_modeBasis (k : ℕ) : ∃ (m : ℕ) (P : Fin m → CliffordPolynomial (n + 1)),
    (∀ i, P i ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧ ∀ y : CliffordSphereL2 (n + 1),
      ‖sphericalMonogenicProjection (n + 1) k y‖ ^ 2 =
          ∑ i, inner ℝ (sphereRestrictL2 (n + 1) (P i)) y ^ 2 ∧
        ‖sphericalMonogenicPositionProjection (n + 1) k y‖ ^ 2 =
          ∑ i, inner ℝ (sphereRestrictL2 (n + 1) (polynomialPosition (P i))) y ^ 2 := by
  set e := stdOrthonormalBasis ℝ (sphericalMonogenicL2 (n + 1) k)
  have hmem : ∀ i, ∃ P ∈ homogeneousMonogenicSubmodule (n + 1) k,
      sphereRestrictL2 (n + 1) P = (e i : CliffordSphereL2 (n + 1)) := fun i =>
    Submodule.mem_map.1 (e i).2
  choose P hP hPe using hmem
  refine ⟨_, P, hP, fun y => ⟨?_, ?_⟩⟩
  · rw [sphericalMonogenicProjection, norm_sq_starProjection_eq_sum e]
    simp only [hPe]
  · rw [sphericalMonogenicPositionProjection_eq_neg, norm_neg, LinearIsometryEquiv.norm_map,
      sphericalMonogenicProjection, norm_sq_starProjection_eq_sum e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← spherePositionL2_sphereRestrictL2, hPe, inner_spherePositionL2_left, neg_sq]

/-- **The traces converge in `L²(S^n)`**: for `D f = μ f` in the unit ball with traces bounded in
`L²(S^n)` on `[0, 1)`, `f(r ·)` converges in `L²(S^n; Cl_{0,n+1})` as `r → 1⁻`.  The energy
`q_k(r) = ‖P(k) f_r‖² + ‖Q(k) f_r‖²` of the `k`-th mode is a finite sum of `A_P(r)² + A_{xP}(r)²`
(`exists_modeBasis`), each with a limit at `1` (`exists_tendsto_sphereCoeff`) and nondecreasing
for `k ≥ (2 + |μ|)²` (`monotoneOn_sphereCoeff_sq`); so `q_k(r) ≤ ℓ_k = lim q_k` for those `k`,
`∑ ℓ_k ≤ sup ‖f_r‖²`, and dominated convergence over the modes makes
`‖f_r − f_s‖² = ∑_k (‖P(k)(f_r − f_s)‖² + ‖Q(k)(f_r − f_s)‖²)` tend to `0`. -/
theorem exists_tendsto_hardySlice {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {C : ℝ}
    (hC : ∀ r ∈ Ico (0 : ℝ) 1, ‖hardySlice f r‖ ≤ C) :
    ∃ G : CliffordSphereL2 (n + 1), Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 G) := by
  have hfc : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1} := hf.continuousOn
  set F := hardySlice f with hFdef
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, one_pos⟩)
  -- the energies of the modes
  set q : ℕ → ℝ → ℝ := fun k r => ‖sphericalMonogenicProjection (n + 1) k (F r)‖ ^ 2 +
    ‖sphericalMonogenicPositionProjection (n + 1) k (F r)‖ ^ 2 with hqdef
  have hpars : ∀ r, HasSum (fun k => q k r) (‖F r‖ ^ 2) := fun r =>
    hasSum_norm_sq_sphericalMonogenicProjection_add (F r)
  have hq0 : ∀ k r, 0 ≤ q k r := fun k r => by positivity
  have hqC : ∀ (s : Finset ℕ), ∀ r ∈ Ico (0 : ℝ) 1, ∑ k ∈ s, q k r ≤ C ^ 2 := fun s r hr =>
    (sum_le_hasSum s (fun k _ => hq0 k r) (hpars r)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hC r hr) 2)
  -- each mode in coordinates
  choose m P hP hPy using fun k => exists_modeBasis (n := n) k
  have hqab : ∀ k, ∀ r ∈ Ico (0 : ℝ) 1, q k r = ∑ i, (sphereCoeff f (P k i) r ^ 2 +
      sphereCoeff f (polynomialPosition (P k i)) r ^ 2) := fun k r hr => by
    simp only [q, hFdef, (hPy k (hardySlice f r)).1, (hPy k (hardySlice f r)).2,
      ← Finset.sum_add_distrib, inner_sphereRestrictL2_hardySlice hfc _ hr.1 hr.2]
  have hcoefC : ∀ (u : CliffordPolynomial (n + 1)), ∀ r ∈ Ico (0 : ℝ) 1,
      |sphereCoeff f u r| ≤ ‖sphereRestrictL2 (n + 1) u‖ * C := fun u r hr => by
    rw [← inner_sphereRestrictL2_hardySlice hfc u hr.1 hr.2]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC r hr) (norm_nonneg _))
  -- the limits of the coefficients
  have hlim : ∀ k i, (∃ A, Tendsto (sphereCoeff f (P k i)) (𝓝[<] 1) (𝓝 A)) ∧
      ∃ B, Tendsto (sphereCoeff f (polynomialPosition (P k i))) (𝓝[<] 1) (𝓝 B) := fun k i =>
    exists_tendsto_sphereCoeff hf hD (hP k i)
      (C := (‖sphereRestrictL2 (n + 1) (P k i)‖ +
        ‖sphereRestrictL2 (n + 1) (polynomialPosition (P k i))‖) * C) fun r hr =>
      ⟨(hcoefC _ r hr).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (norm_nonneg _)) hC0),
        (hcoefC _ r hr).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
          (norm_nonneg _)) hC0)⟩
  choose A hA using fun k i => (hlim k i).1
  choose B hB using fun k i => (hlim k i).2
  set ℓ : ℕ → ℝ := fun k => ∑ i, (A k i ^ 2 + B k i ^ 2) with hℓdef
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ico_self
  have hqℓ : ∀ k, Tendsto (q k) (𝓝[<] 1) (𝓝 (ℓ k)) := fun k => by
    refine (tendsto_finsetSum _ fun i _ => ((hA k i).pow 2).add ((hB k i).pow 2)).congr' ?_
    filter_upwards [hev] with r hr
    exact (hqab k r hr).symm
  have hℓ0 : ∀ k, 0 ≤ ℓ k := fun k => by positivity
  -- the high modes grow
  set k0 := ⌈(2 + |μ|) ^ 2⌉₊ with hk0
  have hqle : ∀ k, k0 ≤ k → ∀ r ∈ Ico (0 : ℝ) 1, q k r ≤ ℓ k := fun k hk r hr => by
    have hk' : (2 + |μ|) ^ 2 ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hmono : MonotoneOn (q k) (Ico 0 1) := fun r hr r' hr' hrr' => by
      rw [hqab k r hr, hqab k r' hr']
      exact Finset.sum_le_sum fun i _ => monotoneOn_sphereCoeff_sq hf hD hk' (hP k i) hr hr' hrr'
    refine ge_of_tendsto (hqℓ k) ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2] with r' hr'
    exact hmono hr ⟨hr.1.trans hr'.1.le, hr'.2⟩ hr'.1.le
  have hℓsum : Summable ℓ := summable_of_sum_range_le hℓ0 fun N =>
    le_of_tendsto (tendsto_finsetSum _ fun k _ => hqℓ k)
      (by filter_upwards [hev] with r hr using hqC _ r hr)
  -- dominated convergence over the modes
  set t : ℝ × ℝ → ℕ → ℝ := fun p k =>
    ‖sphericalMonogenicProjection (n + 1) k (F p.1 - F p.2)‖ ^ 2 +
      ‖sphericalMonogenicPositionProjection (n + 1) k (F p.1 - F p.2)‖ ^ 2 with htdef
  set bound : ℕ → ℝ := fun k => if k < k0 then 4 * C ^ 2 else 4 * ℓ k with hbdef
  have hbsum : Summable bound := by
    refine (hℓsum.mul_left 4).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k0] with k hk
    simp [bound, not_lt.2 hk]
  have hevp : ∀ᶠ p in (𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ)),
      p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 :=
    (hev.prod_mk hev).mono fun p hp => hp
  have hsq2 : ∀ x y : CliffordSphereL2 (n + 1), ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
    fun x y => by
      have := norm_sub_le x y
      nlinarith [norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]
  have hbound : ∀ᶠ p in (𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ)), ∀ k, ‖t p k‖ ≤ bound k := by
    filter_upwards [hevp] with p hp k
    have ht : t p k ≤ 2 * q k p.1 + 2 * q k p.2 := by
      simp only [t, q, map_sub]
      nlinarith [hsq2 (sphericalMonogenicProjection (n + 1) k (F p.1))
          (sphericalMonogenicProjection (n + 1) k (F p.2)),
        hsq2 (sphericalMonogenicPositionProjection (n + 1) k (F p.1))
          (sphericalMonogenicPositionProjection (n + 1) k (F p.2))]
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hk : k < k0
    · have h1 := hqC {k} p.1 hp.1
      have h2 := hqC {k} p.2 hp.2
      simp only [Finset.sum_singleton] at h1 h2
      simp only [bound, hk, ↓reduceIte]
      linarith
    · have h1 := hqle k (not_lt.1 hk) p.1 hp.1
      have h2 := hqle k (not_lt.1 hk) p.2 hp.2
      simp only [bound, hk, ↓reduceIte]
      linarith
  have hab : ∀ k, Tendsto (fun p => t p k) ((𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ))) (𝓝 0) := by
    intro k
    have hlimk : Tendsto (fun p : ℝ × ℝ => ∑ i, ((sphereCoeff f (P k i) p.1 -
        sphereCoeff f (P k i) p.2) ^ 2 + (sphereCoeff f (polynomialPosition (P k i)) p.1 -
          sphereCoeff f (polynomialPosition (P k i)) p.2) ^ 2))
        ((𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ))) (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin (m k))) fun i _ =>
        ((((hA k i).comp tendsto_fst).sub ((hA k i).comp tendsto_snd)).pow 2).add
          ((((hB k i).comp tendsto_fst).sub ((hB k i).comp tendsto_snd)).pow 2)
      simpa using h
    refine hlimk.congr' ?_
    filter_upwards [hevp] with p hp
    simp only [t, hFdef, (hPy k _).1, (hPy k _).2, ← Finset.sum_add_distrib, inner_sub_right,
      inner_sphereRestrictL2_hardySlice hfc _ hp.1.1 hp.1.2,
      inner_sphereRestrictL2_hardySlice hfc _ hp.2.1 hp.2.2]
  have hT := tendsto_tsum_of_dominated_convergence hbsum hab hbound
  simp only [tsum_zero] at hT
  have hT' : Tendsto (fun p : ℝ × ℝ => ‖F p.1 - F p.2‖ ^ 2)
      ((𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ))) (𝓝 0) :=
    hT.congr fun p => (hasSum_norm_sq_sphericalMonogenicProjection_add (F p.1 - F p.2)).tsum_eq
  have hdist : Tendsto (fun p : ℝ × ℝ => dist (F p.1) (F p.2))
      ((𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ))) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hT'
    rw [Real.sqrt_zero] at h
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  have hcau : Cauchy (map F (𝓝[<] 1)) := by
    refine cauchy_map_iff.2 ⟨inferInstance, ?_⟩
    rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    exact hdist
  exact cauchy_map_iff_exists_tendsto.1 hcau

/-! ## The Hardy module in terms of the traces -/

/-- `‖f_r‖² = 2^{n+1} ‖f(r ·)‖²_{L²}`: `|a|₀² = 2^{n+1} [ā a]₀`. -/
theorem ballSphereNormSq_eq {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {r : ℝ} (h : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u)) :
    ballSphereNormSq f r = 2 ^ (n + 1) * ‖hardySlice f r‖ ^ 2 := by
  have h2 : ‖sphereContinuousL2 (n + 1) ⟨fun u => cliffordCoordinates f (r • 𝔢 u), h⟩‖ ^ 2 =
      sphereScalarInner (fun u => f (r • 𝔢 u)) (fun u => f (r • 𝔢 u)) :=
    norm_sq_sphereContinuousL2 (f := fun u => f (r • 𝔢 u)) h
  rw [ballSphereNormSq, hardySlice_of_continuous h, sphereDataL2, h2, sphereScalarInner,
    ← integral_const_mul]
  congr 1
  funext u
  rw [← real_inner_self_eq_norm_sq, inner_cliffordSelf]
  show 2 ^ (n + 1) * cliffordScalarCoord (n + 1) (f (r • 𝔢 u) * cliffordConj (f (r • 𝔢 u))) = _
  rw [cliffordScalarCoord_mul_comm]

/-- `(f_r, g_r)` is the Clifford-valued pairing of the traces in `L²(S^n)`. -/
theorem ballSphereInner_eq {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {r : ℝ} (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u))
    (hg : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (r • 𝔢 u)) :
    ballSphereInner f g r = cliffordSphereInnerL2 (hardySlice f r) (hardySlice g r) := by
  rw [hardySlice_of_continuous hf, hardySlice_of_continuous hg, sphereDataL2, sphereDataL2]
  exact (cliffordSphereInnerL2_sphereContinuousL2 (f := fun u => f (r • 𝔢 u))
      (g := fun u => g (r • 𝔢 u)) hf hg).symm

/-- The sphere norms of `f ∈ H²_μ` are bounded on `[0, 1)`: by their limit near `1`, by the
supremum of `f` on a closed ball before. -/
theorem IsDiracEigenHardy.exists_bound {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenHardy μ f) :
    ∃ C, ∀ r ∈ Ico (0 : ℝ) 1, ‖hardySlice f r‖ ≤ C := by
  obtain ⟨hC1, -, L, hL⟩ := hf
  have hfc : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1} := hC1.continuousOn
  obtain ⟨r1, hr1, hr1'⟩ : ∃ r1 ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r1 1, ballSphereNormSq f r ≤ L + 1 := by
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ballSphereNormSq f r ≤ L + 1 :=
      hL.eventually (Iic_mem_nhds (by linarith))
    obtain ⟨l, hl, hlI⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 from one_pos)).1 hev
    exact ⟨max l (1 / 2), ⟨by positivity, max_lt hl (by norm_num)⟩,
      fun r hr => hlI ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩⟩
  obtain ⟨M, hM⟩ := (isCompact_euclideanClosedBall (0 : EuclideanPoint (n + 1)) r1).exists_bound_of_continuousOn
    (hfc.mono fun x hx => euclideanNormSq_lt_one_of_le hr1.2 (by simpa [euclideanClosedBall] using hx))
  refine ⟨max (√((L + 1) / 2 ^ (n + 1))) (‖sphereContinuousL2 (n + 1)‖ * max M 0),
    fun r hr => ?_⟩
  have hc := continuous_trace_of_continuousOn hfc hr.1 hr.2
  by_cases hrr : r ≤ r1
  · refine le_max_of_le_right ?_
    rw [hardySlice_of_continuous hc]
    refine norm_sphereDataL2_le hc (le_max_right _ _) fun u => (hM _ ?_).trans (le_max_left _ _)
    show euclideanNorm (r • 𝔢 u - 0) ≤ r1
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hr.1]
    exact hrr
  · refine le_max_of_le_left (Real.le_sqrt_of_sq_le ?_)
    have h := hr1' r ⟨not_le.1 hrr, hr.2⟩
    rw [ballSphereNormSq_eq hc] at h
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- **`H²_μ` through the traces**: `f ∈ H²_μ` when it is a `C¹` eigenfunction whose sphere norms
are bounded on `[0, 1)`; its traces then converge in `L²(S^n)`. -/
theorem isDiracEigenHardy_of_bound {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {C : ℝ}
    (hC : ∀ r ∈ Ico (0 : ℝ) 1, ‖hardySlice f r‖ ≤ C) : IsDiracEigenHardy μ f := by
  obtain ⟨G, hG⟩ := exists_tendsto_hardySlice hf hD hC
  refine ⟨hf, hD, 2 ^ (n + 1) * ‖G‖ ^ 2, ((hG.norm.pow 2).const_mul _).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
  exact (ballSphereNormSq_eq (continuous_trace_of_continuousOn hf.continuousOn hr.1.le hr.2)).symm

/-- The traces of `f ∈ H²_μ` converge in `L²(S^n)`. -/
theorem IsDiracEigenHardy.exists_tendsto_hardySlice {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenHardy μ f) :
    ∃ G, Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 G) := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  exact CliffordAnalysis.exists_tendsto_hardySlice hf.1 hf.2.1 hC

/-! ## A uniform bound by the boundary values -/

/-- The energy `‖P(k) f_r‖² + ‖Q(k) f_r‖²` of the `k`-th mode of the traces, as a finite sum of
squares of mode coefficients. -/
theorem exists_modeEnergy {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1}) (k : ℕ) :
    ∃ (m : ℕ) (P : Fin m → CliffordPolynomial (n + 1)),
      (∀ i, P i ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧ ∀ r ∈ Ico (0 : ℝ) 1,
        ‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖ ^ 2 +
            ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖ ^ 2 =
          ∑ i, (sphereCoeff f (P i) r ^ 2 + sphereCoeff f (polynomialPosition (P i)) r ^ 2) := by
  obtain ⟨m, P, hP, hPy⟩ := exists_modeBasis (n := n) k
  refine ⟨m, P, hP, fun r hr => ?_⟩
  simp only [(hPy _).1, (hPy _).2, ← Finset.sum_add_distrib,
    inner_sphereRestrictL2_hardySlice hfc _ hr.1 hr.2]

/-- The energy of the `k`-th mode grows for `k ≥ (2 + |μ|)²`. -/
theorem monotoneOn_modeEnergy {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {k : ℕ}
    (hk : (2 + |μ|) ^ 2 ≤ k) :
    MonotoneOn (fun r => ‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖ ^ 2 +
      ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖ ^ 2) (Ico 0 1) := by
  obtain ⟨m, P, hP, hE⟩ := exists_modeEnergy hf.continuousOn k
  intro r hr r' hr' hrr'
  simp only [hE r hr, hE r' hr']
  exact Finset.sum_le_sum fun i _ => monotoneOn_sphereCoeff_sq hf hD hk (hP i) hr hr' hrr'

/-- The energy of every mode decreases at most exponentially near `1`: `e^{4(n+k) r}` times it is
nondecreasing on `[1/2, 1)` (`ClassicalAnalysis.monotoneOn_exp_mul_sq_add_sq`). -/
theorem monotoneOn_exp_mul_modeEnergy {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) (k : ℕ) :
    MonotoneOn (fun r => Real.exp (4 * ((n + k : ℕ) : ℝ) * r) *
      (‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖ ^ 2))
      (Ico (1 / 2) 1) := by
  obtain ⟨m, P, hP, hE⟩ := exists_modeEnergy hf.continuousOn k
  have hsub : Ico (1 / 2 : ℝ) 1 ⊆ Ico 0 1 := Ico_subset_Ico_left (by norm_num)
  intro r hr r' hr' hrr'
  simp only [hE r (hsub hr), hE r' (hsub hr'), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ClassicalAnalysis.monotoneOn_exp_mul_sq_add_sq (K := n + k)
    (continuousOn_sphereCoeff hf.continuousOn _) (continuousOn_sphereCoeff hf.continuousOn _)
    (fun _ hR => sphereCoeff_stokes_monogenic hf hD (hP i) hR)
    (fun _ hR => sphereCoeff_stokes_position hf hD (hP i) hR) hr hr' hrr'

/-- **The traces are bounded by the boundary value**: for `D f = μ f` in the unit ball with
`f(r ·) → G` in `L²(S^n)`, `‖f(r ·)‖² ≤ e^{4(n + k₀)} ‖G‖²` on `[1/2, 1)`,
`k₀ = ⌈(2 + |μ|)²⌉`: the modes `k ≥ k₀` grow to their limits, the others lose at most the factor
`e^{4(n + k)}`. -/
theorem norm_sq_hardySlice_le {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1})
    {G : CliffordSphereL2 (n + 1)} (hG : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 G)) {r : ℝ}
    (hr : r ∈ Ico (1 / 2 : ℝ) 1) :
    ‖hardySlice f r‖ ^ 2 ≤ Real.exp (4 * ((n + ⌈(2 + |μ|) ^ 2⌉₊ : ℕ) : ℝ)) * ‖G‖ ^ 2 := by
  set k0 := ⌈(2 + |μ|) ^ 2⌉₊ with hk0
  set c := Real.exp (4 * ((n + k0 : ℕ) : ℝ)) with hc
  have hc1 : 1 ≤ c := Real.one_le_exp (by positivity)
  set q : ℕ → ℝ → ℝ := fun k r => ‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖ ^ 2 +
    ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖ ^ 2 with hqdef
  set ℓ : ℕ → ℝ := fun k => ‖sphericalMonogenicProjection (n + 1) k G‖ ^ 2 +
    ‖sphericalMonogenicPositionProjection (n + 1) k G‖ ^ 2 with hℓdef
  have hqℓ : ∀ k, Tendsto (q k) (𝓝[<] 1) (𝓝 (ℓ k)) := fun k =>
    ((((sphericalMonogenicProjection (n + 1) k).continuous.tendsto G).comp hG).norm.pow 2).add
      ((((sphericalMonogenicPositionProjection (n + 1) k).continuous.tendsto G).comp hG).norm.pow 2)
  have hℓ0 : ∀ k, 0 ≤ ℓ k := fun k => by positivity
  have hr0 : r ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hle : ∀ k, q k r ≤ c * ℓ k := by
    intro k
    by_cases hk : k0 ≤ k
    · have hk' : (2 + |μ|) ^ 2 ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      have hmono := monotoneOn_modeEnergy hf hD hk'
      have : q k r ≤ ℓ k := ge_of_tendsto (hqℓ k) (by
        filter_upwards [Ioo_mem_nhdsLT hr.2] with r' hr'
        exact hmono hr0 ⟨hr0.1.trans hr'.1.le, hr'.2⟩ hr'.1.le)
      nlinarith [hℓ0 k]
    · have hmono := monotoneOn_exp_mul_modeEnergy hf hD k
      set K : ℝ := ((n + k : ℕ) : ℝ)
      have hlim : Tendsto (fun s => Real.exp (4 * K * s) * q k s) (𝓝[<] 1)
          (𝓝 (Real.exp (4 * K * 1) * ℓ k)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 1
          |>.mono_left nhdsWithin_le_nhds).mul (hqℓ k)
      have h1 : Real.exp (4 * K * r) * q k r ≤ Real.exp (4 * K * 1) * ℓ k :=
        ge_of_tendsto hlim (by
          filter_upwards [Ioo_mem_nhdsLT hr.2] with r' hr'
          exact hmono hr ⟨hr.1.trans hr'.1.le, hr'.2⟩ hr'.1.le)
      have hK0 : 0 ≤ K := Nat.cast_nonneg _
      have he1 : 1 ≤ Real.exp (4 * K * r) := Real.one_le_exp (by nlinarith [hr0.1])
      have hq0 : 0 ≤ q k r := by positivity
      have hKc : Real.exp (4 * K * 1) ≤ c := by
        rw [hc, Real.exp_le_exp, mul_one]
        have : ((n + k : ℕ) : ℝ) ≤ ((n + k0 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + k ≤ n + k0)
        linarith
      calc q k r ≤ Real.exp (4 * K * r) * q k r := le_mul_of_one_le_left hq0 he1
        _ ≤ Real.exp (4 * K * 1) * ℓ k := h1
        _ ≤ c * ℓ k := mul_le_mul_of_nonneg_right hKc (hℓ0 k)
  exact hasSum_le hle (hasSum_norm_sq_sphericalMonogenicProjection_add (hardySlice f r))
    ((hasSum_norm_sq_sphericalMonogenicProjection_add G).mul_left c)

end CliffordAnalysis
