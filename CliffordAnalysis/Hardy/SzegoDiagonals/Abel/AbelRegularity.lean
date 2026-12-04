/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Variation.AbelChain
public import CliffordAnalysis.Hardy.SphereHilbertTransform

@[expose] public section

/-!
# Actual spherical Abel operators on diagonal graph norms

The released `sphereMultiplierL2` supplies the actual spherical projections.
Here its Abel coefficients are constructed, rather than assumed to satisfy a
strong-approximation hypothesis. The resulting operators are contractions and
converge strongly on the graph of every actual spherical diagonal operator.
In particular this applies to all finite powers of `1 + |Γ|`; on Hardy modes
these are the graph norms of powers of `1 + N`.

No claim is made that the degree operator itself is bounded on Hardy L², or
that multiplication by the cap profiles has yet been bounded between these
graph spaces. Those are separate inputs to the four-operator chain argument.
-/

noncomputable section

open Filter Topology ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingDegreeScale

/-- A common realization of all contractive spherical spectral multipliers.
Its application is the actual released sphereMultiplierL2. -/
def boundedMultiplier (n : ℕ) (ν : ℕ ⊕ ℕ → ℝ) (hν : ∀ i, |ν i| ≤ 1) :
    CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  LinearMap.mkContinuous
    { toFun := sphereMultiplierL2 ν
      map_add' := (sphereMultiplierL2_bounded_selfAdjoint (n := n) hν).1
      map_smul' := (sphereMultiplierL2_bounded_selfAdjoint (n := n) hν).2.1 }
    1 (sphereMultiplierL2_bounded_selfAdjoint (n := n) hν).2.2.1

theorem boundedMultiplier_apply (n : ℕ) (ν : ℕ ⊕ ℕ → ℝ)
    (hν : ∀ i, |ν i| ≤ 1) (f : CliffordSphereL2 n) :
    boundedMultiplier n ν hν f = sphereMultiplierL2 ν f := rfl

theorem norm_boundedMultiplier_apply_le (n : ℕ) (ν : ℕ ⊕ ℕ → ℝ)
    (hν : ∀ i, |ν i| ≤ 1) (f : CliffordSphereL2 n) :
    ‖boundedMultiplier n ν hν f‖ ≤ ‖f‖ := by
  rw [boundedMultiplier_apply]
  simpa only [one_mul] using
    (sphereMultiplierL2_bounded_selfAdjoint (n := n) hν).2.2.1 f

theorem starProjection_boundedMultiplier (n : ℕ) (ν : ℕ ⊕ ℕ → ℝ)
    (hν : ∀ i, |ν i| ≤ 1) (f : CliffordSphereL2 n) (i : ℕ ⊕ ℕ) :
    (sphericalDiracPiece n i).starProjection (boundedMultiplier n ν hν f) =
      ν i • (sphericalDiracPiece n i).starProjection f :=
  starProjection_sphereMultiplierL2 hν f i

end CliffordAnalysis.SzegoDiagonals.ExistingDegreeScale

namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelRegularity

/-- Extend the radius harmlessly outside the interval used by Abel limits. -/
def abelRadius (r : ℝ) : ℝ := max 0 (min r 1)

theorem abelRadius_nonneg (r : ℝ) : 0 ≤ abelRadius r := le_max_left _ _

theorem abelRadius_le_one (r : ℝ) : abelRadius r ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

theorem abelRadius_eq {r : ℝ} (hr : r ∈ Set.Icc 0 1) : abelRadius r = r := by
  rw [abelRadius, min_eq_left hr.2, max_eq_right hr.1]

/-- Degree on the two spherical families. Only the interior family is used
by the Hardy-space chain. The exterior choice supplies a bounded extension. -/
def abelDegree : ℕ ⊕ ℕ → ℕ := Sum.elim id id

/-- The Abel coefficient `r ^ k` on the spherical-monogenic pieces of degree `k`, with `r` clamped
to `[0, 1]`. -/
def abelCoeff (r : ℝ) (i : ℕ ⊕ ℕ) : ℝ := abelRadius r ^ abelDegree i

theorem abelCoeff_nonneg (r : ℝ) (i : ℕ ⊕ ℕ) : 0 ≤ abelCoeff r i :=
  pow_nonneg (abelRadius_nonneg r) _

theorem abs_abelCoeff_le_one (r : ℝ) (i : ℕ ⊕ ℕ) : |abelCoeff r i| ≤ 1 := by
  rw [abs_of_nonneg (abelCoeff_nonneg r i)]
  exact pow_le_one₀ (abelRadius_nonneg r) (abelRadius_le_one r)

/-- The actual spherical spectral multiplier with Abel coefficients. -/
def sphereAbelL2 (n : ℕ) (r : ℝ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  ExistingDegreeScale.boundedMultiplier n (abelCoeff r) (abs_abelCoeff_le_one r)

theorem sphereAbelL2_apply (n : ℕ) (r : ℝ) (f : CliffordSphereL2 n) :
    sphereAbelL2 n r f = sphereMultiplierL2 (abelCoeff r) f := rfl

theorem norm_sphereAbelL2_apply_le (n : ℕ) (r : ℝ) (f : CliffordSphereL2 n) :
    ‖sphereAbelL2 n r f‖ ≤ ‖f‖ :=
  ExistingDegreeScale.norm_boundedMultiplier_apply_le n _ _ f

theorem norm_sphereAbelL2_le (n : ℕ) (r : ℝ) : ‖sphereAbelL2 n r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using norm_sphereAbelL2_apply_le n r f

theorem starProjection_sphereAbelL2 (n : ℕ) (r : ℝ)
    (f : CliffordSphereL2 n) (i : ℕ ⊕ ℕ) :
    (sphericalDiracPiece n i).starProjection (sphereAbelL2 n r f) =
      abelCoeff r i • (sphericalDiracPiece n i).starProjection f :=
  ExistingDegreeScale.starProjection_boundedMultiplier n _ _ f i

/-- On the genuine interior spherical monogenic eigenspaces, this is the
usual Abel multiplier `r^k`, without an additional analytic hypothesis. -/
theorem sphereAbelL2_of_mem_sphericalMonogenicL2 {n k : ℕ} {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicL2 n k) : sphereAbelL2 n r f = r ^ k • f := by
  have h := sphereMultiplierL2_of_mem (abs_abelCoeff_le_one r)
    (j := Sum.inl k) hf
  simpa only [sphereAbelL2_apply, abelCoeff, abelDegree, Sum.elim_inl,
    id_eq, abelRadius_eq hr] using h

theorem starProjection_inr_eq_zero_of_mem_hardyL2 {n : ℕ}
    {f : CliffordSphereL2 n} (hf : f ∈ hardyL2 n) (k : ℕ) :
    (sphericalDiracPiece n (.inr k)).starProjection f = 0 := by
  refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
  have h1 : sphericalMonogenicPositionL2 n k ≤ (hardyL2 n)ᗮ := by
    rw [orthogonal_hardyL2]
    exact sphericalMonogenicPositionL2_le_hardyOuterL2 k
  exact Submodule.isOrtho_iff_le.1 (Submodule.isOrtho_iff_le.2 h1).symm hf

end CliffordAnalysis.SzegoDiagonals.ExistingAbelRegularity

namespace CliffordAnalysis.SzegoDiagonals.ExistingDegreeScale

open ExistingAbelRegularity

theorem boundedMultiplier_mem_hardyL2 {n : ℕ} (ν : ℕ ⊕ ℕ → ℝ)
    (hν : ∀ i, |ν i| ≤ 1) {f : CliffordSphereL2 n} (hf : f ∈ hardyL2 n) :
    boundedMultiplier n ν hν f ∈ hardyL2 n := by
  apply mem_hardyL2_of_forall_inr
  intro k
  rw [starProjection_boundedMultiplier, starProjection_inr_eq_zero_of_mem_hardyL2 hf,
    smul_zero]

end CliffordAnalysis.SzegoDiagonals.ExistingDegreeScale

namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelRegularity

/-- The concrete regularizers preserve the actual spherical Hardy space. -/
theorem sphereAbelL2_mem_hardyL2 {n : ℕ} (r : ℝ)
    {f : CliffordSphereL2 n} (hf : f ∈ hardyL2 n) :
    sphereAbelL2 n r f ∈ hardyL2 n :=
  ExistingDegreeScale.boundedMultiplier_mem_hardyL2 (abelCoeff r)
    (abs_abelCoeff_le_one r) hf

/-- Strong Abel convergence in the actual spherical L² space. -/
theorem tendsto_sphereAbelL2 (n : ℕ) (f : CliffordSphereL2 n) :
    Tendsto (fun r => sphereAbelL2 n r f) (𝓝 1) (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ r : ℝ, ‖sphereAbelL2 n r f - f‖ ^ 2 =
      ∑' i, (abelCoeff r i - 1) ^ 2 * ‖(sphericalDiracPiece n i).starProjection f‖ ^ 2 := by
    intro r
    refine ((hasSum_norm_sq_starProjection_of_isHilbertSum
      sphericalDiracPiece_isHilbertSum (sphereAbelL2 n r f - f)).congr_fun
      fun i => ?_).tsum_eq.symm
    rw [map_sub, starProjection_sphereAbelL2,
      show ∀ (a : ℝ) (v : CliffordSphereL2 n), a • v - v = (a - 1) • v
        from fun a v => by rw [sub_smul, one_smul],
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hlim : Tendsto (fun r => ∑' i, (abelCoeff r i - 1) ^ 2 *
      ‖(sphericalDiracPiece n i).starProjection f‖ ^ 2)
      (𝓝 1) (𝓝 (∑' _ : ℕ ⊕ ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun i => ‖(sphericalDiracPiece n i).starProjection f‖ ^ 2)
      (hasSum_norm_sq_starProjection_of_isHilbertSum
        sphericalDiracPiece_isHilbertSum f).summable (fun i => ?_) ?_
    · have hc : Continuous fun r : ℝ => (abelCoeff r i - 1) ^ 2 *
          ‖(sphericalDiracPiece n i).starProjection f‖ ^ 2 := by
        unfold abelCoeff abelRadius
        fun_prop
      simpa [abelCoeff, abelRadius] using hc.tendsto 1
    · exact Eventually.of_forall fun r i => by
        have h0 := abelCoeff_nonneg r i
        have h1 : abelCoeff r i ≤ 1 := (le_abs_self _).trans (abs_abelCoeff_le_one r i)
        rw [Real.norm_of_nonneg (by positivity)]
        have hs : (abelCoeff r i - 1) ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (by positivity) hs
  rw [tsum_zero] at hlim
  have h2 : Tendsto (fun r => ‖sphereAbelL2 n r f - f‖ ^ 2) (𝓝 1) (𝓝 0) := by
    simpa only [hsq] using hlim
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h3

/-- The graph uses the actual released unbounded diagonal operator, and
inherits the product norm `max (norm f) (norm (T f))`. -/
abbrev diagonalGraph (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) :=
  (diagonalOperator (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily μ).graph

/-- A pointwise comparison of weighted spectral norms transfers membership
in the actual diagonal domain, without any boundedness of the weights. -/
theorem mem_diagonalDomain_of_weighted_projection_norm_le {n : ℕ}
    (μ ν : ℕ ⊕ ℕ → ℝ) {f g : CliffordSphereL2 n}
    (hg : g ∈ diagonalDomain (sphericalDiracPiece n) ν)
    (h : ∀ i, ‖μ i • (sphericalDiracPiece n i).starProjection f‖ ≤
      ‖ν i • (sphericalDiracPiece n i).starProjection g‖) :
    f ∈ diagonalDomain (sphericalDiracPiece n) μ := by
  rw [mem_diagonalDomain] at hg ⊢
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => pow_le_pow_left₀ (norm_nonneg _) (h i) 2) hg

/-- An actual L² majorant supplies the comparison via Parseval. -/
theorem mem_diagonalDomain_of_projection_majorant {n : ℕ}
    (μ : ℕ ⊕ ℕ → ℝ) {f g : CliffordSphereL2 n}
    (h : ∀ i, ‖μ i • (sphericalDiracPiece n i).starProjection f‖ ≤
      ‖(sphericalDiracPiece n i).starProjection g‖) :
    f ∈ diagonalDomain (sphericalDiracPiece n) μ := by
  have hg : g ∈ diagonalDomain (sphericalDiracPiece n) (fun _ => 1) := by
    rw [mem_diagonalDomain]
    simpa only [one_smul] using (hasSum_norm_sq_starProjection_of_isHilbertSum
      sphericalDiracPiece_isHilbertSum g).summable
  exact mem_diagonalDomain_of_weighted_projection_norm_le μ (fun _ => 1) hg
    (fun i => by simpa only [one_smul] using h i)

/-- Complete spectral data of two actual L² vectors characterize a graph
pair: the weighted domain condition follows from Parseval for the second
vector and does not have to be proved independently. -/
theorem mem_diagonalGraph_of_starProjection_eq {n : ℕ} (μ : ℕ ⊕ ℕ → ℝ)
    {f g : CliffordSphereL2 n}
    (hproj : ∀ i, (sphericalDiracPiece n i).starProjection g =
      μ i • (sphericalDiracPiece n i).starProjection f) :
    (f, g) ∈ diagonalGraph n μ := by
  rw [mem_graph_diagonalOperator_iff μ sphericalDiracPiece_isHilbertSum]
  refine ⟨mem_diagonalDomain_of_projection_majorant μ (g := g) ?_, hproj⟩
  intro i
  rw [hproj]

/-- Abel multiplication preserves every actual diagonal domain. -/
theorem sphereAbelL2_mem_diagonalDomain {n : ℕ} (μ : ℕ ⊕ ℕ → ℝ)
    (r : ℝ) {f : CliffordSphereL2 n}
    (hf : f ∈ diagonalDomain (sphericalDiracPiece n) μ) :
    sphereAbelL2 n r f ∈ diagonalDomain (sphericalDiracPiece n) μ := by
  apply mem_diagonalDomain_of_weighted_projection_norm_le μ μ hf
  intro i
  rw [starProjection_sphereAbelL2, smul_comm (μ i) (abelCoeff r i),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_abelCoeff_le_one r i)

/-- The two components of the graph are transformed by the same multiplier:
this proves commutation with the actual unbounded operator on its domain. -/
theorem sphereAbelL2_mem_diagonalGraph {n : ℕ} (μ : ℕ ⊕ ℕ → ℝ)
    (r : ℝ) {f g : CliffordSphereL2 n} (hfg : (f, g) ∈ diagonalGraph n μ) :
    (sphereAbelL2 n r f, sphereAbelL2 n r g) ∈ diagonalGraph n μ := by
  rw [mem_graph_diagonalOperator_iff μ sphericalDiracPiece_isHilbertSum] at hfg
  apply mem_diagonalGraph_of_starProjection_eq μ
  intro i
  rw [starProjection_sphereAbelL2, hfg.2, starProjection_sphereAbelL2,
    smul_comm]

/-- Abel operators lifted to the actual graph norm. -/
def graphAbel (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) (r : ℝ) :
    diagonalGraph n μ →L[ℝ] diagonalGraph n μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨(sphereAbelL2 n r f.1.1, sphereAbelL2 n r f.1.2),
        sphereAbelL2_mem_diagonalGraph μ r f.2⟩
      map_add' := fun f g => by
        apply Subtype.ext
        apply Prod.ext <;> simp
      map_smul' := fun c f => by
        apply Subtype.ext
        apply Prod.ext <;> simp }
    1 (fun f => by
      change max ‖sphereAbelL2 n r f.1.1‖ ‖sphereAbelL2 n r f.1.2‖ ≤
        1 * max ‖f.1.1‖ ‖f.1.2‖
      rw [one_mul]
      exact max_le_max (norm_sphereAbelL2_apply_le _ _ _) (norm_sphereAbelL2_apply_le _ _ _))

theorem graphAbel_apply (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) (r : ℝ)
    (f : diagonalGraph n μ) :
    (graphAbel n μ r f : CliffordSphereL2 n × CliffordSphereL2 n) =
      (sphereAbelL2 n r f.1.1, sphereAbelL2 n r f.1.2) := rfl

theorem norm_graphAbel_apply_le (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) (r : ℝ)
    (f : diagonalGraph n μ) : ‖graphAbel n μ r f‖ ≤ ‖f‖ := by
  change max ‖sphereAbelL2 n r f.1.1‖ ‖sphereAbelL2 n r f.1.2‖ ≤ max ‖f.1.1‖ ‖f.1.2‖
  exact max_le_max (norm_sphereAbelL2_apply_le _ _ _) (norm_sphereAbelL2_apply_le _ _ _)

theorem norm_graphAbel_le (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) (r : ℝ) :
    ‖graphAbel n μ r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using norm_graphAbel_apply_le n μ r f

theorem tendsto_graphAbel (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) (f : diagonalGraph n μ) :
    Tendsto (fun r => graphAbel n μ r f) (𝓝 1) (𝓝 f) := by
  have hp := (tendsto_sphereAbelL2 n f.1.1).prodMk_nhds (tendsto_sphereAbelL2 n f.1.2)
  exact tendsto_subtype_rng.mpr hp

/-- The generic chain theorem's hypotheses are now discharged for these
concrete graph-space Abel operators. -/
theorem graphAbel_strongApproximation (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) :
    AbelChain.StrongApproximation (graphAbel n μ) (𝓝 1) :=
  ⟨⟨1, Eventually.of_forall (norm_graphAbel_le n μ)⟩, tendsto_graphAbel n μ⟩

/-- The degree weight `(1 + |λᵢ|) ^ s`, with `λᵢ` the eigenvalue of the spherical Dirac operator on
the `i`-th piece. -/
def degreeWeight (n s : ℕ) (i : ℕ ⊕ ℕ) : ℝ :=
  (1 + |sphericalDiracEigenvalue n i|) ^ s

/-- On Hardy modes the weight is exactly `(1+k)^s`, i.e. `(1+N)^s`. -/
theorem degreeWeight_inl (n s k : ℕ) : degreeWeight n s (.inl k) = (1 + (k : ℝ)) ^ s := by
  simp [degreeWeight, sphericalDiracEigenvalue]

/-- The graph of the diagonal operator with degree weight `(1 + |λ|) ^ s`, with its graph norm. -/
abbrev degreeGraph (n s : ℕ) := diagonalGraph n (degreeWeight n s)

/-- Abel regularization on the graph with degree weight `(1 + |λ|) ^ s`. -/
abbrev degreeAbel (n s : ℕ) := graphAbel n (degreeWeight n s)

/-- Strong Abel approximation at every finite degree-graph level. -/
theorem degreeAbel_strongApproximation (n s : ℕ) :
    AbelChain.StrongApproximation (degreeAbel n s) (𝓝 1) :=
  graphAbel_strongApproximation n (degreeWeight n s)

/-- Restrict both components of the actual graph to the actual Hardy space. -/
abbrev hardyDiagonalGraph (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) :=
  diagonalGraph n μ ⊓ (hardyL2 n).prod (hardyL2 n)

/-- Abel regularization on the genuine Hardy graph, with its inherited graph norm. -/
def hardyGraphAbel (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) (r : ℝ) :
    hardyDiagonalGraph n μ →L[ℝ] hardyDiagonalGraph n μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨(sphereAbelL2 n r f.1.1, sphereAbelL2 n r f.1.2),
        sphereAbelL2_mem_diagonalGraph μ r f.2.1,
        sphereAbelL2_mem_hardyL2 r f.2.2.1, sphereAbelL2_mem_hardyL2 r f.2.2.2⟩
      map_add' := fun f g => by
        apply Subtype.ext
        apply Prod.ext <;> simp
      map_smul' := fun c f => by
        apply Subtype.ext
        apply Prod.ext <;> simp }
    1 (fun f => by
      change max ‖sphereAbelL2 n r f.1.1‖ ‖sphereAbelL2 n r f.1.2‖ ≤
        1 * max ‖f.1.1‖ ‖f.1.2‖
      rw [one_mul]
      exact max_le_max (norm_sphereAbelL2_apply_le _ _ _) (norm_sphereAbelL2_apply_le _ _ _))

theorem norm_hardyGraphAbel_le (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ) (r : ℝ) :
    ‖hardyGraphAbel n μ r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change max ‖sphereAbelL2 n r f.1.1‖ ‖sphereAbelL2 n r f.1.2‖ ≤
    1 * max ‖f.1.1‖ ‖f.1.2‖
  rw [one_mul]
  exact max_le_max (norm_sphereAbelL2_apply_le _ _ _) (norm_sphereAbelL2_apply_le _ _ _)

theorem tendsto_hardyGraphAbel (n : ℕ) (μ : ℕ ⊕ ℕ → ℝ)
    (f : hardyDiagonalGraph n μ) :
    Tendsto (fun r => hardyGraphAbel n μ r f) (𝓝 1) (𝓝 f) := by
  have hp := (tendsto_sphereAbelL2 n f.1.1).prodMk_nhds (tendsto_sphereAbelL2 n f.1.2)
  exact tendsto_subtype_rng.mpr hp

/-- The Hardy part of the graph with degree weight `(1 + |λ|) ^ s`. -/
abbrev hardyDegreeGraph (n s : ℕ) := hardyDiagonalGraph n (degreeWeight n s)

/-- Abel regularization on the Hardy graph with degree weight `(1 + |λ|) ^ s`. -/
abbrev hardyDegreeAbel (n s : ℕ) := hardyGraphAbel n (degreeWeight n s)

/-- The strong approximation required for chains is verified at every finite
Hardy degree-graph level, including its uniform operator bound. -/
theorem hardyDegreeAbel_strongApproximation (n s : ℕ) :
    AbelChain.StrongApproximation (hardyDegreeAbel n s) (𝓝 1) :=
  ⟨⟨1, Eventually.of_forall (norm_hardyGraphAbel_le n (degreeWeight n s))⟩,
    tendsto_hardyGraphAbel n (degreeWeight n s)⟩

end CliffordAnalysis.SzegoDiagonals.ExistingAbelRegularity
