/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.DiagonalOperator
public import CliffordAnalysis.Spherical.HilbertSum
public import CliffordAnalysis.Spherical.LaplaceBeltramiSphere

/-!
# The Laplace–Beltrami operator of the sphere on `L²(σ)`

`Spherical/LaplaceBeltramiSphere.lean` has `Δ_S` on the restrictions of polynomials to `S^{n−1}`,
diagonal in the spherical harmonics with eigenvalue `−k(k + n − 2)` on `H_k`. Here it becomes an
unbounded operator on `L²(σ) = ⨁̂ₖ H_k` (`Spherical/Orthogonality.lean`): the diagonal operator of
`Analysis/DiagonalOperator.lean` with those eigenvalues, `Δ_S f = ∑ₖ −k(k + n − 2) S(k) f` on
`{f | ∑ₖ k²(k + n − 2)² ‖S(k) f‖² < ∞}`.

## Main results

* `sphereLaplaceBeltramiL2` — the operator; `hasSum_sphereLaplaceBeltramiL2` its **spectral
  decomposition along the Hilbert sum** [DSS92, II.1.12], `sphereLaplaceBeltramiL2_of_mem` the
  eigenvalue on `H_k`.
* `isSelfAdjoint_sphereLaplaceBeltramiL2`, `isClosed_sphereLaplaceBeltramiL2` — **`Δ_S` is
  self-adjoint**, hence closed.
* `sphereLaplaceBeltramiL2_sphereRestrictLp` — it **extends `Δ_S` on polynomials**:
  `Δ_S (p|_S) = (Δ_S p)|_S` in `L²(σ)`, `n ≥ 1`.
* `closure_sphereLaplaceBeltramiL2_domRestrict` — **`Δ_S` on the restricted polynomials is
  essentially self-adjoint**, with closure the operator above.
* `inner_sphereLaplaceBeltramiL2_self_nonpos` — `⟪Δ_S f, f⟫ ≤ 0`, `n ≥ 1`.

## What is not here

The identification of the domain with a Sobolev space `H²(S^{n−1})`. On `L²(σ; Cl_{0,n})`, `Δ_S` is
the Casimir operator `C_B(H)` of `Spherical/Casimir.lean`, with `Δ_S = ((n − 2) − Γ) Γ` there as
unbounded operators.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped LinearPMap

namespace CliffordAnalysis

variable {n : ℕ}

/-- The eigenvalue `−k(k + n − 2)` of `Δ_S` on the spherical harmonics of degree `k`. -/
def laplaceBeltramiEigenvalue (n k : ℕ) : ℝ :=
  -((k : ℝ) * (k + n - 2))

/-- The eigenvalues are nonpositive for `n ≥ 1`. -/
theorem laplaceBeltramiEigenvalue_nonpos (hn : 1 ≤ n) (k : ℕ) : laplaceBeltramiEigenvalue n k ≤ 0 := by
  rw [laplaceBeltramiEigenvalue, neg_nonpos]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (by linarith) (by linarith)

/-- **The Laplace–Beltrami operator of `S^{n−1}` on `L²(σ)`**: `Δ_S f = ∑ₖ −k(k + n − 2) S(k) f`,
on the `f` for which the series converges. -/
def sphereLaplaceBeltramiL2 (n : ℕ) : Lp ℝ 2 (sphereMeasure n) →ₗ.[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  diagonalOperator (sphericalHarmonicLp_isHilbertSum (n := n)).OrthogonalFamily
    (laplaceBeltramiEigenvalue n)

/-- **The spectral decomposition**: `Δ_S f = ∑ₖ −k(k + n − 2) S(k) f` in `L²(σ)`. -/
theorem hasSum_sphereLaplaceBeltramiL2 (f : (sphereLaplaceBeltramiL2 n).domain) :
    HasSum (fun k => laplaceBeltramiEigenvalue n k • sphericalHarmonicProjection n k f)
      (sphereLaplaceBeltramiL2 n f) :=
  hasSum_diagonalOperator _ _ f

/-- The domain: `∑ₖ ‖k(k + n − 2) S(k) f‖² < ∞`. -/
theorem mem_sphereLaplaceBeltramiL2_domain {f : Lp ℝ 2 (sphereMeasure n)} :
    f ∈ (sphereLaplaceBeltramiL2 n).domain ↔
      Summable fun k => ‖laplaceBeltramiEigenvalue n k • sphericalHarmonicProjection n k f‖ ^ 2 :=
  Iff.rfl

/-- **`H_k` is an eigenspace**: `Δ_S Y = −k(k + n − 2) Y`. -/
theorem sphereLaplaceBeltramiL2_of_mem {k : ℕ} {f : Lp ℝ 2 (sphereMeasure n)}
    (hf : f ∈ sphericalHarmonicLp n k) :
    sphereLaplaceBeltramiL2 n ⟨f, mem_diagonalDomain_of_mem sphericalHarmonicLp_orthogonalFamily _ hf⟩ =
      laplaceBeltramiEigenvalue n k • f :=
  diagonalOperator_of_mem _ _ hf

/-- **`Δ_S` is self-adjoint on `L²(σ)`.** -/
theorem isSelfAdjoint_sphereLaplaceBeltramiL2 : IsSelfAdjoint (sphereLaplaceBeltramiL2 n) :=
  isSelfAdjoint_diagonalOperator _ sphericalHarmonicLp_isHilbertSum

/-- `Δ_S` is closed. -/
theorem isClosed_sphereLaplaceBeltramiL2 : (sphereLaplaceBeltramiL2 n).IsClosed :=
  isSelfAdjoint_sphereLaplaceBeltramiL2.isClosed

/-- **`Δ_S` is nonpositive**, `n ≥ 1`: `⟪Δ_S f, f⟫ ≤ 0`. -/
theorem inner_sphereLaplaceBeltramiL2_self_nonpos (hn : 1 ≤ n)
    (f : (sphereLaplaceBeltramiL2 n).domain) :
    inner ℝ (sphereLaplaceBeltramiL2 n f) (f : Lp ℝ 2 (sphereMeasure n)) ≤ 0 :=
  inner_diagonalOperator_self_nonpos _ sphericalHarmonicLp_isHilbertSum
    (laplaceBeltramiEigenvalue_nonpos hn) f

/-- Polynomials with the same restriction to the sphere have the same class in `L²(σ)`. -/
theorem sphereRestrictLp_eq_of_scalarSphereRestrict_eq {p q : MvPolynomial (Fin n) ℝ}
    (h : scalarSphereRestrict n p = scalarSphereRestrict n q) :
    sphereRestrictLp n p = sphereRestrictLp n q := by
  refine Lp.ext ?_
  filter_upwards [sphereRestrictLp_ae_eq p, sphereRestrictLp_ae_eq q] with u hp hq
  rw [hp, hq, h]

/-- The restriction of a polynomial is the sum of the restrictions of the homogeneous components of
its Dirichlet solution, `n ≥ 1`. -/
theorem sphereRestrictLp_eq_sum (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    sphereRestrictLp n p = ∑ k ∈ Finset.range ((scalarDirichletSolution hn p).totalDegree + 1),
      sphereRestrictLp n (MvPolynomial.homogeneousComponent k (scalarDirichletSolution hn p)) := by
  rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
  exact sphereRestrictLp_eq_of_scalarSphereRestrict_eq
    (scalarSphereRestrict_scalarDirichletSolution hn p).symm

/-- The homogeneous components of a harmonic polynomial are spherical harmonics. -/
theorem homogeneousComponent_mem_scalarHarmonicSubmodule {p : MvPolynomial (Fin n) ℝ}
    (hp : ScalarHarmonic p) (k : ℕ) :
    MvPolynomial.homogeneousComponent k p ∈ scalarHarmonicSubmodule n k :=
  (mem_scalarHarmonicSubmodule _).2
    ⟨MvPolynomial.homogeneousComponent_isHomogeneous k p, hp.homogeneousComponent k⟩

/-- The restrictions of polynomials lie in the domain of `Δ_S`, `n ≥ 1`. -/
theorem sphereRestrictLp_mem_domain (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    sphereRestrictLp n p ∈ (sphereLaplaceBeltramiL2 n).domain := by
  rw [sphereRestrictLp_eq_sum hn p]
  exact Submodule.sum_mem _ fun k _ => mem_diagonalDomain_of_mem sphericalHarmonicLp_orthogonalFamily _
    (Submodule.mem_map_of_mem (homogeneousComponent_mem_scalarHarmonicSubmodule
      (scalarHarmonic_scalarDirichletSolution hn p) k))

/-- **`Δ_S` on `L²(σ)` extends `Δ_S` on polynomials**, `n ≥ 1`: `Δ_S (p|_S) = (Δ_S p)|_S`. -/
theorem sphereLaplaceBeltramiL2_sphereRestrictLp (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    sphereLaplaceBeltramiL2 n ⟨sphereRestrictLp n p, sphereRestrictLp_mem_domain hn p⟩ =
      sphereRestrictLp n (scalarLaplaceBeltrami n p) := by
  set g := scalarDirichletSolution hn p
  have hc : ∀ k, MvPolynomial.homogeneousComponent k g ∈ scalarHarmonicSubmodule n k :=
    homogeneousComponent_mem_scalarHarmonicSubmodule (scalarHarmonic_scalarDirichletSolution hn p)
  have hv : ∀ k, sphereRestrictLp n (MvPolynomial.homogeneousComponent k g) ∈
      sphericalHarmonicLp n k := fun k => Submodule.mem_map_of_mem (hc k)
  have hmem : ∑ k ∈ Finset.range (g.totalDegree + 1),
      sphereRestrictLp n (MvPolynomial.homogeneousComponent k g) ∈
        (sphereLaplaceBeltramiL2 n).domain :=
    Submodule.sum_mem _ fun k _ => mem_diagonalDomain_of_mem sphericalHarmonicLp_orthogonalFamily _ (hv k)
  have hx : (⟨sphereRestrictLp n p, sphereRestrictLp_mem_domain hn p⟩ :
      (sphereLaplaceBeltramiL2 n).domain) = ⟨_, hmem⟩ := Subtype.ext (sphereRestrictLp_eq_sum hn p)
  rw [hx]
  refine (diagonalOperator_finset_sum (sphericalHarmonicLp_isHilbertSum (n := n)).OrthogonalFamily
    _ _ hv hmem).trans ?_
  rw [sphereRestrictLp_eq_of_scalarSphereRestrict_eq
    (scalarSphereRestrict_scalarLaplaceBeltrami_eq_of_scalarSphereRestrict_eq
      (scalarSphereRestrict_scalarDirichletSolution hn p).symm)]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (scalarDirichletSolution hn p), ← scalarLaplaceBeltramiLinearMap_apply,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scalarLaplaceBeltramiLinearMap_apply, scalarLaplaceBeltrami_of_mem_scalarHarmonicSubmodule (hc k),
    map_smul, laplaceBeltramiEigenvalue]

/-- **`Δ_S` on the restricted polynomials is essentially self-adjoint**: its closure in `L²(σ)` is
`sphereLaplaceBeltramiL2`. -/
theorem closure_sphereLaplaceBeltramiL2_domRestrict :
    ((sphereLaplaceBeltramiL2 n).domRestrict (LinearMap.range (sphereRestrictLp n))).closure =
      sphereLaplaceBeltramiL2 n :=
  closure_eq_diagonalOperator _ sphericalHarmonicLp_isHilbertSum LinearPMap.domRestrict_le
    fun _ _ hf => ⟨LinearMap.map_le_range hf, mem_diagonalDomain_of_mem sphericalHarmonicLp_orthogonalFamily _ hf⟩

end CliffordAnalysis
