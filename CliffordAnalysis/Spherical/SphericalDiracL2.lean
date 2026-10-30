/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.DiagonalOperator
public import CliffordAnalysis.Spherical.HilbertSum
public import CliffordAnalysis.Spherical.SphericalDirac

/-!
# The spherical Dirac operator on `L²(σ; Cl_{0,n})`

`Spherical/SphericalDirac.lean` has `Γ` on the restrictions of Clifford polynomials to `S^{n−1}`,
with eigenvalue `−k` on `M_k` and `k + n − 1` on `ω M_k` [DSS92, II.1.12.1, Proposition 3 (i),
p. 218]. `L²(σ; Cl_{0,n})` is the Hilbert sum of the `M_k` and the `ω M_k`
(`Spherical/HilbertSum.lean`, [DSS92, II, Theorem 1.3.4]), so `Γ` becomes the diagonal operator of
`Analysis/DiagonalOperator.lean` for that family, indexed by `ℕ ⊕ ℕ`.

## Main results

* `sphericalDiracPiece_isHilbertSum` — `L²(σ; Cl_{0,n}) = ⨁̂ₖ M_k ⊕ ⨁̂ₖ ω M_k`, as one Hilbert sum.
* `sphereAngularL2` — the operator; `hasSum_sphereAngularL2` its **spectral decomposition**
  [DSS92, II.1.12], `sphereAngularL2_of_mem_sphericalMonogenicL2`,
  `sphereAngularL2_of_mem_sphericalMonogenicPositionL2` the eigenvalues.
* `isSelfAdjoint_sphereAngularL2` — **`Γ` is self-adjoint**, hence closed.
* `sphereRestrictL2_mem_graph_diagonalOperator` — a polynomial operator scalar on each monogenic
  Fischer piece `xˢ M` extends to the diagonal operator with those eigenvalues, `n ≥ 1`.
* `sphereRestrictL2_mem_graph_sphereAngularL2` — so `Γ` on `L²` **extends `Γ` on polynomials**:
  `Γ (P|_S) = (Γ P)|_S` in `L²(σ; Cl_{0,n})`, `n ≥ 1`, through the monogenic Fischer pieces `xˢ M`
  (`span_polynomialPositionPower_homogeneousMonogenic`).
* `closure_sphereAngularL2_domRestrict` — **`Γ` on the restricted polynomials is essentially
  self-adjoint**, with closure the operator above.

`Δ_S = ((n − 2) − Γ) Γ` as an identity of unbounded operators on `L²(σ; Cl_{0,n})`, domains
included, is `mem_graph_sphereCasimirHL2_iff` in `Spherical/Casimir.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped LinearPMap

namespace CliffordAnalysis

variable {n : ℕ}

/-- The pieces of `L²(σ; Cl_{0,n})` on which `Γ` is scalar: `M_k` at `inl k`, `ω M_k` at `inr k`. -/
def sphericalDiracPiece (n : ℕ) : ℕ ⊕ ℕ → Submodule ℝ (CliffordSphereL2 n)
  | .inl k => sphericalMonogenicL2 n k
  | .inr k => sphericalMonogenicPositionL2 n k

instance sphericalDiracPiece.instFiniteDimensional (i : ℕ ⊕ ℕ) :
    FiniteDimensional ℝ (sphericalDiracPiece n i) := by
  cases i with
  | inl k => exact sphericalMonogenicL2.instFiniteDimensional k
  | inr k => exact sphericalMonogenicPositionL2.instFiniteDimensional k

/-- The eigenvalue of `Γ` on each piece: `−k` on `M_k`, `k + n − 1` on `ω M_k`. -/
def sphericalDiracEigenvalue (n : ℕ) : ℕ ⊕ ℕ → ℝ
  | .inl k => -(k : ℝ)
  | .inr k => (k + n : ℝ) - 1

/-- The pieces are pairwise orthogonal. -/
theorem sphericalDiracPiece_orthogonalFamily :
    OrthogonalFamily ℝ (fun i => sphericalDiracPiece n i)
      fun i => (sphericalDiracPiece n i).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun i j hij => by
    rcases i with k | k <;> rcases j with l | l
    · exact sphericalMonogenicL2_isOrtho fun h => hij (congrArg Sum.inl h)
    · exact sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 k l
    · exact (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 l k).symm
    · exact sphericalMonogenicPositionL2_isOrtho fun h => hij (congrArg Sum.inr h)

/-- **`L²(σ; Cl_{0,n}) = ⨁̂ₖ M_k ⊕ ⨁̂ₖ ω M_k`**: the pair sum of `sphericalMonogenicPairL2_isHilbertSum`
split into its two halves. -/
theorem sphericalDiracPiece_isHilbertSum :
    IsHilbertSum ℝ (fun i => sphericalDiracPiece n i)
      fun i => (sphericalDiracPiece n i).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ sphericalDiracPiece_orthogonalFamily ?_
  have h : ⨆ i, sphericalDiracPiece n i = ⨆ k, sphericalMonogenicPairL2 n k := by
    rw [iSup_sum]
    simp only [sphericalDiracPiece, sphericalMonogenicPairL2, iSup_sup_eq]
  rw [h]
  exact iSup_sphericalMonogenicPairL2_topologicalClosure.ge

/-- **The spherical Dirac operator on `L²(σ; Cl_{0,n})`**: `Γ f = ∑ₖ (−k P(k) f + (k + n − 1) Q(k) f)`,
`P(k)`, `Q(k)` the projections onto `M_k` and `ω M_k`, on the `f` for which the series converges. -/
def sphereAngularL2 (n : ℕ) : CliffordSphereL2 n →ₗ.[ℝ] CliffordSphereL2 n :=
  diagonalOperator (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily
    (sphericalDiracEigenvalue n)

/-- **The spectral decomposition of `Γ`** along the Hilbert sum. -/
theorem hasSum_sphereAngularL2 (f : (sphereAngularL2 n).domain) :
    HasSum (fun i => sphericalDiracEigenvalue n i • (sphericalDiracPiece n i).starProjection f)
      (sphereAngularL2 n f) :=
  hasSum_diagonalOperator _ _ f

/-- `Γ Y = −k Y` for `Y ∈ M_k`. -/
theorem sphereAngularL2_of_mem_sphericalMonogenicL2 {k : ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicL2 n k) :
    sphereAngularL2 n ⟨f, mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily
      (sphericalDiracEigenvalue n) (j := Sum.inl k) hf⟩ = -(k : ℝ) • f :=
  diagonalOperator_of_mem _ _ (j := Sum.inl k) hf

/-- `Γ (ω Y) = (k + n − 1) ω Y` for `Y ∈ M_k`. -/
theorem sphereAngularL2_of_mem_sphericalMonogenicPositionL2 {k : ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicPositionL2 n k) :
    sphereAngularL2 n ⟨f, mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily
      (sphericalDiracEigenvalue n) (j := Sum.inr k) hf⟩ = ((k + n : ℝ) - 1) • f :=
  diagonalOperator_of_mem _ _ (j := Sum.inr k) hf

/-- **`Γ` is self-adjoint on `L²(σ; Cl_{0,n})`.** -/
theorem isSelfAdjoint_sphereAngularL2 : IsSelfAdjoint (sphereAngularL2 n) :=
  isSelfAdjoint_diagonalOperator _ sphericalDiracPiece_isHilbertSum

/-- `Γ` is closed. -/
theorem isClosed_sphereAngularL2 : (sphereAngularL2 n).IsClosed :=
  isSelfAdjoint_sphereAngularL2.isClosed

/-- **A polynomial operator scalar on the Fischer pieces extends to the diagonal operator**,
`n ≥ 1`: if `T (xˢ M) = ν(k, s) xˢ M` for `M ∈ M_k`, with `ν(k, s)` depending only on the parity of
`s`, then `((P|_S), (T P)|_S)` lies in the graph of the diagonal operator with eigenvalues `ν`.
Route: the pieces `xˢ M` span the polynomials; on the sphere `(x^{2j + r} M)|_S = (−1)ʲ (xʳ M)|_S`
with `r ∈ {0, 1}`, in `M_k` or `ω M_k`. -/
theorem sphereRestrictL2_mem_graph_diagonalOperator (hn : 0 < n)
    (T : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n) (ν : ℕ ⊕ ℕ → ℝ)
    (hT : ∀ k s M, M ∈ homogeneousMonogenicSubmodule n k →
      T (polynomialPositionPower s M) =
        (if Even s then ν (Sum.inl k) else ν (Sum.inr k)) • polynomialPositionPower s M)
    (P : CliffordPolynomial n) :
    (sphereRestrictL2 n P, sphereRestrictL2 n (T P)) ∈
      (diagonalOperator (sphericalDiracPiece_orthogonalFamily (n := n)) ν).graph := by
  set G := diagonalOperator (sphericalDiracPiece_orthogonalFamily (n := n)) ν
  set L : CliffordPolynomial n →ₗ[ℝ] CliffordSphereL2 n × CliffordSphereL2 n :=
    (sphereRestrictL2 n).prod (sphereRestrictL2 n ∘ₗ T)
  suffices h : ⊤ ≤ G.graph.comap L from h (Submodule.mem_top (x := P))
  rw [← span_polynomialPositionPower_homogeneousMonogenic hn, Submodule.span_le]
  rintro _ ⟨k, s, M, hM, rfl⟩
  change (sphereRestrictL2 n (polynomialPositionPower s M),
    sphereRestrictL2 n (T (polynomialPositionPower s M))) ∈ G.graph
  rw [hT k s M hM, map_smul]
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 2 ∧ s = 2 * j + r :=
    ⟨s / 2, s % 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod s 2).symm⟩
  rw [sphereRestrictL2_eq_of_sphereRestrict_eq (Q := ((-1 : ℝ) ^ j) • polynomialPositionPower r M)
    (by rw [map_smul]; exact sphereRestrict_polynomialPositionPower_two_mul_add j r M), map_smul]
  suffices key : (sphereRestrictL2 n (polynomialPositionPower r M),
      (if Even (2 * j + r) then ν (Sum.inl k) else ν (Sum.inr k)) •
        sphereRestrictL2 n (polynomialPositionPower r M)) ∈ G.graph by
    convert G.graph.smul_mem ((-1 : ℝ) ^ j) key using 1
    rw [Prod.smul_mk, smul_comm]
  interval_cases r
  · have hv : sphereRestrictL2 n (polynomialPositionPower 0 M) ∈ sphericalMonogenicL2 n k :=
      Submodule.mem_map_of_mem hM
    rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨_, mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily ν
      (j := Sum.inl k) hv⟩, rfl, ?_⟩
    rw [diagonalOperator_of_mem sphericalDiracPiece_orthogonalFamily ν (j := Sum.inl k) hv]
    simp
  · have hv : sphereRestrictL2 n (polynomialPositionPower 1 M) ∈ sphericalMonogenicPositionL2 n k :=
      Submodule.mem_map_of_mem ⟨M, hM, by
        rw [polynomialPositionPower_succ, polynomialPositionPower_zero]; rfl⟩
    rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨_, mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily ν
      (j := Sum.inr k) hv⟩, rfl, ?_⟩
    rw [diagonalOperator_of_mem sphericalDiracPiece_orthogonalFamily ν (j := Sum.inr k) hv]
    simp

/-- **`Γ` on `L²(σ; Cl_{0,n})` extends `Γ` on polynomials**, `n ≥ 1`: `((P|_S), (Γ P)|_S)` lies in
the graph, `Γ (xˢ M)` being `−k xˢ M` or `(k + n − 1) xˢ M` as `s` is even or odd. -/
theorem sphereRestrictL2_mem_graph_sphereAngularL2 (hn : 0 < n) (P : CliffordPolynomial n) :
    (sphereRestrictL2 n P, sphereRestrictL2 n (polynomialAngular P)) ∈ (sphereAngularL2 n).graph := by
  rw [← polynomialAngularLinearMap_apply]
  refine sphereRestrictL2_mem_graph_diagonalOperator hn _ (sphericalDiracEigenvalue n)
    (fun k s M hM => ?_) P
  have hMs := (mem_homogeneousMonogenicSubmodule _).mp hM
  rw [polynomialAngularLinearMap_apply, polynomialAngular_polynomialPositionPower hMs.1 hMs.2 s]
  rfl

/-- **`Γ` on the restricted polynomials is essentially self-adjoint**: its closure in
`L²(σ; Cl_{0,n})` is `sphereAngularL2`. -/
theorem closure_sphereAngularL2_domRestrict :
    ((sphereAngularL2 n).domRestrict (LinearMap.range (sphereRestrictL2 n))).closure =
      sphereAngularL2 n :=
  closure_eq_diagonalOperator _ sphericalDiracPiece_isHilbertSum LinearPMap.domRestrict_le
    fun i _ hf => ⟨by cases i <;> exact LinearMap.map_le_range hf,
      mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily _ hf⟩

end CliffordAnalysis
