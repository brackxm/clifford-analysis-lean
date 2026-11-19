/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Dirichlet
public import CliffordAnalysis.Spherical.LaplaceBeltrami
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Laplace–Beltrami operator on the sphere

`Spherical/LaplaceBeltrami.lean` defines `Δ_S = |x|² Δ − E(E + n − 2)` on polynomials in `ℝⁿ`.
This file shows that it is an operator on the sphere: `(Δ_S p)|_S` depends only on `p|_S`.  So
`Δ_S` descends to a linear operator on the restrictions of polynomials to `S^{n−1}`, the
Laplace–Beltrami operator of the sphere on that space, and there it is diagonal in the spherical
harmonic decomposition, commutes with `O(n)`, is symmetric for the sphere pairing and is
nonpositive.

## Main results

* `sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq`,
  `scalarSphereRestrict_scalarLaplaceBeltrami_eq_of_scalarSphereRestrict_eq` — **`Δ_S` is well
  defined on the sphere**: `p|_S = q|_S` implies `(Δ_S p)|_S = (Δ_S q)|_S`, Clifford-valued and
  real, for every `n`.  Route: with the harmonic Fischer decompositions
  `P_d = ∑ⱼ |x|^{2j} H_{d,j}` of the components of `P`, `Δ_S` commutes with `|x|^{2j}` and
  `|x|² = 1` on `S`, so `(Δ_S P)|_S = (Δ_S G)|_S` for the harmonic `G = ∑_{d,j} H_{d,j}` with
  `G|_S = P|_S` (`sphereRestrict_polynomialLaplaceBeltrami_fischerHarmonicPart`); `G` is fixed by
  `P|_S` through the uniqueness of the Dirichlet problem.  Hence
  `(Δ_S P)|_S = (Δ_S h)|_S` for the Dirichlet solution `h`
  (`sphereRestrict_polynomialLaplaceBeltrami_dirichletSolution`).
* `sphereLaplaceBeltrami`, `scalarSphereLaplaceBeltrami` — **the operator on restricted
  polynomials**, a linear endomorphism of the range of restriction with
  `Δ_S (P|_S) = (Δ_S P)|_S` (`sphereLaplaceBeltrami_rangeRestrict`).
* `sphereLaplaceBeltrami_rangeRestrict_of_mem_homogeneousHarmonicSubmodule` and the real form —
  **`Δ_S Y = −k(k + n − 2) Y` for `Y ∈ H_k|_S`** ([BDS82, 11.1.3, p. 67]).
* `sphereLaplaceBeltrami_rangeRestrict_eq_sum` — **the spectral decomposition**: for `0 < n`,
  `P|_S = ∑ₖ Yₖ` and `Δ_S (P|_S) = ∑ₖ −k(k + n − 2) Yₖ` with `Yₖ` the restriction of the
  degree-`k` component of the Dirichlet solution; `iSup_eigenspace_sphereLaplaceBeltrami` — the
  eigenspaces span; `eigenspace_sphereLaplaceBeltrami` — **for `2 ≤ n` the eigenspace of
  `−k(k + n − 2)` is exactly `H_k|_S`**.
* `polynomialLaplaceBeltrami_orthogonalAction`, `sphereLaplaceBeltrami_comp_orthogonal` — **`Δ_S`
  commutes with `O(n)`** on Clifford-valued polynomials (coefficientwise from the real
  `scalarLaplaceBeltrami_scalarLinearSubst`, through `polynomialLaplaceBeltrami_tmul`) and on
  their restrictions, `Δ_S (F ∘ A⁻¹) = (Δ_S F) ∘ A⁻¹`.
* `sphereInner_sphereLaplaceBeltrami` — **`Δ_S` is symmetric** for `⟨f, g⟩_σ = ∫ f̄ g dσ` on
  restricted polynomials, and `sphereScalarInner_sphereLaplaceBeltrami_self_nonpos` —
  **nonpositive**: `∫ [(Δ_S f)‾ f]₀ dσ ≤ 0`.  From the spectral decomposition and the
  orthogonality of harmonics of different degrees (`Spherical/Orthogonality.lean`).

## Hypotheses

Well-definedness, the operator, the eigenvalues on `H_k|_S`, the `O(n)` commutation, symmetry
and nonpositivity carry no hypothesis on `n`: for `n = 0` the sphere is empty and every function
on it is `0`.  The spectral decomposition uses `0 < n` (the Dirichlet solution); the eigenspace
identification uses `2 ≤ n`, where `k ↦ k(k + n − 2)` is injective.  For `n = 1` it fails at
`k = 0`: `S⁰ = {±1}`, and the eigenspace of `0` is `H_0|_S ⊕ H_1|_S`, all functions on `S⁰`.

## References

`Δ*_{m+1} S_k = (−k)(k + m − 1) S_k` for the spherical harmonics [BDS82, 11.1.3, p. 67], and
the splitting `Δ = ∂_r² + ((n − 1)/r) ∂_r + r⁻² Δ_S` defining `Δ_S` as an operator in the
angular variables [DSS92, II.0.1.4, eq. (0.15), p. 139], with `m + 1 = n`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## `Δ_S` as a linear map -/

/-- `Δ_S` as a real-linear map, `(n − 2) Γ − Γ²` (`polynomialLaplaceBeltrami_eq_angular`). -/
def polynomialLaplaceBeltramiLinearMap (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ((n : ℝ) - 2) • polynomialAngularLinearMap -
    polynomialAngularLinearMap ∘ₗ polynomialAngularLinearMap

/-- The linear map is `Δ_S`. -/
theorem polynomialLaplaceBeltramiLinearMap_apply (f : CliffordPolynomial n) :
    polynomialLaplaceBeltramiLinearMap n f = polynomialLaplaceBeltrami f := by
  rw [polynomialLaplaceBeltrami_eq_angular]
  simp only [polynomialLaplaceBeltramiLinearMap, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, polynomialAngularLinearMap_apply]

/-! ## Well defined on the sphere -/

/-- On the sphere, `Δ_S (|x|^{2j} P) = Δ_S P`. -/
theorem sphereRestrict_polynomialLaplaceBeltrami_polynomialRadiusPower (j : ℕ)
    (P : CliffordPolynomial n) :
    sphereRestrict n (polynomialLaplaceBeltrami (polynomialRadiusPower j P)) =
      sphereRestrict n (polynomialLaplaceBeltrami P) := by
  rw [polynomialLaplaceBeltrami_polynomialRadiusPower, sphereRestrict_polynomialRadiusPower]

/-- The harmonic polynomial `∑_{d ≤ m} ∑ⱼ H_{d,j}` assembled from the harmonic Fischer
decompositions `P_d = ∑ⱼ |x|^{2j} H_{d,j}` of the components of `P`. -/
def fischerHarmonicPart (m : ℕ) (P : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ d ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (d / 2 + 1),
    homogeneousHarmonicFischerComponent n d j (cliffordHomogeneousComponent d P)

/-- The assembled polynomial is harmonic (`0 < n`). -/
theorem polynomialHarmonic_fischerHarmonicPart (hn : 0 < n) (m : ℕ) (P : CliffordPolynomial n) :
    PolynomialHarmonic (fischerHarmonicPart m P) := by
  rw [PolynomialHarmonic, fischerHarmonicPart, ← polynomialLaplacianLinearMap_apply, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [polynomialLaplacianLinearMap_apply]
  exact ((mem_homogeneousHarmonicSubmodule _).1
    (homogeneousHarmonicFischer_reconstruction_components hn
      (cliffordHomogeneousComponent_mem d P) j hj)).2

/-- `(R ∘ L) P` summed over the harmonic Fischer decompositions of the components of `P`: for a
real-linear `L` with `R (L (|x|^{2j} Q)) = R (L Q)`, `R (L P) = R (L G)`. -/
theorem map_eq_map_fischerHarmonicPart {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : CliffordPolynomial n →ₗ[ℝ] V)
    (hT : ∀ j Q, T (polynomialRadiusPower j Q) = T Q) {m : ℕ} {P : CliffordPolynomial n}
    (hP : ∀ k, m < k → cliffordHomogeneousComponent k P = 0) :
    T P = T (fischerHarmonicPart m P) := by
  conv_lhs => rw [← sum_range_cliffordHomogeneousComponent hP]
  rw [fischerHarmonicPart, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_lhs => rw [homogeneousHarmonicFischer_reconstruction (d := d)
    (cliffordHomogeneousComponent d P)]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => hT j _

@[deprecated (since := "2026-11-18")] alias fischerHarmonicPart_aux :=
  map_eq_map_fischerHarmonicPart

/-- The assembled harmonic polynomial agrees with `P` on the sphere. -/
theorem sphereRestrict_fischerHarmonicPart {m : ℕ} {P : CliffordPolynomial n}
    (hP : ∀ k, m < k → cliffordHomogeneousComponent k P = 0) :
    sphereRestrict n (fischerHarmonicPart m P) = sphereRestrict n P :=
  (map_eq_map_fischerHarmonicPart (sphereRestrict n) sphereRestrict_polynomialRadiusPower hP).symm

/-- **`(Δ_S P)|_S = (Δ_S G)|_S`** for the harmonic `G = fischerHarmonicPart m P`: `Δ_S` commutes
with `|x|^{2j}`, which is `1` on the sphere.  No hypothesis on `n`. -/
theorem sphereRestrict_polynomialLaplaceBeltrami_fischerHarmonicPart {m : ℕ}
    {P : CliffordPolynomial n} (hP : ∀ k, m < k → cliffordHomogeneousComponent k P = 0) :
    sphereRestrict n (polynomialLaplaceBeltrami (fischerHarmonicPart m P)) =
      sphereRestrict n (polynomialLaplaceBeltrami P) := by
  have h := map_eq_map_fischerHarmonicPart (sphereRestrict n ∘ₗ polynomialLaplaceBeltramiLinearMap
      n)
    (fun j Q => by
      simp only [LinearMap.comp_apply, polynomialLaplaceBeltramiLinearMap_apply]
      exact sphereRestrict_polynomialLaplaceBeltrami_polynomialRadiusPower j Q) hP
  simp only [LinearMap.comp_apply, polynomialLaplaceBeltramiLinearMap_apply] at h
  exact h.symm

/-- **`Δ_S` is well defined on the sphere**: if `P|_S = Q|_S` then `(Δ_S P)|_S = (Δ_S Q)|_S`.
No hypothesis on `n`; for `n = 0` the sphere is empty. -/
theorem sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq
    {P Q : CliffordPolynomial n} (h : sphereRestrict n P = sphereRestrict n Q) :
    sphereRestrict n (polynomialLaplaceBeltrami P) =
      sphereRestrict n (polynomialLaplaceBeltrami Q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  obtain ⟨m', hm'⟩ := exists_cliffordHomogeneousComponent_eq_zero Q
  rw [← sphereRestrict_polynomialLaplaceBeltrami_fischerHarmonicPart hm,
    ← sphereRestrict_polynomialLaplaceBeltrami_fischerHarmonicPart hm',
    eq_of_polynomialHarmonic_of_sphereRestrict_eq hn (polynomialHarmonic_fischerHarmonicPart hn m P)
      (polynomialHarmonic_fischerHarmonicPart hn m' Q)
      ((sphereRestrict_fischerHarmonicPart hm).trans
        (h.trans (sphereRestrict_fischerHarmonicPart hm').symm))]

/-- **`(Δ_S P)|_S = (Δ_S h)|_S`** for the solution `h` of the Dirichlet problem with data
`P|_S` (`0 < n`). -/
theorem sphereRestrict_polynomialLaplaceBeltrami_dirichletSolution (hn : 0 < n)
    (P : CliffordPolynomial n) :
    sphereRestrict n (polynomialLaplaceBeltrami (dirichletSolution hn P)) =
      sphereRestrict n (polynomialLaplaceBeltrami P) :=
  sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq
    (sphereRestrict_dirichletSolution hn P)

/-! ## The operator on restricted polynomials -/

/-- `P ↦ (Δ_S P)|_S` vanishes on the kernel of restriction. -/
theorem ker_sphereRestrict_le_ker :
    LinearMap.ker (sphereRestrict n) ≤
      LinearMap.ker ((sphereRestrict n).rangeRestrict ∘ₗ polynomialLaplaceBeltramiLinearMap n) :=
  fun P hP => by
    rw [LinearMap.mem_ker] at hP ⊢
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.codRestrict_apply, polynomialLaplaceBeltramiLinearMap_apply,
      sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq (Q := 0)
        (by rw [hP, map_zero]), ← polynomialLaplaceBeltramiLinearMap_apply, map_zero, map_zero,
      ZeroMemClass.coe_zero]

/-- **The Laplace–Beltrami operator of `S^{n−1}` on the restrictions of Clifford polynomials**:
`Δ_S (P|_S) = (Δ_S P)|_S`, well defined by
`sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq`. -/
def sphereLaplaceBeltrami (n : ℕ) : Module.End ℝ (LinearMap.range (sphereRestrict n)) :=
  (LinearMap.ker (sphereRestrict n)).liftQ _ ker_sphereRestrict_le_ker ∘ₗ
    (sphereRestrict n).quotKerEquivRange.symm.toLinearMap

/-- **The defining property**: `Δ_S (P|_S) = (Δ_S P)|_S`. -/
theorem sphereLaplaceBeltrami_rangeRestrict (P : CliffordPolynomial n) :
    sphereLaplaceBeltrami n ((sphereRestrict n).rangeRestrict P) =
      (sphereRestrict n).rangeRestrict (polynomialLaplaceBeltrami P) := by
  have h : (sphereRestrict n).quotKerEquivRange.symm ((sphereRestrict n).rangeRestrict P) =
      Submodule.Quotient.mk P := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk _ _).symm
  rw [sphereLaplaceBeltrami, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply,
    LinearMap.comp_apply, polynomialLaplaceBeltramiLinearMap_apply]

/-- The same, read on functions: if `F = P|_S` then `Δ_S F = (Δ_S P)|_S`. -/
theorem coe_sphereLaplaceBeltrami_of_eq {F : LinearMap.range (sphereRestrict n)}
    {P : CliffordPolynomial n} (hF : (F : unitSphere n → EuclideanCliffordAlgebra n) =
      sphereRestrict n P) :
    (sphereLaplaceBeltrami n F : unitSphere n → EuclideanCliffordAlgebra n) =
      sphereRestrict n (polynomialLaplaceBeltrami P) := by
  rw [show F = (sphereRestrict n).rangeRestrict P from Subtype.ext hF,
    sphereLaplaceBeltrami_rangeRestrict]
  rfl

/-- **The spherical harmonics are eigenfunctions**: `Δ_S Y = −k(k + n − 2) Y` for `Y = h|_S`,
`h ∈ H_k` ([BDS82, 11.1.3, p. 67]).  No hypothesis on `n`. -/
theorem sphereLaplaceBeltrami_rangeRestrict_of_mem_homogeneousHarmonicSubmodule {k : ℕ}
    {h : CliffordPolynomial n} (hh : h ∈ homogeneousHarmonicSubmodule n k) :
    sphereLaplaceBeltrami n ((sphereRestrict n).rangeRestrict h) =
      -((k : ℝ) * (k + n - 2)) • (sphereRestrict n).rangeRestrict h := by
  rw [sphereLaplaceBeltrami_rangeRestrict,
    polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule hh, map_smul]

/-- `H_k|_S` lies in the eigenspace of `−k(k + n − 2)`. -/
theorem map_homogeneousHarmonicSubmodule_le_eigenspace (k : ℕ) :
    (homogeneousHarmonicSubmodule n k).map (sphereRestrict n).rangeRestrict ≤
      Module.End.eigenspace (sphereLaplaceBeltrami n) (-((k : ℝ) * (k + n - 2))) := by
  rintro _ ⟨h, hh, rfl⟩
  exact Module.End.mem_eigenspace_iff.2
    (sphereLaplaceBeltrami_rangeRestrict_of_mem_homogeneousHarmonicSubmodule hh)

/-- **The spectral decomposition** (`0 < n`): if the components of `P` vanish above degree `m`,
`P|_S = ∑_{k ≤ m} Yₖ` and `Δ_S (P|_S) = ∑_{k ≤ m} −k(k + n − 2) Yₖ`, with `Yₖ` the restriction
of the degree-`k` component `sphereHarmonicComponent n k P ∈ H_k` of the Dirichlet solution. -/
theorem sphereLaplaceBeltrami_rangeRestrict_eq_sum (hn : 0 < n) {m : ℕ}
    {P : CliffordPolynomial n} (hP : ∀ k, m < k → cliffordHomogeneousComponent k P = 0) :
    (sphereRestrict n).rangeRestrict P =
        ∑ k ∈ Finset.range (m + 1),
          (sphereRestrict n).rangeRestrict (sphereHarmonicComponent n k P) ∧
      sphereLaplaceBeltrami n ((sphereRestrict n).rangeRestrict P) =
        ∑ k ∈ Finset.range (m + 1), -((k : ℝ) * (k + n - 2)) •
          (sphereRestrict n).rangeRestrict (sphereHarmonicComponent n k P) := by
  have hsum : (sphereRestrict n).rangeRestrict P =
      ∑ k ∈ Finset.range (m + 1),
        (sphereRestrict n).rangeRestrict (sphereHarmonicComponent n k P) := by
    rw [← map_sum, ← (dirichletSolution_eq_sum hn hP).2]
    exact Subtype.ext (sphereRestrict_dirichletSolution hn P).symm
  refine ⟨hsum, ?_⟩
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun k _ =>
    sphereLaplaceBeltrami_rangeRestrict_of_mem_homogeneousHarmonicSubmodule
      (sphereHarmonicComponent_mem hn k P)

/-- **The eigenspaces of `Δ_S` span the restricted polynomials** (`0 < n`). -/
theorem iSup_eigenspace_sphereLaplaceBeltrami (hn : 0 < n) :
    ⨆ μ : ℝ, Module.End.eigenspace (sphereLaplaceBeltrami n) μ = ⊤ := by
  refine eq_top_iff.2 fun F _ => ?_
  obtain ⟨P, hP⟩ := F.2
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  rw [show F = (sphereRestrict n).rangeRestrict P from Subtype.ext hP.symm,
    (sphereLaplaceBeltrami_rangeRestrict_eq_sum hn hm).1]
  exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem _
    (map_homogeneousHarmonicSubmodule_le_eigenspace k
      ⟨_, sphereHarmonicComponent_mem hn k P, rfl⟩)

/-- `k ↦ k(k + n − 2)` is injective on `ℕ` for `2 ≤ n`. -/
private theorem eigenvalue_injective (hn : 2 ≤ n) {j k : ℕ}
    (h : (j : ℝ) * (j + n - 2) = k * (k + n - 2)) : j = k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra hjk
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- **The eigenspaces, exactly** (`2 ≤ n`): the eigenspace of `Δ_S` for `−k(k + n − 2)` is the
space `H_k|_S` of spherical harmonics of degree `k`.  For `n = 1` it fails at `k = 0`. -/
theorem eigenspace_sphereLaplaceBeltrami (hn : 2 ≤ n) (k : ℕ) :
    Module.End.eigenspace (sphereLaplaceBeltrami n) (-((k : ℝ) * (k + n - 2))) =
      (homogeneousHarmonicSubmodule n k).map (sphereRestrict n).rangeRestrict := by
  have hn0 : 0 < n := by omega
  refine le_antisymm (fun F hF => ?_) (map_homogeneousHarmonicSubmodule_le_eigenspace k)
  obtain ⟨P, hP⟩ := F.2
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  have hF' : F = (sphereRestrict n).rangeRestrict P := Subtype.ext hP.symm
  obtain ⟨hsum, hΔ⟩ := sphereLaplaceBeltrami_rangeRestrict_eq_sum hn0 hm
  have hY : ∀ j, sphereHarmonicComponent n j P ∈ homogeneousHarmonicSubmodule n j :=
    fun j => sphereHarmonicComponent_mem hn0 j P
  -- `G = ∑ⱼ (λⱼ − λₖ) Yⱼ` is harmonic and vanishes on the sphere, so it is `0`
  let ev : ℕ → ℝ := fun j => -((j : ℝ) * (j + n - 2))
  let G := ∑ j ∈ Finset.range (m + 1), (ev j - ev k) • sphereHarmonicComponent n j P
  have hGh : PolynomialHarmonic G := by
    rw [PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [LinearMap.map_smul_of_tower, polynomialLaplacianLinearMap_apply,
      ((mem_homogeneousHarmonicSubmodule _).1 (hY j)).2, smul_zero]
  have hGS : sphereRestrict n G = sphereRestrict n 0 := by
    have h1 := Module.End.mem_eigenspace_iff.1 hF
    rw [hF', hΔ, hsum] at h1
    have h2 : (sphereRestrict n).rangeRestrict G = 0 := by
      simp only [G, map_sum, LinearMap.map_smul_of_tower]
      rw [Finset.sum_congr rfl fun x _ => sub_smul (ev x) (ev k)
        ((sphereRestrict n).rangeRestrict (sphereHarmonicComponent n x P)), Finset.sum_sub_distrib,
        ← Finset.smul_sum, sub_eq_zero]
      exact h1
    rw [map_zero]
    exact congrArg Subtype.val h2
  have hG0 := eq_of_polynomialHarmonic_of_sphereRestrict_eq hn0 hGh
    (by simp [PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply]) hGS
  -- read off the components
  have hYj : ∀ j ∈ Finset.range (m + 1), j ≠ k → sphereHarmonicComponent n j P = 0 := by
    intro j hj hjk
    have hc := congrArg (cliffordHomogeneousComponent j) hG0
    rw [map_zero, map_sum, Finset.sum_eq_single j] at hc
    · rw [LinearMap.map_smul_of_tower, cliffordHomogeneousComponent_of_mem
        ((mem_homogeneousHarmonicSubmodule _).1 (hY j)).1, ite_eq_left rfl] at hc
      refine (smul_eq_zero.1 hc).resolve_left fun h => hjk (eigenvalue_injective hn ?_)
      simp only [ev] at h
      linarith
    · intro i _ hij
      rw [LinearMap.map_smul_of_tower, cliffordHomogeneousComponent_of_mem
        ((mem_homogeneousHarmonicSubmodule _).1 (hY i)).1, ite_eq_right (Ne.symm hij), smul_zero]
    · intro h
      exact absurd hj h
  refine ⟨sphereHarmonicComponent n k P, hY k, ?_⟩
  rw [hF', hsum]
  by_cases hk : k ∈ Finset.range (m + 1)
  · rw [Finset.sum_eq_single k (fun j hj hjk => by rw [hYj j hj hjk, map_zero])
      (fun h => absurd hk h)]
  · rw [Finset.sum_eq_zero fun j hj => by rw [hYj j hj (fun h => hk (h ▸ hj)), map_zero]]
    have : sphereHarmonicComponent n k P = 0 := by
      rw [Finset.mem_range, not_lt] at hk
      rw [← cliffordHomogeneousComponent_dirichletSolution hn0]
      exact (dirichletSolution_eq_sum hn0 hm).1 k hk
    rw [this, map_zero]

/-! ## Commutation with `O(n)` -/

/-- `Δ_S` acts on the scalar factor of a pure tensor: `Δ_S (a ⊗ p) = a ⊗ Δ_S p`. -/
theorem polynomialLaplaceBeltrami_tmul (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplaceBeltrami (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (scalarLaplaceBeltrami n p) := by
  have hE : ∀ q, polynomialEuler (CliffordPolynomial.tmul a q) =
      CliffordPolynomial.tmul a (scalarEuler n q) := fun q => by
    rw [polynomialEuler_eq_sum, scalarEuler_apply]
    simp only [polynomialPartialDerivative_tmul, polynomialCoordinateMultiplication_tmul]
    exact (TensorProduct.tmul_sum _ _ _).symm
  rw [polynomialLaplaceBeltrami, polynomialLaplacian_tmul, polynomialRadiusSq_tmul, hE,
    show ((n : ℝ) - 2) • CliffordPolynomial.tmul a p =
      CliffordPolynomial.tmul a (((n : ℝ) - 2) • p) from (TensorProduct.tmul_smul _ _ _).symm,
    ← TensorProduct.tmul_add, hE, scalarLaplaceBeltrami, scalarRadiusSq, ClassicalAnalysis.polyRadiusSq]
  exact (TensorProduct.tmul_sub _ _ _).symm

/-- **`Δ_S` commutes with an orthogonal change of variables** on Clifford polynomials,
`Δ_S (f ∘ A) = (Δ_S f) ∘ A`, coefficientwise from the real
`scalarLaplaceBeltrami_scalarLinearSubst`. -/
theorem polynomialLaplaceBeltrami_cliffordLinearSubst (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : CliffordPolynomial n) :
    polynomialLaplaceBeltrami (cliffordLinearSubst (orthogonalMatrix A) f) =
      cliffordLinearSubst (orthogonalMatrix A) (polynomialLaplaceBeltrami f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialLaplaceBeltrami (cliffordLinearSubst _ (CliffordPolynomial.tmul a p)) =
        cliffordLinearSubst _ (polynomialLaplaceBeltrami (CliffordPolynomial.tmul a p))
      rw [cliffordLinearSubst_tmul, polynomialLaplaceBeltrami_tmul, polynomialLaplaceBeltrami_tmul,
        cliffordLinearSubst_tmul, scalarLaplaceBeltrami_scalarLinearSubst]
  | add f g hf hg =>
      simp only [map_add, ← polynomialLaplaceBeltramiLinearMap_apply] at hf hg ⊢
      rw [hf, hg]

/-- **`Δ_S` commutes with the action of `O(n)`** on Clifford polynomials,
`Δ_S (A · f) = A · Δ_S f`. -/
theorem polynomialLaplaceBeltrami_orthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : CliffordPolynomial n) :
    polynomialLaplaceBeltrami (orthogonalAction A f) =
      orthogonalAction A (polynomialLaplaceBeltrami f) :=
  polynomialLaplaceBeltrami_cliffordLinearSubst A⁻¹ f

/-- `O(n)` preserves the restricted polynomials: `F ∘ A⁻¹ = (A · P)|_S` for `F = P|_S`. -/
theorem comp_orthogonalSphereHomeomorph_mem_range (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (F : LinearMap.range (sphereRestrict n)) :
    (fun ω => (F : unitSphere n → EuclideanCliffordAlgebra n) (orthogonalSphereHomeomorph A⁻¹ ω))
      ∈ LinearMap.range (sphereRestrict n) := by
  obtain ⟨P, hP⟩ := F.2
  exact ⟨orthogonalAction A P, by rw [sphereRestrict_orthogonalAction, hP]⟩

/-- **`Δ_S` commutes with `O(n)` on the sphere**: `Δ_S (F ∘ A⁻¹) = (Δ_S F) ∘ A⁻¹` for every
restricted polynomial `F` and `A ∈ O(n)`. -/
theorem sphereLaplaceBeltrami_comp_orthogonal (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (F : LinearMap.range (sphereRestrict n)) :
    (sphereLaplaceBeltrami n ⟨_, comp_orthogonalSphereHomeomorph_mem_range A F⟩ :
        unitSphere n → EuclideanCliffordAlgebra n) =
      fun ω => (sphereLaplaceBeltrami n F : unitSphere n → EuclideanCliffordAlgebra n)
        (orthogonalSphereHomeomorph A⁻¹ ω) := by
  obtain ⟨P, hP⟩ := F.2
  rw [coe_sphereLaplaceBeltrami_of_eq (P := orthogonalAction A P)
      (by rw [sphereRestrict_orthogonalAction, hP]),
    coe_sphereLaplaceBeltrami_of_eq hP.symm, polynomialLaplaceBeltrami_orthogonalAction,
    sphereRestrict_orthogonalAction]

/-! ## Symmetry and nonpositivity -/

/-- The sphere pairing of restrictions, as a real bilinear map on polynomials. -/
def sphereInnerBilin (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  LinearMap.mk₂ ℝ (fun P Q => sphereInner (sphereRestrict n P) (sphereRestrict n Q))
    (fun P P' Q => by
      rw [map_add, sphereInner_add_left (continuous_sphereCoordinates_sphereRestrict P)
        (continuous_sphereCoordinates_sphereRestrict P')
        (continuous_sphereCoordinates_sphereRestrict Q)])
    (fun c P Q => by rw [map_smul, sphereInner_smul_left])
    (fun P Q Q' => by
      rw [map_add, sphereInner_add_right (continuous_sphereCoordinates_sphereRestrict P)
        (continuous_sphereCoordinates_sphereRestrict Q)
        (continuous_sphereCoordinates_sphereRestrict Q')])
    (fun c P Q => by rw [map_smul, sphereInner_smul_right])

/-- The real sphere pairing of restrictions, as a real bilinear form on polynomials. -/
private def sphereScalarInnerBilin (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun P Q => sphereScalarInner (sphereRestrict n P) (sphereRestrict n Q))
    (fun P P' Q => by
      rw [map_add, sphereScalarInner_add_left (continuous_sphereCoordinates_sphereRestrict P)
        (continuous_sphereCoordinates_sphereRestrict P')
        (continuous_sphereCoordinates_sphereRestrict Q)])
    (fun c P Q => by rw [map_smul, sphereScalarInner_smul_left, smul_eq_mul])
    (fun P Q Q' => by
      rw [map_add, sphereScalarInner_add_right (continuous_sphereCoordinates_sphereRestrict P)
        (continuous_sphereCoordinates_sphereRestrict Q)
        (continuous_sphereCoordinates_sphereRestrict Q')])
    (fun c P Q => by rw [map_smul, sphereScalarInner_smul_right, smul_eq_mul])

/-- A bilinear map on polynomials evaluated at two sums of homogeneous components. -/
private theorem bilin_sum_components {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n →ₗ[ℝ] V) {m : ℕ}
    {H G : CliffordPolynomial n} (hH : ∀ k, m < k → cliffordHomogeneousComponent k H = 0)
    (hG : ∀ k, m < k → cliffordHomogeneousComponent k G = 0) :
    B H G = ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
      B (cliffordHomogeneousComponent k H) (cliffordHomogeneousComponent l G) := by
  conv_lhs => rw [← sum_range_cliffordHomogeneousComponent hH,
    ← sum_range_cliffordHomogeneousComponent hG]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- A common degree bound for two polynomials. -/
private theorem exists_common_bound (H G : CliffordPolynomial n) :
    ∃ m, (∀ k, m < k → cliffordHomogeneousComponent k H = 0) ∧
      ∀ k, m < k → cliffordHomogeneousComponent k G = 0 := by
  obtain ⟨a, ha⟩ := exists_cliffordHomogeneousComponent_eq_zero H
  obtain ⟨b, hb⟩ := exists_cliffordHomogeneousComponent_eq_zero G
  exact ⟨max a b, fun k hk => ha k (lt_of_le_of_lt (le_max_left _ _) hk),
    fun k hk => hb k (lt_of_le_of_lt (le_max_right _ _) hk)⟩

/-- `Δ_S` on a component of a harmonic polynomial is `−k(k + n − 2)` times it. -/
private theorem polynomialLaplaceBeltrami_component {H : CliffordPolynomial n}
    (hH : PolynomialHarmonic H) (k : ℕ) :
    polynomialLaplaceBeltrami (cliffordHomogeneousComponent k H) =
      -((k : ℝ) * (k + n - 2)) • cliffordHomogeneousComponent k H :=
  polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule
    (cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule hH k)

/-- **`Δ_S` is symmetric for the sphere pairing** on restricted polynomials:
`⟨Δ_S F, G⟩_σ = ⟨F, Δ_S G⟩_σ`.  No hypothesis on `n`. -/
theorem sphereInner_sphereLaplaceBeltrami (F G : LinearMap.range (sphereRestrict n)) :
    sphereInner (sphereLaplaceBeltrami n F : unitSphere n → EuclideanCliffordAlgebra n) G =
      sphereInner F (sphereLaplaceBeltrami n G : unitSphere n → EuclideanCliffordAlgebra n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [sphereInner_of_eq_zero hn, sphereInner_of_eq_zero hn]
  obtain ⟨P, hP⟩ := F.2
  obtain ⟨Q, hQ⟩ := G.2
  set H := dirichletSolution hn P
  set K := dirichletSolution hn Q
  have hHP : sphereRestrict n H = F := (sphereRestrict_dirichletSolution hn P).trans hP
  have hKQ : sphereRestrict n K = G := (sphereRestrict_dirichletSolution hn Q).trans hQ
  rw [coe_sphereLaplaceBeltrami_of_eq hHP.symm, coe_sphereLaplaceBeltrami_of_eq hKQ.symm,
    ← hHP, ← hKQ]
  have hH := polynomialHarmonic_dirichletSolution hn P
  have hK := polynomialHarmonic_dirichletSolution hn Q
  obtain ⟨m, hmH, hmK⟩ := exists_common_bound H K
  have h1 := bilin_sum_components (sphereInnerBilin n ∘ₗ polynomialLaplaceBeltramiLinearMap n)
    hmH hmK
  have h2 := bilin_sum_components
    ((sphereInnerBilin n).compl₂ (polynomialLaplaceBeltramiLinearMap n)) hmH hmK
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, polynomialLaplaceBeltramiLinearMap_apply,
    sphereInnerBilin, LinearMap.mk₂_apply] at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [polynomialLaplaceBeltrami_component hH, polynomialLaplaceBeltrami_component hK, map_smul,
    map_smul, sphereInner_smul_left, sphereInner_smul_right]
  rcases eq_or_ne k l with rfl | hkl
  · rfl
  · rw [sphereInner_homogeneousHarmonic_eq_zero_of_ne
      (cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule hH k)
      (cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule hK l) hkl, smul_zero,
      smul_zero]

/-- **`Δ_S` is nonpositive**: `∫ [(Δ_S F)‾ F]₀ dσ ≤ 0` for every restricted polynomial `F`.
No hypothesis on `n`. -/
theorem sphereScalarInner_sphereLaplaceBeltrami_self_nonpos
    (F : LinearMap.range (sphereRestrict n)) :
    sphereScalarInner (sphereLaplaceBeltrami n F : unitSphere n → EuclideanCliffordAlgebra n) F ≤
      0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨P, hP⟩ := F.2
    obtain ⟨Q, hQ⟩ := (sphereLaplaceBeltrami 0 F).2
    rw [← hP, ← hQ, sphereScalarInner_eq_cliffordScalarCoord_sphereInner
      (continuous_sphereCoordinates_sphereRestrict Q)
      (continuous_sphereCoordinates_sphereRestrict P),
      sphereInner_of_eq_zero rfl, map_zero]
  obtain ⟨P, hP⟩ := F.2
  set H := dirichletSolution hn P
  have hHP : sphereRestrict n H = F := (sphereRestrict_dirichletSolution hn P).trans hP
  rw [coe_sphereLaplaceBeltrami_of_eq hHP.symm, ← hHP]
  have hH := polynomialHarmonic_dirichletSolution hn P
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero H
  have h1 := bilin_sum_components
    (sphereScalarInnerBilin n ∘ₗ polynomialLaplaceBeltramiLinearMap n) hm hm
  simp only [LinearMap.comp_apply, polynomialLaplaceBeltramiLinearMap_apply,
    sphereScalarInnerBilin, LinearMap.mk₂_apply] at h1
  rw [h1]
  refine Finset.sum_nonpos fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [polynomialLaplaceBeltrami_component hH, map_smul, sphereScalarInner_smul_left]
    have hk : 0 ≤ (k : ℝ) * (k + n - 2) := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        exact mul_nonneg (by linarith) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hk) (sphereScalarInner_self_nonneg _)
  · intro l _ hlk
    rw [polynomialLaplaceBeltrami_component hH, map_smul, sphereScalarInner_smul_left,
      sphereScalarInner_homogeneousHarmonic_eq_zero_of_ne
        (cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule hH k)
        (cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule hH l) (Ne.symm hlk),
      mul_zero]
  · intro h
    exact absurd ‹k ∈ Finset.range (m + 1)› h

/-! ## Real-valued polynomials -/

/-- Restrictions of embedded real polynomials determine the real restrictions: the scalar part
of `(1 ⊗ p)|_S` is `p|_S`. -/
private theorem scalarSphereRestrict_eq_of_sphereRestrict_ofMvPolynomial_eq
    {p q : MvPolynomial (Fin n) ℝ}
    (h : sphereRestrict n (CliffordPolynomial.ofMvPolynomial p) =
      sphereRestrict n (CliffordPolynomial.ofMvPolynomial q)) :
    scalarSphereRestrict n p = scalarSphereRestrict n q := funext fun u => by
  have hu := congrFun h u
  rw [sphereRestrict_ofMvPolynomial, sphereRestrict_ofMvPolynomial] at hu
  have hu' := congrArg (cliffordScalarCoord n) hu
  simpa only [Algebra.algebraMap_eq_smul_one, map_smul, cliffordScalarCoord_one, smul_eq_mul,
    mul_one] using hu'

/-- **`Δ_S` is well defined on the sphere, real-valued**: `p|_S = q|_S` implies
`(Δ_S p)|_S = (Δ_S q)|_S`.  No hypothesis on `n`. -/
theorem scalarSphereRestrict_scalarLaplaceBeltrami_eq_of_scalarSphereRestrict_eq
    {p q : MvPolynomial (Fin n) ℝ} (h : scalarSphereRestrict n p = scalarSphereRestrict n q) :
    scalarSphereRestrict n (scalarLaplaceBeltrami n p) =
      scalarSphereRestrict n (scalarLaplaceBeltrami n q) := by
  refine scalarSphereRestrict_eq_of_sphereRestrict_ofMvPolynomial_eq ?_
  rw [ofMvPolynomial_scalarLaplaceBeltrami, ofMvPolynomial_scalarLaplaceBeltrami]
  exact sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq
    (funext fun u => by rw [sphereRestrict_ofMvPolynomial, sphereRestrict_ofMvPolynomial, h])

/-- The real `Δ_S` as a linear map. -/
def scalarLaplaceBeltramiLinearMap (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun := scalarLaplaceBeltrami n
  map_add' p q := by
    simp only [scalarLaplaceBeltrami, map_add, mul_add, smul_add]
    abel
  map_smul' c p := by
    simp only [scalarLaplaceBeltrami, map_smul, mul_smul_comm, map_add, smul_sub, smul_add,
      RingHom.id_apply]
    rw [smul_comm ((n : ℝ) - 2) c]

/-- The linear map is `Δ_S`; true by `rfl`. -/
theorem scalarLaplaceBeltramiLinearMap_apply (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplaceBeltramiLinearMap n p = scalarLaplaceBeltrami n p :=
  rfl

/-- `p ↦ (Δ_S p)|_S` vanishes on the kernel of real restriction. -/
theorem ker_scalarSphereRestrict_le_ker :
    LinearMap.ker (scalarSphereRestrict n) ≤
      LinearMap.ker ((scalarSphereRestrict n).rangeRestrict ∘ₗ scalarLaplaceBeltramiLinearMap n) :=
  fun p hp => by
    rw [LinearMap.mem_ker] at hp ⊢
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.codRestrict_apply, scalarLaplaceBeltramiLinearMap_apply,
      scalarSphereRestrict_scalarLaplaceBeltrami_eq_of_scalarSphereRestrict_eq (q := 0)
        (by rw [hp, map_zero]), ← scalarLaplaceBeltramiLinearMap_apply, map_zero, map_zero,
      ZeroMemClass.coe_zero]

/-- **The Laplace–Beltrami operator of `S^{n−1}` on the restrictions of real polynomials**,
`Δ_S (p|_S) = (Δ_S p)|_S`. -/
def scalarSphereLaplaceBeltrami (n : ℕ) : Module.End ℝ (LinearMap.range (scalarSphereRestrict n)) :=
  (LinearMap.ker (scalarSphereRestrict n)).liftQ _ ker_scalarSphereRestrict_le_ker ∘ₗ
    (scalarSphereRestrict n).quotKerEquivRange.symm.toLinearMap

/-- **The defining property**: `Δ_S (p|_S) = (Δ_S p)|_S`. -/
theorem scalarSphereLaplaceBeltrami_rangeRestrict (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereLaplaceBeltrami n ((scalarSphereRestrict n).rangeRestrict p) =
      (scalarSphereRestrict n).rangeRestrict (scalarLaplaceBeltrami n p) := by
  have h : (scalarSphereRestrict n).quotKerEquivRange.symm
      ((scalarSphereRestrict n).rangeRestrict p) = Submodule.Quotient.mk p := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk _ _).symm
  rw [scalarSphereLaplaceBeltrami, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    Submodule.liftQ_apply, LinearMap.comp_apply, scalarLaplaceBeltramiLinearMap_apply]

/-- **The classical spherical harmonics are eigenfunctions**: `Δ_S Y = −k(k + n − 2) Y` for
`Y = h|_S`, `h ∈ H_k` ([BDS82, 11.1.3, p. 67]).  No hypothesis on `n`. -/
theorem scalarSphereLaplaceBeltrami_rangeRestrict_of_mem_scalarHarmonicSubmodule {k : ℕ}
    {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ scalarHarmonicSubmodule n k) :
    scalarSphereLaplaceBeltrami n ((scalarSphereRestrict n).rangeRestrict h) =
      -((k : ℝ) * (k + n - 2)) • (scalarSphereRestrict n).rangeRestrict h := by
  rw [scalarSphereLaplaceBeltrami_rangeRestrict,
    scalarLaplaceBeltrami_of_mem_scalarHarmonicSubmodule hh, map_smul]

/-- **`Δ_S` commutes with `O(n)` on the sphere, real-valued**: `Δ_S (p|_S ∘ A⁻¹)` is
`(Δ_S p)|_S ∘ A⁻¹`. -/
theorem scalarSphereRestrict_scalarLaplaceBeltrami_scalarOrthogonalAction
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarLaplaceBeltrami n (scalarOrthogonalAction A p)) =
      fun ω => scalarSphereRestrict n (scalarLaplaceBeltrami n p)
        (orthogonalSphereHomeomorph A⁻¹ ω) := by
  rw [scalarLaplaceBeltrami_scalarOrthogonalAction, scalarSphereRestrict_scalarOrthogonalAction]

end CliffordAnalysis
