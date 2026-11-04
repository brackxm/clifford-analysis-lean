/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Casimir
public import CliffordAnalysis.Spherical.Antipodal

/-!
# Commutation relations of `Γ` and the Casimir operators

[DSS92, II.1.12.2, pp. 221–224]: the angular Dirac operator `Γ` and the Casimir operators against
multiplication by `x`, the Dirac operator `D`, the Euler operator `E = r ∂_r` and the inversion
`I* f(ω) = ω̄ f(ω̄)`.

On Clifford polynomials, `x Γ = ((n − 1) − Γ) x` (`polynomialAngular_polynomialPosition`) and
`D Γ = ((n − 1) − Γ) D`; since `C_B(L) = Γ ((n − 1) − Γ) − n(n − 1)/8`, both `x` and `D` commute with
`C_B(L)` [DSS92, II.1.12.2, Corollaries 1–2]. `Γ` preserves degrees, so `E` commutes with `Γ`, with
`C_B(H) = Δ_S` and with `C_B(L)` [DSS92, II.1.12.2, Proposition 3].

On `L²(S^{n−1}; Cl_{0,n})`, `I*` exchanges `M_k` and `ω M_k` (`Q(k) = I* P(k) I*`), where `Γ` has the
eigenvalues `−k` and `k + n − 1 = (n − 1) − (−k)`: so `Γ I* = I* ((n − 1) − Γ)`, and `C_B(L)`, whose
eigenvalue is the same on both pieces, commutes with `I*` [DSS92, II.1.12.2, Proposition 2].

## Main results

* `polynomialDirac_polynomialAngular` — `D Γ = ((n − 1) − Γ) D`.
* `polynomialDirac_polynomialCasimirL`, `polynomialPosition_polynomialCasimirL` — `[D, C_B(L)] =
  [x, C_B(L)] = 0`.
* `polynomialEuler_polynomialAngular`, `polynomialEuler_polynomialCasimirH`,
  `polynomialEuler_polynomialCasimirL` — `[E, Γ] = [E, C_B(H)] = [E, C_B(L)] = 0`.
* `sphereInversionL2_mem_graph_sphereAngularL2` — **`Γ I* = I* ((n − 1) − Γ)`** on `L²`.
* `sphereInversionL2_mem_graph_sphereCasimirLL2` — **`[C_B(L), I*] = 0`** on `L²`.

## What is not here

`[C_B(L), ∂_r] = [C_B(H), ∂_r] = 0` for smooth functions off the origin, stated here with `E = r∂_r`
on polynomials; and `[D, Π(k)] = 0`, `D` not acting on `L²` of the sphere.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## On Clifford polynomials -/

/-- **`D Γ = ((n − 1) − Γ) D`** on Clifford polynomials: `Γ = −x D − E`, `D x + x D = −2E − n` and
`[E, D] = −D`. -/
theorem polynomialDirac_polynomialAngular (f : CliffordPolynomial n) :
    polynomialDirac (polynomialAngular f) =
      ((n : ℝ) - 1) • polynomialDirac f - polynomialAngular (polynomialDirac f) := by
  have h1 := polynomialDirac_polynomialPosition_anticomm (polynomialDirac f)
  have h2 := polynomialEuler_dirac_commutator f
  rw [sub_eq_iff_eq_add] at h2
  have h2' : polynomialDirac (polynomialEuler f) =
      polynomialEuler (polynomialDirac f) + polynomialDirac f := by
    rw [h2]
    abel
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h1
  have h1' := eq_sub_of_add_eq h1
  have hD : polynomialDirac (polynomialAngular f) = -polynomialDirac (polynomialPosition
      (polynomialDirac f)) - polynomialDirac (polynomialEuler f) := by
    rw [polynomialAngular, ← polynomialDiracLinearMap_apply, map_sub, map_neg,
      polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply]
  rw [hD, h1', h2', polynomialAngular]
  push_cast
  module

/-- `C_B(L) = (n − 1) Γ − Γ² − n(n − 1)/8` on Clifford polynomials. -/
theorem polynomialCasimirL_eq_angular (f : CliffordPolynomial n) :
    polynomialCasimirL f = ((n : ℝ) - 1) • polynomialAngular f -
      polynomialAngular (polynomialAngular f) - ((n : ℝ) * (n - 1) / 8) • f := by
  rw [polynomialCasimirL_eq, polynomialLaplaceBeltrami_eq_angular]
  module

/-- `C_B(L)` through the linear map `Γ`. -/
theorem polynomialCasimirL_eq_angularLinearMap (f : CliffordPolynomial n) :
    polynomialCasimirL f = ((n : ℝ) - 1) • polynomialAngularLinearMap f -
      polynomialAngularLinearMap (polynomialAngularLinearMap f) - ((n : ℝ) * (n - 1) / 8) • f := by
  rw [polynomialCasimirL_eq_angular, polynomialAngularLinearMap_apply, polynomialAngularLinearMap_apply]

/-- **`[D, C_B(L)] = 0`** on Clifford polynomials [DSS92, II.1.12.2, Corollary 2 (i), p. 223]:
`C_B(L)` is `Γ ((n − 1) − Γ)` up to a constant, and `D Γ = ((n − 1) − Γ) D`. -/
theorem polynomialDirac_polynomialCasimirL (f : CliffordPolynomial n) :
    polynomialDirac (polynomialCasimirL f) = polynomialCasimirL (polynomialDirac f) := by
  have hDΓ : ∀ g, polynomialDiracLinearMap (polynomialAngularLinearMap g) =
      ((n : ℝ) - 1) • polynomialDiracLinearMap g -
        polynomialAngularLinearMap (polynomialDiracLinearMap g) := fun g => by
    rw [polynomialAngularLinearMap_apply, polynomialAngularLinearMap_apply,
      polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply]
    exact polynomialDirac_polynomialAngular g
  rw [polynomialCasimirL_eq_angularLinearMap, polynomialCasimirL_eq_angularLinearMap,
    ← polynomialDiracLinearMap_apply, ← polynomialDiracLinearMap_apply]
  simp only [map_sub, map_smul, hDΓ]
  module

/-- **`[x, C_B(L)] = 0`** on Clifford polynomials [DSS92, II.1.12.2, Corollary 1 (i), p. 222]:
`Γ x = x ((n − 1) − Γ)`. -/
theorem polynomialPosition_polynomialCasimirL (f : CliffordPolynomial n) :
    polynomialPosition (polynomialCasimirL f) = polynomialCasimirL (polynomialPosition f) := by
  have hΓx : ∀ g, polynomialAngularLinearMap (polynomialPositionLinearMap g) =
      ((n : ℝ) - 1) • polynomialPositionLinearMap g -
        polynomialPositionLinearMap (polynomialAngularLinearMap g) := fun g => by
    rw [polynomialAngularLinearMap_apply, polynomialAngularLinearMap_apply]
    exact eq_sub_of_add_eq (polynomialAngular_polynomialPosition g)
  rw [polynomialCasimirL_eq_angularLinearMap, polynomialCasimirL_eq_angularLinearMap]
  change polynomialPositionLinearMap _ = _ • polynomialAngularLinearMap (polynomialPositionLinearMap f) -
    polynomialAngularLinearMap (polynomialAngularLinearMap (polynomialPositionLinearMap f)) -
      _ • polynomialPositionLinearMap f
  simp only [map_sub, map_smul, hΓx]
  module

/-- **`[E, Γ] = 0`** on Clifford polynomials: `Γ` preserves degrees; from `[E, x] = x` and
`[E, D] = −D`. -/
theorem polynomialEuler_polynomialAngular (f : CliffordPolynomial n) :
    polynomialEuler (polynomialAngular f) = polynomialAngular (polynomialEuler f) := by
  have h1 := polynomialEuler_polynomialPosition (polynomialDirac f)
  have h2 := polynomialEuler_dirac_commutator f
  rw [sub_eq_iff_eq_add] at h2
  have h2' : polynomialDirac (polynomialEuler f) =
      polynomialEuler (polynomialDirac f) + polynomialDirac f := by
    rw [h2]
    abel
  have hE : polynomialEuler (polynomialAngular f) = -polynomialEuler (polynomialPosition
      (polynomialDirac f)) - polynomialEuler (polynomialEuler f) := by
    rw [polynomialAngular, ← polynomialEulerLinearMap_apply, map_sub, map_neg]
    rfl
  have hx : polynomialPosition (polynomialDirac (polynomialEuler f)) =
      polynomialPosition (polynomialEuler (polynomialDirac f)) +
        polynomialPosition (polynomialDirac f) := by
    rw [h2']
    exact map_add polynomialPositionLinearMap _ _
  rw [hE, h1, polynomialAngular, hx]

/-- **`[E, C_B(H)] = 0`** on Clifford polynomials [DSS92, II.1.12.2, Proposition 3 (ii), p. 224,
with `E = r ∂_r`]: `C_B(H) = (n − 2) Γ − Γ²`. -/
theorem polynomialEuler_polynomialCasimirH (f : CliffordPolynomial n) :
    polynomialEuler (polynomialCasimirH f) = polynomialCasimirH (polynomialEuler f) := by
  rw [polynomialCasimirH_eq, polynomialCasimirH_eq, polynomialLaplaceBeltrami_eq_angular,
    polynomialLaplaceBeltrami_eq_angular, ← polynomialEulerLinearMap_apply, map_sub,
    LinearMap.map_smul_of_tower, polynomialEulerLinearMap_apply, polynomialEulerLinearMap_apply,
    polynomialEuler_polynomialAngular, polynomialEuler_polynomialAngular,
    polynomialEuler_polynomialAngular]

/-- **`[E, C_B(L)] = 0`** on Clifford polynomials [DSS92, II.1.12.2, Proposition 3 (i), p. 224,
with `E = r ∂_r`]. -/
theorem polynomialEuler_polynomialCasimirL (f : CliffordPolynomial n) :
    polynomialEuler (polynomialCasimirL f) = polynomialCasimirL (polynomialEuler f) := by
  rw [polynomialCasimirL_eq_angular, polynomialCasimirL_eq_angular, ← polynomialEulerLinearMap_apply,
    map_sub, map_sub, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    polynomialEulerLinearMap_apply, polynomialEulerLinearMap_apply, polynomialEulerLinearMap_apply,
    polynomialEuler_polynomialAngular, polynomialEuler_polynomialAngular,
    polynomialEuler_polynomialAngular]

/-! ## The inversion on `L²` -/

/-- **`I*` exchanges the pieces**: `P(k) I* = I* Q(k)` and `Q(k) I* = I* P(k)`. -/
theorem starProjection_sphericalDiracPiece_sphereInversionL2 (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    (sphericalDiracPiece n (Equiv.sumComm ℕ ℕ i)).starProjection (sphereInversionL2 n f) =
      sphereInversionL2 n ((sphericalDiracPiece n i).starProjection f) := by
  cases i with
  | inl k =>
    change sphericalMonogenicPositionProjection n k (sphereInversionL2 n f) = _
    rw [sphericalMonogenicPositionProjection_eq_sphereInversionL2,
      sphereInversionL2_sphereInversionL2]
    rfl
  | inr k =>
    change sphericalMonogenicProjection n k (sphereInversionL2 n f) = _
    rw [sphericalMonogenicProjection_eq_sphereInversionL2, sphereInversionL2_sphereInversionL2]
    rfl

/-- **`Γ I* = I* ((n − 1) − Γ)`** on `L²(S^{n−1}; Cl_{0,n})` [DSS92, II.1.12.2, Proposition 2 (i),
p. 224]: if `Γ f = g`, then `Γ (I* f) = I* ((n − 1) f − g)`. -/
theorem sphereInversionL2_mem_graph_sphereAngularL2 {f g : CliffordSphereL2 n}
    (h : (f, g) ∈ (sphereAngularL2 n).graph) :
    (sphereInversionL2 n f, ((n : ℝ) - 1) • sphereInversionL2 n f - sphereInversionL2 n g) ∈
      (sphereAngularL2 n).graph := by
  set ν : ℕ ⊕ ℕ → ℝ := fun i => ((n : ℝ) - 1) - sphericalDiracEigenvalue n i
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  have h' : (f, ((n : ℝ) - 1) • f - g) ∈ (diagonalOperator hH.OrthogonalFamily ν).graph := by
    rw [mem_graph_diagonalOperator_iff _ hH]
    rw [sphereAngularL2, mem_graph_diagonalOperator_iff _ hH] at h
    obtain ⟨hf, hg⟩ := h
    refine ⟨mem_diagonalDomain_of_abs_le _ hH zero_le_one le_rfl (c := |(n : ℝ) - 1|)
      (fun k => ?_) hf hf, fun k => ?_⟩
    · simp only [ν]
      calc |((n : ℝ) - 1) - sphericalDiracEigenvalue n k|
          ≤ |(n : ℝ) - 1| + |sphericalDiracEigenvalue n k| := abs_sub _ _
        _ = 1 * |sphericalDiracEigenvalue n k| + 0 * |sphericalDiracEigenvalue n k| +
            |(n : ℝ) - 1| := by ring
    · rw [map_sub, map_smul, hg k]
      simp only [ν]
      module
  have h2 := mem_graph_diagonalOperator_map_equiv (sphericalDiracEigenvalue n) hH
    (sphereInversionL2 n) (Equiv.sumComm ℕ ℕ) starProjection_sphericalDiracPiece_sphereInversionL2
    (fun i => by cases i <;> simp [ν, sphericalDiracEigenvalue]; ring) h'
  rw [map_sub, map_smul] at h2
  exact h2

/-- **`[C_B(L), I*] = 0`** on `L²(S^{n−1}; Cl_{0,n})` [DSS92, II.1.12.2, Proposition 2 (ii),
p. 224]: `C_B(L)` has the same eigenvalue on `M_k` and `ω M_k`. -/
theorem sphereInversionL2_mem_graph_sphereCasimirLL2 {f g : CliffordSphereL2 n}
    (h : (f, g) ∈ (sphereCasimirLL2 n).graph) :
    (sphereInversionL2 n f, sphereInversionL2 n g) ∈ (sphereCasimirLL2 n).graph :=
  mem_graph_diagonalOperator_map_equiv _ sphericalDiracPiece_isHilbertSum (sphereInversionL2 n)
    (Equiv.sumComm ℕ ℕ) starProjection_sphericalDiracPiece_sphereInversionL2
    (fun i => by cases i <;> rfl) h

end CliffordAnalysis
