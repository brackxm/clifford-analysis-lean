/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.HilbertRiesz
import CliffordAnalysis.Spherical.Casimir

/-!
# The Hilbert–Riesz transform and the square roots of the Casimir operators

[DSS92, II.1.11.4, Theorem, p. 213], with `n = m + 1`:

* `√(((n − 2)/2)² − Δ_S) = H (Γ − (n − 2)/2)`,
* `√(((n − 1)/2)² − (Δ_S + Γ)) = H (Γ − (n − 1)/2)`,

on `L²(S^{n−1}; Cl_{0,n})`: the Hilbert–Riesz transform `H = Π₋ − Π₊` is the sign that turns
`Γ − c` into a nonnegative operator. The square roots are the diagonal operators along
`⨁̂ M_k ⊕ ⨁̂ ω M_k` with the square roots of the eigenvalues of `c² − Δ_S`, resp.
`c² − (Δ_S + Γ)` (`sphereSqrtL2`), whose squares are those operators (`mem_graph_sphereSqrtL2_sq_iff`);
`H` is `−1` on `M_k` and `1` on `ω M_k` projection by projection
(`starProjection_sphericalDiracPiece_hilbertRiesz`), and the eigenvalues agree:
`√(c² + k(k + n − 2)) = k + c`, `√(c² + (k + 1)(k + n − 1)) = k + n − 1 − c` for `c = (n − 2)/2`.

## Main results

* `starProjection_sphericalDiracPiece_hilbertRiesz` — `P(k) H = −P(k)`, `Q(k) H = Q(k)`.
* `sphereSqrtL2`, `isSelfAdjoint_sphereSqrtL2`, `mem_graph_sphereSqrtL2_sq_iff` — the square root
  of a nonnegative diagonal operator along the pieces, self-adjoint, squaring to it.
* `mem_graph_sphereSqrtL2_iff` — the square root is `H (Γ − c)` whenever the eigenvalues match.
* `mem_graph_sphereSqrtL2_casimirH_iff` — **`√(((n − 2)/2)² − Δ_S) = H (Γ − (n − 2)/2)`**,
  `n ≥ 2`.
* `mem_graph_sphereSqrtL2_casimirL_iff` — **`√(((n − 1)/2)² − (Δ_S + Γ)) = H (Γ − (n − 1)/2)`**,
  `n ≥ 1`.

See the reference key in `references.md`.
-/

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- The sign of `H` on each piece: `−1` on `M_k`, `1` on `ω M_k`. -/
def hilbertRieszSign : ℕ ⊕ ℕ → ℝ
  | .inl _ => -1
  | .inr _ => 1

/-- **`H` projection by projection**: `P(k) H = −P(k)` and `Q(k) H = Q(k)`. -/
theorem starProjection_sphericalDiracPiece_hilbertRiesz (i : ℕ ⊕ ℕ) (x : CliffordSphereL2 n) :
    (sphericalDiracPiece n i).starProjection (hilbertRiesz n x) =
      hilbertRieszSign i • (sphericalDiracPiece n i).starProjection x := by
  have hx : x = hardyProjection n x + hardyOuterProjection n x :=
    (hardyProjection_add_hardyOuterProjection x).symm
  have hp : hardyProjection n x ∈ hardyL2 n := Submodule.starProjection_apply_mem _ _
  have hq : hardyOuterProjection n x ∈ (hardyL2 n)ᗮ := Submodule.starProjection_apply_mem _ _
  rw [hilbertRiesz, sub_apply]
  cases i with
  | inl k =>
    have h0 : (sphericalDiracPiece n (.inl k)).starProjection (hardyOuterProjection n x) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).2
        (Submodule.orthogonal_le (sphericalMonogenicL2_le_hardyL2 k) hq)
    conv_rhs => rw [hx]
    rw [map_sub, map_add, h0]
    simp [hilbertRieszSign]
  | inr k =>
    have h0 : (sphericalDiracPiece n (.inr k)).starProjection (hardyProjection n x) = 0 := by
      refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
      have h1 : sphericalMonogenicPositionL2 n k ≤ (hardyL2 n)ᗮ := by
        rw [orthogonal_hardyL2]; exact sphericalMonogenicPositionL2_le_hardyOuterL2 k
      exact Submodule.isOrtho_iff_le.1 (Submodule.isOrtho_iff_le.2 h1).symm hp
    conv_rhs => rw [hx]
    rw [map_sub, map_add, h0]
    simp [hilbertRieszSign]

/-- **The square root of a diagonal operator along the pieces**: eigenvalues `√μᵢ`. -/
def sphereSqrtL2 (μ : ℕ ⊕ ℕ → ℝ) : CliffordSphereL2 n →ₗ.[ℝ] CliffordSphereL2 n :=
  diagonalOperator (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily
    fun i => Real.sqrt (μ i)

/-- The square root is self-adjoint. -/
theorem isSelfAdjoint_sphereSqrtL2 (μ : ℕ ⊕ ℕ → ℝ) : IsSelfAdjoint (sphereSqrtL2 (n := n) μ) :=
  isSelfAdjoint_diagonalOperator _ sphericalDiracPiece_isHilbertSum

/-- **It squares to the operator**: for `μ ≥ 0`, `√T √T = T` on the domain of `√T`. -/
theorem mem_graph_sphereSqrtL2_sq_iff {μ : ℕ ⊕ ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {f : CliffordSphereL2 n} (hf : f ∈ (sphereSqrtL2 (n := n) μ).domain) {z : CliffordSphereL2 n} :
    (sphereSqrtL2 μ ⟨f, hf⟩, z) ∈ (sphereSqrtL2 (n := n) μ).graph ↔
      (f, z) ∈ (diagonalOperator (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily
        μ).graph := by
  have h := mem_graph_diagonalOperator_mul_iff (fun i => Real.sqrt (μ i))
    (sphericalDiracPiece_isHilbertSum (n := n)) hf (ν := fun i => Real.sqrt (μ i)) (z := z)
  have hsq : ((fun i => Real.sqrt (μ i)) * fun i => Real.sqrt (μ i)) = μ := by
    funext i; exact Real.mul_self_sqrt (hμ i)
  rw [hsq] at h
  exact h

/-- A square root of a square: `√(c² − δ) = s (γ − c)` when `c² − δ = (γ − c)²`, `s = ±1` and
`s (γ − c) ≥ 0`. -/
theorem sqrt_eq_sign_mul_of_sq {c δ γ s : ℝ} (h : c ^ 2 - δ = (γ - c) ^ 2) (hs : s = 1 ∨ s = -1)
    (hpos : 0 ≤ s * (γ - c)) : Real.sqrt (c ^ 2 - δ) = s * (γ - c) := by
  rw [h, ← Real.sqrt_sq hpos]
  congr 1
  rcases hs with rfl | rfl <;> ring

/-- **The square root is `H (Γ − c)`**, whenever its eigenvalues are `s (γ − c)` with `s` the sign of
`H`: `(f, g)` is in the graph of `√(c² − T)` iff `f` is in the domain of `Γ` and
`g = H (Γ f − c f)`. -/
theorem mem_graph_sphereSqrtL2_iff {c : ℝ} {δ : ℕ ⊕ ℕ → ℝ}
    (hδ : ∀ i, Real.sqrt (c ^ 2 - δ i) = hilbertRieszSign i * (sphericalDiracEigenvalue n i - c))
    {f g : CliffordSphereL2 n} :
    (f, g) ∈ (sphereSqrtL2 (n := n) fun i => c ^ 2 - δ i).graph ↔
      ∃ h, (f, h) ∈ (sphereAngularL2 n).graph ∧ g = hilbertRiesz n (h - c • f) := by
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  have hext : ∀ x y : CliffordSphereL2 n, (∀ i, (sphericalDiracPiece n i).starProjection x =
      (sphericalDiracPiece n i).starProjection y) → x = y := fun x y hxy =>
    (hasSum_starProjection_of_isHilbertSum hH x).unique (by
      simpa only [hxy] using hasSum_starProjection_of_isHilbertSum hH y)
  have hsign : ∀ i, |hilbertRieszSign i| = 1 := fun i => by
    cases i <;> simp [hilbertRieszSign]
  have habs : ∀ i, |hilbertRieszSign i * (sphericalDiracEigenvalue n i - c)| =
      |sphericalDiracEigenvalue n i - c| := fun i => by rw [abs_mul, hsign, one_mul]
  unfold sphereSqrtL2 sphereAngularL2
  rw [mem_graph_diagonalOperator_iff _ hH]
  simp_rw [hδ]
  constructor
  · rintro ⟨hf, hg⟩
    have hfγ : f ∈ diagonalDomain (sphericalDiracPiece n) (sphericalDiracEigenvalue n) :=
      mem_diagonalDomain_of_abs_le _ hH zero_le_one zero_le_one (c := |c|) (fun i => by
        rw [habs]
        have := abs_sub_abs_le_abs_sub (sphericalDiracEigenvalue n i) c
        linarith [abs_nonneg (sphericalDiracEigenvalue n i - c)]) hf hf
    refine ⟨_, LinearPMap.mem_graph _ ⟨f, hfγ⟩, hext _ _ fun i => ?_⟩
    rw [hg, starProjection_sphericalDiracPiece_hilbertRiesz, map_sub, map_smul,
      starProjection_diagonalOperator]
    change _ = hilbertRieszSign i • (sphericalDiracEigenvalue n i •
      (sphericalDiracPiece n i).starProjection f - c • (sphericalDiracPiece n i).starProjection f)
    module
  · rintro ⟨h, h1, rfl⟩
    rw [mem_graph_diagonalOperator_iff _ hH] at h1
    obtain ⟨hfγ, hh⟩ := h1
    refine ⟨mem_diagonalDomain_of_abs_le _ hH zero_le_one zero_le_one (c := |c|) (fun i => by
        rw [habs]
        have := abs_add_le (sphericalDiracEigenvalue n i) (-c)
        rw [abs_neg, ← sub_eq_add_neg] at this
        linarith [abs_nonneg (sphericalDiracEigenvalue n i)]) hfγ hfγ, fun i => ?_⟩
    rw [starProjection_sphericalDiracPiece_hilbertRiesz, map_sub, map_smul, hh i]
    module

/-- **`√(((n − 2)/2)² − Δ_S) = H (Γ − (n − 2)/2)`** [DSS92, II.1.11.4, Theorem (i), p. 213], `n ≥ 2`,
on `L²(S^{n−1}; Cl_{0,n})`: the eigenvalues `((n − 2)/2)² + k(k + n − 2) = (k + (n − 2)/2)²` on `M_k`
and `((n − 2)/2)² + (k + 1)(k + n − 1) = (k + n/2)²` on `ω M_k`. -/
theorem mem_graph_sphereSqrtL2_casimirH_iff (hn : 2 ≤ n) {f g : CliffordSphereL2 n} :
    (f, g) ∈ (sphereSqrtL2 (n := n) fun i =>
        (((n : ℝ) - 2) / 2) ^ 2 - casimirHEigenvalue n i).graph ↔
      ∃ h, (f, h) ∈ (sphereAngularL2 n).graph ∧
        g = hilbertRiesz n (h - (((n : ℝ) - 2) / 2) • f) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine mem_graph_sphereSqrtL2_iff fun i => ?_
  cases i with
  | inl k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    refine sqrt_eq_sign_mul_of_sq ?_ (Or.inr rfl) ?_ <;>
      simp only [casimirHEigenvalue, sphericalDiracEigenvalue, hilbertRieszSign] <;> nlinarith
  | inr k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    refine sqrt_eq_sign_mul_of_sq ?_ (Or.inl rfl) ?_ <;>
      simp only [casimirHEigenvalue, sphericalDiracEigenvalue, hilbertRieszSign] <;> nlinarith

/-- **`√(((n − 1)/2)² − (Δ_S + Γ)) = H (Γ − (n − 1)/2)`** [DSS92, II.1.11.4, Theorem (ii), p. 213],
`n ≥ 1`: `Δ_S + Γ = C_B(L) + n(n − 1)/8` has eigenvalue `−k(k + n − 1)` on `M_k` and on `ω M_k`, and
`((n − 1)/2)² + k(k + n − 1) = (k + (n − 1)/2)²`. -/
theorem mem_graph_sphereSqrtL2_casimirL_iff (hn : 1 ≤ n) {f g : CliffordSphereL2 n} :
    (f, g) ∈ (sphereSqrtL2 (n := n) fun i =>
        (((n : ℝ) - 1) / 2) ^ 2 - (casimirHEigenvalue n i + sphericalDiracEigenvalue n i)).graph ↔
      ∃ h, (f, h) ∈ (sphereAngularL2 n).graph ∧
        g = hilbertRiesz n (h - (((n : ℝ) - 1) / 2) • f) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine mem_graph_sphereSqrtL2_iff fun i => ?_
  cases i with
  | inl k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    refine sqrt_eq_sign_mul_of_sq ?_ (Or.inr rfl) ?_ <;>
      simp only [casimirHEigenvalue, sphericalDiracEigenvalue, hilbertRieszSign] <;> nlinarith
  | inr k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    refine sqrt_eq_sign_mul_of_sq ?_ (Or.inl rfl) ?_ <;>
      simp only [casimirHEigenvalue, sphericalDiracEigenvalue, hilbertRieszSign] <;> nlinarith

end CliffordAnalysis
