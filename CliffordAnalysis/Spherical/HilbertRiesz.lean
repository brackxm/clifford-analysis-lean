/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.OmegaMultiplication
public import CliffordAnalysis.Spherical.SphericalDiracL2

/-!
# The Hardy spaces of the sphere and the Hilbert–Riesz transform

[DSS92, II.1.8.2–1.8.4, pp. 197–200]: `L²(S^{n−1}; Cl_{0,n})` splits orthogonally into the closed
span `M²` of the spherical monogenics `M_k` — the boundary values of monogenic functions in the
ball, a Hardy space — and the closed span `M_{0,2}` of their position images `ω M_k`. The
orthogonal projections `Π₊`, `Π₋` onto them satisfy `Π₊ + Π₋ = 1`, `Π₊ Π₋ = Π₋ Π₊ = 0`; the
**Hilbert–Riesz transform** is `H = Π₋ − Π₊`, with `H² = 1`; and multiplication by `ω`
exchanges the two spaces, `Ω Π₊ = Π₋ Ω`, so `Ω H = −H Ω`.

## Main results

* `hardyL2`, `orthogonal_hardyL2` — `M²`, and **its orthogonal complement is `M_{0,2}`**, the
  closed span of the `ω M_k`: the pieces `M_k`, `ω M_k` make up the Hilbert sum
  (`sphericalDiracPiece_isHilbertSum`).
* `hardyProjection`, `hardyOuterProjection`, `hardyProjection_add_hardyOuterProjection`,
  `hardyProjection_comp_hardyOuterProjection` — `Π₊`, `Π₋`, `Π₊ + Π₋ = 1`, `Π₊ Π₋ = 0`.
* `hilbertRiesz`, `hilbertRiesz_hilbertRiesz`, `isSelfAdjoint_hilbertRiesz` — **`H = Π₋ − Π₊`,
  `H² = 1`**, self-adjoint, hence unitary (`norm_hilbertRiesz`); `H = −1` on `M_k`, `H = 1` on
  `ω M_k`.
* `map_spherePositionL2_hardyL2`, `hardyOuterProjection_spherePositionL2`,
  `hilbertRiesz_spherePositionL2` — `Ω M² = M_{0,2}`, `Π₋ Ω = Ω Π₊`, **`H Ω = −Ω H`**.

## What is not here

The Szegő kernel. The source's Theorems 2 and 3 (pp. 197–198), `M²` and `M_{0,2}` as the `L²`
boundary values of monogenic functions inside and outside the ball, are
`Hardy/Boundary.lean`; the antipodal map and the source's inversion `I` are
`Spherical/Antipodal.lean`; `H` and the square roots of the Casimir operators are
`Spherical/HilbertRieszCasimir.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- **The Hardy space `M²(S^{n−1}; Cl_{0,n})`**: the closed span of the spherical monogenics
[DSS92, II.1.8.2, p. 197]. -/
def hardyL2 (n : ℕ) : Submodule ℝ (CliffordSphereL2 n) :=
  (⨆ k, sphericalMonogenicL2 n k).topologicalClosure

/-- The closed span `M_{0,2}` of the position images `ω M_k`. -/
def hardyOuterL2 (n : ℕ) : Submodule ℝ (CliffordSphereL2 n) :=
  (⨆ k, sphericalMonogenicPositionL2 n k).topologicalClosure

theorem isClosed_hardyL2 : IsClosed (hardyL2 n : Set (CliffordSphereL2 n)) :=
  Submodule.isClosed_topologicalClosure _

instance hardyL2.instCompleteSpace : CompleteSpace (hardyL2 n) :=
  isClosed_hardyL2.completeSpace_coe

theorem isClosed_hardyOuterL2 : IsClosed (hardyOuterL2 n : Set (CliffordSphereL2 n)) :=
  Submodule.isClosed_topologicalClosure _

theorem sphericalMonogenicL2_le_hardyL2 (k : ℕ) : sphericalMonogenicL2 n k ≤ hardyL2 n :=
  (le_iSup (fun k => sphericalMonogenicL2 n k) k).trans (Submodule.le_topologicalClosure _)

theorem sphericalMonogenicPositionL2_le_hardyOuterL2 (k : ℕ) :
    sphericalMonogenicPositionL2 n k ≤ hardyOuterL2 n :=
  (le_iSup (fun k => sphericalMonogenicPositionL2 n k) k).trans (Submodule.le_topologicalClosure _)

/-- **`M²ᗮ = M_{0,2}`** [DSS92, II.1.8.3, p. 199]: `L²(σ; Cl_{0,n}) = M² ⊕ M_{0,2}`, orthogonally.
`⊇`: `M_k ⊥ ω M_l`. `⊆`: an `f ⊥ M²` has `P(k) f = 0`, so the Hilbert sum
`f = ∑ₖ P(k) f + ∑ₖ Q(k) f` is a limit of elements of `⨆ₖ ω M_k`. -/
theorem orthogonal_hardyL2 : (hardyL2 n)ᗮ = hardyOuterL2 n := by
  apply le_antisymm
  · intro f hf
    have hH := sphericalDiracPiece_isHilbertSum (n := n)
    have hsum := hasSum_starProjection_of_isHilbertSum hH f
    have hzero : ∀ k, (sphericalDiracPiece n (.inl k)).starProjection f = 0 := fun k =>
      (Submodule.starProjection_apply_eq_zero_iff _).2
        (Submodule.orthogonal_le (sphericalMonogenicL2_le_hardyL2 k) hf)
    refine isClosed_hardyOuterL2.mem_of_tendsto hsum (Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    cases i with
    | inl k => rw [hzero k]; exact Submodule.zero_mem _
    | inr k =>
      exact sphericalMonogenicPositionL2_le_hardyOuterL2 k
        (Submodule.starProjection_apply_mem _ _)
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    refine iSup_le fun k => ?_
    have h : hardyL2 n ≤ (sphericalMonogenicPositionL2 n k)ᗮ :=
      Submodule.topologicalClosure_minimal _ (iSup_le fun j => Submodule.isOrtho_iff_le.1
        (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 j k))
        (Submodule.isClosed_orthogonal _)
    exact Submodule.isOrtho_iff_le.1 (Submodule.isOrtho_iff_le.2 h).symm

/-- **`Π₊`**, the orthogonal projection onto `M²` [DSS92, II.1.8.3, p. 199]. -/
def hardyProjection (n : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (hardyL2 n).starProjection

/-- **`Π₋`**, the orthogonal projection onto `M²ᗮ = M_{0,2}` (`orthogonal_hardyL2`). -/
def hardyOuterProjection (n : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (hardyL2 n)ᗮ.starProjection

/-- **`Π₊ + Π₋ = 1`**. -/
theorem hardyProjection_add_hardyOuterProjection (f : CliffordSphereL2 n) :
    hardyProjection n f + hardyOuterProjection n f = f :=
  Submodule.starProjection_add_starProjection_orthogonal f

/-- **`Π₊ Π₋ = 0`**. -/
theorem hardyProjection_comp_hardyOuterProjection :
    hardyProjection n ∘L hardyOuterProjection n = 0 :=
  Submodule.IsOrtho.starProjection_comp_starProjection (Submodule.isOrtho_orthogonal_right _)

/-- **`Π₋ Π₊ = 0`**. -/
theorem hardyOuterProjection_comp_hardyProjection :
    hardyOuterProjection n ∘L hardyProjection n = 0 :=
  Submodule.IsOrtho.starProjection_comp_starProjection (Submodule.isOrtho_orthogonal_left _)

/-- **The Hilbert–Riesz transform** `H = Π₋ − Π₊` on `L²(S^{n−1}; Cl_{0,n})`
[DSS92, II.1.8.3, p. 199]. -/
def hilbertRiesz (n : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  hardyOuterProjection n - hardyProjection n

theorem hilbertRiesz_apply (f : CliffordSphereL2 n) :
    hilbertRiesz n f = f - (2 : ℝ) • hardyProjection n f := by
  rw [hilbertRiesz, sub_apply,
    eq_sub_of_add_eq' (hardyProjection_add_hardyOuterProjection f)]
  module

/-- **`H² = 1`**. -/
theorem hilbertRiesz_hilbertRiesz (f : CliffordSphereL2 n) : hilbertRiesz n (hilbertRiesz n f) = f := by
  have hidem : hardyProjection n (hardyProjection n f) = hardyProjection n f :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
  rw [hilbertRiesz_apply, hilbertRiesz_apply, map_sub, map_smul, hidem]
  module

/-- **`H` is self-adjoint.** -/
theorem isSelfAdjoint_hilbertRiesz : IsSelfAdjoint (hilbertRiesz n) := by
  unfold hilbertRiesz hardyOuterProjection hardyProjection
  have h1 := isSelfAdjoint_starProjection (hardyL2 n)ᗮ
  have h2 := isSelfAdjoint_starProjection (hardyL2 n)
  exact h1.sub h2

/-- **`H` is unitary**: `‖H f‖ = ‖f‖`, by Pythagoras on `f = Π₊ f + Π₋ f`. -/
theorem norm_hilbertRiesz (f : CliffordSphereL2 n) : ‖hilbertRiesz n f‖ = ‖f‖ := by
  obtain ⟨a, ha⟩ : ∃ a : CliffordSphereL2 n, a = hardyProjection n f := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : CliffordSphereL2 n, b = hardyOuterProjection n f := ⟨_, rfl⟩
  have hamem : a ∈ hardyL2 n := by rw [ha]; exact Submodule.starProjection_apply_mem _ _
  have hbmem : b ∈ (hardyL2 n)ᗮ := by rw [hb]; exact Submodule.starProjection_apply_mem _ _
  have horth : inner ℝ a b = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K := hardyL2 n) hamem hbmem
  have hf : f = a + b := by rw [ha, hb, hardyProjection_add_hardyOuterProjection]
  have hH : hilbertRiesz n f = b - a := by
    rw [hilbertRiesz, sub_apply, ← ha, ← hb]
  have horth' : inner ℝ b a = 0 := by rw [real_inner_comm]; exact horth
  have h1 := norm_sub_sq_eq_norm_sq_add_norm_sq_real horth'
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have h : ‖hilbertRiesz n f‖ * ‖hilbertRiesz n f‖ = ‖f‖ * ‖f‖ := by
    rw [hH, h1, hf, h2, add_comm]
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h

/-- `H = −1` on the spherical monogenics `M_k`. -/
theorem hilbertRiesz_of_mem_sphericalMonogenicL2 {k : ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicL2 n k) : hilbertRiesz n f = -f := by
  have hp : hardyProjection n f = f :=
    Submodule.starProjection_eq_self_iff.2 (sphericalMonogenicL2_le_hardyL2 k hf)
  rw [hilbertRiesz_apply, hp]
  module

/-- `H = 1` on the position images `ω M_k`. -/
theorem hilbertRiesz_of_mem_sphericalMonogenicPositionL2 {k : ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicPositionL2 n k) : hilbertRiesz n f = f := by
  have hp : hardyProjection n f = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2 (by
    rw [orthogonal_hardyL2]; exact sphericalMonogenicPositionL2_le_hardyOuterL2 k hf)
  rw [hilbertRiesz_apply, hp, smul_zero, sub_zero]

/-! ## `Ω` exchanges the Hardy spaces -/

/-- **`Ω M² = M_{0,2}`**: multiplication by `ω` carries `M_k` onto `ω M_k`
(`map_spherePositionL2_sphericalMonogenicL2`), and is a homeomorphism. -/
theorem map_spherePositionL2_hardyL2 :
    (hardyL2 n).map ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) =
      hardyOuterL2 n := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    rw [hardyL2, Submodule.topologicalClosure_coe] at hf
    refine closure_minimal (fun g hg => ?_)
      (isClosed_hardyOuterL2.preimage (spherePositionL2 n).continuous) hf
    have h : spherePositionL2 n g ∈ (⨆ k, sphericalMonogenicL2 n k).map
        ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) := ⟨g, hg, rfl⟩
    rw [Submodule.map_iSup] at h
    simp only [map_spherePositionL2_sphericalMonogenicL2] at h
    exact Submodule.le_topologicalClosure _ h
  · have hclosed : IsClosed (SetLike.coe ((hardyL2 n).map
        ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n))) := by
      rw [Submodule.map_coe]
      exact (spherePositionL2 n).toHomeomorph.isClosedMap _ isClosed_hardyL2
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun k => ?_) hclosed
    rw [← map_spherePositionL2_sphericalMonogenicL2 k]
    exact Submodule.map_mono (sphericalMonogenicL2_le_hardyL2 k)

/-- **`Π₋ Ω = Ω Π₊`** [DSS92, II.1.8.4, p. 200]. -/
theorem hardyOuterProjection_spherePositionL2 (f : CliffordSphereL2 n) :
    hardyOuterProjection n (spherePositionL2 n f) = spherePositionL2 n (hardyProjection n f) := by
  have e : spherePositionL2 n f - spherePositionL2 n (hardyProjection n f) =
      spherePositionL2 n (hardyOuterProjection n f) := by
    rw [← map_sub, ← eq_sub_of_add_eq' (hardyProjection_add_hardyOuterProjection f)]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [orthogonal_hardyL2, ← map_spherePositionL2_hardyL2]
    exact ⟨_, Submodule.starProjection_apply_mem _ _, rfl⟩
  · rw [orthogonal_hardyL2, ← map_spherePositionL2_hardyL2] at hw
    obtain ⟨g, hg, rfl⟩ := hw
    rw [e]
    change inner ℝ (spherePositionL2 n (hardyOuterProjection n f)) (spherePositionL2 n g) = 0
    rw [LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_left_of_mem_orthogonal hg (Submodule.starProjection_apply_mem _ _)

/-- **`Π₊ Ω = Ω Π₋`**. -/
theorem hardyProjection_spherePositionL2 (f : CliffordSphereL2 n) :
    hardyProjection n (spherePositionL2 n f) = spherePositionL2 n (hardyOuterProjection n f) := by
  rw [eq_sub_of_add_eq (hardyProjection_add_hardyOuterProjection (spherePositionL2 n f)),
    hardyOuterProjection_spherePositionL2, ← map_sub,
    ← eq_sub_of_add_eq' (hardyProjection_add_hardyOuterProjection f)]

/-- `P[ζ h] = 0` for `h ∈ H²`: `ζ H² = H²ᗮ`. -/
theorem hardyProjection_spherePositionL2_of_mem {h : CliffordSphereL2 n} (hh : h ∈ hardyL2 n) :
    hardyProjection n (spherePositionL2 n h) = 0 := by
  rw [hardyProjection_spherePositionL2]
  have : hardyOuterProjection n h = 0 := by
    rw [hardyOuterProjection]
    exact (Submodule.starProjection_apply_eq_zero_iff _).2
      (Submodule.le_orthogonal_orthogonal _ hh)
  rw [this, map_zero]

theorem hardyProjection_of_mem {h : CliffordSphereL2 n} (hh : h ∈ hardyL2 n) :
    hardyProjection n h = h :=
  Submodule.starProjection_eq_self_iff.2 hh

/-- **`H Ω = −Ω H`** [DSS92, II.1.8.4, p. 200]: `ω` exchanges the Hardy spaces, so it
anticommutes with the Hilbert–Riesz transform. -/
theorem hilbertRiesz_spherePositionL2 (f : CliffordSphereL2 n) :
    hilbertRiesz n (spherePositionL2 n f) = -spherePositionL2 n (hilbertRiesz n f) := by
  rw [hilbertRiesz, sub_apply, sub_apply,
    hardyOuterProjection_spherePositionL2, hardyProjection_spherePositionL2, map_sub, neg_sub]

end CliffordAnalysis
