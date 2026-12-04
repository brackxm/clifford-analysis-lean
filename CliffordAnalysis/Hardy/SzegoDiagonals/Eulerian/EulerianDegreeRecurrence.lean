/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.SmoothMultiplierDegree
public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.SecondEulerianJet

@[expose] public section

/-!
# Genuine Eulerian L_i on the intersection of finite Hardy domains

The preceding smooth multiplication estimates imply that the actual
T_i = P0 M_i preserves rapidly decreasing Hardy spectral vectors.
The degree operator preserves that intersection with a loss of one
finite weight. Thus L_i = N T_i + T_i N + n T_i is well-defined there.

The actual second corrected jet is identified with -L_i x_j-L_j x_i
by all the released spherical projections, not merely by a formal
recurrence. Its membership in every finite degree domain then follows.

-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianDegreeRecurrence

open ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingMonogenicReproduction ExistingSecondEulerianJet
open ExistingSmoothMultiplierDegree

/-- The unshifted degree costs one power of the actual spectral
weight, including on the exterior pieces. -/
theorem shiftedDegree_zero_mem_degreeDomain {m : ℕ}
    (f : CliffordSphereL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1))
    (s : ℕ)
    (hs : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m (s+1))) :
    shiftedDegree 0 f hf ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m s) := by
  apply mem_diagonalDomain_of_weighted_projection_norm_le
    (degreeWeight m s) (degreeWeight m (s+1)) hs
  intro a
  rw [starProjection_shiftedDegree,smul_smul]
  have hb : 0 ≤ 1+|sphericalDiracEigenvalue m a| := by positivity
  simp only [shiftCoeff,add_zero,degreeWeight,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hb _)]
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : |sphericalDiracEigenvalue m a| ≤
      1+|sphericalDiracEigenvalue m a|) (pow_nonneg hb _)) (norm_nonneg _)

theorem rapidHardy_shiftedDegree_zero {m : ℕ} (f : CliffordSphereL2 m)
    (hf : RapidHardy m f) :
    RapidHardy m (shiftedDegree 0 f (hf.2 1)) :=
  ⟨shiftedDegree_mem_hardyL2 0 f (hf.2 1) hf.1,
    fun s => shiftedDegree_zero_mem_degreeDomain f (hf.2 1) s (hf.2 (s+1))⟩

theorem rapidHardy_shiftedDegree {m : ℕ} (c : ℝ) (f : CliffordSphereL2 m)
    (hf : RapidHardy m f) : RapidHardy m (shiftedDegree c f (hf.2 1)) := by
  rw [shiftedDegree_eq_add]
  exact (rapidHardy_shiftedDegree_zero f hf).add (hf.smul c)

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianDegreeRecurrence

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingSmoothMultiplierDegree ExistingEulerianDegreeRecurrence

/-- The true Eulerian first variation operator on its sufficient
common domain. This definition does not extend N to all of L². -/
def eulerianL (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) :
    CliffordSphereL2 (n+1) :=
  let p := projectedCapMultiplier n hm Pprof i f
  shiftedDegree 0 p ((rapidHardy_projectedCapMultiplier n hm Pprof i f hf).2 1) +
    projectedCapMultiplier n hm Pprof i (shiftedDegree 0 f (hf.2 1)) +
    (n : ℝ) • p

theorem rapidHardy_eulerianL (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) :
    RapidHardy (n+1) (eulerianL n hm Pprof i f hf) := by
  let p := projectedCapMultiplier n hm Pprof i f
  have hp : RapidHardy (n+1) p := rapidHardy_projectedCapMultiplier n hm Pprof i f hf
  have hN := rapidHardy_shiftedDegree_zero f hf
  have hNp := rapidHardy_shiftedDegree_zero p hp
  exact (hNp.add (rapidHardy_projectedCapMultiplier n hm Pprof i _ hN)).add (hp.smul (n : ℝ))

/-- Actual degree-d matrix coefficient of L_i. The full area term is
n and the second summand is the actual projected M_i N input. -/
theorem starProjection_eulerianL_inl (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (i : Fin 4) (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) (d : ℕ) :
    (sphericalDiracPiece (n+1) (.inl d)).starProjection (eulerianL n hm Pprof i f hf) =
      ((d : ℝ)+(n : ℝ)) •
        (sphericalDiracPiece (n+1) (.inl d)).starProjection (capMultiplier n hm Pprof i f) +
      (sphericalDiracPiece (n+1) (.inl d)).starProjection
        (capMultiplier n hm Pprof i (shiftedDegree 0 f (hf.2 1))) := by
  unfold eulerianL
  simp only [map_add,map_smul,starProjection_shiftedDegree,shiftCoeff_inl,add_zero,
    projectedCapMultiplier,ExistingMonogenicReproduction.starProjection_inl_hardyProjection]
  module

theorem rapidHardy_firstEulerianJet (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    RapidHardy (n+1) (firstEulerianJet n hm Pprof i) :=
  ⟨firstEulerianJet_mem_hardyL2 n hm Pprof i,firstEulerianJet_mem_degreeDomain n hm Pprof i⟩

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianDegreeRecurrence

open ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingMonogenicReproduction ExistingSecondEulerianJet
open ExistingSmoothMultiplierDegree

/-- The first Eulerian operator of the `i`-th cap: `N(P Mᵢ f) + P Mᵢ (N f) + n P Mᵢ f`, with `N` the
degree operator, `Mᵢ` multiplication by the cap profile and `P` the Hardy projection. -/
def eulerianL (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) :
    CliffordSphereL2 (n+1) :=
  let p := projectedCapMultiplier n hm k i f
  shiftedDegree 0 p ((rapidHardy_projectedCapMultiplier n hm k i f hf).2 1) +
    projectedCapMultiplier n hm k i (shiftedDegree 0 f (hf.2 1)) +
    (n : ℝ) • p

theorem rapidHardy_eulerianL (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) :
    RapidHardy (n+1) (eulerianL n hm k i f hf) :=
  ExistingGeneralRadial.rapidHardy_eulerianL n hm
    (ExistingLocalizedFamilies.profiles (n+1) hm k) i f hf

/-- Actual degree-d matrix coefficient of L_i. The full area term is
n and the second summand is the actual projected M_i N input. -/
theorem starProjection_eulerianL_inl (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i : Fin 4) (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) (d : ℕ) :
    (sphericalDiracPiece (n+1) (.inl d)).starProjection (eulerianL n hm k i f hf) =
      ((d : ℝ)+(n : ℝ)) •
        (sphericalDiracPiece (n+1) (.inl d)).starProjection (capMultiplier n hm k i f) +
      (sphericalDiracPiece (n+1) (.inl d)).starProjection
        (capMultiplier n hm k i (shiftedDegree 0 f (hf.2 1))) :=
  ExistingGeneralRadial.starProjection_eulerianL_inl n hm
    (ExistingLocalizedFamilies.profiles (n+1) hm k) i f hf d

theorem rapidHardy_firstEulerianJet (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    RapidHardy (n+1) (firstEulerianJet n hm k i) :=
  ExistingGeneralRadial.rapidHardy_firstEulerianJet n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i

/-- Genuine L² equality for the corrected second jet, with both
ordered applications of the actual Eulerian operator. -/
theorem secondEulerianJet_eq_neg_eulerianL (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i j : Fin 4) (hij : i ≠ j) :
    secondEulerianJet n hm k i j =
      -eulerianL n hm k i (firstEulerianJet n hm k j) (rapidHardy_firstEulerianJet n hm k j) -
        eulerianL n hm k j (firstEulerianJet n hm k i) (rapidHardy_firstEulerianJet n hm k i) := by
  let xi := firstEulerianJet n hm k i
  let xj := firstEulerianJet n hm k j
  let hi := rapidHardy_firstEulerianJet n hm k i
  let hj := rapidHardy_firstEulerianJet n hm k j
  have hLi := rapidHardy_eulerianL n hm k i xj hj
  have hLj := rapidHardy_eulerianL n hm k j xi hi
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro a
  cases a with
  | inr d =>
      rw [starProjection_inr_eq_zero_of_mem_hardyL2
        (secondEulerianJet_mem_hardyL2 n hm k i j hij),
        map_sub,map_neg,starProjection_inr_eq_zero_of_mem_hardyL2 hLi.1,
        starProjection_inr_eq_zero_of_mem_hardyL2 hLj.1]
      simp
  | inl d =>
      rw [secondEulerianJet_starProjection_inl n hm k i j hij d,map_sub,map_neg,
        starProjection_eulerianL_inl,starProjection_eulerianL_inl]
      simp only [secondEulerianForcing,firstJetDegree,map_add,map_smul]
      module

/-- The actual corrected second Eulerian jet has all finite weights.
This closes the regularity input needed to form its first transport
corrections in the genuine third-order mixed-jet argument. -/
theorem rapidHardy_secondEulerianJet (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i j : Fin 4) (hij : i ≠ j) :
    RapidHardy (n+1) (secondEulerianJet n hm k i j) := by
  rw [secondEulerianJet_eq_neg_eulerianL n hm k i j hij]
  exact (rapidHardy_eulerianL n hm k i _ (rapidHardy_firstEulerianJet n hm k j)).neg.sub
    (rapidHardy_eulerianL n hm k j _ (rapidHardy_firstEulerianJet n hm k i))

theorem secondEulerianJet_mem_degreeDomain (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i j : Fin 4) (hij : i ≠ j) (s : ℕ) :
    secondEulerianJet n hm k i j ∈
      diagonalDomain (sphericalDiracPiece (n+1)) (degreeWeight (n+1) s) :=
  (rapidHardy_secondEulerianJet n hm k i j hij).2 s

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianDegreeRecurrence
