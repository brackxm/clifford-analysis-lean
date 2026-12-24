/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfacePlemelj
public import ClassicalAnalysis.SmoothDomain.UnitBallDomain

/-!
# The Plemelj–Sokhotzki formulae for Hölder densities on the unit sphere

The formulae of `CliffordAnalysis/Hardy/HypersurfacePlemelj.lean` for `ν`-Hölder densities,
`0 < ν ≤ 1`, read on the unit sphere `S = ∂B` of `ℝ^{n+1}` (`unitBallDomain`), for densities
given on `S` itself (the setting of the Hölder algebra `C^{0,ν}(S)`,
`CliffordAnalysis/Hermitian/SphereHolderAlgebra.lean`):

* `sphereExtend f` — a function on `S` extended by `0` to `ℝ^{n+1}`; a `ν`-Hölder function on
  `S` (`HolderWith`) extends to a `ν`-Hölder function on `S = ∂B` (`holderOnWith_sphereExtend`;
  `boundary_unitBallDomain`: `∂B = S`);
* for `f : S → ℝ_{0,n+1}` `ν`-Hölder in coordinates, the Cauchy integral `C[f]` tends to
  `½f(ξ) + ½H[f](ξ)` from inside and to `−½f(ξ) + ½H[f](ξ)` from outside the ball
  (`tendsto_hypersurfaceCauchy_unitBall_inner`, `…_outer`), its extensions `C^±[f]` are
  continuous on the closed ball and on the closed exterior (`continuousOn_…InnerExt_unitBall`,
  `continuousOn_…OuterExt_unitBall`), `H[f]` is continuous on `S`, and
  `‖C[f](x)‖ ≤ C(sup_S ‖f‖ + |f|_ν)` off `S` (`exists_norm_coord_hypersurfaceCauchy_unitBall_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped NNReal

namespace CliffordAnalysis

open ClassicalAnalysis

open Classical in
/-- A function on the unit sphere extended by `0` to `ℝᵐ`. -/
def sphereExtend {m : ℕ} {E : Type*} [Zero E] (f : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → E)
    (ζ : EuclideanSpace ℝ (Fin m)) : E :=
  if h : ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin m)) 1 then f ⟨ζ, h⟩ else 0

/-- `sphereExtend f = f` on the sphere. -/
@[simp] theorem sphereExtend_coe {m : ℕ} {E : Type*} [Zero E]
    (f : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → E)
    (U : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    sphereExtend f U = f U :=
  dite_eq_left U.2

/-- `sphereExtend f ζ = f ζ` for `ζ` on the sphere. -/
theorem sphereExtend_of_mem {m : ℕ} {E : Type*} [Zero E]
    (f : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → E) {ζ : EuclideanSpace ℝ (Fin m)}
    (hζ : ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : sphereExtend f ζ = f ⟨ζ, hζ⟩ :=
  dite_eq_left hζ

/-- **The boundary of the unit ball is the unit sphere.** -/
theorem boundary_unitBallDomain (m : ℕ) :
    (unitBallDomain m).boundary = sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  ext ζ
  change ‖ζ‖ ^ 2 - 1 = 0 ↔ _
  rw [mem_sphere_zero_iff_norm, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero]

/-- **A `ν`-Hölder function on the sphere extends to a `ν`-Hölder function on `∂B`**, also after
composing with any map `g` (e.g. coordinates). -/
theorem holderOnWith_sphereExtend {m : ℕ} {E F : Type*} [Zero E] [PseudoEMetricSpace F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → E} {g : E → F} {C ν : ℝ≥0}
    (hf : HolderWith C ν fun U => g (f U)) :
    HolderOnWith C ν (fun ζ => g (sphereExtend f ζ)) (unitBallDomain m).boundary := by
  rw [boundary_unitBallDomain]
  intro x hx y hy
  simp only [sphereExtend_of_mem f hx, sphereExtend_of_mem f hy]
  exact hf ⟨x, hx⟩ ⟨y, hy⟩

variable {n : ℕ}
  {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanCliffordAlgebra (n + 1)}
  {L ν : ℝ≥0}

local notation "𝔹" => unitBallDomain (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- **The Plemelj–Sokhotzki formula from inside the unit ball** for a `ν`-Hölder density on the
sphere, `0 < ν ≤ 1`: `C[f](x) → ½f(ξ) + ½H[f](ξ)` as `x → ξ ∈ S` in `B` (in coordinates). -/
theorem tendsto_hypersurfaceCauchy_unitBall_inner (hn : 2 ≤ n + 1) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hf : HolderWith L ν fun U => 𝔈 (f U)) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy 𝔹 (sphereExtend f)))
      (𝓝[domainInner 𝔹] (euclideanSpaceEquiv (n + 1) ξ))
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • f ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert 𝔹 (sphereExtend f) ξ))) := by
  have h := tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith 𝔹 hn hν hν1
    (holderOnWith_sphereExtend hf) (ξ := ξ) (by rw [boundary_unitBallDomain]; exact ξ.2)
  rwa [sphereExtend_coe] at h

/-- **The Plemelj–Sokhotzki formula from outside the unit ball** for a `ν`-Hölder density on the
sphere, `0 < ν ≤ 1`: `C[f](x) → −½f(ξ) + ½H[f](ξ)` as `x → ξ ∈ S` with `|x| > 1`. -/
private theorem tendsto_hypersurfaceCauchy_unitBall_outer (hn : 2 ≤ n + 1) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hf : HolderWith L ν fun U => 𝔈 (f U)) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy 𝔹 (sphereExtend f)))
      (𝓝[domainOuter 𝔹] (euclideanSpaceEquiv (n + 1) ξ))
      (𝓝 (𝔈 (-((2 : ℝ)⁻¹ • f ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert 𝔹 (sphereExtend f) ξ))) := by
  have h := tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith 𝔹 hn hν hν1
    (holderOnWith_sphereExtend hf) (ξ := ξ) (by rw [boundary_unitBallDomain]; exact ξ.2)
  rwa [sphereExtend_coe] at h

/-- The Hilbert transform of a `ν`-Hölder density on the sphere is continuous on `S`. -/
private theorem continuous_coord_hypersurfaceHilbert_unitBall (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hf : HolderWith L ν fun U => 𝔈 (f U)) :
    Continuous fun U : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      𝔈 (hypersurfaceHilbert 𝔹 (sphereExtend f) U) := by
  have h := continuousOn_coord_hypersurfaceHilbert_of_holderOnWith 𝔹 hn hν hν1
    (holderOnWith_sphereExtend hf)
  rw [boundary_unitBallDomain] at h
  exact h.comp_continuous continuous_subtype_val fun U => U.2

/-- `C⁺[f]` is continuous on the closed unit ball, for a `ν`-Hölder density on the sphere. -/
private theorem continuousOn_hypersurfaceCauchyInnerExt_unitBall (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hf : HolderWith L ν fun U => 𝔈 (f U)) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchyInnerExt 𝔹 (sphereExtend f)))
      (closure (domainInner 𝔹)) :=
  continuousOn_hypersurfaceCauchyInnerExt_of_holderOnWith 𝔹 hn hν hν1
    (holderOnWith_sphereExtend hf)

/-- `C⁻[f]` is continuous on the closed exterior of the unit ball, for a `ν`-Hölder density on
the sphere. -/
private theorem continuousOn_hypersurfaceCauchyOuterExt_unitBall (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hf : HolderWith L ν fun U => 𝔈 (f U)) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchyOuterExt 𝔹 (sphereExtend f)))
      (closure (domainOuter 𝔹)) :=
  continuousOn_hypersurfaceCauchyOuterExt_of_holderOnWith 𝔹 hn hν hν1
    (holderOnWith_sphereExtend hf)

/-- **The Cauchy integral of a Hölder density on the sphere is bounded by its Hölder norm**:
there is `C` with `‖C[f](x)‖ ≤ C(M + L)` off `S` for every `f` with `‖f‖ ≤ M` on `S` and
`ν`-Hölder constant `L` (in coordinates). -/
theorem exists_norm_coord_hypersurfaceCauchy_unitBall_le (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) : ∃ C, 0 ≤ C ∧
    ∀ (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanCliffordAlgebra (n + 1))
      (L : ℝ≥0) (M : ℝ), HolderWith L ν (fun U => 𝔈 (f U)) → (∀ U, ‖𝔈 (f U)‖ ≤ M) →
      ∀ y, y ∉ domainBoundary 𝔹 →
        ‖cliffordCoordinates (hypersurfaceCauchy 𝔹 (sphereExtend f)) y‖ ≤ C * (M + L) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_hypersurfaceCauchy_le_of_holderOnWith 𝔹 hn hν hν1
  refine ⟨C, hC0, fun f L M hf hM => hC _ L M (holderOnWith_sphereExtend hf) fun ζ hζ => ?_⟩
  rw [boundary_unitBallDomain] at hζ
  rw [sphereExtend_of_mem f hζ]
  exact hM ⟨ζ, hζ⟩

end CliffordAnalysis
