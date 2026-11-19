/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicCKConvergence
public import CliffordAnalysis.Polynomial.CliffordL2Module
public import ClassicalAnalysis.PotentialTheory.Subconstant

/-!
# Powers of the modulus of a monogenic function are subconstant

[BPdom, Remark 3.2, p. 9]: for `g` left monogenic in an open `ω ⊆ ℝ^{n+1}` for the CK operator
`D = ∂₀ + ∑ eⱼ∂ⱼ`, `n ≥ 1`, the function `|g|₀^p`, `p ≥ 1`, is subconstant in `ω`
(`isSubconstantOn_norm_rpow_of_ckPointDirac`).

## The argument

* The coordinates of `g` are harmonic: `Φ g` is `D`-null for the Dirac operator of `ℝ^{n+1}`
  (`harmonicOnNhd_ckCoords_of_ckPointDirac`).
* `|g|₀² = 2ⁿ ∑_A g_A²` (`sq_norm_ofCl`), so on a compact `K ⊆ ω` the maximum principle on the
  interior of `K`, whose frontier lies in `∂K`, bounds `|g|₀` on `K` by its maximum on the compact
  `∂K`, which is `< M` when `|g|₀^p < M` there.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace ClassicalAnalysis
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **`|a|₀² = 2ⁿ ∑_A a_A²`** [BDS82, 1.11]. -/
theorem sq_norm_ofCl (a : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl a‖ ^ 2 = 2 ^ n * ∑ s, (𝔈 n a s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cliffordSelf, cliffordInnerZero_self]
  rfl

/-- **The coordinates of a monogenic function are harmonic**, for the CK operator on `ℝ^{n+1}`,
`n ≥ 1`: `g` `C¹` with `D g = 0` on `w` open has harmonic coordinates there. -/
theorem harmonicOnNhd_ckCoords_of_ckPointDirac (hn : 1 ≤ n) {w : Set (EuclideanPoint (n + 1))}
    (hw : IsOpen w) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiffOn ℝ 1 (fun x => 𝔈 n (g x)) w) (hD : EqOn (ckPointDirac g) 0 w) :
    HarmonicOnNhd (fun z => 𝔈 n (g (𝔢 z))) (𝔢 ⁻¹' w) := by
  have hsm : ContDiffOn ℝ ∞ (fun x => 𝔈 n (g x)) w :=
    contDiffOn_of_ckPointDirac_eqOn hn hw hg (g := fun _ => 0) (by simp [contDiffOn_const]) hD
  have hF := (cliffordSmoothOn_ckVectorForm hsm).cliffordContDiffOn 2
  have hDF : EqOn (smoothDirac (ckVectorForm g)) 0 w := fun y hy => by
    have hd : DifferentiableAt ℝ (fun x => 𝔈 n (g x)) y :=
      ((hsm.contDiffAt (hw.mem_nhds hy)).differentiableAt (by simp))
    change smoothDirac (fun x => ckToVector n (g x)) y = 0
    rw [smoothDirac_ckToVector hd, hD hy, Pi.zero_apply, map_zero]
  have hh := (hF.harmonicOnNhd hw hDF).comp_CLM (ckToVectorCoordInv n)
  convert hh using 1
  funext z
  simp [cliffordCoordinatesL2, cliffordCoordinates_apply, ckVectorForm, ckToVectorCoordInv_apply]

/-- **`|g|₀^p` is subconstant for `g` monogenic** [BPdom, Remark 3.2, p. 9], `n ≥ 1`, `p ≥ 1`
(any `p > 0` would do). -/
theorem isSubconstantOn_norm_rpow_of_ckPointDirac (hn : 1 ≤ n) {w : Set (EuclideanPoint (n + 1))}
    (hw : IsOpen w) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiffOn ℝ 1 (fun x => 𝔈 n (g x)) w) (hD : EqOn (ckPointDirac g) 0 w) {p : ℝ}
    (hp : 1 ≤ p) :
    IsSubconstantOn (fun x => ((‖CliffordSelf.ofCl (g x)‖ ^ p : ℝ) : EReal)) w := by
  have hcg : ContinuousOn (fun x => 𝔈 n (g x)) w := hg.continuousOn
  set S : EuclideanPoint (n + 1) → ℝ := fun x => ∑ s, (𝔈 n (g x) s) ^ 2
  have hS : ContinuousOn S w := continuousOn_finsetSum _ fun s _ =>
    ((continuous_apply s).comp_continuousOn hcg).pow 2
  have hnorm : ∀ x, ‖CliffordSelf.ofCl (g x)‖ = Real.sqrt (2 ^ n * S x) := fun x => by
    rw [← sq_norm_ofCl, Real.sqrt_sq (norm_nonneg _)]
  have hN : ContinuousOn (fun x => ‖CliffordSelf.ofCl (g x)‖) w := by
    simp_rw [hnorm]
    exact (continuousOn_const.mul hS).sqrt
  refine ⟨(continuous_coe_real_ereal.comp_continuousOn
    (hN.rpow_const fun _ _ => Or.inr (by linarith))).upperSemicontinuousOn, ?_⟩
  intro K hKw hKc M hM x hxK
  by_cases hxf : x ∈ frontier K
  · exact hM x hxf
  have hxi : x ∈ interior K := by
    rw [frontier, hKc.isClosed.closure_eq] at hxf
    by_contra h
    exact hxf ⟨hxK, h⟩
  -- the maximum of `S` on the compact `∂K`
  have hfrK : frontier K ⊆ K := hKc.isClosed.frontier_subset
  have hfrne : (frontier K).Nonempty := nonempty_frontier_iff.2
    ⟨⟨x, hxK⟩, fun h => noncompact_univ (EuclideanPoint (n + 1)) (h ▸ hKc)⟩
  obtain ⟨y₀, hy₀, hmax⟩ := (hKc.of_isClosed_subset isClosed_frontier hfrK).exists_isMaxOn hfrne
    (hS.mono (hfrK.trans hKw))
  -- the maximum principle on the interior of `K`
  set e := 𝔢
  have hb : Bornology.IsBounded (e ⁻¹' interior K) := by
    rw [← e.image_symm_eq_preimage]
    exact (ContinuousLinearMap.lipschitzWith (e.symm : EuclideanPoint (n + 1) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))).isBounded_image
      (hKc.isBounded.subset interior_subset)
  have hcl : closure (e ⁻¹' interior K) = e ⁻¹' closure (interior K) :=
    (e.preimage_closure _).symm
  have hfr : frontier (e ⁻¹' interior K) = e ⁻¹' frontier (interior K) :=
    (e.toHomeomorph.preimage_frontier _).symm
  have hclK : closure (interior K) ⊆ K := closure_minimal interior_subset hKc.isClosed
  have hmp := sum_sq_le_of_forall_frontier_sum_sq_le (n := n + 1) (by omega)
    (u := fun z => 𝔈 n (g (e z))) (Ω := e ⁻¹' interior K)
    (isOpen_interior.preimage e.continuous) hb
    (by
      rw [hcl]
      exact hcg.comp e.continuous.continuousOn fun z hz => hKw (hclK hz))
    ((harmonicOnNhd_ckCoords_of_ckPointDirac hn hw hg hD).mono
      (preimage_mono (interior_subset.trans hKw)))
    (M := Real.sqrt (S y₀))
    (fun z hz => by
      rw [hfr] at hz
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hmax (frontier_interior_subset hz))
    (x₀ := e.symm x) (by rw [hcl, mem_preimage, e.apply_symm_apply]; exact subset_closure hxi)
  simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hmp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hmp
  have hle : ‖CliffordSelf.ofCl (g x)‖ ≤ ‖CliffordSelf.ofCl (g y₀)‖ := by
    rw [hnorm, hnorm]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmp (by positivity))
  exact lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (Real.rpow_le_rpow (norm_nonneg _) hle
    (by linarith))) (hM y₀ hy₀)

end CliffordAnalysis
