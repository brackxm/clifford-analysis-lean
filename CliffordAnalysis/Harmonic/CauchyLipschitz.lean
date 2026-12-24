/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyCubeChain
public import ClassicalAnalysis.Forms.LipschitzDomain

/-!
# The Cauchy formulas on a Lipschitz domain

Plan item 7, stage 2: on a
`LipschitzDomain` (`ClassicalAnalysis/Forms/LipschitzDomain.lean`), the Clifford flux
`∫_{∂Ω} g dσ f` is the boundary flux of the field `(g eⱼ f)ⱼ`, chart by chart.

* `LipschitzDomain.fluxMul D g f` — the Clifford flux;
* `LipschitzDomain.fluxMul_eq_integral`, `fluxMul_eq_zero` — **the Clifford–Stokes theorem**
  `∫_{∂Ω} g dσ f = ∫_Ω ((gD)f + g(Df))` and **Cauchy's theorem**, from the divergence theorem on
  Lipschitz domains;
* `LipschitzDomain.continuous_fluxMul_regularizedCauchyKernel` — the flux of `E_ε(· − x) dσ f` is
  continuous in `ε` for `x ∈ Ω` (the graph points carrying flux lie in `∂Ω`, at positive distance
  from `x`; dominated convergence chart by chart);
* `LipschitzDomain.fluxMul_cauchyKernel_sub_eq`,
  `cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub`, `fluxMul_fundamentalSolution_sub` —
  **the Cauchy–Pompeiu formula and the Cauchy integral formula** `f(x) = ∫_{∂Ω} E(y − x) dσ_y f(y)`
  at every `x ∈ Ω`, through `cauchyPompeiu_of_stokes`;
* `LipschitzDomain.fluxMul_fundamentalSolution_sub_of_notMem`,
  `fluxMul_fundamentalSolution_sub_eq_zero_of_notMem` — **the exterior formulas** for `x ∉ Ω̄`
  [BDS82, 9.5–9.6].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

open ClassicalAnalysis

namespace ClassicalAnalysis.LipschitzDomain

open CliffordAnalysis

variable {n : ℕ} (D : LipschitzDomain n)

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "ιv" i => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)

/-- **The Clifford flux `∫_{∂Ω} g dσ f`** through the boundary of a Lipschitz domain: the boundary
flux of `(g eⱼ f)ⱼ`, in coordinates. -/
def fluxMul (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  D.flux (fluxMulField g f)

/-- The Clifford flux is real-linear in `g`. -/
theorem fluxMul_smul_left (r : ℝ) (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    D.fluxMul (fun y => r • g y) f = r • D.fluxMul g f := by
  have h : ∀ j y, fluxMulField (fun y => r • g y) f j y = r • fluxMulField g f j y := fun j y => by
    simp only [fluxMulField, cliffordCoordinates_apply, smul_mul_assoc, map_smul]
  simp only [fluxMul, flux, LipschitzChart.flux, Finset.smul_sum, ← integral_smul]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x' => ?_)
  simp only [graphFlux, motionField, h, smul_sub, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [smul_comm (D.ψ _ _) r, smul_comm _ r, smul_comm _ r]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_comm (D.ψ _ _) r, smul_comm _ r]

/-- **The Clifford–Stokes theorem on a Lipschitz domain**:
`∫_{∂Ω} g dσ f = ∫_Ω ((g D) f + g (D f))` for `g`, `f` of class `C¹` on an open `U ⊇ Ω̄`. -/
theorem fluxMul_eq_integral {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    D.fluxMul g f = ∫ x in D.Ω,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  rw [fluxMul, ← D.setIntegral_familyDiv hU hK (contDiffOn_fluxMulField hg hf)]
  refine setIntegral_congr_fun D.isOpen_Ω.measurableSet fun x hx => familyDiv_fluxMulField ?_ ?_
  · exact ((show ContDiffOn ℝ 1 (cliffordCoordinates g) U from hg).contDiffAt
      (hU.mem_nhds (hK (subset_closure hx)))).differentiableAt one_ne_zero
  · exact ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).contDiffAt
      (hU.mem_nhds (hK (subset_closure hx)))).differentiableAt one_ne_zero

/-- **Cauchy's theorem on a Lipschitz domain**: `∫_{∂Ω} g dσ f = 0` for `g` right and `f` left
monogenic of class `C¹` near `Ω̄`. -/
theorem fluxMul_eq_zero {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U)
    (hDg : EqOn (smoothRightDirac g) 0 U) (hDf : EqOn (smoothDirac f) 0 U) :
    D.fluxMul g f = 0 := by
  rw [D.fluxMul_eq_integral hU hK hg hf]
  refine (setIntegral_congr_fun D.isOpen_Ω.measurableSet (g := fun _ => 0) fun y hy => ?_).trans
    (integral_zero _ _)
  have hy' := hK (subset_closure hy)
  simp [cliffordCoordinates_apply, hDg hy', hDf hy']

/-- The flux of `E_ε(· − x) dσ f` is continuous in `ε` for `x ∈ Ω` and `f` continuous on `Ω̄`. -/
private theorem continuous_fluxMul_regularizedCauchyKernel
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) (closure D.Ω)) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ D.Ω) :
    Continuous fun ε => D.fluxMul (fun y => regularizedCauchyKernel (n + 1) ε (y - x)) f := by
  simp only [fluxMul, flux]
  refine continuous_finsetSum _ fun i _ => ?_
  set K := tsupport (D.ψ (some i)) ∩ frontier D.Ω
  have hKc : IsCompact K := (D.hasCompactSupport_ψ _).inter_right isClosed_frontier
  have hxK : x ∉ K := fun h => by
    have h2 := h.2
    rw [frontier, D.isOpen_Ω.interior_eq] at h2
    exact h2.2 hx
  refine (D.chart i).continuous_flux hKc (fun ε j x' hx' => ?_) fun j => ?_
  · by_contra hne
    have h0 : D.ψ (some i) (rigidMotion (D.chart i).Q (D.chart i).x₀
        (graphPoint (D.chart i).k (D.chart i).φ x')) ≠ 0 := fun h => hne (by simp [h])
    exact hx' (D.mem_frontier_of_ψ_ne_zero i x' h0)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous fun q : ↥((univ : Set ℝ) ×ˢ K) => (q : ℝ × EuclideanPoint (n + 1)) :=
      continuous_subtype_val
    have hE := continuous_regularizedCauchyKernel_comp (n := n)
      (h := fun q : ↥((univ : Set ℝ) ×ˢ K) => q.1.2 - x) (hv.snd.sub continuous_const)
      (fun q h0 => hxK (by rw [← sub_eq_zero.1 h0]; exact q.2.2))
      (e := fun q : ↥((univ : Set ℝ) ×ˢ K) => q.1.1) hv.fst
    have hF : Continuous fun q : ↥((univ : Set ℝ) ×ˢ K) => cliffordCoordinates f q.1.2 :=
      hf.comp_continuous hv.snd fun q => frontier_subset_closure q.2.2.2
    have hψ : Continuous fun q : ↥((univ : Set ℝ) ×ˢ K) => D.ψ (some i) q.1.2 :=
      (D.contDiff_ψ _).continuous.comp hv.snd
    refine (hψ.smul (((𝕄).continuous.comp (((𝕄).continuous.comp hE).clm_apply
      (continuous_const (y := 𝔈 (ιv j))))).clm_apply hF)).congr fun q => ?_
    simp [fluxMulField, cliffordCoordinates_apply, cliffordMulCoord_apply]

/-- **The Cauchy–Pompeiu formula on a Lipschitz domain**, unnormalized:
`∫_{∂Ω} K(y − x) dσ_y f(y) = −σ(S^n) f(x) + ∫_Ω K(y − x) D f(y) dy` for `x ∈ Ω`. -/
theorem fluxMul_cauchyKernel_sub_eq {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : x ∈ D.Ω) :
    D.fluxMul (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in D.Ω,
          cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y :=
  cauchyPompeiu_of_stokes D.isOpen_Ω D.isCompact_closure subset_closure hU hK hx hf
    (fun g => D.fluxMul g f) (fun _g hg => D.fluxMul_eq_integral hU hK hg hf)
    (D.continuous_fluxMul_regularizedCauchyKernel
      ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn.mono hK) hx)

/-- **The Cauchy–Pompeiu formula on a Lipschitz domain** [BDS82, 9.5, p. 53]:
`f(x) = ∫_{∂Ω} E(y − x) dσ_y f(y) − ∫_Ω E(y − x) D f(y) dy` for `x ∈ Ω`. -/
theorem cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : x ∈ D.Ω) :
    cliffordCoordinates f x =
      D.fluxMul (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in D.Ω,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [D.fluxMul_smul_left, D.fluxMul_cauchyKernel_sub_eq hU hK hf hx, smul_add,
    smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul,
    add_sub_cancel_right]

/-- **The Cauchy integral formula on a Lipschitz domain** [BDS82, 9.6, p. 54]:
`f(x) = ∫_{∂Ω} E(y − x) dσ_y f(y)` for `f` monogenic near `Ω̄` and every `x ∈ Ω`. -/
theorem fluxMul_fundamentalSolution_sub
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ D.Ω) :
    D.fluxMul (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  rw [D.cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub hU hK hf hx,
    setIntegral_congr_fun D.isOpen_Ω.measurableSet (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply, hD (hK (subset_closure hy))]]
  simp

/-! ## Outside the domain -/

/-- Outside the domain, unnormalized: `∫_{∂Ω} K(y − x) dσ_y f(y) = ∫_Ω K(y − x) D f(y) dy` for
`x ∉ Ω̄`. -/
theorem fluxMul_cauchyKernel_sub_of_notMem
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : x ∉ closure D.Ω) :
    D.fluxMul (fun y => cauchyKernel (n + 1) (y - x)) f =
      ∫ y in D.Ω,
        cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hsubV : closure D.Ω ⊆ U ∩ {x}ᶜ := fun y hy => ⟨hK hy, fun h => hx (h ▸ hy)⟩
  rw [D.fluxMul_eq_integral (hU.inter isOpen_compl_singleton) hsubV
    ((show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).mono inter_subset_right)
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).mono inter_subset_left)]
  refine setIntegral_congr_fun D.isOpen_Ω.measurableSet fun y hy => ?_
  simp [cliffordCoordinates_apply, smoothRightDirac_cauchyKernel_sub x (hsubV (subset_closure hy)).2]

/-- **The Cauchy–Pompeiu formula outside a Lipschitz domain** [BDS82, 9.5, p. 53]:
`∫_{∂Ω} E(y − x) dσ_y f(y) − ∫_Ω E(y − x) D f(y) dy = 0` for `x ∉ Ω̄`. -/
theorem fluxMul_fundamentalSolution_sub_of_notMem
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : x ∉ closure D.Ω) :
    D.fluxMul (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in D.Ω,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y =
      0 := by
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [D.fluxMul_smul_left, D.fluxMul_cauchyKernel_sub_of_notMem hU hK hf hx, sub_self]

/-- **The exterior Cauchy formula on a Lipschitz domain**: `∫_{∂Ω} E(y − x) dσ_y f(y) = 0` for `f`
monogenic near `Ω̄` and `x ∉ Ω̄`. -/
theorem fluxMul_fundamentalSolution_sub_eq_zero_of_notMem
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) {x : EuclideanPoint (n + 1)}
    (hx : x ∉ closure D.Ω) :
    D.fluxMul (fun y => fundamentalSolution (n + 1) (y - x)) f = 0 := by
  have h := D.fluxMul_fundamentalSolution_sub_of_notMem hU hK hf hx
  rwa [setIntegral_congr_fun D.isOpen_Ω.measurableSet (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply, hD (hK (subset_closure hy))], integral_zero,
    sub_zero] at h

end ClassicalAnalysis.LipschitzDomain
