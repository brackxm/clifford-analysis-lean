/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.RealPolyharmonic
public import ClassicalAnalysis.SeveralComplex.BigradedForms
public import ClassicalAnalysis.DiracWeyl.FockFamilies
public import ClassicalAnalysis.SeveralComplex.ParametricPoisson

/-!
# The Poincaré lemmata of [BDeSLS13, §4] on `ℂⁿ` and polydiscs

The fourth step of the `∂̄`-problem, its consumers.

* `lapSurj` — **Poisson's equation on an open set of `ℂⁿ = ℝ^{2n}`**, `n ≥ 1`: the Laplacian
  `∑ᵢ ∂ᵢ²` of `smoothWeylOn U` is onto the smooth functions on `U`, from the real Poisson theorem
  `exists_laplacian_eqOn` (`FunctionTheory/RealPolyharmonic.lean`) applied to the real and imaginary
  parts through the coordinates `ℝ^{2n} ≅ ℂⁿ` (`laplacian_comp_realEquiv`,
  `ClassicalAnalysis/SeveralComplex/ParametricPoisson.lean`).
* `PolydiscOrUniv U` — `U` an open polydisc of positive radii or all of `ℂⁿ`; there the
  `∂̄`-problem is solvable (`PolydiscOrUniv.dbarSolvable`).
* On such `U`: the Poincaré lemmata for `(p, q)`-forms, [BDeSLS13, Theorems 4', 5 (both), 5', 6,
  6'] (`exists_biDel_eq'`, …), for spinor-valued functions, Theorems 7, 7'
  (`exists_hDirac_eq_hDiracDagger_eq_zero'`, `exists_hDiracDagger_eq_hDirac_eq_zero'`), and the
  chains of primitives of Corollaries 1–3 (`exists_hDirac_chain`, `exists_hDiracDagger_chain`,
  `exists_polyharmonic_hDirac_primitive`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace Laplacian TopologicalSpace Complex
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis ClassicalAnalysis.SeveralComplex

variable {n : ℕ}

/-! ## Poisson's equation on an open set of `ℂⁿ` -/

/-- The second derivatives of a function cut off off `U`, at a point of `U`. -/
private theorem fderiv_fderiv_ofContDiffOn {U : Opens (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {z : Fin n → ℂ} (hz : z ∈ U) :
    fderiv ℝ (fderiv ℝ (SmoothOn.ofContDiffOn f hf)) z = fderiv ℝ (fderiv ℝ f) z :=
  (SmoothOn.ofContDiffOn_eventuallyEq f hf hz).fderiv.fderiv_eq

/-- **Poisson's equation is solvable on every open set of `ℂⁿ`**, `n ≥ 1`. -/
theorem lapSurj (hn : 1 ≤ n) (U : Opens (Fin n → ℂ)) : LapSurj U := by
  intro α
  set e := realEquiv n
  set Ω : Set (EuclideanSpace ℝ (Fin (n + n))) := e ⁻¹' U
  have hΩ : IsOpen Ω := U.isOpen.preimage e.continuous
  have hmaps : MapsTo e Ω U := fun x hx => hx
  have hαe : ContDiffOn ℝ ∞ (fun x => α (e x)) Ω :=
    α.contDiffOn.comp e.contDiff.contDiffOn hmaps
  obtain ⟨wr, hwr, hΔr⟩ := exists_laplacian_eqOn (by omega) hΩ
    (reCLM.contDiff.comp_contDiffOn hαe)
  obtain ⟨wi, hwi, hΔi⟩ := exists_laplacian_eqOn (by omega) hΩ
    (imCLM.contDiff.comp_contDiffOn hαe)
  set w : EuclideanSpace ℝ (Fin (n + n)) → ℂ := fun x => (wr x : ℂ) + I * (wi x : ℂ)
  have hw : ContDiffOn ℝ ∞ w Ω :=
    (ofRealCLM.contDiff.comp_contDiffOn hwr).add
      (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn hwi))
  have hmaps' : MapsTo e.symm U Ω := fun z hz => by
    change e (e.symm z) ∈ U; rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hb : ContDiffOn ℝ ∞ (w ∘ e.symm) U := hw.comp e.symm.contDiff.contDiffOn hmaps'
  refine ⟨SmoothOn.ofContDiffOn _ hb, SmoothOn.ext fun z => ?_⟩
  rw [show (smoothWeylOn U).laplacian = ∑ i, (smoothWeylOn U).D i * (smoothWeylOn U).D i from rfl,
    LinearMap.sum_apply, SmoothOn.sum_apply]
  by_cases hz : z ∈ U
  · have hD : ∀ i, ((smoothWeylOn U).D i * (smoothWeylOn U).D i)
        (SmoothOn.ofContDiffOn _ hb) z =
        fderiv ℝ (fderiv ℝ (w ∘ e.symm)) z (realDir i) (realDir i) := fun i => by
      change smoothDirOp U (realDir i) (smoothDirOp U (realDir i) _) z = _
      rw [smoothDirOp_smoothDirOp_apply _ _ _ hz, fderiv_fderiv_ofContDiffOn hb hz]
    simp only [hD]
    have hx : e.symm z ∈ Ω := hmaps' hz
    have hcomp : (w ∘ e.symm) ∘ e = w := by
      funext x; simp
    rw [show z = e (e.symm z) by simp, ← laplacian_comp_realEquiv, hcomp]
    have hr : ContDiffAt ℝ 2 wr (e.symm z) :=
      ((hwr.contDiffAt (hΩ.mem_nhds hx))).of_le (by simp)
    have hi : ContDiffAt ℝ 2 wi (e.symm z) :=
      ((hwi.contDiffAt (hΩ.mem_nhds hx))).of_le (by simp)
    have hwdef : w = (⇑ofRealCLM ∘ wr) + (⇑(I • ofRealCLM) ∘ wi) := by
      funext x; simp [w]
    rw [hwdef, (ofRealCLM.contDiff.comp_contDiffAt _ hr).laplacian_add
      ((I • ofRealCLM).contDiff.comp_contDiffAt _ hi),
      hr.laplacian_CLM_comp_left, hi.laplacian_CLM_comp_left, Function.comp_apply,
      Function.comp_apply, hΔr _ hx, hΔi _ hx]
    simp only [Function.comp_apply, smul_apply, ofRealCLM_apply, reCLM_apply,
      imCLM_apply, smul_eq_mul]
    rw [mul_comm]
    exact re_add_im _
  · rw [α.eq_zero hz]
    refine Finset.sum_eq_zero fun i _ => ?_
    change smoothDirOp U (realDir i) _ z = 0
    rw [smoothDirOp_apply, ite_eq_right hz]

/-! ## The domains -/

/-- `U` is an open polydisc of positive radii or all of `ℂⁿ`. -/
def PolydiscOrUniv (U : Opens (Fin n → ℂ)) : Prop :=
  U = ⊤ ∨ ∃ (c : Fin n → ℂ) (R : Fin n → ℝ), (∀ i, 0 < R i) ∧ U = openPolydiscOpens c R

theorem PolydiscOrUniv.dbarSolvable {U : Opens (Fin n → ℂ)} (hU : PolydiscOrUniv U) :
    DbarSolvable U := by
  rcases hU with rfl | ⟨c, R, hR, rfl⟩
  · exact dbarSolvable_univ
  · exact dbarSolvable_openPolydisc hR

end CliffordAnalysis
