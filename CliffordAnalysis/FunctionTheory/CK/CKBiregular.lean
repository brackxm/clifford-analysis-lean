/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotential
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicCKConvergence

/-!
# Biregular functions

[BP84] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}` and `A = Cl_{0,n}`: a function
`f : ℝ^{n+1} × ℝ^{n+1} → A` is biregular in `Ω` (`IsCKBiregular`) when it is `C¹` and left
monogenic in `x`, `D_x f = 0`, and `C¹` and right monogenic in `y`, `f D_y = 0`, on the slices of
`Ω`.

* **Right monogenic functions, by reversion**: the reversion carries `g D` to `D rev(g)`
  (`ckPointRightDirac_eq_reverse`, `ckPointDirac_reverse_eq`) and fixes `E` and the normal
  paravector, so Cauchy's formula `g(y) = ∫_{|v−c|=R} g dσ_v E(v − y)`
  (`ckCoords_eq_ckBallFlux_right`) and the mean value theorem
  (`ckCoords_eq_volume_inv_smul_integral_right`) hold on the right.
* **Liouville's theorem for `D`** (`eq_const_of_ckPointDirac_eq_zero`), `n ≥ 1`, through `Φ f` and
  the Dirac operator on `ℝ^{n+1}`.
* **Biregular functions** [BP84, §2]: Cauchy's formula on a product of balls, as the iterated
  integral (2.1) (`ckCoords_eq_ckBallFlux_ckBallFlux`, Theorem 2.6), the mean value theorem
  (`ckCoords_eq_volume_inv_smul_integral_integral`, Corollary 2.7), Liouville's theorem
  (`eq_const_of_isCKBiregular_univ`, Proposition 2.11), Weierstrass's theorem
  (`exists_isCKBiregular_tendstoLocallyUniformlyOn`, Theorem 2.12), each slice by slice, and the
  normal convergence of product series (`exists_summable_norm_mul_le`, Lemma 2.1).
* **[BP84, Lemma 3.1]**: for `φ` of class `C^p`, `p ≥ 1`, with compact support, the Newtonian
  potential `F = E ∗ φ` is of class `C^p` (`contDiff_ckNewtonianPotential_zero`, a convolution with
  a locally integrable kernel) and `DF = φ` (`ckPointDirac_ckNewtonianPotential_zero`): `F` is a
  weak solution ([BP82, Property 3]), so `∫ θ (DF − φ) = 0` for every test function `θ` by Stokes
  on a large ball.

The paper's own statements: `Literature/BrackxPincket1985HartogsTheorems.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-! ## Right monogenic functions, by reversion -/

theorem reverse_ckParavectorPoint (v : EuclideanPoint (n + 1)) :
    rev (ckParavectorPoint v) = ckParavectorPoint v := by
  simp [ckParavectorPoint, CliffordAlgebra.reverse_ι]

theorem ckPointRightDirac_eq_reverse (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint (n + 1)) :
    ckPointRightDirac g y = rev (ckPointDirac (fun z => rev (g z)) y) :=
  ckPointRightDirac_iterate_eq_reverse 1 g y

theorem contDiffOn_reverse {k : ℕ∞} {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hg : ContDiffOn ℝ k (fun y => 𝔈 n (g y)) U) :
    ContDiffOn ℝ k (fun y => 𝔈 n (rev (g y))) U := by
  simp only [coords_reverse]
  exact (reverseCoordEquiv n).contDiff.comp_contDiffOn hg

/-- **Cauchy's formula for right monogenic functions** on a ball:
`g(y) = ∫_{|v−c|=R} g(v) dσ_v E(v − y)`, by reversion of the left-handed one. -/
theorem ckCoords_eq_ckBallFlux_right {c y : EuclideanPoint (n + 1)} {R : ℝ}
    (hy : y ∈ euclideanBall c R) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hg : ContDiffOn ℝ 1 (fun v => 𝔈 n (g v)) U) (hD : EqOn (ckPointRightDirac g) 0 U) :
    𝔈 n (g y) = ckBallFlux c R g (fun v => ckFundamentalSolution n (v - y)) := by
  have hD' : EqOn (ckPointDirac^[0 + 1] fun z => rev (g z)) 0 U := fun z hz => by
    have h := hD hz
    rw [ckPointRightDirac_eq_reverse, Pi.zero_apply] at h
    have h' := congrArg rev h
    rwa [CliffordAlgebra.reverse_reverse, map_zero] at h'
  have h := ckCoords_eq_sum_ckBallFlux 0 hy hU hsub (contDiffOn_reverse hg) hD'
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
    Function.iterate_zero, id, ckPolyFundamentalSolution_zero] at h
  have h2 := congrArg (reverseCoordEquiv n) h
  rw [← coords_reverse, CliffordAlgebra.reverse_reverse, ckBallFlux,
    ← (reverseCoordEquiv n).integral_comp_comm] at h2
  rw [h2, ckBallFlux]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [map_smul, ← coords_reverse, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_reverse,
    reverse_ckParavectorPoint, ← ckPolyFundamentalSolution_zero,
    reverse_ckPolyFundamentalSolution, mul_assoc]

/-- **The mean value theorem for right monogenic functions**:
`g(b) = (1/|B(b, t)|) ∫_{B(b, t)} g`, by reversion of the left-handed one. -/
theorem ckCoords_eq_volume_inv_smul_integral_right {b : EuclideanPoint (n + 1)} {t : ℝ}
    (ht : 0 < t) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall b t ⊆ U)
    (hg : ContDiffOn ℝ 1 (fun v => 𝔈 n (g v)) U) (hD : EqOn (ckPointRightDirac g) 0 U) :
    𝔈 n (g b) = (volume.real (euclideanBall b t))⁻¹ • ∫ v in euclideanBall b t, 𝔈 n (g v) := by
  have hD' : EqOn (ckPointDirac^[0 + 1] fun z => rev (g z)) 0 U := fun z hz => by
    have h := hD hz
    rw [ckPointRightDirac_eq_reverse, Pi.zero_apply] at h
    have h' := congrArg rev h
    rwa [CliffordAlgebra.reverse_reverse, map_zero] at h'
  have h := ckCoords_eq_volume_inv_smul_sum 0 ht hU hsub (contDiffOn_reverse hg) hD'
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
    Function.iterate_zero, id] at h
  have h2 := congrArg (reverseCoordEquiv n) h
  rw [← coords_reverse, CliffordAlgebra.reverse_reverse, map_smul,
    ← (reverseCoordEquiv n).integral_comp_comm] at h2
  rw [h2]
  congr 1
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [ckAxisMonomial_zero, one_smul, ← coords_reverse, CliffordAlgebra.reverse_reverse]

/-! ## Liouville's theorem for the CK operator -/

/-- **Liouville's theorem for CK-monogenic functions**, `n ≥ 1`: a bounded `C¹` function on
`ℝ^{n+1}` with `D f = 0` is constant; `Φ f` is a bounded solution of the Dirac equation on
`ℝ^{n+1}` (`eq_const_of_smoothDirac_eq_zero`). -/
theorem eq_const_of_ckPointDirac_eq_zero (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiff ℝ 1 (fun y => 𝔈 n (f y))) (hD : ∀ y, ckPointDirac f y = 0) {M : ℝ}
    (hM : ∀ y, ‖𝔈 n (f y)‖ ≤ M) (x y : EuclideanPoint (n + 1)) : f x = f y := by
  have hsm : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) univ :=
    contDiffOn_of_ckPointDirac_eqOn hn isOpen_univ hf.contDiffOn
      (g := fun _ => 0) (by simp [contDiffOn_const]) fun y _ => hD y
  have hF : CliffordContDiff 2 (fun y => ckToVector n (f y)) :=
    contDiffOn_univ.1 (cliffordContDiffOn_ckLinearMap (ckToVector n) (hsm.of_le (by simp)))
  have hdiff : ∀ y, DifferentiableAt ℝ (fun y => 𝔈 n (f y)) y := fun y =>
    (contDiffOn_univ.1 hsm).differentiable (by simp) y
  have hDF : smoothDirac (fun y => ckToVector n (f y)) = 0 := funext fun y => by
    rw [smoothDirac_ckToVector (hdiff y), hD y, map_zero, Pi.zero_apply]
  have hcoord : ∀ y, cliffordCoordinates (fun y => ckToVector n (f y)) y =
      ckCoordinateMap (ckToVector n) (𝔈 n (f y)) := fun y => by
    rw [cliffordCoordinates_apply, ckCoordinateMap_apply]
  have h := eq_const_of_smoothDirac_eq_zero (by omega) hF hDF
    (M := ‖ckCoordinateMap (ckToVector n)‖ * M) (fun y => by
      rw [hcoord]
      exact ((ckCoordinateMap _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _))) x y
  exact ckToVector_injective h

/-! ## Biregular functions -/

/-- **Biregular functions** [BP84, Definition 1.1], `m = k = n`: `f : ℝ^{n+1} × ℝ^{n+1} → A` is
`C¹` in `x` on every `U_y` and in `y` on every `V_x`, left monogenic in `x`, `D_x f = 0`, and right
monogenic in `y`, `f D_y = 0`. -/
def IsCKBiregular (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  (∀ y, ContDiffOn ℝ 1 (fun x => 𝔈 n (f (x, y))) {x | (x, y) ∈ Ω}) ∧
  (∀ x, ContDiffOn ℝ 1 (fun y => 𝔈 n (f (x, y))) {y | (x, y) ∈ Ω}) ∧
  (∀ p ∈ Ω, ckPointDirac (fun x => f (x, p.2)) p.1 = 0) ∧
  (∀ p ∈ Ω, ckPointRightDirac (fun y => f (p.1, y)) p.2 = 0)

theorem isOpen_slice_left {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (y : EuclideanPoint (n + 1)) : IsOpen {x | (x, y) ∈ Ω} :=
  hΩ.preimage (continuous_id.prodMk continuous_const)

theorem isOpen_slice_right {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (x : EuclideanPoint (n + 1)) : IsOpen {y | (x, y) ∈ Ω} :=
  hΩ.preimage (continuous_const.prodMk continuous_id)

/-- **Cauchy's integral formula for biregular functions** [BP84, (2.1), Theorem 2.6], on a product
of balls, iterated: `f(x, y) = ∫_{|v−b|=R₂} (∫_{|u−a|=R₁} E(u − x) dσ_u f(u, v)) dσ_v E(v − y)`. -/
theorem ckCoords_eq_ckBallFlux_ckBallFlux
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {a b x y : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    (hsub : euclideanClosedBall a R₁ ×ˢ euclideanClosedBall b R₂ ⊆ Ω)
    (hx : x ∈ euclideanBall a R₁) (hy : y ∈ euclideanBall b R₂) :
    𝔈 n (f (x, y)) = ckBallFlux b R₂
      (fun v => (𝔈 n).symm (ckBallFlux a R₁ (fun u => ckFundamentalSolution n (u - x))
        (fun u => f (u, v))))
      (fun v => ckFundamentalSolution n (v - y)) := by
  have hxc : x ∈ euclideanClosedBall a R₁ := euclideanBall_subset_euclideanClosedBall a R₁ hx
  have hR : 0 < R₂ := lt_of_le_of_lt (euclideanNorm_nonneg _) hy
  have hleft : ∀ v ∈ euclideanClosedBall b R₂, 𝔈 n (f (x, v)) =
      ckBallFlux a R₁ (fun u => ckFundamentalSolution n (u - x)) (fun u => f (u, v)) := by
    intro v hv
    have hc : ContDiffOn ℝ ((0 + 1 : ℕ) : ℕ∞) (fun u => 𝔈 n (f (u, v))) {u | (u, v) ∈ Ω} := by
      rw [zero_add, Nat.cast_one]; exact hf.1 v
    have hD : EqOn (ckPointDirac^[0 + 1] fun u => f (u, v)) 0 {u | (u, v) ∈ Ω} := fun u hu => by
      rw [zero_add, Function.iterate_one]; exact hf.2.2.1 (u, v) hu
    have hs : euclideanClosedBall a R₁ ⊆ {u | (u, v) ∈ Ω} := fun u hu => hsub (mk_mem_prod hu hv)
    have h := ckCoords_eq_sum_ckBallFlux 0 hx (isOpen_slice_left hΩ v) hs hc hD
    rw [h, Finset.sum_range_one, pow_zero, one_smul, Function.iterate_zero, id,
      ckPolyFundamentalSolution_zero]
  have hs : euclideanClosedBall b R₂ ⊆ {v | (x, v) ∈ Ω} := fun v hv => hsub (mk_mem_prod hxc hv)
  rw [ckCoords_eq_ckBallFlux_right hy (isOpen_slice_right hΩ x) hs
    (hf.2.1 x) (fun v hv => hf.2.2.2 (x, v) hv)]
  rw [ckBallFlux, ckBallFlux]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have hu : b + R₂ • 𝔢 u ∈ euclideanClosedBall b R₂ := by
    show euclideanNorm (b + R₂ • 𝔢 u - b) ≤ R₂
    rw [add_sub_cancel_left, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR, norm_eq_of_mem_sphere u, mul_one]
  dsimp only
  rw [← hleft _ hu, LinearEquiv.symm_apply_apply]

/-- **The mean value theorem for biregular functions** [BP84, Corollary 2.7], iterated:
`f(a, b) = (1/|B(b, R)|) ∫_{B(b, R)} (1/|B(a, R)|) ∫_{B(a, R)} f(u, v) du dv`. -/
theorem ckCoords_eq_volume_inv_smul_integral_integral
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {a b : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : euclideanClosedBall a R ×ˢ euclideanClosedBall b R ⊆ Ω) :
    𝔈 n (f (a, b)) = (volume.real (euclideanBall b R))⁻¹ • ∫ v in euclideanBall b R,
      (volume.real (euclideanBall a R))⁻¹ • ∫ u in euclideanBall a R, 𝔈 n (f (u, v)) := by
  have ha : a ∈ euclideanClosedBall a R := by
    show euclideanNorm (a - a) ≤ R
    rw [sub_self, show (0 : EuclideanPoint (n + 1)) = 𝔢 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    exact hR.le
  have hs : euclideanClosedBall b R ⊆ {v | (a, v) ∈ Ω} := fun v hv => hsub (mk_mem_prod ha hv)
  rw [ckCoords_eq_volume_inv_smul_integral_right hR (isOpen_slice_right hΩ a) hs (hf.2.1 a)
    (fun v hv => hf.2.2.2 (a, v) hv)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_euclideanBall b R) fun v hv => ?_
  have hv' := euclideanBall_subset_euclideanClosedBall b R hv
  have hs' : euclideanClosedBall a R ⊆ {u | (u, v) ∈ Ω} := fun u hu => hsub (mk_mem_prod hu hv')
  have hc : ContDiffOn ℝ ((0 + 1 : ℕ) : ℕ∞) (fun u => 𝔈 n (f (u, v))) {u | (u, v) ∈ Ω} := by
    rw [zero_add, Nat.cast_one]; exact hf.1 v
  have hD : EqOn (ckPointDirac^[0 + 1] fun u => f (u, v)) 0 {u | (u, v) ∈ Ω} := fun u hu => by
    rw [zero_add, Function.iterate_one]; exact hf.2.2.1 (u, v) hu
  rw [ckCoords_eq_volume_inv_smul_sum 0 hR (isOpen_slice_left hΩ v) hs' hc hD,
    Finset.sum_range_one, pow_zero, one_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [Function.iterate_zero, id, ckAxisMonomial_zero, one_smul]

/-- **Liouville's theorem for biregular functions** [BP84, Proposition 2.11], `n ≥ 1`: a bounded
biregular function in `ℝ^{n+1} × ℝ^{n+1}` is constant; in each variable it is a bounded monogenic
function, left in `x` and, by reversion, right in `y`. -/
theorem eq_const_of_isCKBiregular_univ (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular univ f) {M : ℝ} (hM : ∀ p, ‖𝔈 n (f p)‖ ≤ M) (p q) : f p = f q := by
  have hx : ∀ x x' y, f (x, y) = f (x', y) := fun x x' y =>
    eq_const_of_ckPointDirac_eq_zero hn (f := fun x => f (x, y))
      (contDiffOn_univ.1 (by simpa using hf.1 y)) (fun x => hf.2.2.1 (x, y) (mem_univ _))
      (fun x => hM _) x x'
  have hy : ∀ x y y', f (x, y) = f (x, y') := fun x y y' => by
    have hc : ContDiff ℝ 1 (fun y => 𝔈 n (rev (f (x, y)))) :=
      contDiffOn_univ.1 (contDiffOn_reverse (by simpa using hf.2.1 x))
    have hD : ∀ y, ckPointDirac (fun y => rev (f (x, y))) y = 0 := fun y => by
      have h := hf.2.2.2 (x, y) (mem_univ _)
      rw [ckPointRightDirac_eq_reverse] at h
      have h' := congrArg rev h
      rwa [CliffordAlgebra.reverse_reverse, map_zero] at h'
    have h := eq_const_of_ckPointDirac_eq_zero hn hc hD
      (M := ‖(reverseCoordEquiv n).toContinuousLinearMap‖ * M)
      (fun y => by
        rw [coords_reverse]
        exact ((reverseCoordEquiv n).toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))) y y'
    simpa using congrArg rev h
  rw [hx p.1 q.1 p.2, hy q.1 p.2 q.2]

/-- **[BP84, Lemma 2.1]**: if `∑ f_r` and `∑ g_s` converge normally on `G_x` and `G_y`, the
product series `∑ f_r(x) g_s(y)` converges normally on `G_x × G_y`. -/
theorem exists_summable_norm_mul_le {X Y : Type*} {f : ℕ → X → EuclideanCliffordAlgebra n}
    {g : ℕ → Y → EuclideanCliffordAlgebra n} {Gx : Set X} {Gy : Set Y} {M N : ℕ → ℝ}
    (hf : ∀ r, ∀ x ∈ Gx, ‖𝔈 n (f r x)‖ ≤ M r) (hg : ∀ s, ∀ y ∈ Gy, ‖𝔈 n (g s y)‖ ≤ N s)
    (hM : Summable M) (hN : Summable N) :
    ∃ L : ℕ × ℕ → ℝ, Summable L ∧
      ∀ p : ℕ × ℕ, ∀ x ∈ Gx, ∀ y ∈ Gy, ‖𝔈 n (f p.1 x * g p.2 y)‖ ≤ L p := by
  set B := cliffordMulCoord n
  by_cases hX : Gx.Nonempty
  · by_cases hY : Gy.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hX
      obtain ⟨y₀, hy₀⟩ := hY
      have hM0 : ∀ r, 0 ≤ M r := fun r => (norm_nonneg _).trans (hf r x₀ hx₀)
      have hN0 : ∀ s, 0 ≤ N s := fun s => (norm_nonneg _).trans (hg s y₀ hy₀)
      refine ⟨fun p => ‖B‖ * (M p.1 * N p.2),
        (hM.mul_of_nonneg hN hM0 hN0).mul_left _, fun p x hx y hy => ?_⟩
      rw [← cliffordMulCoord_apply]
      calc ‖B (𝔈 n (f p.1 x)) (𝔈 n (g p.2 y))‖
          ≤ ‖B‖ * ‖𝔈 n (f p.1 x)‖ * ‖𝔈 n (g p.2 y)‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * M p.1 * N p.2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hf _ x hx) (by positivity)) (hg _ y hy)
              (norm_nonneg _) (mul_nonneg (by positivity) (hM0 _))
        _ = ‖B‖ * (M p.1 * N p.2) := by ring
    · exact ⟨0, summable_zero, fun p x _ y hy => absurd ⟨y, hy⟩ hY⟩
  · exact ⟨0, summable_zero, fun p x hx => absurd ⟨x, hx⟩ hX⟩

theorem ckPointDirac_reverse_eq (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint (n + 1)) :
    ckPointDirac (fun z => rev (g z)) y = rev (ckPointRightDirac g y) := by
  rw [ckPointRightDirac_eq_reverse, CliffordAlgebra.reverse_reverse]

theorem eq_zero_of_tendsto_coords_zero {F : ℕ → EuclideanCliffordAlgebra n}
    {a : EuclideanCliffordAlgebra n} (hF : ∀ s, F s = 0)
    (h : Tendsto (fun s => 𝔈 n (F s)) atTop (𝓝 (𝔈 n a))) : a = 0 := by
  simp only [hF, map_zero] at h
  exact (𝔈 n).map_eq_zero_iff.1 (tendsto_nhds_unique tendsto_const_nhds h).symm

/-- **Weierstrass's theorem for biregular functions** [BP84, Theorem 2.12]: a sequence of
biregular functions in `Ω`, uniformly Cauchy on the compact subsets of `Ω`, converges uniformly on
them to a biregular function; the slices are sequences of monogenic functions, left in `x` and, by
reversion, right in `y`, to which Weierstrass's theorem for `D` applies. -/
theorem exists_isCKBiregular_tendstoLocallyUniformlyOn (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ s, IsCKBiregular Ω (F s))
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn (fun s p => 𝔈 n (F s p)) atTop K) :
    ∃ f, IsCKBiregular Ω f ∧
      TendstoLocallyUniformlyOn (fun s p => 𝔈 n (F s p)) (fun p => 𝔈 n (f p)) atTop Ω := by
  have hpt : ∀ p ∈ Ω, ∃ L, Tendsto (fun s => 𝔈 n (F s p)) atTop (𝓝 L) := fun p hp =>
    cauchySeq_tendsto_of_complete
      ((hC {p} (singleton_subset_iff.2 hp) isCompact_singleton).cauchySeq (mem_singleton p))
  choose! G hG using hpt
  set f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun p => (𝔈 n).symm (G p)
  have hlim : TendstoLocallyUniformlyOn (fun s p => 𝔈 n (F s p)) (fun p => 𝔈 n (f p)) atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro K hK hKc
    refine (hC K hK hKc).tendstoUniformlyOn_of_tendsto fun p hp => ?_
    simpa [f] using hG p (hK hp)
  -- the slices in `x`
  have hleft : ∀ y, ContDiffOn ℝ ∞ (fun x => 𝔈 n (f (x, y))) {x | (x, y) ∈ Ω} ∧
      EqOn (ckPointDirac fun x => f (x, y)) 0 {x | (x, y) ∈ Ω} := fun y => by
    have hU := isOpen_slice_left hΩ y
    have hsl : TendstoLocallyUniformlyOn (fun s x => 𝔈 n (F s (x, y))) (fun x => 𝔈 n (f (x, y)))
        atTop {x | (x, y) ∈ Ω} :=
      hlim.comp (fun x => (x, y)) (fun _ hx => hx)
        (continuous_id.prodMk continuous_const).continuousOn
    have hsm : ∀ s, ContDiffOn ℝ ∞ (fun x => 𝔈 n (F s (x, y))) {x | (x, y) ∈ Ω} ∧
        EqOn (ckPointDirac^[1] fun x => F s (x, y)) 0 {x | (x, y) ∈ Ω} := fun s =>
      ⟨contDiffOn_of_ckPointDirac_eqOn hn hU ((hF s).1 y) (g := fun _ => 0)
        (by simp [contDiffOn_const]) fun x hx => (hF s).2.2.1 (x, y) hx,
        fun x hx => (hF s).2.2.1 (x, y) hx⟩
    obtain ⟨hcd, hD⟩ := tendstoLocallyUniformlyOn_ckPointDirac hn hU (.of_forall hsm) hsl
    exact ⟨hcd, fun x hx => eq_zero_of_tendsto_coords_zero
      (fun s => (hF s).2.2.1 (x, y) hx) (hD.tendsto_at hx)⟩
  -- the slices in `y`, by reversion
  have hright : ∀ x, ContDiffOn ℝ ∞ (fun y => 𝔈 n (rev (f (x, y)))) {y | (x, y) ∈ Ω} ∧
      EqOn (ckPointDirac fun y => rev (f (x, y))) 0 {y | (x, y) ∈ Ω} := fun x => by
    have hV := isOpen_slice_right hΩ x
    have hsl : TendstoLocallyUniformlyOn (fun s y => 𝔈 n (rev (F s (x, y))))
        (fun y => 𝔈 n (rev (f (x, y)))) atTop {y | (x, y) ∈ Ω} := by
      simp only [coords_reverse]
      exact (reverseCoordEquiv n).toContinuousLinearMap.uniformContinuous
        |>.comp_tendstoLocallyUniformlyOn
        (hlim.comp (fun y => (x, y)) (fun _ hy => hy)
          (continuous_const.prodMk continuous_id).continuousOn)
    have hsm : ∀ s, ContDiffOn ℝ ∞ (fun y => 𝔈 n (rev (F s (x, y)))) {y | (x, y) ∈ Ω} ∧
        EqOn (ckPointDirac^[1] fun y => rev (F s (x, y))) 0 {y | (x, y) ∈ Ω} := fun s => by
      have hD : EqOn (ckPointDirac fun y => rev (F s (x, y))) 0 {y | (x, y) ∈ Ω} := fun y hy => by
        rw [ckPointDirac_reverse_eq, (hF s).2.2.2 (x, y) hy, map_zero, Pi.zero_apply]
      exact ⟨contDiffOn_of_ckPointDirac_eqOn hn hV (contDiffOn_reverse ((hF s).2.1 x))
        (g := fun _ => 0) (by simp [contDiffOn_const]) hD, hD⟩
    obtain ⟨hcd, hD⟩ := tendstoLocallyUniformlyOn_ckPointDirac hn hV (.of_forall hsm) hsl
    refine ⟨hcd, fun y hy => eq_zero_of_tendsto_coords_zero (fun s => ?_) (hD.tendsto_at hy)⟩
    rw [ckPointDirac_reverse_eq, (hF s).2.2.2 (x, y) hy, map_zero]
  refine ⟨f, ⟨fun y => (hleft y).1.of_le (by simp), fun x => ?_, fun p hp => (hleft p.2).2 hp,
    fun p hp => ?_⟩, hlim⟩
  · have h := contDiffOn_reverse (k := 1) ((hright x).1.of_le (by simp))
    simp only [CliffordAlgebra.reverse_reverse] at h
    exact_mod_cast h
  · have h := (hright p.1).2 hp
    rw [Pi.zero_apply, ckPointDirac_reverse_eq] at h
    have h' := congrArg rev h
    rwa [CliffordAlgebra.reverse_reverse, map_zero] at h'

/-! ## [BP84, Lemma 3.1]: solving `DF = φ` -/

/-- The Newtonian potential of `D` as a convolution: `F = E ∗ φ` in coordinates. -/
theorem coords_ckNewtonianPotential_eq_convolution
    (φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    (fun x => 𝔈 n (ckNewtonianPotential 0 φ x)) =
      convolution (fun z => 𝔈 n (ckPolyFundamentalSolution n 0 z)) (fun y => 𝔈 n (φ y))
        (cliffordMulCoord n) volume := by
  funext x
  rw [coords_ckNewtonianPotential, convolution_eq_swap]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [cliffordMulCoord_apply]

/-- **[BP84, Lemma 3.1]**, the regularity: for `φ ∈ D^p(ℝ^{n+1}; A)` the Newtonian potential
`F = E ∗ φ` is of class `C^p`. -/
theorem contDiff_ckNewtonianPotential_zero {p : ℕ∞}
    {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ p (fun y => 𝔈 n (φ y))) (hφc : HasCompactSupport φ) :
    ContDiff ℝ p (fun x => 𝔈 n (ckNewtonianPotential 0 φ x)) := by
  rw [coords_ckNewtonianPotential_eq_convolution]
  exact (hφc.comp_left (map_zero (𝔈 n))).contDiff_convolution_right _
    (locallyIntegrable_ckPolyFundamentalSolution 0) hφ

/-- **[BP84, Lemma 3.1]**: for `φ ∈ D^p(ℝ^{n+1}; A)`, `p ≥ 1`, the function
`F(x) = −(1/ω_{n+1}) ∫ (u − x)‾/|u − x|^{n+1} φ(u) du` satisfies `DF = φ` in `ℝ^{n+1}`: `F` is a
weak solution ([BP82, Property 3]) of class `C¹`, so `∫ ψ (DF − φ) = 0` for every test function by
Stokes on a large ball, and `DF − φ` is continuous. -/
theorem ckPointDirac_ckNewtonianPotential_zero {p : ℕ∞} (hp : 1 ≤ p)
    {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ p (fun y => 𝔈 n (φ y))) (hφc : HasCompactSupport φ) :
    ckPointDirac (ckNewtonianPotential 0 φ) = φ := by
  set F := ckNewtonianPotential 0 φ with hFdef
  have hF : ContDiff ℝ 1 (fun x => 𝔈 n (F x)) :=
    (contDiff_ckNewtonianPotential_zero hφ hφc).of_le (by exact_mod_cast hp)
  have hφ1 : ContDiff ℝ 1 (fun y => 𝔈 n (φ y)) := hφ.of_le (by exact_mod_cast hp)
  have hφi : Integrable (fun y => 𝔈 n (φ y)) :=
    hφ1.continuous.integrable_of_hasCompactSupport (hφc.comp_left (map_zero (𝔈 n)))
  have hDF : Continuous fun x => 𝔈 n (ckPointDirac F x) := by
    have h := contDiffOn_ckPointDirac (m := 0) isOpen_univ (by simpa using hF.contDiffOn)
    exact continuousOn_univ.1 h.continuousOn
  set h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun x => 𝔈 n (ckPointDirac F x) - 𝔈 n (φ x) with hdef
  have hcont : Continuous h := hDF.sub hφ1.continuous
  -- `∫ θ (DF − φ) = 0` for every real test function `θ`
  have hθ : ∀ θ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ x, θ x • h x = 0 := by
    intro θ hθ hθc
    obtain ⟨ψ, hψdef⟩ : ∃ ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        ψ = fun x => θ x • 1 := ⟨_, rfl⟩
    have hψ : ContDiff ℝ (0 + 1 : ℕ) (fun y => 𝔈 n (ψ y)) := by
      rw [hψdef]
      simp only [map_smul]
      exact (hθ.of_le (by simp)).smul contDiff_const
    have hψc : HasCompactSupport ψ := hθc.mono' fun x hx => subset_tsupport _ fun h =>
      hx (by rw [hψdef]; simp [h])
    have hweak := integral_ckPointRightDirac_iterate_mul_ckNewtonianPotential (n := n) 0
      (ρ := φ) (ψ := ψ) hφi hφc hψ hψc
    rw [← hFdef] at hweak
    simp only [zero_add, Function.iterate_one, pow_one, neg_one_smul] at hweak
    -- Stokes on a ball containing the support of `ψ`
    obtain ⟨B, hB⟩ := hψc.isCompact.exists_bound_of_continuousOn
      continuous_euclideanNorm.continuousOn
    set R : ℝ := max B 0 + 1
    have hR : 0 < R := by positivity
    have hout : ∀ y, R ≤ euclideanNorm y → y ∉ tsupport ψ := fun y hy hmem => by
      have := hB y hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)] at this
      linarith [le_max_left B 0]
    have hstokes := sum_ckBallFlux_eq_integral 0 (c := 0) hR isOpen_univ (subset_univ _)
      (hψ.contDiffOn (s := univ)) (by simpa using hF.contDiffOn)
    have hflux : ckBallFlux 0 R ψ F = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
      have hu : euclideanNorm (R • 𝔢 u) = R := by
        rw [← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
          Real.norm_eq_abs, abs_of_pos hR, norm_eq_of_mem_sphere u, mul_one]
      have h0 := image_eq_zero_of_notMem_tsupport (hout _ hu.ge)
      simp [h0]
    have hball : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        (∀ y, y ∉ tsupport ψ → G y = 0) →
        ∫ y in euclideanBall 0 R, 𝔈 n (G y) = ∫ y, 𝔈 n (G y) := fun G hG =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [hG y (hout y (by
          have : ¬ euclideanNorm (y - 0) < R := hy
          rw [sub_zero] at this; exact not_lt.1 this)), map_zero]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
      Nat.sub_zero, Function.iterate_zero, id, Function.iterate_one, hflux] at hstokes
    rw [hball _ (fun y hy => by
        rw [show ckPointRightDirac ψ y = 0 by
          simpa using ckPointRightDirac_iterate_eq_zero_of_notMem_tsupport 1 hy, zero_mul]),
      hball _ (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]), hweak] at hstokes
    -- `∫ ψ DF = ∫ ψ φ`
    have hint1 : Integrable fun y => 𝔈 n (ψ y * ckPointDirac F y) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · simp only [hψdef, smul_mul_assoc, one_mul, map_smul]
        exact (hθ.continuous).smul hDF
      · exact (hψc.mul_right).comp_left (map_zero _)
    have hint2 : Integrable fun y => 𝔈 n (ψ y * φ y) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · simp only [hψdef, smul_mul_assoc, one_mul, map_smul]
        exact (hθ.continuous).smul hφ1.continuous
      · exact (hψc.mul_right).comp_left (map_zero _)
    have hfun : (fun x => θ x • h x) =
        fun x => 𝔈 n (ψ x * ckPointDirac F x) - 𝔈 n (ψ x * φ x) := by
      funext x
      simp only [hdef, hψdef, smul_mul_assoc, one_mul, map_smul, smul_sub]
    rw [hfun, integral_sub hint1 hint2, sub_eq_zero]
    exact (neg_add_eq_zero.1 hstokes.symm).symm
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable hθ
  have h0 : h = 0 := (hcont.ae_eq_iff_eq volume continuous_const).1 hae
  funext x
  have hx := congrFun h0 x
  simp only [hdef, Pi.zero_apply, sub_eq_zero] at hx
  exact (𝔈 n).injective hx

end CliffordAnalysis
