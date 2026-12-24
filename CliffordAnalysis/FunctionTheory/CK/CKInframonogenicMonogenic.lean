/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicExtension

/-!
# The monogenic CK extensions as inframonogenic ones

[MPS09, p. 4]: for `A₁ = −∂ₓA₀`,
`CK[A₀, −∂ₓA₀](x) = ∑ₙ (−x₀)ⁿ/n! ∂ₓⁿA₀(x)`, "which is nothing else but the left monogenic
extension (or CK-extension) of `A₀`", and `CK[A₀, −A₀∂ₓ]` is the right monogenic extension.

* `inframonogenicCK_neg_smoothDirac` — for `A₀` real-analytic in an open `Ω`, on an `x₀`-normal
  open neighbourhood of `Ω` the series `∑ₙ (−x₀)ⁿ/n! ∂ₓⁿA₀` converges to `CK[A₀, −∂ₓA₀]`, which is
  left monogenic there and `A₀` on `Ω`: the CK extension of `A₀`;
* `inframonogenicCK_neg_smoothRightDirac` — the same for `∑ₙ (−x₀)ⁿ/n! A₀∂ₓⁿ`,
  `CK[A₀, −A₀∂ₓ]` and right monogenicity.

The proof: near `(0, y)`, `CK[A₀, A₁]` is analytic (`exists_ball_inframonogenicCK`), so is
`G = ∂CK` (resp. `CK∂`), and the time-Taylor coefficients of `G` at `(0, x)` are
`(−1)ᵏ⁺¹∂ₓᵏ⁺¹A₀ + ∂ₓ((−1)ᵏ∂ₓᵏA₀) = 0` (`eqOn_inframonogenicCKCoeff_neg_smoothDirac`), so `G`
vanishes near `(0, y)` (`exists_hasSum_iterate_directionalDeriv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "dᵢ" j:max => ((0 : ℝ), standardBasisVector (n := n) j)
local notation "𝒯" => directionalDeriv ((1 : ℝ), (0 : EuclideanPoint _))
local notation "ℒ" => ckCoordSpatialOp cliffordCoordinateMulι
local notation "ℛ" => ckCoordSpatialOp cliffordCoordinateMulιRight

/-! ## Calculus on analytic coordinates -/

section Calculus

variable {W : Set (ℝ × EuclideanPoint n)} {Φ Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
  {c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n}

private theorem analyticOnNhd_directionalDeriv (hΦ : AnalyticOnNhd ℝ Φ W)
    (v : ℝ × EuclideanPoint n) : AnalyticOnNhd ℝ (directionalDeriv v Φ) W := fun q hq =>
  ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).analyticAt _).comp
    (hΦ.fderiv q hq)

private theorem analyticOnNhd_ckCoordSpatialOp (hΦ : AnalyticOnNhd ℝ Φ W) :
    AnalyticOnNhd ℝ (ckCoordSpatialOp c Φ) W := fun q hq =>
  Finset.analyticAt_fun_sum _ fun j _ =>
    ((c j).analyticAt _).comp (analyticOnNhd_directionalDeriv hΦ _ q hq)

private theorem dAt (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) {q : ℝ × EuclideanPoint n}
    (hq : q ∈ W) : DifferentiableAt ℝ Φ q :=
  (hΦ.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)

/-- `∂₀ᵏ` commutes with the spatial operators where `Φ` is smooth. -/
private theorem iterate_ckCoordSpatialOp (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) (k : ℕ) :
    EqOn (𝒯^[k] (ckCoordSpatialOp c Φ)) (ckCoordSpatialOp c (𝒯^[k] Φ)) W := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      directionalDeriv_eqOn hW ih _ hq,
      directionalDeriv_ckCoordSpatialOp hW (contDiffOn_iterate_directionalDeriv hW hΦ _ k) _ hq]

/-- `∂₀ᵏ` is additive on smooth functions. -/
private theorem iterate_add (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) (hΨ : ContDiffOn ℝ ∞ Ψ W)
    (k : ℕ) :
    EqOn (𝒯^[k] fun q => Φ q + Ψ q) (fun q => 𝒯^[k] Φ q + 𝒯^[k] Ψ q) W := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', directionalDeriv_eqOn hW ih _ hq,
      directionalDeriv_add_apply (dAt hW (contDiffOn_iterate_directionalDeriv hW hΦ _ k) hq)
        (dAt hW (contDiffOn_iterate_directionalDeriv hW hΨ _ k) hq),
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- **Vanishing from the time-Taylor coefficients**: if `Ψ` is analytic on an open `W` containing
the box `B((0, y), r)` and `D₀ᵏ⁺¹Ψ + S D₀ᵏΨ` vanishes at `(0, x)` for `‖x − y‖ < r`, `S` a spatial
operator, then `D₀Ψ + SΨ` vanishes near `(0, y)`. -/
private theorem exists_ball_eqOn_zero (hW : IsOpen W) (hΨ : AnalyticOnNhd ℝ Ψ W)
    {y : EuclideanPoint n} {r : ℝ} (hr : 0 < r) (hrW : ball ((0 : ℝ), y) r ⊆ W)
    (h : ∀ k, ∀ x, ‖x - y‖ < r →
      𝒯^[k + 1] Ψ ((0 : ℝ), x) + ckCoordSpatialOp c (𝒯^[k] Ψ) ((0 : ℝ), x) = 0) :
    ∃ r' > 0, r' ≤ r ∧ EqOn (fun q => 𝒯 Ψ q + ckCoordSpatialOp c Ψ q) 0 (ball ((0 : ℝ), y) r') := by
  have hΨs : ContDiffOn ℝ ∞ Ψ W := hΨ.contDiffOn hW.uniqueDiffOn
  set G := fun q => 𝒯 Ψ q + ckCoordSpatialOp c Ψ q
  have hy : ((0 : ℝ), y) ∈ W := hrW (mem_ball_self hr)
  have hGa : AnalyticOnNhd ℝ G W :=
    (analyticOnNhd_directionalDeriv hΨ _).add (analyticOnNhd_ckCoordSpatialOp hΨ)
  have hcoef : ∀ k, ∀ x, ‖x - y‖ < r → (𝒯^[k] G) ((0 : ℝ), x) = 0 := fun k x hx => by
    have hx0 : ((0 : ℝ), x) ∈ W := hrW (by
      rw [mem_ball, Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt hr hx)
    rw [iterate_add hW (contDiffOn_directionalDeriv hW hΨs _) (contDiffOn_ckCoordSpatialOp hW hΨs)
      k hx0]
    beta_reduce
    rw [iterate_ckCoordSpatialOp hW hΨs k hx0, ← Function.iterate_succ_apply]
    exact h k x hx
  obtain ⟨r₂, hr₂, hT⟩ := exists_hasSum_iterate_directionalDeriv (hGa _ hy)
  refine ⟨min r r₂, lt_min hr hr₂, min_le_left _ _, fun q hq => ?_⟩
  have hq' : |q.1| < min r r₂ ∧ ‖q.2 - y‖ < min r r₂ := by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_eq_norm] at hq
    exact ⟨(le_max_left _ _).trans_lt hq, (le_max_right _ _).trans_lt hq⟩
  have hs := (hT q.2 (hq'.2.trans_le (min_le_right _ _)) q.1 (hq'.1.trans_le (min_le_right _ _))).1
  simp only [hcoef _ q.2 (hq'.2.trans_le (min_le_left _ _)), smul_zero] at hs
  exact hs.unique hasSum_zero

end Calculus

/-! ## The left and right CK extensions -/

section Extensions

variable {Ω : Set (EuclideanPoint n)} {A₀ : EuclideanPoint n → EuclideanCliffordAlgebra n}

private theorem rd_smul {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hu : DifferentiableAt ℝ (cliffordCoordinates u) x) (c : ℝ) :
    smoothRightDirac (fun y => c • u y) x = c • smoothRightDirac u x := by
  simp only [smoothRightDirac, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => c • u y) = fun y =>
      (c • LinearMap.id : EuclideanCliffordAlgebra n →ₗ[ℝ] _) (u y) from rfl,
    smoothPartial_comp_linearMap_apply i _ hu]
  simp

/-- The common local step for `Op = ∂ₓ` (`c = M`) and `Op = ·∂ₓ` (`c = N`): with `A₁ = −Op A₀`
and `Aₖ = (−1)ᵏ/k! Opᵏ A₀`, near `(0, y)` the coordinates `Ψ` of `CK[A₀, A₁]` are analytic,
`D₀Ψ + S_cΨ = 0`, and the series (3) converges to `CK[A₀, A₁]`. -/
private theorem exists_ball_extension (hΩ : IsOpen Ω)
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω)
    (Op : (EuclideanPoint n → EuclideanCliffordAlgebra n) → EuclideanPoint n →
      EuclideanCliffordAlgebra n)
    (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hOp : ∀ g x, DifferentiableAt ℝ (cliffordCoordinates g) x →
      𝔈 (Op g x) = ∑ j, c j (fderiv ℝ (cliffordCoordinates g) x (standardBasisVector j)))
    (hloc : ∀ {O : Set (EuclideanPoint n)} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n},
      IsOpen O → EqOn f g O → EqOn (Op f) (Op g) O)
    (hsmul : ∀ (g : EuclideanPoint n → EuclideanCliffordAlgebra n) x (a : ℝ),
      DifferentiableAt ℝ (cliffordCoordinates g) x → Op (fun y => a • g y) x = a • Op g x)
    (hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates fun x => -Op A₀ x) Ω)
    (hsm : ∀ k, CliffordSmoothOn (Op^[k] A₀) Ω)
    (hcoeff : ∀ k, EqOn (inframonogenicCKCoeff A₀ (fun x => -Op A₀ x) k)
      (fun x => ((-1 : ℝ) ^ k / k !) • (Op^[k] A₀) x) Ω)
    {y : EuclideanPoint n} (hy : y ∈ Ω) :
    ∃ r > 0, ball y r ⊆ Ω ∧
      AnalyticOnNhd ℝ (ckCoordinates (inframonogenicCK A₀ fun x => -Op A₀ x))
        (ball ((0 : ℝ), y) r) ∧
      EqOn (fun q => 𝒯 (ckCoordinates (inframonogenicCK A₀ fun x => -Op A₀ x)) q +
        ckCoordSpatialOp c (ckCoordinates (inframonogenicCK A₀ fun x => -Op A₀ x)) q) 0
        (ball ((0 : ℝ), y) r) ∧
      ∀ p ∈ ball ((0 : ℝ), y) r, HasSum (fun k => p.1 ^ k •
          𝔈 (inframonogenicCKCoeff A₀ (fun x => -Op A₀ x) k p.2))
        (𝔈 (inframonogenicCK A₀ (fun x => -Op A₀ x) p)) := by
  set A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x => -Op A₀ x
  obtain ⟨r, hr, hrΩ, hΨa, hS, hT1, hsum⟩ := exists_ball_inframonogenicCK hΩ hA₀ hA₁ hy
  set Ψ := ckCoordinates (inframonogenicCK A₀ A₁)
  set B := ball ((0 : ℝ), y) r
  have hBo : IsOpen B := isOpen_ball
  have hΨs : ContDiffOn ℝ ∞ Ψ B := hΨa.contDiffOn hBo.uniqueDiffOn
  have hmem : ∀ x, ‖x - y‖ < r → ((0 : ℝ), x) ∈ B := fun x hx => by
    rw [mem_ball, Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_lt hr hx
  have hb : IsOpen (ball y r) := isOpen_ball
  have hsmB : ∀ k, CliffordSmoothOn (Op^[k] A₀) (ball y r) := fun k => (hsm k).mono hrΩ
  -- the slices of `D₀ᵏΨ`
  have hslice : ∀ k, ∀ x ∈ ball y r, (𝒯^[k] Ψ) ((0 : ℝ), x) = ((-1 : ℝ) ^ k) • 𝔈 ((Op^[k] A₀) x) :=
    fun k x hx => by
      have hx' : ‖x - y‖ < r := by simpa [dist_eq_norm] using hx
      rw [iterate_directionalDeriv_zero_fst_eq hBo hΨs hS hb
        ((cliffordSmoothOn_of_analyticOnNhd hA₀ hΩ).mono hrΩ)
        ((cliffordSmoothOn_of_analyticOnNhd hA₁ hΩ).mono hrΩ) (fun z hz => hmem z (by
          simpa [dist_eq_norm] using hz))
        (fun z _ => by simp only [Ψ, ckCoordinates, inframonogenicCK_zero_fst])
        (fun z hz => hT1 z (hmem z (by simpa [dist_eq_norm] using hz))) k hx,
        hcoeff k (hrΩ hx), map_smul, smul_smul]
      congr 1
      have : (k ! : ℝ) ≠ 0 := by positivity
      field_simp
  have hsliceEq : ∀ k, EqOn (ckTimeZeroSlice (𝒯^[k] Ψ)) (fun z => ((-1 : ℝ) ^ k) • (Op^[k] A₀) z)
      (ball y r) := fun k z hz => by
    simp [ckTimeZeroSlice, hslice k z hz]
  obtain ⟨r', hr', hr'r, hzero⟩ := exists_ball_eqOn_zero hBo hΨa hr subset_rfl fun k x hx => by
    have hxb : x ∈ ball y r := by simpa [dist_eq_norm] using hx
    have hd : DifferentiableAt ℝ (𝒯^[k] Ψ) ((0 : ℝ), x) :=
      dAt hBo (contDiffOn_iterate_directionalDeriv hBo hΨs _ k) (hmem x hx)
    have hdk : DifferentiableAt ℝ (cliffordCoordinates (Op^[k] A₀)) x :=
      ((hsmB k).cliffordSmoothAt hb hxb).differentiableAt (by simp)
    rw [ckCoordSpatialOp_zero_fst hd, ← hOp _ _ (differentiableAt_ckTimeZeroSlice hd),
      hloc hb (hsliceEq k) hxb, hsmul _ _ _ hdk, hslice (k + 1) x hxb, map_smul,
      Function.iterate_succ_apply', pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  refine ⟨r', hr', (ball_subset_ball hr'r).trans hrΩ, hΨa.mono (ball_subset_ball hr'r), hzero,
    fun p hp => (hsum p (ball_subset_ball hr'r hp)).1⟩

/-- Gluing the local extensions: `CK[A₀, −Op A₀]` on an `x₀`-normal neighbourhood. -/
private theorem exists_extension (hΩ : IsOpen Ω)
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω)
    (Op : (EuclideanPoint n → EuclideanCliffordAlgebra n) → EuclideanPoint n →
      EuclideanCliffordAlgebra n)
    (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hOp : ∀ g x, DifferentiableAt ℝ (cliffordCoordinates g) x →
      𝔈 (Op g x) = ∑ j, c j (fderiv ℝ (cliffordCoordinates g) x (standardBasisVector j)))
    (hloc : ∀ {O : Set (EuclideanPoint n)} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n},
      IsOpen O → EqOn f g O → EqOn (Op f) (Op g) O)
    (hsmul : ∀ (g : EuclideanPoint n → EuclideanCliffordAlgebra n) x (a : ℝ),
      DifferentiableAt ℝ (cliffordCoordinates g) x → Op (fun y => a • g y) x = a • Op g x)
    (hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates fun x => -Op A₀ x) Ω)
    (hsm : ∀ k, CliffordSmoothOn (Op^[k] A₀) Ω)
    (hcoeff : ∀ k, EqOn (inframonogenicCKCoeff A₀ (fun x => -Op A₀ x) k)
      (fun x => ((-1 : ℝ) ^ k / k !) • (Op^[k] A₀) x) Ω) :
    ∃ U, IsX0NormalNhd Ω U ∧
      ContDiffOn ℝ ∞ (ckCoordinates (inframonogenicCK A₀ fun x => -Op A₀ x)) U ∧
      EqOn (fun q => 𝒯 (ckCoordinates (inframonogenicCK A₀ fun x => -Op A₀ x)) q +
        ckCoordSpatialOp c (ckCoordinates (inframonogenicCK A₀ fun x => -Op A₀ x)) q) 0 U ∧
      ∀ p ∈ U, HasSum (fun k => ((-p.1) ^ k / k !) • 𝔈 ((Op^[k] A₀) p.2))
        (𝔈 (inframonogenicCK A₀ (fun x => -Op A₀ x) p)) := by
  have hloc' := fun y (hy : y ∈ Ω) =>
    exists_ball_extension hΩ hA₀ Op c hOp hloc hsmul hA₁ hsm hcoeff hy
  choose! r hr hrΩ hra hrz hrsum using hloc'
  set B : EuclideanPoint n → Set (ℝ × EuclideanPoint n) := fun y => ball ((0 : ℝ), y) (r y)
  set U₀ := ⋃ y ∈ Ω, B y
  have hU₀ : IsOpen U₀ := isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨U, hUU, hU⟩ := exists_isX0NormalNhd_subset hΩ hU₀ fun x hx =>
    mem_biUnion hx (mem_ball_self (hr x hx))
  have hmem : ∀ p ∈ U, ∃ y ∈ Ω, p ∈ B y := fun p hp => by
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hUU hp)
    exact ⟨y, hy, h⟩
  refine ⟨U, hU, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    obtain ⟨y, hy, hpy⟩ := hmem p hp
    exact ⟨B y, isOpen_ball, hpy,
      ((hra y hy).contDiffOn isOpen_ball.uniqueDiffOn).mono inter_subset_right⟩
  · obtain ⟨y, hy, hpy⟩ := hmem p hp
    exact hrz y hy hpy
  · obtain ⟨y, hy, hpy⟩ := hmem p hp
    have hp2 : p.2 ∈ Ω := ((isX0NormalNhd_iff.1 hU).2.2 p hp).1
    convert hrsum y hy p hpy using 2 with k
    rw [hcoeff k hp2, map_smul, smul_smul, neg_pow p.1, div_eq_mul_inv, div_eq_mul_inv]
    congr 1
    ring

/-- **[MPS09, p. 4]: `CK[A₀, −∂ₓA₀]` is the left monogenic extension of `A₀`**: for `A₀`
real-analytic in an open `Ω`, on an `x₀`-normal open neighbourhood `U` of `Ω` the series
`∑ₙ (−x₀)ⁿ/n! ∂ₓⁿA₀(x)` converges to `CK[A₀, −∂ₓA₀]`, which is left monogenic on `U` and `A₀` on
`Ω`. -/
theorem inframonogenicCK_neg_smoothDirac (hΩ : IsOpen Ω)
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω) :
    ∃ U, IsX0NormalNhd Ω U ∧
      SmoothCKMonogenicOnNhd (inframonogenicCK A₀ fun x => -smoothDirac A₀ x) U ∧
      (∀ x ∈ Ω, inframonogenicCK A₀ (fun x => -smoothDirac A₀ x) ((0 : ℝ), x) = A₀ x) ∧
      ∀ p ∈ U, HasSum (fun k => ((-p.1) ^ k / k !) • 𝔈 ((smoothDirac^[k] A₀) p.2))
        (𝔈 (inframonogenicCK A₀ (fun x => -smoothDirac A₀ x) p)) := by
  have hsm := cliffordSmoothOn_of_analyticOnNhd hA₀ hΩ
  have hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates fun x => -smoothDirac A₀ x) Ω := by
    have h := (analyticOnNhd_cliffordCoordinates_smoothDirac hA₀ hΩ).neg
    rwa [show (-cliffordCoordinates (smoothDirac A₀)) =
      cliffordCoordinates (fun x => -smoothDirac A₀ x) by funext x; simp] at h
  obtain ⟨U, hU, hs, hz, hsum⟩ := exists_extension hΩ hA₀ smoothDirac cliffordCoordinateMulι
    (fun g x hg => euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv hg)
    (fun hO h => smoothDirac_eqOn_of_eqOn hO h)
    (fun g x a hg => smoothDirac_const_smul_apply hg a) hA₁
    (cliffordSmoothOn_iterate_smoothDirac hsm hΩ) (eqOn_inframonogenicCKCoeff_neg_smoothDirac hΩ hsm)
  refine ⟨U, hU, (smoothCKMonogenicOnNhd_iff_of_isOpen hU.1).2 ⟨hs, fun p hp => ?_⟩,
    fun x _ => inframonogenicCK_zero_fst x, hsum⟩
  have hd : DifferentiableAt ℝ (ckCoordinates (inframonogenicCK A₀ fun x => -smoothDirac A₀ x)) p :=
    (hs.contDiffAt (hU.1.mem_nhds hp)).differentiableAt (by simp)
  apply (𝔈).injective
  rw [smoothCKDirac, map_add, coord_smoothCKTimeDerivative hd, coord_smoothCKSpatialDirac hd]
  simpa using hz hp

/-- **[MPS09, p. 4]: `CK[A₀, −A₀∂ₓ]` is the right monogenic extension of `A₀`**: for `A₀`
real-analytic in an open `Ω`, on an `x₀`-normal open neighbourhood `U` of `Ω` the series
`∑ₙ (−x₀)ⁿ/n! A₀∂ₓⁿ(x)` converges to `CK[A₀, −A₀∂ₓ]`, which is smooth and right monogenic
(`F∂ = 0`) on `U` and `A₀` on `Ω`. -/
theorem inframonogenicCK_neg_smoothRightDirac (hΩ : IsOpen Ω)
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω) :
    ∃ U, IsX0NormalNhd Ω U ∧
      ContDiffOn ℝ ∞ (ckCoordinates (inframonogenicCK A₀ fun x => -smoothRightDirac A₀ x)) U ∧
      (∀ p ∈ U, smoothCKRightDirac (inframonogenicCK A₀ fun x => -smoothRightDirac A₀ x) p = 0) ∧
      (∀ x ∈ Ω, inframonogenicCK A₀ (fun x => -smoothRightDirac A₀ x) ((0 : ℝ), x) = A₀ x) ∧
      ∀ p ∈ U, HasSum (fun k => ((-p.1) ^ k / k !) • 𝔈 ((smoothRightDirac^[k] A₀) p.2))
        (𝔈 (inframonogenicCK A₀ (fun x => -smoothRightDirac A₀ x) p)) := by
  have hsm := cliffordSmoothOn_of_analyticOnNhd hA₀ hΩ
  have hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates fun x => -smoothRightDirac A₀ x) Ω := by
    have h := (analyticOnNhd_cliffordCoordinates_smoothRightDirac hA₀ hΩ).neg
    rwa [show (-cliffordCoordinates (smoothRightDirac A₀)) =
      cliffordCoordinates (fun x => -smoothRightDirac A₀ x) by funext x; simp] at h
  obtain ⟨U, hU, hs, hz, hsum⟩ := exists_extension hΩ hA₀ smoothRightDirac
    cliffordCoordinateMulιRight
    (fun g x hg => euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv hg)
    (fun hO h => smoothRightDirac_eqOn_of_eqOn hO h) (fun g x a hg => rd_smul hg a) hA₁
    (cliffordSmoothOn_iterate_smoothRightDirac hsm hΩ)
    (eqOn_inframonogenicCKCoeff_neg_smoothRightDirac hΩ hsm)
  refine ⟨U, hU, hs, fun p hp => ?_, fun x _ => inframonogenicCK_zero_fst x, hsum⟩
  apply (𝔈).injective
  have h := ckCoordinates_smoothCKRightDirac_eqOn hU.1 hs hp
  simp only [ckCoordinates] at h
  rw [h, map_zero]
  simpa using hz hp

end Extensions

end CliffordAnalysis
