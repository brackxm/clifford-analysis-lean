/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.DirectionalTaylor
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic
public import CliffordAnalysis.Harmonic.InframonogenicBasic
public import CliffordAnalysis.CKSmooth.Exponential

/-!
# Inframonogenic functions of `(x₀, x)`

[MPS09, §1, p. 2]: in the CK model `ℝ^{m+1} = ℝ × ℝᵐ` with the generalized Cauchy–Riemann
operator `∂ = ∂₀ + ∂ₓ` (`smoothCKDirac`), a `Cl_{0,m}`-valued `F ∈ C²(U)` is **inframonogenic**
in `U` when `∂F∂ = 0` there (`CKInframonogenicOn`), read as `∂(F∂)`, `F∂ = ∂₀F + F∂ₓ`
(`smoothCKRightDirac`). The right spatial operator of the slices is `smoothCKSpatialRightDirac`.

## Coordinates

With `Φ` the coordinates of `F`, `D_v` the directional derivative (`directionalDeriv`),
`d₀ = (1, 0)`, `dⱼ = (0, eⱼ)`, and `Mⱼ`, `Nⱼ` left and right multiplication by `eⱼ`:
`∂₀F ↔ D_{d₀}Φ`, `∂ₓF ↔ ∑ⱼ Mⱼ D_{dⱼ}Φ`, `F∂ₓ ↔ ∑ⱼ Nⱼ D_{dⱼ}Φ` (`ckCoordSpatialOp`), and on an
open set where `Φ` is smooth

`∂F∂ ↔ D_{d₀}²Φ + (∑ⱼ Nⱼ D_{dⱼ}) D_{d₀}Φ + (∑ⱼ Mⱼ D_{dⱼ}) D_{d₀}Φ + (∑ⱼ Mⱼ D_{dⱼ})(∑ₖ Nₖ D_{dₖ})Φ`

(`euclideanCliffordCoordinateEquiv_smoothCKDirac_smoothCKRightDirac`, `ckCoordSandwich`), the
time derivative commuting with the spatial operators (`directionalDeriv_ckCoordSpatialOp`).

## Main results

* `smoothCKDirac_smoothCKRightDirac_pow_smul` — **[MPS09, p. 3, first display]**:
  `∂(x₀ⁿ A)∂ = n(n − 1)x₀ⁿ⁻² A + n x₀ⁿ⁻¹(∂ₓA + A∂ₓ) + x₀ⁿ ∂ₓA∂ₓ`;
* `smoothCKDirac_smoothCKRightDirac_sum_pow_smul` — **[MPS09, p. 3, second display]** for a
  finite sum `F = ∑ₙ x₀ⁿ Aₙ`;
* `iterate_time_slice_recurrence` — the time-Taylor coefficients of a smooth inframonogenic
  function satisfy the recurrence of [MPS09, p. 3]:
  `φₙ₊₂ = −(∂ₓφₙ₊₁ + φₙ₊₁∂ₓ) − ∂ₓφₙ∂ₓ`, `φₙ = ∂₀ⁿF|_{x₀=0}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝐞" j:max => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)
local notation "d₀" => ((1 : ℝ), (0 : EuclideanPoint n))
local notation "dᵢ" j:max => ((0 : ℝ), standardBasisVector (n := n) j)
local notation "𝒯" => directionalDeriv ((1 : ℝ), (0 : EuclideanPoint _))

/-! ## Definitions -/

/-- The right spatial Dirac operator of the slices, `F ∂ₓ = ∑ⱼ ∂ⱼF eⱼ` on `x₀ = const`. -/
def smoothCKSpatialRightDirac (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => smoothRightDirac (fun x => F (p.1, x)) p.2

/-- `F ∂ = ∂₀F + F ∂ₓ`; true by `rfl`. -/
theorem smoothCKRightDirac_eq_add (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) :
    smoothCKRightDirac F p = smoothCKTimeDerivative F p + smoothCKSpatialRightDirac F p :=
  rfl

/-- **[MPS09, p. 2]**: `F` is *inframonogenic* in `U ⊆ ℝ^{m+1}`: `C²` on `U` and `∂F∂ = 0` at
every point of `U`, `∂ = ∂₀ + ∂ₓ` the generalized Cauchy–Riemann operator, read as `∂(F∂)`. -/
def CKInframonogenicOn (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (U : Set (ℝ × EuclideanPoint n)) : Prop :=
  ContDiffOn ℝ 2 (ckCoordinates F) U ∧ ∀ p ∈ U, smoothCKDirac (smoothCKRightDirac F) p = 0

theorem CKInframonogenicOn.mono {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U V : Set (ℝ × EuclideanPoint n)} (hF : CKInframonogenicOn F U) (hVU : V ⊆ U) :
    CKInframonogenicOn F V :=
  ⟨hF.1.mono hVU, fun p hp => hF.2 p (hVU hp)⟩

/-! ## The operators in coordinates -/

/-- Right multiplication by `eⱼ` in coordinates. -/
def cliffordCoordinateMulιRight (j : Fin n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  cliffordCoordMulRight (𝐞 j)

/-- A first-order spatial operator `∑ⱼ cⱼ D_{dⱼ}Φ` with constant coefficients, `dⱼ = (0, eⱼ)`. -/
def ckCoordSpatialOp (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n) :
    ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun q => ∑ j, c j (directionalDeriv (dᵢ j) Φ q)

local notation "ℒ" => ckCoordSpatialOp cliffordCoordinateMulι
local notation "ℛ" => ckCoordSpatialOp cliffordCoordinateMulιRight

/-- `∂F∂` in coordinates: `D₀²Φ + R D₀Φ + L D₀Φ + L R Φ`. -/
def ckCoordSandwich (Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n) :
    ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun q => 𝒯 (𝒯 Φ) q + ℛ (𝒯 Φ) q +
    ℒ (𝒯 Φ) q + ℒ (ℛ Φ) q

section CoordCalculus

variable {W : Set (ℝ × EuclideanPoint n)}
  {c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n}

theorem contDiffOn_ckCoordSpatialOp (hW : IsOpen W)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hΦ : ContDiffOn ℝ ∞ Φ W) :
    ContDiffOn ℝ ∞ (ckCoordSpatialOp c Φ) W :=
  ContDiffOn.sum fun j _ => (c j).contDiff.comp_contDiffOn
    (contDiffOn_directionalDeriv hW hΦ _)

theorem ckCoordSpatialOp_eqOn (hW : IsOpen W)
    {Φ Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (h : EqOn Φ Ψ W) :
    EqOn (ckCoordSpatialOp c Φ) (ckCoordSpatialOp c Ψ) W := fun q hq => by
  simp only [ckCoordSpatialOp, directionalDeriv_eqOn hW h _ hq]

theorem ckCoordSpatialOp_add_apply {Φ Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    {q : ℝ × EuclideanPoint n} (hΦ : DifferentiableAt ℝ Φ q) (hΨ : DifferentiableAt ℝ Ψ q) :
    ckCoordSpatialOp c (fun r => Φ r + Ψ r) q = ckCoordSpatialOp c Φ q + ckCoordSpatialOp c Ψ q := by
  simp only [ckCoordSpatialOp, directionalDeriv_add_apply hΦ hΨ, map_add, Finset.sum_add_distrib]

theorem ckCoordSpatialOp_neg_apply {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    {q : ℝ × EuclideanPoint n} :
    ckCoordSpatialOp c (fun r => -Φ r) q = -ckCoordSpatialOp c Φ q := by
  simp only [ckCoordSpatialOp, directionalDeriv_neg_apply, map_neg, Finset.sum_neg_distrib]

/-- **`∂₀` commutes with the constant-coefficient spatial operators** where `Φ` is smooth. -/
theorem directionalDeriv_ckCoordSpatialOp (hW : IsOpen W)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hΦ : ContDiffOn ℝ ∞ Φ W)
    (v : ℝ × EuclideanPoint n) {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    directionalDeriv v (ckCoordSpatialOp c Φ) q = ckCoordSpatialOp c (directionalDeriv v Φ) q := by
  have hΦq : ContDiffAt ℝ ∞ Φ q := hΦ.contDiffAt (hW.mem_nhds hq)
  have hd : ∀ j, DifferentiableAt ℝ (fun r => c j (directionalDeriv (dᵢ j) Φ r)) q := fun j =>
    (c j).differentiableAt.comp q
      (((contDiffOn_directionalDeriv hW hΦ _).contDiffAt (hW.mem_nhds hq)).differentiableAt
        (by simp))
  rw [show ckCoordSpatialOp c Φ = fun r => ∑ j, c j (directionalDeriv (dᵢ j) Φ r) from rfl,
    directionalDeriv_sum_apply _ fun j _ => hd j]
  simp only [ckCoordSpatialOp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [directionalDeriv_clm_apply (c j)
    (((contDiffOn_directionalDeriv hW hΦ _).contDiffAt (hW.mem_nhds hq)).differentiableAt
      (by simp)), directionalDeriv_comm (hΦq.of_le (by simp))]

end CoordCalculus

/-! ## From Clifford operators to coordinates -/

section Bridge

variable {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}

/-- The derivative of a slice `x ↦ Φ(t, x)` in the direction `eⱼ` is `D_{dⱼ}Φ(t, x)`. -/
theorem fderiv_slice_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : ℝ × EuclideanPoint n → V} (hΦ : DifferentiableAt ℝ Φ p) (w : EuclideanPoint n) :
    fderiv ℝ (fun x => Φ (p.1, x)) p.2 w = directionalDeriv ((0 : ℝ), w) Φ p := by
  have hr : HasFDerivAt (fun x : EuclideanPoint n => (p.1, x))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) p.2 := hasFDerivAt_prodMk_right p.1 p.2
  have hc := (show HasFDerivAt Φ (fderiv ℝ Φ p) (p.1, p.2) from hΦ.hasFDerivAt).comp p.2 hr
  rw [show (fun x => Φ (p.1, x)) = Φ ∘ Prod.mk p.1 from rfl, hc.fderiv]
  rfl

theorem differentiableAt_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : ℝ × EuclideanPoint n → V} (hΦ : DifferentiableAt ℝ Φ p) :
    DifferentiableAt ℝ (fun x => Φ (p.1, x)) p.2 :=
  (show DifferentiableAt ℝ Φ (p.1, p.2) from hΦ).comp p.2
    (differentiableAt_const p.1 |>.prodMk differentiableAt_id)

/-- `f ∂ₓ` in coordinates: `∑ⱼ Nⱼ ∂ⱼ f`. -/
theorem euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    𝔈 (smoothRightDirac g x) =
      ∑ j, cliffordCoordinateMulιRight j (fderiv ℝ (cliffordCoordinates g) x (standardBasisVector j)) := by
  simp only [smoothRightDirac, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← cliffordCoordinates_smoothPartial_apply j g x hg, cliffordCoordinates_apply,
    cliffordCoordinateMulιRight, cliffordCoordMulRight_apply]

/-- `∂ₓ` in coordinates: `∑ⱼ Mⱼ ∂ⱼ f`. -/
theorem euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv'
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    𝔈 (smoothDirac g x) =
      ∑ j, cliffordCoordinateMulι j (fderiv ℝ (cliffordCoordinates g) x (standardBasisVector j)) :=
  euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv hg

/-- `∂₀F` in coordinates. -/
theorem coord_smoothCKTimeDerivative (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    𝔈 (smoothCKTimeDerivative F p) = 𝒯 (ckCoordinates F) p :=
  euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF

/-- `∂ₓF` in coordinates. -/
theorem coord_smoothCKSpatialDirac (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    𝔈 (smoothCKSpatialDirac F p) = ℒ (ckCoordinates F) p :=
  euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hF

/-- `F∂ₓ` in coordinates. -/
theorem coord_smoothCKSpatialRightDirac (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    𝔈 (smoothCKSpatialRightDirac F p) = ℛ (ckCoordinates F) p := by
  have hs : cliffordCoordinates (fun x => F (p.1, x)) = fun x => ckCoordinates F (p.1, x) := rfl
  rw [smoothCKSpatialRightDirac, euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv
    (by rw [hs]; exact differentiableAt_slice hF)]
  simp only [ckCoordSpatialOp, hs, fderiv_slice_apply hF]

end Bridge

section Sandwich

variable {W : Set (ℝ × EuclideanPoint n)} {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}

private theorem diffAt (hW : IsOpen W) {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ ∞ Φ W) {q : ℝ × EuclideanPoint n} (hq : q ∈ W) : DifferentiableAt ℝ Φ q :=
  (hΦ.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)

/-- The coordinates of `F∂` are `D₀Φ + RΦ` on an open set where `Φ` is smooth. -/
theorem ckCoordinates_smoothCKRightDirac_eqOn (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) W) :
    EqOn (ckCoordinates (smoothCKRightDirac F))
      (fun q => 𝒯 (ckCoordinates F) q + ℛ (ckCoordinates F) q) W :=
  fun q hq => by
    simp only [ckCoordinates, smoothCKRightDirac_eq_add, map_add]
    rw [coord_smoothCKTimeDerivative (diffAt hW hF hq),
      coord_smoothCKSpatialRightDirac (diffAt hW hF hq)]

/-- **`∂F∂` in coordinates** on an open set where the coordinates `Φ` of `F` are smooth:
`D₀²Φ + R D₀Φ + L D₀Φ + L R Φ`. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKDirac_smoothCKRightDirac (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) W) {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    𝔈 (smoothCKDirac (smoothCKRightDirac F) q) = ckCoordSandwich (ckCoordinates F) q := by
  set Φ := ckCoordinates F
  have hT : ContDiffOn ℝ ∞ (𝒯 Φ) W := contDiffOn_directionalDeriv hW hF _
  have hR : ContDiffOn ℝ ∞ (ℛ Φ) W := contDiffOn_ckCoordSpatialOp hW hF
  have hH := ckCoordinates_smoothCKRightDirac_eqOn hW hF
  have hHs : ContDiffOn ℝ ∞ (ckCoordinates (smoothCKRightDirac F)) W :=
    (hT.add hR).congr hH
  rw [smoothCKDirac, map_add, coord_smoothCKTimeDerivative (diffAt hW hHs hq),
    coord_smoothCKSpatialDirac (diffAt hW hHs hq), directionalDeriv_eqOn hW hH _ hq,
    ckCoordSpatialOp_eqOn hW hH hq,
    directionalDeriv_add_apply (diffAt hW hT hq) (diffAt hW hR hq),
    ckCoordSpatialOp_add_apply (diffAt hW hT hq) (diffAt hW hR hq),
    directionalDeriv_ckCoordSpatialOp hW hF _ hq, ckCoordSandwich]
  abel

/-- On an open set where `F` is smooth, `F` is inframonogenic iff `∂F∂ = 0` in coordinates. -/
theorem ckInframonogenicOn_iff (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ (ckCoordinates F) W) :
    CKInframonogenicOn F W ↔ EqOn (ckCoordSandwich (ckCoordinates F)) 0 W := by
  refine ⟨fun h q hq => ?_, fun h => ⟨hF.of_le (by simp), fun q hq => ?_⟩⟩
  · rw [← euclideanCliffordCoordinateEquiv_smoothCKDirac_smoothCKRightDirac hW hF hq, h.2 q hq,
      map_zero, Pi.zero_apply]
  · apply (𝔈).injective
    rw [euclideanCliffordCoordinateEquiv_smoothCKDirac_smoothCKRightDirac hW hF hq, h hq,
      map_zero, Pi.zero_apply]

end Sandwich

/-! ## The recurrence for the time-Taylor coefficients -/

section Recurrence

variable {W : Set (ℝ × EuclideanPoint n)} {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}

private theorem diffAt' (hW : IsOpen W) {Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΨ : ContDiffOn ℝ ∞ Ψ W) {q : ℝ × EuclideanPoint n} (hq : q ∈ W) : DifferentiableAt ℝ Ψ q :=
  (hΨ.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)

/-- **The recurrence in time**: if `Φ` is smooth on an open `W` with `∂Φ∂ = 0` there (in
coordinates), then `D₀ᵏ⁺²Φ = −(L D₀ᵏ⁺¹Φ + R D₀ᵏ⁺¹Φ) − L R D₀ᵏΦ` on `W`. -/
theorem iterate_timeDeriv_recurrence (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hS : EqOn (ckCoordSandwich Φ) 0 W) (k : ℕ) :
    EqOn (𝒯^[k + 2] Φ) (fun q => -(ℒ (𝒯^[k + 1] Φ) q +
      ℛ (𝒯^[k + 1] Φ) q) -
        ℒ (ℛ (𝒯^[k] Φ)) q) W := by
  have hsm : ∀ j, ContDiffOn ℝ ∞ (𝒯^[j] Φ) W := fun j =>
    contDiffOn_iterate_directionalDeriv hW hΦ _ j
  induction k with
  | zero =>
    intro q hq
    have h := hS hq
    simp only [ckCoordSandwich, Pi.zero_apply] at h
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [← sub_eq_zero]
    rw [← h]
    abel
  | succ k ih =>
    intro q hq
    set Ψ₁ := 𝒯^[k + 1] Φ
    set Ψ₀ := 𝒯^[k] Φ
    have h1 := hsm (k + 1)
    have h0 := hsm k
    have hL1 : ContDiffOn ℝ ∞ (ℒ Ψ₁) W := contDiffOn_ckCoordSpatialOp hW h1
    have hR1 : ContDiffOn ℝ ∞ (ℛ Ψ₁) W := contDiffOn_ckCoordSpatialOp hW h1
    have hR0 : ContDiffOn ℝ ∞ (ℛ Ψ₀) W := contDiffOn_ckCoordSpatialOp hW h0
    have hLR0 : ContDiffOn ℝ ∞ (ℒ (ℛ Ψ₀)) W :=
      contDiffOn_ckCoordSpatialOp hW hR0
    rw [Function.iterate_succ_apply', directionalDeriv_eqOn hW ih _ hq,
      directionalDeriv_sub_apply (f := fun r => -(ℒ Ψ₁ r + ℛ Ψ₁ r)) (g := ℒ (ℛ Ψ₀))
        ((diffAt' hW hL1 hq).add (diffAt' hW hR1 hq)).neg (diffAt' hW hLR0 hq),
      directionalDeriv_neg_apply (f := fun r => ℒ Ψ₁ r + ℛ Ψ₁ r),
      directionalDeriv_add_apply (f := ℒ Ψ₁) (g := ℛ Ψ₁) (diffAt' hW hL1 hq)
        (diffAt' hW hR1 hq),
      directionalDeriv_ckCoordSpatialOp hW h1 _ hq, directionalDeriv_ckCoordSpatialOp hW h1 _ hq,
      directionalDeriv_ckCoordSpatialOp hW hR0 _ hq,
      ckCoordSpatialOp_eqOn hW (fun r hr => directionalDeriv_ckCoordSpatialOp hW h0 _ hr) hq]
    simp only [Ψ₁, Function.iterate_succ_apply']

/-- The slice `x ↦ Ψ(0, x)` as a Clifford-valued function. -/
def ckTimeZeroSlice (Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => (𝔈).symm (Ψ ((0 : ℝ), x))

theorem cliffordCoordinates_ckTimeZeroSlice
    (Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n) :
    cliffordCoordinates (ckTimeZeroSlice Ψ) = fun x => Ψ ((0 : ℝ), x) := by
  funext x
  simp [ckTimeZeroSlice]

/-- `∑ⱼ cⱼ D_{dⱼ}Ψ` at `(0, x)` is `∑ⱼ cⱼ ∂ⱼ` of the slice. -/
theorem ckCoordSpatialOp_zero_fst
    {c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n}
    {Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} {x : EuclideanPoint n}
    (hΨ : DifferentiableAt ℝ Ψ ((0 : ℝ), x)) :
    ckCoordSpatialOp c Ψ ((0 : ℝ), x) =
      ∑ j, c j (fderiv ℝ (cliffordCoordinates (ckTimeZeroSlice Ψ)) x (standardBasisVector j)) := by
  rw [cliffordCoordinates_ckTimeZeroSlice]
  simp only [ckCoordSpatialOp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun z => Ψ ((0 : ℝ), z)) = fun z => Ψ ((((0 : ℝ), x) : ℝ × EuclideanPoint n).1, z)
    from rfl, fderiv_slice_apply hΨ]

theorem differentiableAt_ckTimeZeroSlice
    {Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} {x : EuclideanPoint n}
    (hΨ : DifferentiableAt ℝ Ψ ((0 : ℝ), x)) :
    DifferentiableAt ℝ (cliffordCoordinates (ckTimeZeroSlice Ψ)) x := by
  rw [cliffordCoordinates_ckTimeZeroSlice]
  exact differentiableAt_slice (p := ((0 : ℝ), x)) hΨ

/-- **The time-Taylor coefficients satisfy the recurrence** [MPS09, p. 3]: if `Φ` is smooth on an
open `W` with `∂Φ∂ = 0` there, the slices `φₖ = D₀ᵏΦ(0, ·)` satisfy, at each `x` with `(0, x) ∈ W`,

`φₖ₊₂ = −(∂ₓφₖ₊₁ + φₖ₊₁∂ₓ) − ∂ₓ(φₖ∂ₓ)`. -/
theorem iterate_time_slice_recurrence (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hS : EqOn (ckCoordSandwich Φ) 0 W) (k : ℕ) {x : EuclideanPoint n} (hx : ((0 : ℝ), x) ∈ W) :
    ckTimeZeroSlice (𝒯^[k + 2] Φ) x =
      -(smoothDirac (ckTimeZeroSlice (𝒯^[k + 1] Φ)) x +
        smoothRightDirac (ckTimeZeroSlice (𝒯^[k + 1] Φ)) x) -
        smoothDirac (smoothRightDirac (ckTimeZeroSlice (𝒯^[k] Φ))) x := by
  have hsm : ∀ j, ContDiffOn ℝ ∞ (𝒯^[j] Φ) W := fun j =>
    contDiffOn_iterate_directionalDeriv hW hΦ _ j
  set B : Set (EuclideanPoint n) := {z | ((0 : ℝ), z) ∈ W}
  have hBo : IsOpen B := hW.preimage (continuous_const.prodMk continuous_id)
  -- the right operator of the slice of `D₀ᵏΦ` is the slice of `R D₀ᵏΦ` on `B`
  have hRB : EqOn (smoothRightDirac (ckTimeZeroSlice (𝒯^[k] Φ)))
      (ckTimeZeroSlice (ℛ (𝒯^[k] Φ))) B := fun z hz => by
    apply (𝔈).injective
    rw [euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv
      (differentiableAt_ckTimeZeroSlice (diffAt' hW (hsm k) hz)), ckTimeZeroSlice,
      LinearEquiv.apply_symm_apply, ckCoordSpatialOp_zero_fst (diffAt' hW (hsm k) hz)]
  have hLR := smoothDirac_eqOn_of_eqOn hBo hRB hx
  apply (𝔈).injective
  rw [map_sub, map_neg, map_add, hLR,
    euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv
      (differentiableAt_ckTimeZeroSlice (diffAt' hW (hsm (k + 1)) hx)),
    euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv
      (differentiableAt_ckTimeZeroSlice (diffAt' hW (hsm (k + 1)) hx)),
    euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv
      (differentiableAt_ckTimeZeroSlice
        (diffAt' hW (contDiffOn_ckCoordSpatialOp hW (hsm k)) hx)),
    ← ckCoordSpatialOp_zero_fst (diffAt' hW (hsm (k + 1)) hx),
    ← ckCoordSpatialOp_zero_fst (diffAt' hW (hsm (k + 1)) hx),
    ← ckCoordSpatialOp_zero_fst (diffAt' hW (contDiffOn_ckCoordSpatialOp hW (hsm k)) hx)]
  simp only [ckTimeZeroSlice, LinearEquiv.apply_symm_apply]
  exact iterate_timeDeriv_recurrence hW hΦ hS k hx

end Recurrence

end CliffordAnalysis
