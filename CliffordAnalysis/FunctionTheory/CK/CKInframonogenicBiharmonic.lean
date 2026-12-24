/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicSandwich

/-!
# Inframonogenic functions of `(x₀, x)` are biharmonic

[MPS09, p. 2]: as `Δ = ∂∂̄ = ∂̄∂`, an inframonogenic function satisfies `Δ²F = 0`
(`CKInframonogenicOn.biharmonic`, for `F ∈ C⁴`). In coordinates, with `L = ∂ₓ`, `R = ·∂ₓ`:
`(∂₀ − L)(∂₀ + L) = Δ = (∂₀ − R)(∂₀ + R)` (`LL = RR = −∑ₖ∂ₖ²`, the generators anticommuting), and
`∂F∂ = (∂₀ + L)(∂₀ + R)F`; so `X = (∂₀ + R)F` has `ΔX = 0`, `ΔX = (∂₀ + R)ΔF`, and `Δ²F = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "dᵢ" j:max => ((0 : ℝ), standardBasisVector (n := n) j)
local notation "𝒯" => directionalDeriv ((1 : ℝ), (0 : EuclideanPoint _))
local notation "ℒ" => ckCoordSpatialOp cliffordCoordinateMulι
local notation "ℛ" => ckCoordSpatialOp cliffordCoordinateMulιRight

/-! ## The generators anticommute -/

/-- `NⱼNₖ + NₖNⱼ = −2δⱼₖ` for right multiplication by the generators, in coordinates. -/
private theorem mulιRight_add_swap (j k : Fin n) (c : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMulιRight j (cliffordCoordinateMulιRight k c) +
        cliffordCoordinateMulιRight k (cliffordCoordinateMulιRight j c) =
      if j = k then (-2 : ℝ) • c else 0 := by
  simp only [cliffordCoordinateMulιRight, cliffordCoordMulRight_eq, LinearEquiv.symm_apply_apply,
    ← map_add, mul_assoc, ← mul_add]
  split_ifs with hjk
  · subst hjk
    have h := (standardCliffordFrame n).gen_sq j
    simp only [standardCliffordFrame_vec] at h
    rw [h, show (-1 + -1 : EuclideanCliffordAlgebra n) =
        algebraMap ℝ (EuclideanCliffordAlgebra n) (-2) by rw [map_neg, map_ofNat]; norm_num,
      ← Algebra.commutes, ← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply]
  · have h := (standardCliffordFrame n).gen_anticommute (Ne.symm hjk)
    simp only [standardCliffordFrame_vec] at h
    rw [h, mul_zero, map_zero]

/-- The double sum `∑ₖ ∑ⱼ cₖcⱼ Cₖⱼ` against a symmetric `C` is `−∑ₖ Cₖₖ` for anticommuting `c`. -/
private theorem sum_sum_of_symm
    (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hc : ∀ j k v, c j (c k v) + c k (c j v) = if j = k then (-2 : ℝ) • v else 0)
    (C : Fin n → Fin n → EuclideanCliffordCoordinates n) (hC : ∀ j k, C j k = C k j) :
    ∑ k, ∑ j, c k (c j (C k j)) = -∑ k, C k k := by
  set T := ∑ k, ∑ j, c k (c j (C k j))
  have hT : T = ∑ k, ∑ j, c j (c k (C k j)) := by
    simp only [T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hC]
  have h2 : T + T = (-2 : ℝ) • ∑ k, C k k := by
    conv_lhs => arg 2; rw [hT]
    simp only [T, ← Finset.sum_add_distrib, hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have : (2 : ℝ) • T = (2 : ℝ) • -∑ k, C k k := by
    rw [two_smul, h2, smul_neg, neg_smul]
  exact smul_right_injective _ two_ne_zero this

/-! ## The calculus at finite regularity -/

variable {W : Set (ℝ × EuclideanPoint n)}

private theorem cdd {k : ℕ} (hW : IsOpen W)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ (k + 1 : ℕ) Φ W) (v : ℝ × EuclideanPoint n) :
    ContDiffOn ℝ k (directionalDeriv v Φ) W :=
  (hΦ.fderiv_of_isOpen hW (by push_cast; exact le_rfl)).clm_apply contDiffOn_const

private theorem cS {k : ℕ} (hW : IsOpen W)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ (k + 1 : ℕ) Φ W)
    (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) :
    ContDiffOn ℝ k (ckCoordSpatialOp c Φ) W :=
  ContDiffOn.sum fun j _ => (c j).contDiff.comp_contDiffOn (cdd hW hΦ _)

private theorem dAt {k : ℕ} (hW : IsOpen W)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ (k + 1 : ℕ) Φ W) {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    DifferentiableAt ℝ Φ q :=
  (hΦ.contDiffAt (hW.mem_nhds hq)).differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)

/-- `∂ᵥ` commutes with a constant-coefficient spatial operator on `C²` functions. -/
private theorem ddS (hW : IsOpen W)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hΦ : ContDiffOn ℝ (1 + 1 : ℕ) Φ W)
    (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (v : ℝ × EuclideanPoint n) {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    directionalDeriv v (ckCoordSpatialOp c Φ) q = ckCoordSpatialOp c (directionalDeriv v Φ) q := by
  have hΦq : ContDiffAt ℝ 2 Φ q := hΦ.contDiffAt (hW.mem_nhds hq)
  have hdd : ∀ w, DifferentiableAt ℝ (directionalDeriv w Φ) q := fun w =>
    dAt (k := 0) hW (cdd hW hΦ w) hq
  rw [show ckCoordSpatialOp c Φ = fun r => ∑ j ∈ Finset.univ, c j (directionalDeriv (dᵢ j) Φ r)
      from rfl, directionalDeriv_sum_apply (f := fun j r => c j (directionalDeriv (dᵢ j) Φ r)) _
      (fun j _ => (c j).differentiableAt.comp q (hdd _))]
  simp only [ckCoordSpatialOp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [directionalDeriv_clm_apply (c j) (hdd _), directionalDeriv_comm hΦq]

/-- `∂F∂` in coordinates for `F` of class `C²` on an open set. -/
private theorem coord_sandwich {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hW : IsOpen W) (hF : ContDiffOn ℝ (1 + 1 : ℕ) (ckCoordinates F) W)
    {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    𝔈 (smoothCKDirac (smoothCKRightDirac F) q) = ckCoordSandwich (ckCoordinates F) q := by
  set Φ := ckCoordinates F
  have hT : ContDiffOn ℝ (0 + 1 : ℕ) (𝒯 Φ) W := cdd hW hF _
  have hR : ContDiffOn ℝ (0 + 1 : ℕ) (ℛ Φ) W := cS hW hF _
  have hH : EqOn (ckCoordinates (smoothCKRightDirac F)) (fun r => 𝒯 Φ r + ℛ Φ r) W :=
    fun r hr => by
      simp only [ckCoordinates, smoothCKRightDirac_eq_add, map_add]
      rw [coord_smoothCKTimeDerivative (dAt hW hF hr), coord_smoothCKSpatialRightDirac (dAt hW hF hr)]
  have hHs : ContDiffOn ℝ (0 + 1 : ℕ) (ckCoordinates (smoothCKRightDirac F)) W :=
    (hT.add hR).congr hH
  rw [smoothCKDirac, map_add, coord_smoothCKTimeDerivative (dAt hW hHs hq),
    coord_smoothCKSpatialDirac (dAt hW hHs hq), directionalDeriv_eqOn hW hH _ hq,
    ckCoordSpatialOp_eqOn hW hH hq,
    directionalDeriv_add_apply (dAt hW hT hq) (dAt hW hR hq),
    ckCoordSpatialOp_add_apply (dAt hW hT hq) (dAt hW hR hq), ddS hW hF _ _ hq, ckCoordSandwich]
  abel

/-! ## The Laplacian in coordinates -/

/-- `Δ = ∂₀² + ∑ₖ ∂ₖ²` in coordinates. -/
private def lap (Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n) :
    ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun q => 𝒯 (𝒯 Φ) q + ∑ k, directionalDeriv (dᵢ k) (directionalDeriv (dᵢ k) Φ) q

/-- `S(SΦ) = −∑ₖ∂ₖ²Φ` for a spatial operator with anticommuting coefficients. -/
private theorem spatial_sq (hW : IsOpen W)
    (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hc : ∀ j k v, c j (c k v) + c k (c j v) = if j = k then (-2 : ℝ) • v else 0)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hΦ : ContDiffOn ℝ (1 + 1 : ℕ) Φ W)
    {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    ckCoordSpatialOp c (ckCoordSpatialOp c Φ) q =
      -∑ k, directionalDeriv (dᵢ k) (directionalDeriv (dᵢ k) Φ) q := by
  have hdd : ∀ j, DifferentiableAt ℝ (directionalDeriv (dᵢ j) Φ) q := fun j =>
    dAt (k := 0) hW (cdd hW hΦ _) hq
  have hΦq : ContDiffAt ℝ 2 Φ q := hΦ.contDiffAt (hW.mem_nhds hq)
  have key : ckCoordSpatialOp c (ckCoordSpatialOp c Φ) q =
      ∑ j, ∑ k, c j (c k (directionalDeriv (dᵢ j) (directionalDeriv (dᵢ k) Φ) q)) := by
    simp only [ckCoordSpatialOp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ckCoordSpatialOp c Φ = fun r => ∑ k, c k (directionalDeriv (dᵢ k) Φ r) from rfl,
      directionalDeriv_sum_apply (f := fun k r => c k (directionalDeriv (dᵢ k) Φ r)) _
        (fun k _ => (c k).differentiableAt.comp q (hdd k)), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [directionalDeriv_clm_apply (c k) (hdd k)]
  rw [key]
  exact sum_sum_of_symm c hc _ fun j k => directionalDeriv_comm hΦq _ _

/-- `(∂₀ − S)(∂₀ + S)Φ = ΔΦ`: so `ΔΦ = 0` where `∂₀Φ + SΦ = 0`, `Φ` of class `C²`. -/
private theorem lap_eq_zero (hW : IsOpen W)
    (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hc : ∀ j k v, c j (c k v) + c k (c j v) = if j = k then (-2 : ℝ) • v else 0)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hΦ : ContDiffOn ℝ (1 + 1 : ℕ) Φ W)
    (h : EqOn (fun q => 𝒯 Φ q + ckCoordSpatialOp c Φ q) 0 W) : EqOn (lap Φ) 0 W := by
  have hT : EqOn (𝒯 Φ) (fun q => -ckCoordSpatialOp c Φ q) W := fun q hq =>
    eq_neg_of_add_eq_zero_left (h hq)
  intro q hq
  simp only [lap, Pi.zero_apply]
  rw [directionalDeriv_eqOn hW hT _ hq, directionalDeriv_neg_apply (f := ckCoordSpatialOp c Φ),
    ddS hW hΦ _ _ hq, ckCoordSpatialOp_eqOn hW hT hq,
    ckCoordSpatialOp_neg_apply, spatial_sq hW c hc hΦ hq]
  abel

private theorem contDiffOn_lap {k : ℕ} (hW : IsOpen W)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ (k + 1 + 1 : ℕ) Φ W) : ContDiffOn ℝ k (lap Φ) W :=
  (cdd hW (cdd hW hΦ _) _).add (ContDiffOn.sum fun _ _ => cdd hW (cdd hW hΦ _) _)

/-- `Δ` commutes with `∂₀ + R` on `C⁴` functions. -/
private theorem lap_timeOp_add_right (hW : IsOpen W)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ (2 + 1 + 1 : ℕ) Φ W) :
    EqOn (lap fun q => 𝒯 Φ q + ℛ Φ q) (fun q => 𝒯 (lap Φ) q + ℛ (lap Φ) q) W := by
  have hΦ3 : ContDiffOn ℝ (2 + 1 : ℕ) Φ W := hΦ.of_le (by norm_num)
  have hΦ2 : ContDiffOn ℝ (1 + 1 : ℕ) Φ W := hΦ.of_le (by norm_num)
  have hT : ContDiffOn ℝ (2 + 1 : ℕ) (𝒯 Φ) W := cdd hW hΦ _
  have hR : ContDiffOn ℝ (2 + 1 : ℕ) (ℛ Φ) W := cS hW hΦ _
  have hdir : ∀ v {Ψ Θ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n},
      ContDiffOn ℝ (2 + 1 : ℕ) Ψ W → ContDiffOn ℝ (2 + 1 : ℕ) Θ W →
        EqOn (directionalDeriv v fun q => Ψ q + Θ q)
          (fun q => directionalDeriv v Ψ q + directionalDeriv v Θ q) W :=
    fun v Ψ Θ hΨ hΘ q hq => directionalDeriv_add_apply (dAt hW hΨ hq) (dAt hW hΘ hq) v
  have hdd : ∀ v w {Ψ Θ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n},
      ContDiffOn ℝ (2 + 1 : ℕ) Ψ W → ContDiffOn ℝ (2 + 1 : ℕ) Θ W →
        EqOn (directionalDeriv w (directionalDeriv v fun q => Ψ q + Θ q))
          (fun q => directionalDeriv w (directionalDeriv v Ψ) q +
            directionalDeriv w (directionalDeriv v Θ) q) W := fun v w Ψ Θ hΨ hΘ q hq => by
    rw [directionalDeriv_eqOn hW (hdir v hΨ hΘ) _ hq]
    exact directionalDeriv_add_apply (dAt hW (cdd hW hΨ _) hq) (dAt hW (cdd hW hΘ _) hq) w
  have hcT : ∀ v w, EqOn (directionalDeriv w (directionalDeriv v (𝒯 Φ)))
      (𝒯 (directionalDeriv w (directionalDeriv v Φ))) W := fun v w q hq => by
    have h1 : EqOn (directionalDeriv v (𝒯 Φ)) (𝒯 (directionalDeriv v Φ)) W := fun r hr =>
      directionalDeriv_comm ((hΦ2.contDiffAt (hW.mem_nhds hr))) _ _
    rw [directionalDeriv_eqOn hW h1 _ hq]
    exact directionalDeriv_comm ((cdd hW hΦ3 v).contDiffAt (hW.mem_nhds hq)) _ _
  have hcR : ∀ v w, EqOn (directionalDeriv w (directionalDeriv v (ℛ Φ)))
      (ℛ (directionalDeriv w (directionalDeriv v Φ))) W := fun v w q hq => by
    rw [directionalDeriv_eqOn hW (fun r hr => ddS hW hΦ2 _ v hr) _ hq,
      ddS hW (cdd hW hΦ3 v) _ w hq]
  intro q hq
  simp only [lap]
  rw [hdd _ _ hT hR hq, Finset.sum_congr rfl fun _ _ => hdd _ _ hT hR hq]
  beta_reduce
  rw [hcT _ _ hq, hcR _ _ hq, Finset.sum_congr rfl fun _ _ => by rw [hcT _ _ hq, hcR _ _ hq]]
  have hTT : ContDiffOn ℝ (0 + 1 + 1 : ℕ) (𝒯 (𝒯 Φ)) W := cdd hW (cdd hW hΦ _) _
  have hKK : ∀ k, ContDiffOn ℝ (0 + 1 + 1 : ℕ)
      (directionalDeriv (dᵢ k) (directionalDeriv (dᵢ k) Φ)) W :=
    fun k => cdd hW (cdd hW hΦ _) _
  rw [show lap Φ =
      fun q => 𝒯 (𝒯 Φ) q + ∑ k ∈ Finset.univ, directionalDeriv (dᵢ k) (directionalDeriv (dᵢ k) Φ) q
      from rfl,
    directionalDeriv_add_apply (dAt hW hTT hq) (DifferentiableAt.fun_sum fun k _ => dAt hW (hKK k) hq),
    ckCoordSpatialOp_add_apply (dAt hW hTT hq) (DifferentiableAt.fun_sum fun k _ => dAt hW (hKK k) hq),
    directionalDeriv_sum_apply _ (fun k _ => dAt hW (hKK k) hq)]
  have hS : ckCoordSpatialOp cliffordCoordinateMulιRight
      (fun q => ∑ k ∈ Finset.univ, directionalDeriv (dᵢ k) (directionalDeriv (dᵢ k) Φ) q) q =
      ∑ k, ℛ (directionalDeriv (dᵢ k) (directionalDeriv (dᵢ k) Φ)) q := by
    simp only [ckCoordSpatialOp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [directionalDeriv_sum_apply _ (fun k _ => dAt hW (hKK k) hq), map_sum]
  rw [hS, Finset.sum_add_distrib]
  abel

/-! ## The Laplacian of `ℝ^{m+1}` -/

/-- **`Δ` in coordinates**: on an open set where `F` is `C²`, the coordinates of
`ΔF = ∂₀²F + ΔₓF` are `∂₀²Φ + ∑ₖ ∂ₖ²Φ`. -/
private theorem coord_smoothCKLaplacian (hW : IsOpen W)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ (1 + 1 : ℕ) (ckCoordinates F) W) {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    𝔈 (smoothCKLaplacian F q) = lap (ckCoordinates F) q := by
  set Φ := ckCoordinates F
  have hTF : EqOn (ckCoordinates (smoothCKTimeDerivative F)) (𝒯 Φ) W := fun r hr =>
    coord_smoothCKTimeDerivative (dAt hW hF hr)
  have hTs : ContDiffOn ℝ (0 + 1 : ℕ) (ckCoordinates (smoothCKTimeDerivative F)) W :=
    (cdd hW hF _).congr hTF
  set S : Set (EuclideanPoint n) := {x | (q.1, x) ∈ W}
  have hSo : IsOpen S := hW.preimage (continuous_const.prodMk continuous_id)
  have hqS : q.2 ∈ S := hq
  have hsl : CliffordContDiffOn 2 (fun x => F (q.1, x)) S :=
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => hx
  rw [smoothCKLaplacian, map_add, coord_smoothCKTimeDerivative (dAt hW hTs hq),
    directionalDeriv_eqOn hW hTF _ hq,
    euclideanCliffordCoordinateEquiv_smoothLaplacian_eq_sum_fderiv hSo hsl hqS]
  simp only [lap]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcs : cliffordCoordinates (fun x => F (q.1, x)) = fun x => Φ (q.1, x) := rfl
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (cliffordCoordinates fun x => F (q.1, x))) q.2 := by
    rw [hcs]
    exact ((hsl.contDiffAt (hSo.mem_nhds hqS)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  rw [fderiv_fderiv_apply_eq_fderiv hd2, hcs]
  have hev : (fun z => fderiv ℝ (fun x => Φ (q.1, x)) z (standardBasisVector k)) =ᶠ[𝓝 q.2]
      fun z => directionalDeriv (dᵢ k) Φ (q.1, z) := by
    filter_upwards [hSo.mem_nhds hqS] with z hz
    exact fderiv_slice_apply (p := (q.1, z)) (dAt hW hF hz) _
  rw [hev.fderiv_eq]
  exact fderiv_slice_apply (p := q) (dAt (k := 0) hW (cdd hW hF _) hq) _

/-- **[MPS09, p. 2]: inframonogenic functions are biharmonic**, `Δ²F = 0`, for `F` of class `C⁴`
on an open `U`. -/
theorem CKInframonogenicOn.biharmonic {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 (ckCoordinates F) U)
    (hF : CKInframonogenicOn F U) : ∀ p ∈ U, smoothCKLaplacian (smoothCKLaplacian F) p = 0 := by
  set Φ := ckCoordinates F
  have hs : ContDiffOn ℝ (2 + 1 + 1 : ℕ) Φ U := h4
  have hs3 : ContDiffOn ℝ (2 + 1 : ℕ) Φ U := hs.of_le (by norm_num)
  have hs2 : ContDiffOn ℝ (1 + 1 : ℕ) Φ U := hs.of_le (by norm_num)
  have hT : ContDiffOn ℝ (1 + 1 : ℕ) (𝒯 Φ) U := cdd hU hs3 _
  have hR : ContDiffOn ℝ (1 + 1 : ℕ) (ℛ Φ) U := cS hU hs3 _
  have hX : ContDiffOn ℝ (1 + 1 : ℕ) (fun q => 𝒯 Φ q + ℛ Φ q) U := hT.add hR
  have hS : EqOn (ckCoordSandwich Φ) 0 U := fun q hq => by
    rw [Pi.zero_apply, ← coord_sandwich hU hs2 hq, hF.2 q hq, map_zero]
  have hLX : EqOn (fun q => 𝒯 (fun q => 𝒯 Φ q + ℛ Φ q) q + ℒ (fun q => 𝒯 Φ q + ℛ Φ q) q) 0 U :=
    fun q hq => by
      have h := hS hq
      simp only [ckCoordSandwich, Pi.zero_apply] at h
      simp only [Pi.zero_apply]
      rw [directionalDeriv_add_apply (dAt hU hT hq) (dAt hU hR hq),
        ckCoordSpatialOp_add_apply (dAt hU hT hq) (dAt hU hR hq), ddS hU hs2 _ _ hq]
      rw [← h]
      abel
  have hlapX := lap_eq_zero hU _ (fun j k v => cliffordCoordinateMulι_add_swap j k v) hX hLX
  have hY : EqOn (fun q => 𝒯 (lap Φ) q + ℛ (lap Φ) q) 0 U := fun q hq => by
    rw [← lap_timeOp_add_right hU hs hq]
    exact hlapX hq
  have hlapY := lap_eq_zero hU _ (fun j k v => mulιRight_add_swap j k v) (contDiffOn_lap hU hs) hY
  have hcoord : EqOn (ckCoordinates (smoothCKLaplacian F)) (lap Φ) U := fun q hq =>
    coord_smoothCKLaplacian hU hs2 hq
  have hLs : ContDiffOn ℝ (1 + 1 : ℕ) (ckCoordinates (smoothCKLaplacian F)) U :=
    (contDiffOn_lap hU hs).congr hcoord
  intro p hp
  apply (𝔈).injective
  rw [coord_smoothCKLaplacian hU hLs hp, map_zero]
  have h1 : lap (ckCoordinates (smoothCKLaplacian F)) p = lap (lap Φ) p := by
    simp only [lap]
    rw [directionalDeriv_eqOn hU (directionalDeriv_eqOn hU hcoord _) _ hp]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [directionalDeriv_eqOn hU (directionalDeriv_eqOn hU hcoord _) _ hp]
  rw [h1]
  exact hlapY hp

end CliffordAnalysis
