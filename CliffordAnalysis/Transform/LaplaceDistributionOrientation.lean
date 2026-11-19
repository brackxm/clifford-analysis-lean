/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceDistributionMonogenic

/-!
# The orientation of a tempered distribution

[BDS82, 31.16, pp. 263–264]: for `T ∈ S*_(l)(ℝᵐ; A)` vanishing in `B̊(0, R)` the source puts
`L₊T = LT` on `ℝ^{m+1}_+` and `0` on `ℝ^{m+1}_-`, `L₋T` the reverse, both left monogenic with
`LT = L₊T + L₋T`; through Theorem 31.12 it obtains `P±T` with `LP±T = L±T`, `P±² = P±`,
`P₊ + P₋ = 1`, `P₊P₋ = P₋P₊ = 0`, and states `P±T = (2|t|)⁻¹ (|t| ∓ ∑ⱼ S₁ ⋯ Sⱼ₋₁ tⱼ) T`, the
orientation operators `P± = ½(1 ∓ Ω)` (`orientationUpper`, `orientationLower`,
`Transform/LaplaceOrientation.lean`). Here `P±T` is defined by that formula, and the identities are
proved directly:

* `orientationOp_comp_linearMap`, `orientationUpper_comp_linearMap`,
  `orientationLower_comp_linearMap` — `Ω`, `P±` commute with linear maps;
  `orientationOp_congr`, `orientationUpper_congr`, `orientationLower_congr` — functions equal on
  `|s| ≥ r` have equal `Ω`, `P±` there, the reflections `S₁ ⋯ Sⱼ₋₁` preserving `|t|`;
* `contDiffAt_orientationOp`, `contDiff_cutoff_smul_orientationUpper`,
  `contDiff_cutoff_smul_orientationLower` — `β P±w` is smooth for `w` smooth and `β` a cut-off
  vanishing near the origin;
* `orientationUpper_cliffordExpUpper`, `orientationLower_cliffordExpUpper`,
  `orientationUpper_cliffordExpLower`, `orientationLower_cliffordExpLower` — `P₊E₂ = E₂`,
  `P₋E₂ = 0`, `P₊E₁ = 0`, `P₋E₁ = E₁` off the origin;
* `orientationUpperDist`, `orientationLowerDist` — **`⟨P±T, w⟩ = ⟨T, β P±w⟩`**, `P±` self-adjoint
  (`integral_orientationOp_comm`), `β` a cut-off equal to `1` on `|t| ≥ r`, `r < R`;
* `eq_of_eqOn_euclideanNorm_ge`, `ne_zero_of_cutoff_eq_one` — `T` vanishing in `B(0, R)` sees
  only `|t| ≥ r`;
* `orientationUpperDist_add_orientationLowerDist`, `orientationUpperDist_orientationUpperDist`,
  `orientationLowerDist_orientationLowerDist`, `orientationUpperDist_orientationLowerDist`,
  `orientationLowerDist_orientationUpperDist` — **`P₊ + P₋ = 1`, `P±² = P±`,
  `P₊P₋ = P₋P₊ = 0`** on `T`;
* `cliffordLaplaceUpperDist_orientationUpperDist`, `cliffordLaplaceLowerDist_orientationUpperDist`,
  `cliffordLaplaceUpperDist_orientationLowerDist`, `cliffordLaplaceLowerDist_orientationLowerDist`
  — **`L(P₊T) = LT` and `L(P₋T) = 0` on `x₀ > 0`, `L(P₊T) = 0` and `L(P₋T) = LT` on `x₀ < 0`**,
  so `LP±T = L±T`;
* `cliffordLaplacePlusDist`, `cliffordLaplaceMinusDist`,
  `cliffordLaplacePlusDist_add_cliffordLaplaceMinusDist`,
  `smoothCKMonogenicOnNhd_cliffordLaplacePlusDist`,
  `smoothCKMonogenicOnNhd_cliffordLaplaceMinusDist` — **`L±T`, left monogenic off `x₀ = 0`, with
  `LT = L₊T + L₋T`**.

## Deviations from the source

* `T` acts on smooth functions in Clifford coordinates; for the identities only
  `T(w₁ − w₂) = T w₁ − T w₂` on smooth functions and "`T = 0` in `B̊(0, R)`" (`T w = 0` for smooth
  `w` vanishing on `|t| ≥ r`, some `r < R`) are used, for the monogenicity of `L±T` the hypotheses
  of `smoothCKMonogenicOnNhd_cliffordLaplaceUpperDist`.
* The source obtains `P±T` from `L±T` by Theorem 31.12 and then states the formula; here `P±T` is
  defined by the formula, with a cut-off `β` making `β P±w` smooth (`P±w` is singular at the
  origin, where `T` vanishes), and `LP±T = L±T` and the projection identities are proved from
  `ΩE₂ = −E₂`, `ΩE₁ = E₁` and `Ω² = 1` off the origin. That `P±T` is tempered, and its
  uniqueness through 31.12, are not formalized. The source's illustrations for `m = 1, 2` and the
  comparison with the cartesian Laplace transform are not reproduced; for functions see
  `Transform/LaplaceOrientation.lean`.
* `L±T` take the value `0` on `x₀ = 0`, a convention.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The orientation operator off a ball -/

section Operator

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `Ω` commutes with linear maps. -/
theorem orientationOp_comp_linearMap {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    (f : V →ₗ[ℝ] V') (u : EuclideanPoint n → V) (t : EuclideanPoint n) :
    orientationOp (fun s => f (u s)) t = f (orientationOp u t) := by
  simp only [orientationOp, map_smul, map_sum]

/-- `Ωu(t)` depends only on `u` on the sphere `|s| = |t|`: functions equal on `|s| ≥ r` have
equal `Ω` there. -/
theorem orientationOp_congr {u v : EuclideanPoint n → V} {r : ℝ}
    (h : ∀ s, r ≤ euclideanNorm s → u s = v s) {t : EuclideanPoint n} (ht : r ≤ euclideanNorm t) :
    orientationOp u t = orientationOp v t := by
  simp only [orientationOp]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h _ (by rw [euclideanNorm_reflectBefore]; exact ht)]

theorem orientationUpper_congr {u v : EuclideanPoint n → V} {r : ℝ}
    (h : ∀ s, r ≤ euclideanNorm s → u s = v s) {t : EuclideanPoint n} (ht : r ≤ euclideanNorm t) :
    orientationUpper u t = orientationUpper v t := by
  simp only [orientationUpper, Pi.smul_apply, Pi.sub_apply, h t ht, orientationOp_congr h ht]

theorem orientationLower_congr {u v : EuclideanPoint n → V} {r : ℝ}
    (h : ∀ s, r ≤ euclideanNorm s → u s = v s) {t : EuclideanPoint n} (ht : r ≤ euclideanNorm t) :
    orientationLower u t = orientationLower v t := by
  simp only [orientationLower, Pi.smul_apply, Pi.add_apply, h t ht, orientationOp_congr h ht]

end Operator

/-- `Ωu` is smooth off the origin for `u` smooth. -/
theorem contDiffAt_orientationOp {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) {t : EuclideanPoint n} (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ (orientationOp u) t := by
  have hs : ContDiff ℝ ∞ fun t : EuclideanPoint n => ∑ j, t j • u (reflectBefore j t) :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ (fun _ => ℝ) j).smul (hu.comp (contDiff_coordReflect _))
  exact ((contDiffAt_euclideanNorm ht).inv (euclideanNorm_ne_zero ht)).smul hs.contDiffAt

/-- `β P₊u` is smooth for `u` smooth and `β` a smooth cut-off vanishing near the origin. -/
theorem contDiff_cutoff_smul_orientationUpper {β : EuclideanPoint n → ℝ} (hβ : ContDiff ℝ ∞ β)
    {ρ : ℝ} (hρ : 0 < ρ) (hβ0 : ∀ t, euclideanNorm t ≤ ρ → β t = 0)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun t => β t • orientationUpper u t :=
  contDiff_cutoff_smul_of_contDiffAt hβ hρ hβ0 fun t ht => by
    show ContDiffAt ℝ ∞ (fun t => (1 / 2 : ℝ) • (u t - orientationOp u t)) t
    exact (hu.contDiffAt.sub (contDiffAt_orientationOp hu ht)).const_smul _

/-- `β P₋u` is smooth for `u` smooth and `β` a smooth cut-off vanishing near the origin. -/
theorem contDiff_cutoff_smul_orientationLower {β : EuclideanPoint n → ℝ} (hβ : ContDiff ℝ ∞ β)
    {ρ : ℝ} (hρ : 0 < ρ) (hβ0 : ∀ t, euclideanNorm t ≤ ρ → β t = 0)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun t => β t • orientationLower u t :=
  contDiff_cutoff_smul_of_contDiffAt hβ hρ hβ0 fun t ht => by
    show ContDiffAt ℝ ∞ (fun t => (1 / 2 : ℝ) • (u t + orientationOp u t)) t
    exact (hu.contDiffAt.add (contDiffAt_orientationOp hu ht)).const_smul _

/-! ## The orientation of `T` -/

/-- **The orientation projections of a distribution** [BDS82, 31.16, p. 263]:
`⟨P₊T, w⟩ = ⟨T, β P₊w⟩`, `P₊ = ½(1 − Ω)` self-adjoint (`integral_orientationOp_comm`), the
cut-off `β` (`0` near the origin, `1` off a ball inside the one where `T` vanishes) making
`β P₊w` smooth. -/
def orientationUpperDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (β : EuclideanPoint n → ℝ) (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanCliffordCoordinates n :=
  T fun t => β t • orientationUpper w t

/-- `⟨P₋T, w⟩ = ⟨T, β P₋w⟩`. -/
def orientationLowerDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (β : EuclideanPoint n → ℝ) (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanCliffordCoordinates n :=
  T fun t => β t • orientationLower w t

/-- `P₊` and `P₋` commute with linear maps. -/
theorem orientationUpper_comp_linearMap {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (f : V →ₗ[ℝ] V') (u : EuclideanPoint n → V)
    (t : EuclideanPoint n) :
    orientationUpper (fun s => f (u s)) t = f (orientationUpper u t) := by
  simp only [orientationUpper, Pi.smul_apply, Pi.sub_apply, orientationOp_comp_linearMap,
    map_smul, map_sub]

theorem orientationLower_comp_linearMap {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (f : V →ₗ[ℝ] V') (u : EuclideanPoint n → V)
    (t : EuclideanPoint n) :
    orientationLower (fun s => f (u s)) t = f (orientationLower u t) := by
  simp only [orientationLower, Pi.smul_apply, Pi.add_apply, orientationOp_comp_linearMap,
    map_smul, map_add]

/-- **`P₊E₂ = E₂`** off the origin, `ΩE₂ = −E₂`. -/
theorem orientationUpper_cliffordExpUpper (p : ℝ × EuclideanPoint n) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationUpper (fun s => cliffordExpUpper s p) t = cliffordExpUpper t p := by
  simp only [orientationUpper, Pi.smul_apply, Pi.sub_apply, orientationOp_cliffordExpUpper p ht]
  module

/-- **`P₋E₂ = 0`** off the origin. -/
theorem orientationLower_cliffordExpUpper (p : ℝ × EuclideanPoint n) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationLower (fun s => cliffordExpUpper s p) t = 0 := by
  simp only [orientationLower, Pi.smul_apply, Pi.add_apply, orientationOp_cliffordExpUpper p ht,
    add_neg_cancel, smul_zero]

/-- **`P₊E₁ = 0`** off the origin, `ΩE₁ = E₁`. -/
theorem orientationUpper_cliffordExpLower (p : ℝ × EuclideanPoint n) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationUpper (fun s => cliffordExpLower s p) t = 0 := by
  simp only [orientationUpper, Pi.smul_apply, Pi.sub_apply, orientationOp_cliffordExpLower p ht,
    sub_self, smul_zero]

/-- **`P₋E₁ = E₁`** off the origin. -/
theorem orientationLower_cliffordExpLower (p : ℝ × EuclideanPoint n) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationLower (fun s => cliffordExpLower s p) t = cliffordExpLower t p := by
  simp only [orientationLower, Pi.smul_apply, Pi.add_apply, orientationOp_cliffordExpLower p ht]
  module

section Support

variable {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
  (hsub : ∀ w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w₁ →
    ContDiff ℝ ∞ w₂ → T (w₁ - w₂) = T w₁ - T w₂)
  {R : ℝ} (hsupp : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w →
    ∀ r < R, (∀ t, r ≤ euclideanNorm t → w t = 0) → T w = 0)
include hsub hsupp

/-- **`T` vanishing in `B(0, R)` sees only `|t| ≥ r`, `r < R`**: smooth functions equal there have
the same image. -/
theorem eq_of_eqOn_euclideanNorm_ge {w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) {r : ℝ} (hr : r < R)
    (h : ∀ t, r ≤ euclideanNorm t → w₁ t = w₂ t) : T w₁ = T w₂ := by
  have hz := hsupp (w₁ - w₂) (h₁.sub h₂) r hr fun t ht => by
    rw [Pi.sub_apply, h t ht, sub_self]
  rw [hsub _ _ h₁ h₂] at hz
  exact sub_eq_zero.1 hz

@[deprecated (since := "2026-11-18")] alias eq_of_eqOn_euclideanAbs_ge :=
  eq_of_eqOn_euclideanNorm_ge

variable {β : EuclideanPoint n → ℝ} (hβ : ContDiff ℝ ∞ β) {ρ : ℝ} (hρ : 0 < ρ)
  (hβ0 : ∀ t, euclideanNorm t ≤ ρ → β t = 0) {r : ℝ} (hr : r < R)
  (hβ1 : ∀ t, r ≤ euclideanNorm t → β t = 1)
include hβ hρ hβ0 hr hβ1

omit hsub hsupp hβ hr in
theorem ne_zero_of_cutoff_eq_one {t : EuclideanPoint n} (ht : r ≤ euclideanNorm t) : t ≠ 0 := by
  rintro rfl
  have h1 := hβ1 0 ht
  rw [hβ0 0 (by simp [euclideanNorm, euclideanNormSq, hρ.le])] at h1
  exact zero_ne_one h1

/-- **`P₊T + P₋T = T`** [BDS82, 31.16, p. 263]. -/
theorem orientationUpperDist_add_orientationLowerDist
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w) :
    orientationUpperDist T β w + orientationLowerDist T β w = T w := by
  have hPu := contDiff_cutoff_smul_orientationUpper hβ hρ hβ0 hw
  have hPl := contDiff_cutoff_smul_orientationLower hβ hρ hβ0 hw
  have hsum := hsub ((fun t => β t • orientationUpper w t) + fun t => β t • orientationLower w t)
    (fun t => β t • orientationLower w t) (hPu.add hPl) hPl
  rw [add_sub_cancel_right] at hsum
  unfold orientationUpperDist orientationLowerDist
  rw [hsum, sub_add_cancel]
  refine eq_of_eqOn_euclideanNorm_ge hsub hsupp (hPu.add hPl) hw hr fun t ht => ?_
  rw [Pi.add_apply, hβ1 t ht, one_smul, one_smul]
  exact congrFun (orientationUpper_add_orientationLower w) t

/-- **`P₊²T = P₊T`** [BDS82, 31.16, p. 263]. -/
theorem orientationUpperDist_orientationUpperDist
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w) :
    orientationUpperDist (orientationUpperDist T β) β w = orientationUpperDist T β w := by
  have h₁ := contDiff_cutoff_smul_orientationUpper hβ hρ hβ0 hw
  refine eq_of_eqOn_euclideanNorm_ge hsub hsupp
    (contDiff_cutoff_smul_orientationUpper hβ hρ hβ0 h₁) h₁ hr fun t ht => ?_
  rw [hβ1 t ht, one_smul, one_smul, orientationUpper_congr (fun s hs => by
    rw [hβ1 s hs, one_smul]) ht,
    orientationUpper_orientationUpper _ (ne_zero_of_cutoff_eq_one hρ hβ0 hβ1 ht)]

/-- **`P₋²T = P₋T`** [BDS82, 31.16, p. 263]. -/
theorem orientationLowerDist_orientationLowerDist
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w) :
    orientationLowerDist (orientationLowerDist T β) β w = orientationLowerDist T β w := by
  have h₁ := contDiff_cutoff_smul_orientationLower hβ hρ hβ0 hw
  refine eq_of_eqOn_euclideanNorm_ge hsub hsupp
    (contDiff_cutoff_smul_orientationLower hβ hρ hβ0 h₁) h₁ hr fun t ht => ?_
  rw [hβ1 t ht, one_smul, one_smul, orientationLower_congr (fun s hs => by
    rw [hβ1 s hs, one_smul]) ht,
    orientationLower_orientationLower _ (ne_zero_of_cutoff_eq_one hρ hβ0 hβ1 ht)]

omit hsub in
/-- **`P₊P₋T = 0`** [BDS82, 31.16, p. 263]: `⟨P₊P₋T, w⟩ = ⟨T, β P₋(β P₊w)⟩` and
`P₋P₊ = 0` off the origin. -/
theorem orientationUpperDist_orientationLowerDist
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w) :
    orientationUpperDist (orientationLowerDist T β) β w = 0 := by
  have h₁ := contDiff_cutoff_smul_orientationUpper hβ hρ hβ0 hw
  refine hsupp _ (contDiff_cutoff_smul_orientationLower hβ hρ hβ0 h₁) r hr fun t ht => ?_
  rw [hβ1 t ht, one_smul, orientationLower_congr (fun s hs => by
    rw [hβ1 s hs, one_smul]) ht,
    orientationLower_orientationUpper _ (ne_zero_of_cutoff_eq_one hρ hβ0 hβ1 ht)]

omit hsub in
/-- **`P₋P₊T = 0`** [BDS82, 31.16, p. 263]. -/
theorem orientationLowerDist_orientationUpperDist
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w) :
    orientationLowerDist (orientationUpperDist T β) β w = 0 := by
  have h₁ := contDiff_cutoff_smul_orientationLower hβ hρ hβ0 hw
  refine hsupp _ (contDiff_cutoff_smul_orientationUpper hβ hρ hβ0 h₁) r hr fun t ht => ?_
  rw [hβ1 t ht, one_smul, orientationUpper_congr (fun s hs => by
    rw [hβ1 s hs, one_smul]) ht,
    orientationUpper_orientationLower _ (ne_zero_of_cutoff_eq_one hρ hβ0 hβ1 ht)]

variable {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ' : ℝ} (hρ' : 0 < ρ')
  (hα0 : ∀ t, euclideanNorm t ≤ ρ' → α t = 0) (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1)
include hα hρ' hα0 hα1

/-- **`L(P₊T) = LT` on `x₀ > 0`** [BDS82, 31.16, p. 263]: `⟨P₊T, α E₂⟩ = ⟨T, β P₊(α E₂)⟩` and
`P₊E₂ = E₂` off the origin, so `L₊T = L(P₊T)` there without 31.12. -/
theorem cliffordLaplaceUpperDist_orientationUpperDist :
    cliffordLaplaceUpperDist (orientationUpperDist T β) α = cliffordLaplaceUpperDist T α := by
  funext p
  have hK := contDiff_cutoff_smul_cliffordExpUpper hα hρ' hα0 p
  unfold cliffordLaplaceUpperDist orientationUpperDist
  congr 1
  refine eq_of_eqOn_euclideanNorm_ge hsub hsupp
    (contDiff_cutoff_smul_orientationUpper hβ hρ hβ0 hK) hK hr fun t ht => ?_
  rw [hβ1 t ht, hα1 t ht, one_smul, one_smul, orientationUpper_congr (v := fun s =>
    (𝔈).toLinearMap (cliffordExpUpper s p)) (fun s hs => by
      rw [hα1 s hs, one_smul]; rfl) ht,
    orientationUpper_comp_linearMap, orientationUpper_cliffordExpUpper p
      (ne_zero_of_cutoff_eq_one hρ hβ0 hβ1 ht)]
  rfl

omit hsub in
/-- **`L(P₊T) = 0` on `x₀ < 0`** [BDS82, 31.16, p. 263]: `P₊E₁ = 0` off the origin. -/
theorem cliffordLaplaceLowerDist_orientationUpperDist :
    cliffordLaplaceLowerDist (orientationUpperDist T β) α = 0 := by
  funext p
  have hK := contDiff_cutoff_smul_cliffordExpLower hα hρ' hα0 p
  unfold cliffordLaplaceLowerDist orientationUpperDist
  rw [Pi.zero_apply, LinearEquiv.map_eq_zero_iff]
  refine hsupp _ (contDiff_cutoff_smul_orientationUpper hβ hρ hβ0 hK) r hr fun t ht => ?_
  rw [hβ1 t ht, one_smul, orientationUpper_congr (v := fun s =>
    (𝔈).toLinearMap (cliffordExpLower s p)) (fun s hs => by
      rw [hα1 s hs, one_smul]; rfl) ht,
    orientationUpper_comp_linearMap, orientationUpper_cliffordExpLower p
      (ne_zero_of_cutoff_eq_one hρ hβ0 hβ1 ht), map_zero]

omit hsub in
/-- **`L(P₋T) = 0` on `x₀ > 0`** [BDS82, 31.16, p. 263]: `P₋E₂ = 0` off the origin. -/
theorem cliffordLaplaceUpperDist_orientationLowerDist :
    cliffordLaplaceUpperDist (orientationLowerDist T β) α = 0 := by
  funext p
  have hK := contDiff_cutoff_smul_cliffordExpUpper hα hρ' hα0 p
  unfold cliffordLaplaceUpperDist orientationLowerDist
  rw [Pi.zero_apply, LinearEquiv.map_eq_zero_iff]
  refine hsupp _ (contDiff_cutoff_smul_orientationLower hβ hρ hβ0 hK) r hr fun t ht => ?_
  rw [hβ1 t ht, one_smul, orientationLower_congr (v := fun s =>
    (𝔈).toLinearMap (cliffordExpUpper s p)) (fun s hs => by
      rw [hα1 s hs, one_smul]; rfl) ht,
    orientationLower_comp_linearMap, orientationLower_cliffordExpUpper p
      (ne_zero_of_cutoff_eq_one hρ hβ0 hβ1 ht), map_zero]

/-- **`L(P₋T) = LT` on `x₀ < 0`** [BDS82, 31.16, p. 263]: `P₋E₁ = E₁` off the origin. -/
theorem cliffordLaplaceLowerDist_orientationLowerDist :
    cliffordLaplaceLowerDist (orientationLowerDist T β) α = cliffordLaplaceLowerDist T α := by
  funext p
  have hK := contDiff_cutoff_smul_cliffordExpLower hα hρ' hα0 p
  unfold cliffordLaplaceLowerDist orientationLowerDist
  congr 1
  refine eq_of_eqOn_euclideanNorm_ge hsub hsupp
    (contDiff_cutoff_smul_orientationLower hβ hρ hβ0 hK) hK hr fun t ht => ?_
  rw [hβ1 t ht, hα1 t ht, one_smul, one_smul, orientationLower_congr (v := fun s =>
    (𝔈).toLinearMap (cliffordExpLower s p)) (fun s hs => by
      rw [hα1 s hs, one_smul]; rfl) ht,
    orientationLower_comp_linearMap, orientationLower_cliffordExpLower p
      (ne_zero_of_cutoff_eq_one hρ hβ0 hβ1 ht)]
  rfl

end Support

/-! ## `L₊T` and `L₋T` -/

/-- **`L₊T`** [BDS82, 31.16, p. 263]: `LT` on `x₀ > 0`, `0` on `x₀ ≤ 0`. -/
def cliffordLaplacePlusDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (α : EuclideanPoint n → ℝ) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  if 0 < p.1 then cliffordLaplaceUpperDist T α p else 0

/-- **`L₋T`** [BDS82, 31.16, p. 263]: `LT` on `x₀ < 0`, `0` on `x₀ ≥ 0`. -/
def cliffordLaplaceMinusDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (α : EuclideanPoint n → ℝ) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  if p.1 < 0 then cliffordLaplaceLowerDist T α p else 0

/-- **`LT = L₊T + L₋T`** off `x₀ = 0` [BDS82, 31.16, p. 263]. -/
theorem cliffordLaplacePlusDist_add_cliffordLaplaceMinusDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (α : EuclideanPoint n → ℝ) (p : ℝ × EuclideanPoint n) :
    cliffordLaplacePlusDist T α p + cliffordLaplaceMinusDist T α p =
      if 0 < p.1 then cliffordLaplaceUpperDist T α p
      else if p.1 < 0 then cliffordLaplaceLowerDist T α p else 0 := by
  unfold cliffordLaplacePlusDist cliffordLaplaceMinusDist
  by_cases h : 0 < p.1
  · simp [h, not_lt.2 h.le]
  · simp [h]

section Monogenic

variable {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
  {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
  (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
    ContDiff ℝ ∞ w →
      T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
  {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
  (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
  (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
include hT hmul hα hρ hα0 hαb

/-- **`L₊T` is left monogenic off `x₀ = 0`** [BDS82, 31.16, p. 263]. -/
theorem smoothCKMonogenicOnNhd_cliffordLaplacePlusDist :
    SmoothCKMonogenicOnNhd (cliffordLaplacePlusDist T α) {p | p.1 ≠ 0} := by
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp) with hneg | hpos
  · refine (smoothCKMonogenicOnNhd_zero p (mem_univ p)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show p ∈ {q : ℝ × EuclideanPoint n | q.1 < 0} from hneg)] with q (hq : q.1 < 0)
    exact (ite_eq_right (not_lt.2 hq.le)).symm
  · refine (smoothCKMonogenicOnNhd_cliffordLaplaceUpperDist hT hmul hα hρ hα0 hαb p
      hpos).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show p ∈ {q : ℝ × EuclideanPoint n | 0 < q.1} from hpos)] with q (hq : 0 < q.1)
    exact (ite_eq_left hq).symm

/-- **`L₋T` is left monogenic off `x₀ = 0`** [BDS82, 31.16, p. 263]. -/
theorem smoothCKMonogenicOnNhd_cliffordLaplaceMinusDist :
    SmoothCKMonogenicOnNhd (cliffordLaplaceMinusDist T α) {p | p.1 ≠ 0} := by
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp) with hneg | hpos
  · refine (smoothCKMonogenicOnNhd_cliffordLaplaceLowerDist hT hmul hα hρ hα0 hαb p
      hneg).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show p ∈ {q : ℝ × EuclideanPoint n | q.1 < 0} from hneg)] with q (hq : q.1 < 0)
    exact (ite_eq_left hq).symm
  · refine (smoothCKMonogenicOnNhd_zero p (mem_univ p)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show p ∈ {q : ℝ × EuclideanPoint n | 0 < q.1} from hpos)] with q (hq : 0 < q.1)
    exact (ite_eq_right (not_lt.2 hq.le)).symm

end Monogenic

end CliffordAnalysis
