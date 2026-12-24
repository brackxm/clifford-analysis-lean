/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.InframonogenicBasic
public import CliffordAnalysis.Smooth.MultivectorDirac

/-!
# Harmonic and inframonogenic multivector functions

[MPS10, Proposition 3 and the remarks after it, pp. 6–7]. With `S a = ∑ⱼ eⱼ a eⱼ`
(`generatorSandwichSum`), which is `(−1)ᵏ(2k − m)` on `k`-vectors:

* `smoothDirac_smoothLaplacian_mul_position`, `smoothRightDirac_smoothLaplacian_smoothPosition`,
  `smoothLaplacian_iterate_two_position_sandwich` — **the three displays of p. 7**, on smooth
  functions, and their `_eqOn` forms on an open set:
  `∂ₓΔₓ(Fx) = 2∂ₓF∂ₓ + (∂ₓΔₓF)x + S(ΔₓF)`, `Δₓ(xF)∂ₓ = 2∂ₓF∂ₓ + x(ΔₓF∂ₓ) + S(ΔₓF)`,
  `Δₓ²(xFx) = 4(2∂ₓF∂ₓ + S(ΔₓF) + (∂ₓΔₓF)x + x(ΔₓF∂ₓ)) + x(Δₓ²F)x`;
* `inframonogenic_harmonic_iff_of_grade` — **Proposition 3**: for a `k`-vector valued `F`,
  `2k ≠ m`, harmonic (resp. inframonogenic), `F` is also inframonogenic (resp. harmonic) iff
  `Fx` is left `3`-monogenic, iff `xF` is right `3`-monogenic, iff `xFx` is biharmonic;
* `inframonogenic_harmonic_iff_of_odd` — the closing remark: for `m` odd, the same for
  `Cl_{0,m}`-valued `F`;
* `inframonogenicOn_iff_three_monogenic_of_half` — the first remark: for `m` even, an
  `m/2`-vector valued `F` is inframonogenic iff `F` and `Fx` are left `3`-monogenic, iff `F` and
  `xF` are right `3`-monogenic.

"Harmonic in `Ω`" is `C²` with `Δₓ F = 0`, "left (right) `3`-monogenic" is `C³` with
`∂ₓ³ G = 0` (`G ∂ₓ³ = 0`), "biharmonic" is `C⁴` with `Δₓ² G = 0`, all on the open `Ω`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Set ClassicalAnalysis

open scoped Topology

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ### Linearity on smooth functions -/

section Linear

variable {g h : EuclideanPoint m → EuclideanCliffordAlgebra m}

private theorem CliffordSmooth.smoothLaplacian' (hg : CliffordSmooth g) :
    CliffordSmooth (smoothLaplacian g) :=
  cliffordSmoothOn_univ.1 ((cliffordSmoothOn_univ.2 hg).smoothLaplacian isOpen_univ)

private theorem CliffordSmooth.mul_position (hg : CliffordSmooth g) :
    CliffordSmooth fun y => g y * ιₘ y := by
  have h := (cliffordSmooth_smoothPosition hg.smoothReverse).smoothReverse
  convert h using 1
  funext y
  simp [CliffordAnalysis.smoothReverse, smoothPosition]

private theorem CliffordSmooth.const_smul' (hg : CliffordSmooth g) (c : ℝ) :
    CliffordSmooth fun y => c • g y := by
  have := hg.comp_linearMap (c • LinearMap.id)
  simpa using this

private theorem smoothLaplacian_add' (hg : CliffordSmooth g) (hh : CliffordSmooth h) :
    smoothLaplacian (fun y => g y + h y) = fun y => smoothLaplacian g y + smoothLaplacian h y := by
  rw [smoothLaplacian_eq_sum (hg.add hh), smoothLaplacian_eq_sum hg, smoothLaplacian_eq_sum hh]
  funext y
  simp only [smoothPartial_add _ hg hh,
    smoothPartial_add _ (hg.smoothPartial _) (hh.smoothPartial _), Finset.sum_add_distrib]

private theorem smoothLaplacian_smul' (hg : CliffordSmooth g) (c : ℝ) :
    smoothLaplacian (fun y => c • g y) = fun y => c • smoothLaplacian g y := by
  funext y
  have := smoothLaplacian_comp_linearMap_apply (c • LinearMap.id) (x := y)
    ((hg.cliffordContDiff 2).contDiffAt)
  simpa using this

private theorem smoothDirac_add' (hg : CliffordSmooth g) (hh : CliffordSmooth h) :
    smoothDirac (fun y => g y + h y) = fun y => smoothDirac g y + smoothDirac h y :=
  funext fun y => smoothDirac_add_apply (hg.differentiable_cliffordCoordinates y)
    (hh.differentiable_cliffordCoordinates y)

private theorem smoothRightDirac_add' (hg : CliffordSmooth g) (hh : CliffordSmooth h) :
    smoothRightDirac (fun y => g y + h y) =
      fun y => smoothRightDirac g y + smoothRightDirac h y := by
  funext y
  simp only [smoothRightDirac, smoothPartial_add _ hg hh, add_mul, Finset.sum_add_distrib]

private theorem smoothDirac_smul' (hg : CliffordSmooth g) (c : ℝ) :
    smoothDirac (fun y => c • g y) = fun y => c • smoothDirac g y :=
  funext fun y => smoothDirac_const_smul_apply (hg.differentiable_cliffordCoordinates y) c

private theorem smoothRightDirac_smul' (hg : CliffordSmooth g) (c : ℝ) :
    smoothRightDirac (fun y => c • g y) = fun y => c • smoothRightDirac g y := by
  funext y
  simp only [smoothRightDirac, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := smoothPartial_comp_linearMap (n := m) i hg (c • LinearMap.id)
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at this
  rw [this, smul_mul_assoc]

private theorem smoothLaplacian_neg_eq (hg : CliffordSmooth g) :
    smoothLaplacian g = fun y => -smoothDirac (smoothDirac g) y := by
  rw [smoothDirac_sq hg]; funext y; simp

/-- `∂ₓ Δₓ = Δₓ ∂ₓ` on smooth functions. -/
theorem smoothDirac_smoothLaplacian (hg : CliffordSmooth g) :
    smoothDirac (smoothLaplacian g) = smoothLaplacian (smoothDirac g) := by
  rw [smoothLaplacian_neg_eq hg, smoothLaplacian_neg_eq hg.smoothDirac]
  have h := smoothDirac_smul' hg.smoothDirac.smoothDirac (-1)
  simp only [neg_one_smul] at h
  rw [h]

/-- `(Δₓ g)∂ₓ = Δₓ(g∂ₓ)` on smooth functions. -/
theorem smoothRightDirac_smoothLaplacian (hg : CliffordSmooth g) :
    smoothRightDirac (smoothLaplacian g) = smoothLaplacian (smoothRightDirac g) := by
  have h1 : smoothLaplacian g = fun y => -smoothRightDirac (smoothRightDirac g) y := by
    rw [smoothRightDirac_smoothRightDirac hg]; funext y; simp
  have h2 : smoothLaplacian (smoothRightDirac g) =
      fun y => -smoothRightDirac (smoothRightDirac (smoothRightDirac g)) y := by
    rw [smoothRightDirac_smoothRightDirac hg.smoothRightDirac]; funext y; simp
  rw [h1, h2]
  have h := smoothRightDirac_smul' hg.smoothRightDirac.smoothRightDirac (-1)
  simp only [neg_one_smul] at h
  rw [h]

end Linear

/-! ### The displays of p. 7 -/

section Displays

variable {g : EuclideanPoint m → EuclideanCliffordAlgebra m}

/-- **[MPS10, p. 7]**: `∂ₓΔₓ(gx) = 2∂ₓg∂ₓ + (∂ₓΔₓg)x + ∑ⱼ eⱼ(Δₓg)eⱼ`, `g` smooth. -/
theorem smoothDirac_smoothLaplacian_mul_position (hg : CliffordSmooth g) :
    smoothDirac (smoothLaplacian fun y => g y * ιₘ y) = fun y =>
      (2 : ℝ) • smoothDirac (smoothRightDirac g) y + smoothDirac (smoothLaplacian g) y * ιₘ y +
        generatorSandwichSum m (smoothLaplacian g y) := by
  rw [smoothLaplacian_mul_position hg,
    smoothDirac_add' (hg.smoothRightDirac.const_smul' 2)
      hg.smoothLaplacian'.mul_position, smoothDirac_smul' hg.smoothRightDirac]
  funext y
  rw [smoothDirac_mul_position_apply (hg.smoothLaplacian'.differentiable_cliffordCoordinates y),
    generatorSandwichSum_apply, add_assoc]

/-- **[MPS10, p. 7]**: `Δₓ(xg)∂ₓ = 2∂ₓg∂ₓ + x(Δₓg∂ₓ) + ∑ⱼ eⱼ(Δₓg)eⱼ`, `g` smooth. -/
theorem smoothRightDirac_smoothLaplacian_smoothPosition (hg : CliffordSmooth g) :
    smoothRightDirac (smoothLaplacian (smoothPosition g)) = fun y =>
      (2 : ℝ) • smoothDirac (smoothRightDirac g) y + ιₘ y * smoothRightDirac (smoothLaplacian g) y +
        generatorSandwichSum m (smoothLaplacian g y) := by
  rw [smoothLaplacian_smoothPosition hg,
    smoothRightDirac_add' (hg.smoothDirac.const_smul' 2)
      (cliffordSmooth_smoothPosition hg.smoothLaplacian'),
    smoothRightDirac_smul' hg.smoothDirac, ← smoothDirac_smoothRightDirac_comm hg]
  funext y
  rw [smoothRightDirac_smoothPosition_apply
    (hg.smoothLaplacian'.differentiable_cliffordCoordinates y), generatorSandwichSum_apply,
    add_assoc]

private theorem smoothLaplacian_iterate_two_mul_position (hg : CliffordSmooth g) :
    smoothLaplacian (smoothLaplacian fun y => g y * ιₘ y) = fun y =>
      (4 : ℝ) • smoothRightDirac (smoothLaplacian g) y +
        smoothLaplacian (smoothLaplacian g) y * ιₘ y := by
  rw [smoothLaplacian_mul_position hg,
    smoothLaplacian_add' (hg.smoothRightDirac.const_smul' 2)
      hg.smoothLaplacian'.mul_position, smoothLaplacian_smul' hg.smoothRightDirac,
    smoothLaplacian_mul_position hg.smoothLaplacian', ← smoothRightDirac_smoothLaplacian hg]
  funext y
  rw [← add_assoc, ← add_smul]
  norm_num

private theorem smoothLaplacian_iterate_two_smoothPosition {G : EuclideanPoint m →
    EuclideanCliffordAlgebra m} (hG : CliffordSmooth G) :
    smoothLaplacian (smoothLaplacian (smoothPosition G)) = fun y =>
      (4 : ℝ) • smoothDirac (smoothLaplacian G) y + ιₘ y * smoothLaplacian (smoothLaplacian G) y := by
  rw [smoothLaplacian_smoothPosition hG,
    smoothLaplacian_add' (hG.smoothDirac.const_smul' 2)
      (cliffordSmooth_smoothPosition hG.smoothLaplacian'), smoothLaplacian_smul' hG.smoothDirac,
    smoothLaplacian_smoothPosition hG.smoothLaplacian', ← smoothDirac_smoothLaplacian hG]
  funext y
  simp only [smoothPosition]
  rw [← add_assoc, ← add_smul]
  norm_num

/-- **[MPS10, p. 7]**: `Δₓ²(xgx) = 4(2∂ₓg∂ₓ + ∑ⱼ eⱼ(Δₓg)eⱼ + (∂ₓΔₓg)x + x(Δₓg∂ₓ)) + x(Δₓ²g)x`,
`g` smooth. -/
theorem smoothLaplacian_iterate_two_position_sandwich (hg : CliffordSmooth g) :
    smoothLaplacian^[2] (fun y => ιₘ y * g y * ιₘ y) = fun y =>
      (4 : ℝ) • ((2 : ℝ) • smoothDirac (smoothRightDirac g) y +
        generatorSandwichSum m (smoothLaplacian g y) + smoothDirac (smoothLaplacian g) y * ιₘ y +
          ιₘ y * smoothRightDirac (smoothLaplacian g) y) +
        ιₘ y * (smoothLaplacian^[2] g) y * ιₘ y := by
  have hpos : (fun y => ιₘ y * g y * ιₘ y) = smoothPosition fun y => g y * ιₘ y := by
    funext y; simp [smoothPosition, mul_assoc]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hpos, smoothLaplacian_iterate_two_smoothPosition hg.mul_position,
    smoothDirac_smoothLaplacian_mul_position hg, smoothLaplacian_iterate_two_mul_position hg]
  funext y
  simp only [smul_add, mul_add, mul_smul_comm, mul_assoc]
  abel

end Displays

/-! ### On an open set -/

section Local

variable {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}

private theorem IsGermLocal.neg' {T : (EuclideanPoint m → EuclideanCliffordAlgebra m) →
    EuclideanPoint m → EuclideanCliffordAlgebra m} (hT : IsGermLocal T) :
    IsGermLocal fun f y => -T f y :=
  fun _ _ _ h => by simp only [hT h]

private theorem isGermLocal_sandwich_laplacian :
    IsGermLocal (m := m) fun f y => generatorSandwichSum m (smoothLaplacian f y) :=
  fun _ _ _ h => congrArg (generatorSandwichSum m) (IsGermLocal.smoothLaplacian h)

/-- **[MPS10, p. 7]**, first display, on `Ω`. -/
theorem smoothDirac_smoothLaplacian_mul_position_eqOn (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) :
    EqOn (smoothDirac (smoothLaplacian fun y => F y * ιₘ y)) (fun y =>
      (2 : ℝ) • smoothDirac (smoothRightDirac F) y + smoothDirac (smoothLaplacian F) y * ιₘ y +
        generatorSandwichSum m (smoothLaplacian F y)) Ω :=
  (IsGermLocal.smoothDirac.comp (IsGermLocal.smoothLaplacian.comp
    (IsGermLocal.id.mul_right fun y => ιₘ y))).eqOn
    ((((IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac).smul 2).add
      ((IsGermLocal.smoothDirac.comp IsGermLocal.smoothLaplacian).mul_right fun y => ιₘ y)).add
      isGermLocal_sandwich_laplacian)
    (fun _ hg => smoothDirac_smoothLaplacian_mul_position hg) hF hΩ

/-- **[MPS10, p. 7]**, second display, on `Ω`. -/
theorem smoothRightDirac_smoothLaplacian_smoothPosition_eqOn (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) :
    EqOn (smoothRightDirac (smoothLaplacian (smoothPosition F))) (fun y =>
      (2 : ℝ) • smoothDirac (smoothRightDirac F) y + ιₘ y * smoothRightDirac (smoothLaplacian F) y +
        generatorSandwichSum m (smoothLaplacian F y)) Ω :=
  (IsGermLocal.smoothRightDirac.comp (IsGermLocal.smoothLaplacian.comp
    (IsGermLocal.id.mul_left fun y => ιₘ y))).eqOn
    ((((IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac).smul 2).add
      ((IsGermLocal.smoothRightDirac.comp IsGermLocal.smoothLaplacian).mul_left fun y => ιₘ y)).add
      isGermLocal_sandwich_laplacian)
    (fun _ hg => smoothRightDirac_smoothLaplacian_smoothPosition hg) hF hΩ

/-- **[MPS10, p. 7]**, third display, on `Ω`. -/
theorem smoothLaplacian_iterate_two_position_sandwich_eqOn (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) :
    EqOn (smoothLaplacian^[2] (fun y => ιₘ y * F y * ιₘ y)) (fun y =>
      (4 : ℝ) • ((2 : ℝ) • smoothDirac (smoothRightDirac F) y +
        generatorSandwichSum m (smoothLaplacian F y) + smoothDirac (smoothLaplacian F) y * ιₘ y +
          ιₘ y * smoothRightDirac (smoothLaplacian F) y) +
        ιₘ y * (smoothLaplacian^[2] F) y * ιₘ y) Ω :=
  ((IsGermLocal.smoothLaplacian.iterate 2).comp
    ((IsGermLocal.id.mul_left fun y => ιₘ y).mul_right fun y => ιₘ y)).eqOn
    (((((((IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac).smul 2).add
      isGermLocal_sandwich_laplacian).add
      ((IsGermLocal.smoothDirac.comp IsGermLocal.smoothLaplacian).mul_right fun y => ιₘ y)).add
      ((IsGermLocal.smoothRightDirac.comp IsGermLocal.smoothLaplacian).mul_left
        fun y => ιₘ y)).smul 4).add
      (((IsGermLocal.smoothLaplacian.iterate 2).mul_left fun y => ιₘ y).mul_right fun y => ιₘ y))
    (fun _ hg => smoothLaplacian_iterate_two_position_sandwich hg) hF hΩ

private theorem smoothDirac_iterate_three_eq {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothDirac^[3] g = fun y => -smoothDirac (smoothLaplacian g) y := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [smoothDirac_sq hg]
  have h := smoothDirac_smul' hg.smoothLaplacian' (-1)
  simp only [neg_one_smul] at h
  exact h

private theorem smoothRightDirac_iterate_three_eq
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordSmooth g) :
    smoothRightDirac^[3] g = fun y => -smoothRightDirac (smoothLaplacian g) y := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [smoothRightDirac_smoothRightDirac hg]
  have h := smoothRightDirac_smul' hg.smoothLaplacian' (-1)
  simp only [neg_one_smul] at h
  exact h

private theorem iterate_three_eqOn (hF : CliffordSmoothOn F Ω) (hΩ : IsOpen Ω) :
    EqOn (smoothDirac^[3] F) (fun y => -smoothDirac (smoothLaplacian F) y) Ω ∧
      EqOn (smoothRightDirac^[3] F) (fun y => -smoothRightDirac (smoothLaplacian F) y) Ω :=
  ⟨(IsGermLocal.smoothDirac.iterate 3).eqOn
      (IsGermLocal.smoothDirac.comp IsGermLocal.smoothLaplacian).neg'
      (fun _ hg => smoothDirac_iterate_three_eq hg) hF hΩ,
    (IsGermLocal.smoothRightDirac.iterate 3).eqOn
      (IsGermLocal.smoothRightDirac.comp IsGermLocal.smoothLaplacian).neg'
      (fun _ hg => smoothRightDirac_iterate_three_eq hg) hF hΩ⟩

private theorem cliffordSmoothOn_of_harmonic (hΩ : IsOpen Ω)
    (hH : CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) : CliffordSmoothOn F Ω := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold CliffordSmoothOn
    exact contDiffOn_const.congr fun y _ => by rw [Subsingleton.elim y 0]
  refine cliffordSmoothOn_of_smoothDirac_iterate_eqOn_zero (l := 2) hm hΩ hH.1 fun y hy => ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, hH.1.smoothDirac_smoothDirac_eqOn hΩ hy,
    Pi.neg_apply, hH.2 y hy, neg_zero]

private theorem eqOn_zero_of_eqOn_zero (hΩ : IsOpen Ω) {G : EuclideanPoint m →
    EuclideanCliffordAlgebra m} (hG : ∀ y ∈ Ω, G y = 0) :
    (∀ y ∈ Ω, smoothDirac G y = 0) ∧ (∀ y ∈ Ω, smoothRightDirac G y = 0) ∧
      (∀ y ∈ Ω, smoothLaplacian G y = 0) :=
  ⟨fun y hy => (smoothDirac_eqOn_of_eqOn hΩ (g := 0) hG hy).trans (by simp [smoothDirac_zero]),
    fun y hy => (smoothRightDirac_eqOn_of_eqOn hΩ (g := 0) hG hy).trans
      (by simp [smoothRightDirac_zero]),
    fun y hy => (smoothLaplacian_eqOn_of_eqOn hΩ (g := 0) hG hy).trans
      (by rw [show (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) = fun _ => 0 from rfl,
        smoothLaplacian_eq_sum (cliffordSmooth_const 0)]; simp [smoothPartial_const])⟩

/-- **[MPS10, Proposition 3], pp. 6–7**, for a `Cl_{0,m}`-valued `F` on which `a ↦ ∑ⱼ eⱼ a eⱼ`
is injective at the values of `ΔₓF`: if `F` is harmonic (resp. inframonogenic) in `Ω`, then it is
also inframonogenic (resp. harmonic) iff `Fx` is left `3`-monogenic, iff `xF` is right
`3`-monogenic, iff `xFx` is biharmonic in `Ω`. -/
theorem inframonogenic_harmonic_iff_of_sandwich (hΩ : IsOpen Ω)
    (hS : CliffordSmoothOn F Ω → ∀ y ∈ Ω,
      generatorSandwichSum m (smoothLaplacian F y) = 0 → smoothLaplacian F y = 0) :
    ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) →
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (smoothPosition F) Ω ∧
          ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) ∧
    (InframonogenicOn F Ω →
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (smoothPosition F) Ω ∧
            ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) := by
  -- the three functions are smooth where `F` is
  have hsm : CliffordSmoothOn F Ω → CliffordSmoothOn (fun y => F y * ιₘ y) Ω ∧
      CliffordSmoothOn (smoothPosition F) Ω ∧ CliffordSmoothOn (fun y => ιₘ y * F y * ιₘ y) Ω :=
    fun hs => by
      have h1 : CliffordSmoothOn (fun y => F y * ιₘ y) Ω :=
        ((cliffordSmoothOn_smoothPosition hs.smoothReverse).smoothReverse).congr fun y _ => by
          simp [CliffordAnalysis.smoothReverse, smoothPosition]
      exact ⟨h1, cliffordSmoothOn_smoothPosition hs,
        (cliffordSmoothOn_smoothPosition h1).congr fun y _ => by simp [smoothPosition, mul_assoc]⟩
  -- the three conditions, through the displays
  have hcond : CliffordSmoothOn F Ω →
      ((CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ↔
        ∀ y ∈ Ω, (2 : ℝ) • smoothDirac (smoothRightDirac F) y +
          smoothDirac (smoothLaplacian F) y * ιₘ y + generatorSandwichSum m (smoothLaplacian F y) = 0) ∧
      ((CliffordContDiffOn 3 (smoothPosition F) Ω ∧
          ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ↔
        ∀ y ∈ Ω, (2 : ℝ) • smoothDirac (smoothRightDirac F) y +
          ιₘ y * smoothRightDirac (smoothLaplacian F) y +
            generatorSandwichSum m (smoothLaplacian F y) = 0) ∧
      ((CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0) ↔
        ∀ y ∈ Ω, (4 : ℝ) • ((2 : ℝ) • smoothDirac (smoothRightDirac F) y +
          generatorSandwichSum m (smoothLaplacian F y) + smoothDirac (smoothLaplacian F) y * ιₘ y +
            ιₘ y * smoothRightDirac (smoothLaplacian F) y) +
          ιₘ y * (smoothLaplacian^[2] F) y * ιₘ y = 0) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := hsm hs
    refine ⟨⟨fun h y hy => ?_, fun h => ⟨h1.cliffordContDiffOn 3, fun y hy => ?_⟩⟩,
      ⟨fun h y hy => ?_, fun h => ⟨h2.cliffordContDiffOn 3, fun y hy => ?_⟩⟩,
      ⟨fun h y hy => ?_, fun h => ⟨h3.cliffordContDiffOn 4, fun y hy => ?_⟩⟩⟩
    all_goals
      have e1 := smoothDirac_smoothLaplacian_mul_position_eqOn hs hΩ hy
      have e2 := smoothRightDirac_smoothLaplacian_smoothPosition_eqOn hs hΩ hy
      have e3 := smoothLaplacian_iterate_two_position_sandwich_eqOn hs hΩ hy
      have e4 := (iterate_three_eqOn h1 hΩ).1 hy
      have e5 := (iterate_three_eqOn h2 hΩ).2 hy
      beta_reduce at e1 e2 e3 e4 e5
    · rw [← e1, ← neg_eq_zero, ← e4]; exact h.2 y hy
    · rw [e4, e1, h y hy, neg_zero]
    · rw [← e2, ← neg_eq_zero, ← e5]; exact h.2 y hy
    · rw [e5, e2, h y hy, neg_zero]
    · rw [← e3]; exact h.2 y hy
    · rw [e3]; exact h y hy
  have two : ∀ a : EuclideanCliffordAlgebra m, (2 : ℝ) • a = 0 ↔ a = 0 := fun a =>
    ⟨fun h => (smul_eq_zero.1 h).resolve_left (by norm_num), fun h => by rw [h, smul_zero]⟩
  have four : ∀ a : EuclideanCliffordAlgebra m, (4 : ℝ) • a = 0 ↔ a = 0 := fun a =>
    ⟨fun h => (smul_eq_zero.1 h).resolve_left (by norm_num), fun h => by rw [h, smul_zero]⟩
  refine ⟨fun hH => ?_, fun hI => ?_⟩
  · have hs := cliffordSmoothOn_of_harmonic hΩ hH
    obtain ⟨hD, hR, hL⟩ := eqOn_zero_of_eqOn_zero hΩ hH.2
    have hL2 : ∀ y ∈ Ω, (smoothLaplacian^[2] F) y = 0 := fun y hy => by
      rw [Function.iterate_succ_apply', Function.iterate_one]; exact hL y hy
    have hinf : InframonogenicOn F Ω ↔ ∀ y ∈ Ω, smoothDirac (smoothRightDirac F) y = 0 :=
      ⟨fun h => h.2, fun h => ⟨hH.1, h⟩⟩
    obtain ⟨c1, c2, c3⟩ := hcond hs
    rw [c1, c2, c3, hinf]
    refine ⟨?_, ?_, ?_⟩ <;> refine forall₂_congr fun y hy => ?_ <;>
      simp only [hD y hy, hR y hy, hL2 y hy, hH.2 y hy, map_zero, zero_mul, mul_zero, add_zero,
        two, four]
  · have hs := hI.cliffordSmoothOn hΩ
    obtain ⟨-, h3⟩ := hI.twoSided_three_monogenic hΩ
    have hB := hI.biharmonic hΩ
    have hD : ∀ y ∈ Ω, smoothDirac (smoothLaplacian F) y = 0 := fun y hy => by
      have e := (iterate_three_eqOn hs hΩ).1 hy
      beta_reduce at e
      rw [← neg_eq_zero, ← e]; exact (h3 y hy).1
    have hR : ∀ y ∈ Ω, smoothRightDirac (smoothLaplacian F) y = 0 := fun y hy => by
      have e := (iterate_three_eqOn hs hΩ).2 hy
      beta_reduce at e
      rw [← neg_eq_zero, ← e]; exact (h3 y hy).2
    have hharm : (CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
        ∀ y ∈ Ω, generatorSandwichSum m (smoothLaplacian F y) = 0 :=
      ⟨fun h y hy => by rw [h.2 y hy, map_zero],
        fun h => ⟨hI.1, fun y hy => hS hs y hy (h y hy)⟩⟩
    obtain ⟨c1, c2, c3⟩ := hcond hs
    rw [c1, c2, c3, hharm]
    refine ⟨?_, ?_, ?_⟩ <;> refine forall₂_congr fun y hy => ?_ <;>
      simp only [hD y hy, hR y hy, hB y hy, hI.2 y hy, smul_zero, zero_mul, mul_zero, zero_add,
        add_zero, four]

/-- `∑ⱼ eⱼ a eⱼ = (−1)ᵏ(2k − m) a` vanishes only at `a = 0` on `k`-vectors, `2k ≠ m`. -/
private theorem generatorSandwichSum_eq_zero_of_grade {k : ℕ} (hk : 2 * k ≠ m)
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m k)
    (h : generatorSandwichSum m a = 0) : a = 0 := by
  rw [generatorSandwichSum_apply, sum_gen_mul_mul_gen_of_mem_euclideanGrade ha] at h
  refine (smul_eq_zero.1 h).resolve_left ?_
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.2 fun h' => hk ?_)
  exact_mod_cast h'.symm

/-- **[MPS10, Proposition 3], pp. 6–7**: for a `k`-vector valued `F` with `2k ≠ m`, harmonic
(resp. inframonogenic) in `Ω`, `F` is also inframonogenic (resp. harmonic) iff `Fx` is left
`3`-monogenic, iff `xF` is right `3`-monogenic, iff `xFx` is biharmonic in `Ω`. -/
theorem inframonogenic_harmonic_iff_of_grade (hΩ : IsOpen Ω) {k : ℕ} (hk : 2 * k ≠ m)
    (hF : ∀ y ∈ Ω, F y ∈ euclideanGrade m k) :
    ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) →
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (smoothPosition F) Ω ∧
          ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) ∧
    (InframonogenicOn F Ω →
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (smoothPosition F) Ω ∧
            ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) := by
  refine inframonogenic_harmonic_iff_of_sandwich hΩ fun hs y hy h => ?_
  refine generatorSandwichSum_eq_zero_of_grade hk ?_ h
  have hev : F =ᶠ[𝓝 y] fun z => gradeProj m k (F z) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz using (gradeProj_of_mem (hF z hz)).symm
  rw [IsGermLocal.smoothLaplacian hev, smoothLaplacian_comp_linearMap_apply _
    ((hs.cliffordSmoothAt hΩ hy).of_le (by simp))]
  exact gradeProj_mem _ _

end Local

/-! ### The remarks of p. 7 -/

section Remarks

variable {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}

/-- For `m` odd, `a ↦ ∑ⱼ eⱼ a eⱼ` is injective: on `r`-vectors it is `(−1)^{r+1}(m − 2r) ≠ 0`. -/
theorem generatorSandwichSum_eq_zero_of_odd (hm : Odd m) {a : EuclideanCliffordAlgebra m}
    (h : generatorSandwichSum m a = 0) : a = 0 := by
  have hc : ∀ r : ℕ, ((-1 : ℝ) ^ (r + 1) * ((m : ℝ) - 2 * r)) ≠ 0 := fun r =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.2 fun h' => by
      obtain ⟨j, rfl⟩ := hm
      have : (2 * j + 1 : ℤ) = 2 * r := by exact_mod_cast h'
      omega)
  have hproj : ∀ s r, gradeProj m s (gradeProj m r a) = if r = s then gradeProj m r a else 0 :=
    fun s r => by
      split_ifs with hrs
      · subst hrs; exact gradeProj_of_mem (gradeProj_mem _ _)
      · exact gradeProj_of_mem_of_ne (gradeProj_mem _ _) hrs
  have hS : ∀ s ∈ Finset.range (m + 1), gradeProj m s a = 0 := fun s hs => by
    have h1 := congrArg (gradeProj m s) h
    rw [← sum_gradeProj a, map_sum, map_sum] at h1
    simp only [generatorSandwichSum_apply, sum_gen_mul_mul_gen_of_mem_euclideanGrade
      (gradeProj_mem _ _), map_smul, hproj, smul_ite, smul_zero, Finset.sum_ite_eq', hs,
      ite_true, map_zero] at h1
    exact (smul_eq_zero.1 h1).resolve_left (hc s)
  rw [← sum_gradeProj a]
  exact Finset.sum_eq_zero hS

/-- **[MPS10, p. 7]**: for `m` odd, Proposition 3 holds for `Cl_{0,m}`-valued `F`. -/
theorem inframonogenic_harmonic_iff_of_odd (hΩ : IsOpen Ω) (hm : Odd m) :
    ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) →
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 3 (smoothPosition F) Ω ∧
          ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      (InframonogenicOn F Ω ↔ CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) ∧
    (InframonogenicOn F Ω →
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 3 (smoothPosition F) Ω ∧
            ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) ∧
      ((CliffordContDiffOn 2 F Ω ∧ ∀ y ∈ Ω, smoothLaplacian F y = 0) ↔
          CliffordContDiffOn 4 (fun y => ιₘ y * F y * ιₘ y) Ω ∧
            ∀ y ∈ Ω, (smoothLaplacian^[2] fun y => ιₘ y * F y * ιₘ y) y = 0)) :=
  inframonogenic_harmonic_iff_of_sandwich hΩ fun _ _ _ h => generatorSandwichSum_eq_zero_of_odd hm h

private theorem sandwich_laplacian_eq_zero_of_half (hΩ : IsOpen Ω) {k : ℕ} (hk : 2 * k = m)
    (hF : ∀ y ∈ Ω, F y ∈ euclideanGrade m k) (hs : CliffordSmoothOn F Ω) {y : EuclideanPoint m}
    (hy : y ∈ Ω) : generatorSandwichSum m (smoothLaplacian F y) = 0 := by
  have hev : F =ᶠ[𝓝 y] fun z => gradeProj m k (F z) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz using (gradeProj_of_mem (hF z hz)).symm
  have hg : smoothLaplacian F y ∈ euclideanGrade m k := by
    rw [IsGermLocal.smoothLaplacian hev, smoothLaplacian_comp_linearMap_apply _
      ((hs.cliffordSmoothAt hΩ hy).of_le (by simp))]
    exact gradeProj_mem _ _
  have h0 : (m : ℝ) - 2 * (k : ℝ) = 0 := by rw [← hk]; push_cast; ring
  rw [generatorSandwichSum_apply, sum_gen_mul_mul_gen_of_mem_euclideanGrade hg, h0]
  simp

/-- **[MPS10, p. 7]**, first remark: for `m = 2k` even, a `k`-vector valued `F` is
inframonogenic in `Ω` iff `F` and `Fx` are left `3`-monogenic in `Ω`. -/
theorem inframonogenicOn_iff_three_monogenic_of_half (hΩ : IsOpen Ω) {k : ℕ} (hk : 2 * k = m)
    (hF : ∀ y ∈ Ω, F y ∈ euclideanGrade m k) :
    InframonogenicOn F Ω ↔
      (CliffordContDiffOn 3 F Ω ∧ ∀ y ∈ Ω, (smoothDirac^[3] F) y = 0) ∧
        (CliffordContDiffOn 3 (fun y => F y * ιₘ y) Ω ∧
          ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y = 0) := by
  have hsm : CliffordSmoothOn F Ω → CliffordSmoothOn (fun y => F y * ιₘ y) Ω := fun hs =>
    ((cliffordSmoothOn_smoothPosition hs.smoothReverse).smoothReverse).congr fun y _ => by
      simp [CliffordAnalysis.smoothReverse, smoothPosition]
  have key : CliffordSmoothOn F Ω → ∀ y ∈ Ω, (smoothDirac^[3] fun y => F y * ιₘ y) y =
      -((2 : ℝ) • smoothDirac (smoothRightDirac F) y - (smoothDirac^[3] F) y * ιₘ y) :=
    fun hs y hy => by
      have e1 := smoothDirac_smoothLaplacian_mul_position_eqOn hs hΩ hy
      have e2 := (iterate_three_eqOn (hsm hs) hΩ).1 hy
      have e3 := (iterate_three_eqOn hs hΩ).1 hy
      beta_reduce at e1 e2 e3
      rw [e2, e1, e3, sandwich_laplacian_eq_zero_of_half hΩ hk hF hs hy, add_zero, neg_mul,
        sub_neg_eq_add]
  constructor
  · intro hI
    have hs := hI.cliffordSmoothOn hΩ
    obtain ⟨-, h3⟩ := hI.twoSided_three_monogenic hΩ
    refine ⟨⟨hs.cliffordContDiffOn 3, fun y hy => (h3 y hy).1⟩,
      ⟨(hsm hs).cliffordContDiffOn 3, fun y hy => ?_⟩⟩
    rw [key hs y hy, hI.2 y hy, (h3 y hy).1, smul_zero, zero_mul, sub_zero, neg_zero]
  · rintro ⟨⟨hC, hD⟩, -, hDx⟩
    have hs : CliffordSmoothOn F Ω := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        unfold CliffordSmoothOn
        exact contDiffOn_const.congr fun y _ => by rw [Subsingleton.elim y 0]
      · exact cliffordSmoothOn_of_smoothDirac_iterate_eqOn_zero hm hΩ hC hD
    refine ⟨hs.cliffordContDiffOn 2, fun y hy => ?_⟩
    have := key hs y hy
    rw [hDx y hy, hD y hy, zero_mul, sub_zero, eq_comm, neg_eq_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)

end Remarks

section RightRemark

variable {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}

private theorem smoothDirac_smoothReverse_eq {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hh : CliffordContDiff 1 h) :
    smoothDirac (CliffordAnalysis.smoothReverse h) =
      CliffordAnalysis.smoothReverse (smoothRightDirac h) := by
  funext y
  have hd : DifferentiableAt ℝ (cliffordCoordinates h) y :=
    hh.differentiable_cliffordCoordinates y
  have := reverse_smoothDirac_apply (differentiableAt_cliffordCoordinates_smoothReverse hd)
  rw [smoothReverse_smoothReverse] at this
  simp only [CliffordAnalysis.smoothReverse, ← this, CliffordAlgebra.reverse_reverse]

private theorem CliffordContDiff.smoothRightDirac_of_succ' {k : ℕ}
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordContDiff (k + 1) h) :
    CliffordContDiff k (smoothRightDirac h) :=
  cliffordContDiffOn_univ.1 (CliffordContDiffOn.smoothRightDirac_of_succ isOpen_univ
    (cliffordContDiffOn_univ.2 hh))

private theorem smoothDirac_iterate_three_smoothReverse
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordContDiff 3 g) :
    smoothDirac^[3] (CliffordAnalysis.smoothReverse g) =
      CliffordAnalysis.smoothReverse (smoothRightDirac^[3] g) := by
  have h1 : CliffordContDiff 2 (smoothRightDirac g) := hg.smoothRightDirac_of_succ'
  have h2 : CliffordContDiff 1 (smoothRightDirac (smoothRightDirac g)) :=
    h1.smoothRightDirac_of_succ'
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [smoothDirac_smoothReverse_eq (hg.of_le (by norm_num)),
    smoothDirac_smoothReverse_eq (h1.of_le (by norm_num)), smoothDirac_smoothReverse_eq h2]

/-- A `C³` function with `F∂ₓ³ = 0` on `Ω` open is smooth there, `m ≥ 1`. -/
private theorem cliffordSmoothOn_of_right_three (hm : 0 < m) (hΩ : IsOpen Ω)
    (hC : CliffordContDiffOn 3 F Ω) (hR : ∀ y ∈ Ω, (smoothRightDirac^[3] F) y = 0) :
    CliffordSmoothOn F Ω := by
  have hr : CliffordSmoothOn (CliffordAnalysis.smoothReverse F) Ω := by
    refine cliffordSmoothOn_of_smoothDirac_iterate_eqOn_zero hm hΩ hC.smoothReverse
      fun y hy => ?_
    obtain ⟨g, hg, hFg⟩ := hC.exists_cliffordContDiff_eventuallyEq hΩ hy
    have hev : CliffordAnalysis.smoothReverse F =ᶠ[𝓝 y] CliffordAnalysis.smoothReverse g := by
      filter_upwards [hFg] with z hz
      simp [CliffordAnalysis.smoothReverse, hz]
    have e1 := (IsGermLocal.smoothDirac.iterate 3) hev
    have e2 := (IsGermLocal.smoothRightDirac.iterate 3) hFg
    beta_reduce at e1 e2
    rw [e1, smoothDirac_iterate_three_smoothReverse hg]
    simp only [CliffordAnalysis.smoothReverse]
    rw [← e2, hR y hy, map_zero]
  have := hr.smoothReverse
  rwa [smoothReverse_smoothReverse] at this

/-- **[MPS10, p. 7]**, first remark, right-hand form: for `m = 2k` even, a `k`-vector valued
`F` is inframonogenic in `Ω` iff `F` and `xF` are right `3`-monogenic in `Ω`. -/
theorem inframonogenicOn_iff_right_three_monogenic_of_half (hΩ : IsOpen Ω) {k : ℕ}
    (hk : 2 * k = m) (hF : ∀ y ∈ Ω, F y ∈ euclideanGrade m k) :
    InframonogenicOn F Ω ↔
      (CliffordContDiffOn 3 F Ω ∧ ∀ y ∈ Ω, (smoothRightDirac^[3] F) y = 0) ∧
        (CliffordContDiffOn 3 (smoothPosition F) Ω ∧
          ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y = 0) := by
  have key : CliffordSmoothOn F Ω → ∀ y ∈ Ω, (smoothRightDirac^[3] (smoothPosition F)) y =
      -((2 : ℝ) • smoothDirac (smoothRightDirac F) y - ιₘ y * (smoothRightDirac^[3] F) y) :=
    fun hs y hy => by
      have e1 := smoothRightDirac_smoothLaplacian_smoothPosition_eqOn hs hΩ hy
      have e2 := (iterate_three_eqOn (cliffordSmoothOn_smoothPosition hs) hΩ).2 hy
      have e3 := (iterate_three_eqOn hs hΩ).2 hy
      beta_reduce at e1 e2 e3
      rw [e2, e1, e3, sandwich_laplacian_eq_zero_of_half hΩ hk hF hs hy, add_zero, mul_neg,
        sub_neg_eq_add]
  constructor
  · intro hI
    have hs := hI.cliffordSmoothOn hΩ
    obtain ⟨-, h3⟩ := hI.twoSided_three_monogenic hΩ
    refine ⟨⟨hs.cliffordContDiffOn 3, fun y hy => (h3 y hy).2⟩,
      ⟨(cliffordSmoothOn_smoothPosition hs).cliffordContDiffOn 3, fun y hy => ?_⟩⟩
    rw [key hs y hy, hI.2 y hy, (h3 y hy).2, smul_zero, mul_zero, sub_zero, neg_zero]
  · rintro ⟨⟨hC, hR⟩, -, hRx⟩
    have hs : CliffordSmoothOn F Ω := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        unfold CliffordSmoothOn
        exact contDiffOn_const.congr fun y _ => by rw [Subsingleton.elim y 0]
      · exact cliffordSmoothOn_of_right_three hm hΩ hC hR
    refine ⟨hs.cliffordContDiffOn 2, fun y hy => ?_⟩
    have := key hs y hy
    rw [hRx y hy, hR y hy, mul_zero, sub_zero, eq_comm, neg_eq_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)

end RightRemark

end CliffordAnalysis
