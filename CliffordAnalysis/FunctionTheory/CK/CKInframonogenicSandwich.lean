/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenic

/-!
# The sandwich of `x₀ⁿ A(x)`, and monogenic functions

[MPS09, pp. 2–3]. For `A` smooth on an open `Ω ⊆ ℝᵐ` and `u` a smooth function of `x₀`,
`∂(u(x₀)A)∂ = u''A + u'(∂ₓA + A∂ₓ) + u ∂ₓA∂ₓ` on `ℝ × Ω` (`smoothCKDirac_smoothCKRightDirac_smul`),
whence

* `smoothCKDirac_smoothCKRightDirac_pow_smul` — **[MPS09, p. 3, first display]**:
  `∂(x₀ⁿAₙ)∂ = n(n − 1)x₀ⁿ⁻²Aₙ + n x₀ⁿ⁻¹(∂ₓAₙ + Aₙ∂ₓ) + x₀ⁿ ∂ₓAₙ∂ₓ`;
* `smoothCKDirac_smoothCKRightDirac_sum_pow_smul` — **[MPS09, p. 3, second display]**, for a finite
  sum `F = ∑ₙ x₀ⁿAₙ` (`Aₙ = 0` for `n > N`):
  `∂F∂ = ∑ₙ x₀ⁿ((n + 2)(n + 1)Aₙ₊₂ + (n + 1)(∂ₓAₙ₊₁ + Aₙ₊₁∂ₓ) + ∂ₓAₙ∂ₓ)`;
* `SmoothCKMonogenicOnNhd.ckInframonogenicOn` — **[MPS09, p. 2]**: monogenic functions are
  inframonogenic; `smoothCKRightMonogenic_ckInframonogenicOn` for right monogenic ones.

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

/-! ## Products `u(x₀) a(x)` -/

section Product

variable {u : ℝ → ℝ} {a : EuclideanPoint n → EuclideanCliffordCoordinates n}
  {q : ℝ × EuclideanPoint n}

private theorem hasFDerivAt_prod (hu : DifferentiableAt ℝ u q.1) (ha : DifferentiableAt ℝ a q.2) :
    HasFDerivAt (fun r : ℝ × EuclideanPoint n => u r.1 • a r.2)
      (u q.1 • (fderiv ℝ a q.2).comp (ContinuousLinearMap.snd ℝ ℝ _) +
        ((fderiv ℝ u q.1).comp (ContinuousLinearMap.fst ℝ ℝ _)).smulRight (a q.2)) q :=
  (hu.hasFDerivAt.comp q hasFDerivAt_fst).smul (ha.hasFDerivAt.comp q hasFDerivAt_snd)

theorem directionalDeriv_time_smul (hu : DifferentiableAt ℝ u q.1)
    (ha : DifferentiableAt ℝ a q.2) :
    𝒯 (fun r : ℝ × EuclideanPoint n => u r.1 • a r.2) q = deriv u q.1 • a q.2 := by
  simp only [directionalDeriv, (hasFDerivAt_prod hu ha).fderiv]
  simp

theorem directionalDeriv_space_smul (hu : DifferentiableAt ℝ u q.1)
    (ha : DifferentiableAt ℝ a q.2) (w : EuclideanPoint n) :
    directionalDeriv ((0 : ℝ), w) (fun r : ℝ × EuclideanPoint n => u r.1 • a r.2) q =
      u q.1 • fderiv ℝ a q.2 w := by
  simp only [directionalDeriv, (hasFDerivAt_prod hu ha).fderiv]
  simp

theorem ckCoordSpatialOp_smul
    {c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n}
    (hu : DifferentiableAt ℝ u q.1) (ha : DifferentiableAt ℝ a q.2) :
    ckCoordSpatialOp c (fun r : ℝ × EuclideanPoint n => u r.1 • a r.2) q =
      u q.1 • ∑ j, c j (fderiv ℝ a q.2 (standardBasisVector j)) := by
  simp only [ckCoordSpatialOp, directionalDeriv_space_smul hu ha, map_smul, Finset.smul_sum]

end Product

/-! ## The sandwich of `u(x₀) A(x)` -/

section Sandwich

variable {Ω : Set (EuclideanPoint n)} {A : EuclideanPoint n → EuclideanCliffordAlgebra n}

private theorem dA (hΩ : IsOpen Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (cliffordCoordinates f) x :=
  (hf.cliffordSmoothAt hΩ hx).differentiableAt (by simp)

private theorem isOpen_slab (hΩ : IsOpen Ω) : IsOpen {q : ℝ × EuclideanPoint n | q.2 ∈ Ω} :=
  hΩ.preimage continuous_snd

/-- **`∂(u(x₀)A)∂ = u''A + u'(∂ₓA + A∂ₓ) + u ∂ₓA∂ₓ`** at `(x₀, x)`, `x ∈ Ω`, for `A` smooth on the
open `Ω` and `u` smooth. -/
theorem smoothCKDirac_smoothCKRightDirac_smul (hΩ : IsOpen Ω) (hA : CliffordSmoothOn A Ω)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {p : ℝ × EuclideanPoint n} (hp : p.2 ∈ Ω) :
    smoothCKDirac (smoothCKRightDirac fun q => u q.1 • A q.2) p =
      deriv (deriv u) p.1 • A p.2 + deriv u p.1 • (smoothDirac A p.2 + smoothRightDirac A p.2) +
        u p.1 • smoothDirac (smoothRightDirac A) p.2 := by
  set W : Set (ℝ × EuclideanPoint n) := {q | q.2 ∈ Ω}
  have hW : IsOpen W := isOpen_slab hΩ
  set a := cliffordCoordinates A
  have ha : ContDiffOn ℝ ∞ a Ω := hA
  have hdu : ∀ t, DifferentiableAt ℝ u t := fun t => hu.differentiable (by simp) t
  have hu' : ContDiff ℝ ∞ (deriv u) := hu.iterate_deriv 1
  have hdu' : ∀ t, DifferentiableAt ℝ (deriv u) t := fun t => hu'.differentiable (by simp) t
  have hΦ : ckCoordinates (fun q => u q.1 • A q.2) = fun q => u q.1 • a q.2 := by
    funext q; simp [ckCoordinates, a]
  have hΦs : ContDiffOn ℝ ∞ (ckCoordinates (fun q => u q.1 • A q.2)) W := by
    rw [hΦ]
    exact (hu.comp contDiff_fst).contDiffOn.smul (ha.comp contDiffOn_snd fun q hq => hq)
  have hda : ∀ q ∈ W, DifferentiableAt ℝ a q.2 := fun q hq => dA hΩ hA hq
  -- the coordinates of `∂₀F`, `F∂ₓ`
  have hT : EqOn (𝒯 fun q => u q.1 • a q.2) (fun q => deriv u q.1 • a q.2) W := fun q hq =>
    directionalDeriv_time_smul (hdu _) (hda q hq)
  have hR : EqOn (ℛ fun q => u q.1 • a q.2)
      (fun q => u q.1 • cliffordCoordinates (smoothRightDirac A) q.2) W := fun q hq => by
    rw [ckCoordSpatialOp_smul (hdu _) (hda q hq)]
    beta_reduce
    rw [cliffordCoordinates_apply,
      euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv (hda q hq)]
  have hRA : CliffordSmoothOn (smoothRightDirac A) Ω := hA.smoothRightDirac hΩ
  apply (𝔈).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac_smoothCKRightDirac hW hΦs hp, hΦ,
    ckCoordSandwich]
  rw [directionalDeriv_eqOn hW hT _ hp, ckCoordSpatialOp_eqOn hW hT hp,
    ckCoordSpatialOp_eqOn hW hT hp, ckCoordSpatialOp_eqOn hW hR hp,
    directionalDeriv_time_smul (hdu' _) (hda p hp), ckCoordSpatialOp_smul (hdu' _) (hda p hp),
    ckCoordSpatialOp_smul (hdu' _) (hda p hp), ckCoordSpatialOp_smul (hdu _) (dA hΩ hRA hp),
    ← euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv (hda p hp),
    ← euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv (hda p hp),
    ← euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv (dA hΩ hRA hp)]
  simp only [map_add, map_smul, a, cliffordCoordinates_apply, smul_add]
  abel

/-- **[MPS09, p. 3, first display]**: `∂(x₀ⁿA)∂ = n(n − 1)x₀ⁿ⁻²A + n x₀ⁿ⁻¹(∂ₓA + A∂ₓ) + x₀ⁿ ∂ₓA∂ₓ`
at `(x₀, x)`, `x ∈ Ω`, for `A` smooth on the open `Ω`. -/
theorem smoothCKDirac_smoothCKRightDirac_pow_smul (hΩ : IsOpen Ω) (hA : CliffordSmoothOn A Ω)
    (k : ℕ) {p : ℝ × EuclideanPoint n} (hp : p.2 ∈ Ω) :
    smoothCKDirac (smoothCKRightDirac fun q => q.1 ^ k • A q.2) p =
      (((k * (k - 1) : ℕ) : ℝ) * p.1 ^ (k - 2)) • A p.2 +
        ((k : ℝ) * p.1 ^ (k - 1)) • (smoothDirac A p.2 + smoothRightDirac A p.2) +
          p.1 ^ k • smoothDirac (smoothRightDirac A) p.2 := by
  have hu : ContDiff ℝ ∞ (fun t : ℝ => t ^ k) := contDiff_id.pow k
  rw [smoothCKDirac_smoothCKRightDirac_smul hΩ hA hu hp]
  have h1 : deriv (fun t : ℝ => t ^ k) = fun t => (k : ℝ) * t ^ (k - 1) :=
    funext fun t => deriv_pow_field k
  have h2 : deriv (fun t : ℝ => (k : ℝ) * t ^ (k - 1)) p.1 =
      ((k * (k - 1) : ℕ) : ℝ) * p.1 ^ (k - 2) := by
    rw [deriv_const_mul_field']
    simp only [deriv_pow_field]
    rw [Nat.cast_mul, Nat.sub_sub]
    ring
  simp only [h1, h2]

/-- `∂F∂` is additive on smooth functions, in coordinates. -/
theorem ckCoordSandwich_sum_apply {ι : Type*} (s : Finset ι) {W : Set (ℝ × EuclideanPoint n)}
    (hW : IsOpen W) {Φ : ι → ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ∀ i ∈ s, ContDiffOn ℝ ∞ (Φ i) W) {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    ckCoordSandwich (fun r => ∑ i ∈ s, Φ i r) q = ∑ i ∈ s, ckCoordSandwich (Φ i) q := by
  have hd : ∀ {Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n},
      ContDiffOn ℝ ∞ Ψ W → ∀ r ∈ W, DifferentiableAt ℝ Ψ r := fun hΨ r hr =>
    (hΨ.contDiffAt (hW.mem_nhds hr)).differentiableAt (by simp)
  have hT : ∀ v, EqOn (directionalDeriv v fun r => ∑ i ∈ s, Φ i r)
      (fun r => ∑ i ∈ s, directionalDeriv v (Φ i) r) W := fun v r hr =>
    directionalDeriv_sum_apply s (fun i hi => hd (hΦ i hi) r hr) v
  have hS : ∀ (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
      {Ψ : ι → ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n},
      (∀ i ∈ s, ContDiffOn ℝ ∞ (Ψ i) W) → ∀ r ∈ W,
        ckCoordSpatialOp c (fun r => ∑ i ∈ s, Ψ i r) r = ∑ i ∈ s, ckCoordSpatialOp c (Ψ i) r :=
    fun c Ψ hΨ r hr => by
      simp only [ckCoordSpatialOp, directionalDeriv_sum_apply s (fun i hi => hd (hΨ i hi) r hr),
        map_sum]
      rw [Finset.sum_comm]
  have hTs : ∀ i ∈ s, ContDiffOn ℝ ∞ (𝒯 (Φ i)) W := fun i hi =>
    contDiffOn_directionalDeriv hW (hΦ i hi) _
  have hRs : ∀ i ∈ s, ContDiffOn ℝ ∞ (ℛ (Φ i)) W := fun i hi =>
    contDiffOn_ckCoordSpatialOp hW (hΦ i hi)
  simp only [ckCoordSandwich]
  rw [directionalDeriv_eqOn hW (hT _) _ hq, ckCoordSpatialOp_eqOn hW (hT _) hq,
    ckCoordSpatialOp_eqOn hW (hT _) hq, ckCoordSpatialOp_eqOn hW (hS _ hΦ) hq,
    directionalDeriv_sum_apply s (fun i hi => hd (hTs i hi) q hq), hS _ hTs q hq,
    hS _ hTs q hq, hS _ hRs q hq]
  simp only [Finset.sum_add_distrib]

end Sandwich

/-! ## Monogenic functions are inframonogenic -/

section Monogenic

variable {W : Set (ℝ × EuclideanPoint n)} {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- Two constant-coefficient spatial operators with commuting coefficients commute on smooth
functions. -/
theorem ckCoordSpatialOp_comm (hW : IsOpen W)
    {c c' : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n}
    (hc : ∀ j k v, c j (c' k v) = c' k (c j v))
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hΦ : ContDiffOn ℝ ∞ Φ W)
    {q : ℝ × EuclideanPoint n} (hq : q ∈ W) :
    ckCoordSpatialOp c (ckCoordSpatialOp c' Φ) q = ckCoordSpatialOp c' (ckCoordSpatialOp c Φ) q := by
  have hdd : ∀ j, DifferentiableAt ℝ (directionalDeriv (dᵢ j) Φ) q := fun j =>
    ((contDiffOn_directionalDeriv hW hΦ _).contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  have hd : ∀ (b : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) j,
      DifferentiableAt ℝ (fun r => b j (directionalDeriv (dᵢ j) Φ r)) q := fun b j =>
    (b j).differentiableAt.comp q (hdd j)
  have hΦq : ContDiffAt ℝ 2 Φ q := (hΦ.contDiffAt (hW.mem_nhds hq)).of_le (by simp)
  have key : ∀ (b b' : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n),
      ckCoordSpatialOp b (ckCoordSpatialOp b' Φ) q =
        ∑ j, ∑ k, b j (b' k (directionalDeriv (dᵢ j) (directionalDeriv (dᵢ k) Φ) q)) := by
    intro b b'
    simp only [ckCoordSpatialOp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ckCoordSpatialOp b' Φ = fun r => ∑ k, b' k (directionalDeriv (dᵢ k) Φ r) from rfl,
      directionalDeriv_sum_apply _ (fun k _ => hd b' k), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [directionalDeriv_clm_apply (b' k) (hdd k)]
  rw [key, key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hc, directionalDeriv_comm hΦq]

/-- Left and right multiplication by generators commute. -/
theorem cliffordCoordinateMulι_mulιRight (j k : Fin n) (v : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMulι j (cliffordCoordinateMulιRight k v) =
      cliffordCoordinateMulιRight k (cliffordCoordinateMulι j v) := by
  simp [cliffordCoordinateMulι, cliffordCoordinateMulιRight, cliffordCoordMulRight_eq, mul_assoc]

/-- **[MPS09, p. 2]: monogenic functions are inframonogenic.** -/
theorem SmoothCKMonogenicOnNhd.ckInframonogenicOn (hW : IsOpen W)
    (hF : SmoothCKMonogenicOnNhd F W) : CKInframonogenicOn F W := by
  obtain ⟨hs, hD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hW).1 hF
  set Φ := ckCoordinates F
  have hd : ∀ r ∈ W, DifferentiableAt ℝ Φ r := fun r hr =>
    (hs.contDiffAt (hW.mem_nhds hr)).differentiableAt (by simp)
  have hT : EqOn (𝒯 Φ) (fun r => -ℒ Φ r) W := fun r hr => by
    have h := hD hr
    rw [Pi.zero_apply] at h
    have h' := congrArg (𝔈) h
    rw [smoothCKDirac, map_add, coord_smoothCKTimeDerivative (hd r hr),
      coord_smoothCKSpatialDirac (hd r hr), map_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'
  refine (ckInframonogenicOn_iff hW hs).2 fun q hq => ?_
  change ckCoordSandwich Φ q = 0
  simp only [ckCoordSandwich]
  rw [directionalDeriv_eqOn hW hT _ hq, directionalDeriv_neg_apply (f := ℒ Φ),
    directionalDeriv_ckCoordSpatialOp hW hs _ hq,
    ckCoordSpatialOp_eqOn (c := cliffordCoordinateMulιRight) hW hT hq,
    ckCoordSpatialOp_neg_apply,
    ckCoordSpatialOp_comm hW (fun j k v => cliffordCoordinateMulι_mulιRight j k v) hs hq]
  abel

/-- **Right monogenic functions are inframonogenic**: `F∂ = 0` and `F` smooth on the open `W`. -/
theorem ckInframonogenicOn_of_smoothCKRightDirac_eqOn (hW : IsOpen W)
    (hs : ContDiffOn ℝ ∞ (ckCoordinates F) W) (hF : EqOn (smoothCKRightDirac F) 0 W) :
    CKInframonogenicOn F W := by
  set Φ := ckCoordinates F
  have hT : EqOn (𝒯 Φ) (fun r => -ℛ Φ r) W := fun r hr => by
    have h := ckCoordinates_smoothCKRightDirac_eqOn hW hs hr
    simp only [ckCoordinates, hF hr, Pi.zero_apply, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  refine (ckInframonogenicOn_iff hW hs).2 fun q hq => ?_
  change ckCoordSandwich Φ q = 0
  simp only [ckCoordSandwich]
  rw [directionalDeriv_eqOn hW hT _ hq, directionalDeriv_neg_apply (f := ℛ Φ),
    directionalDeriv_ckCoordSpatialOp hW hs _ hq,
    ckCoordSpatialOp_eqOn (c := cliffordCoordinateMulι) hW hT hq,
    ckCoordSpatialOp_neg_apply]
  abel

end Monogenic

/-! ## Finite sums: the second display of p. 3 -/

section FiniteSum

variable {Ω : Set (EuclideanPoint n)}

/-- `∂F∂` of a finite sum of smooth functions is the sum of the `∂Fᵢ∂`. -/
theorem smoothCKDirac_smoothCKRightDirac_finset_sum {ι : Type*} (s : Finset ι)
    {W : Set (ℝ × EuclideanPoint n)} (hW : IsOpen W)
    {F : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, ContDiffOn ℝ ∞ (ckCoordinates (F i)) W) {q : ℝ × EuclideanPoint n}
    (hq : q ∈ W) :
    smoothCKDirac (smoothCKRightDirac fun r => ∑ i ∈ s, F i r) q =
      ∑ i ∈ s, smoothCKDirac (smoothCKRightDirac (F i)) q := by
  have hc : ckCoordinates (fun r => ∑ i ∈ s, F i r) = fun r => ∑ i ∈ s, ckCoordinates (F i) r := by
    funext r; simp [ckCoordinates, map_sum]
  have hs : ContDiffOn ℝ ∞ (ckCoordinates fun r => ∑ i ∈ s, F i r) W := by
    rw [hc]; exact ContDiffOn.sum hF
  apply (𝔈).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac_smoothCKRightDirac hW hs hq, hc,
    ckCoordSandwich_sum_apply s hW hF hq, map_sum]
  exact Finset.sum_congr rfl fun i hi =>
    (euclideanCliffordCoordinateEquiv_smoothCKDirac_smoothCKRightDirac hW (hF i hi) hq).symm

/-- **[MPS09, p. 3, second display]**, for a finite sum `F = ∑_{n ≤ N} x₀ⁿAₙ` with `Aₙ` smooth
on the open `Ω` and `Aₙ = 0` for `n > N`: at `(x₀, x)`, `x ∈ Ω`,
`∂F∂ = ∑_{n ≤ N} x₀ⁿ((n + 2)(n + 1)Aₙ₊₂ + (n + 1)(∂ₓAₙ₊₁ + Aₙ₊₁∂ₓ) + ∂ₓAₙ∂ₓ)`. -/
theorem smoothCKDirac_smoothCKRightDirac_sum_pow_smul (hΩ : IsOpen Ω)
    {A : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} (hA : ∀ k, CliffordSmoothOn (A k) Ω)
    (N : ℕ) (hN : ∀ k, N < k → A k = 0) {p : ℝ × EuclideanPoint n} (hp : p.2 ∈ Ω) :
    smoothCKDirac (smoothCKRightDirac fun q => ∑ k ∈ range (N + 1), q.1 ^ k • A k q.2) p =
      ∑ k ∈ range (N + 1), p.1 ^ k • ((((k + 2) * (k + 1) : ℕ) : ℝ) • A (k + 2) p.2 +
        ((k + 1 : ℕ) : ℝ) • (smoothDirac (A (k + 1)) p.2 + smoothRightDirac (A (k + 1)) p.2) +
          smoothDirac (smoothRightDirac (A k)) p.2) := by
  set W : Set (ℝ × EuclideanPoint n) := {q | q.2 ∈ Ω}
  have hW : IsOpen W := isOpen_slab hΩ
  have hs : ∀ k ∈ range (N + 1), ContDiffOn ℝ ∞
      (ckCoordinates fun q : ℝ × EuclideanPoint n => q.1 ^ k • A k q.2) W := fun k _ => by
    have h : ckCoordinates (fun q : ℝ × EuclideanPoint n => q.1 ^ k • A k q.2) =
        fun q => q.1 ^ k • cliffordCoordinates (A k) q.2 := by
      funext q; simp [ckCoordinates]
    rw [h]
    exact (contDiff_fst.pow k).contDiffOn.smul ((hA k).comp contDiffOn_snd fun q hq => hq)
  rw [smoothCKDirac_smoothCKRightDirac_finset_sum _ hW hs hp]
  simp only [smoothCKDirac_smoothCKRightDirac_pow_smul hΩ (hA _) _ hp]
  set t := p.1
  set x := p.2
  -- the three pieces
  set f₁ : ℕ → EuclideanCliffordAlgebra n := fun k => (((k * (k - 1) : ℕ) : ℝ) * t ^ (k - 2)) • A k x
  set f₂ : ℕ → EuclideanCliffordAlgebra n := fun k =>
    ((k : ℝ) * t ^ (k - 1)) • (smoothDirac (A k) x + smoothRightDirac (A k) x)
  have hzero : ∀ k, N < k → f₁ k = 0 ∧ f₂ k = 0 := fun k hk => by
    simp only [f₁, f₂, hN k hk, smoothDirac_zero, smoothRightDirac_zero, Pi.zero_apply,
      smul_zero, add_zero, and_self]
  have h₁ : ∑ k ∈ range (N + 1), f₁ k =
      ∑ k ∈ range (N + 1), t ^ k • ((((k + 2) * (k + 1) : ℕ) : ℝ) • A (k + 2) x) := by
    have e : ∑ k ∈ range (N + 1 + 1 + 1), f₁ k = ∑ k ∈ range (N + 1), f₁ k := by
      rw [Finset.sum_range_succ f₁ (N + 1 + 1), Finset.sum_range_succ f₁ (N + 1),
        (hzero (N + 1) (by omega)).1, (hzero (N + 1 + 1) (by omega)).1, add_zero, add_zero]
    rw [← e, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f₁, Nat.zero_sub, mul_zero, Nat.cast_zero, zero_mul, zero_smul, add_zero,
      Nat.sub_self]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega,
      show k + 1 + 1 = k + 2 by omega]
    congr 1
    push_cast
    ring
  have h₂ : ∑ k ∈ range (N + 1), f₂ k =
      ∑ k ∈ range (N + 1), t ^ k • (((k + 1 : ℕ) : ℝ) •
        (smoothDirac (A (k + 1)) x + smoothRightDirac (A (k + 1)) x)) := by
    have e : ∑ k ∈ range (N + 1 + 1), f₂ k = ∑ k ∈ range (N + 1), f₂ k := by
      rw [Finset.sum_range_succ f₂ (N + 1), (hzero (N + 1) (by omega)).2, add_zero]
    rw [← e, Finset.sum_range_succ']
    simp only [f₂, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, show k + 1 - 1 = k by omega]
    congr 1
    push_cast
    ring
  have hsplit : ∀ k, (((k * (k - 1) : ℕ) : ℝ) * t ^ (k - 2)) • A k x +
      ((k : ℝ) * t ^ (k - 1)) • (smoothDirac (A k) x + smoothRightDirac (A k) x) +
        t ^ k • smoothDirac (smoothRightDirac (A k)) x =
      f₁ k + f₂ k + t ^ k • smoothDirac (smoothRightDirac (A k)) x := fun k => rfl
  rw [Finset.sum_congr rfl fun k _ => hsplit k]
  simp only [Finset.sum_add_distrib, smul_add]
  rw [h₁, h₂]
  simp only [smul_add, Finset.sum_add_distrib]

end FiniteSum

/-! ## The recurrence makes a finite sum inframonogenic -/

section FiniteRecurrence

variable {Ω : Set (EuclideanPoint n)}

/-- **[MPS09, p. 3]**, the converse direction for finite sums: if `Aₙ` is smooth on the open `Ω`,
`Aₙ = 0` for `n > N`, and on `Ω`
`Aₙ₊₂ = −1/((n + 2)(n + 1)) ((n + 1)(∂ₓAₙ₊₁ + Aₙ₊₁∂ₓ) + ∂ₓAₙ∂ₓ)`, then `F = ∑_{n ≤ N} x₀ⁿAₙ` is
inframonogenic in `ℝ × Ω`. -/
theorem ckInframonogenicOn_sum_pow_smul_of_recurrence (hΩ : IsOpen Ω)
    {A : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} (hA : ∀ k, CliffordSmoothOn (A k) Ω)
    (N : ℕ) (hN : ∀ k, N < k → A k = 0)
    (hrec : ∀ k, ∀ x ∈ Ω, A (k + 2) x =
      -(1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) • (((k : ℝ) + 1) •
        (smoothDirac (A (k + 1)) x + smoothRightDirac (A (k + 1)) x) +
          smoothDirac (smoothRightDirac (A k)) x)) :
    CKInframonogenicOn (fun q => ∑ k ∈ range (N + 1), q.1 ^ k • A k q.2)
      {q : ℝ × EuclideanPoint n | q.2 ∈ Ω} := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h : ckCoordinates (fun q : ℝ × EuclideanPoint n => ∑ k ∈ range (N + 1), q.1 ^ k • A k q.2)
        = fun q => ∑ k ∈ range (N + 1), q.1 ^ k • cliffordCoordinates (A k) q.2 := by
      funext q; simp [ckCoordinates, map_sum]
    rw [h]
    exact (ContDiffOn.sum fun k _ => (contDiff_fst.pow k).contDiffOn.smul
      ((hA k).comp contDiffOn_snd fun q hq => hq)).of_le (by simp)
  · rw [smoothCKDirac_smoothCKRightDirac_sum_pow_smul hΩ hA N hN hp]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hrec k p.2 hp, smul_smul]
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hc : (((k + 2) * (k + 1) : ℕ) : ℝ) * -(1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) = -1 := by
      push_cast
      field_simp
    rw [hc]
    push_cast
    module

end FiniteRecurrence

end CliffordAnalysis
