/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.FunctionTheory.CKPrimitive

/-!
# Smooth conjugate harmonic functions

[BDS02, Theorem 1, p. 1559]: for `U` harmonic on an open `Ω ⊂ ℝ^{m+1}` normal with respect to the
`e₀`-direction, there is a harmonic `V` conjugate to `U`: `U + e₀V` is monogenic, that is
[BDS02, (7), p. 1558]

`∂₀ V + D U = 0`,   `D V + ∂₀ U = 0`.

In the CK model (`CK/ConjugatePotential.lean`, where the polynomial case is proved, explains the
reading of `e₀`) this is `exists_conjugateHarmonic_smooth`, `n + 1 ≥ 2`, on every open `Ω` containing
with each `(t, x)` the segment from `(0, x)` — the source's normal domains with `x₀* = 0` — for `U`
with harmonic coordinates; `V` is harmonic and `U + V` monogenic. Two conjugates differ by a `W`
with `∂₀ W = 0` and `D W = 0` (`smoothCKTimeDerivative_sub_eq_zero_of_conjugate`), the source's
remark on p. 1558.

The proof is not the source's. It splits `U = F₁ + F₂` with `(∂₀ + D) F₁ = 0` and `(∂₀ − D) F₂ = 0`
[BDS82, 28.2] (`exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero`) and takes
`V = F₁ − F₂`: then `∂₀ V + D U = (∂₀ + D) F₁ − (∂₀ − D) F₂` and `D V + ∂₀ U = (∂₀ + D) F₁ + (∂₀ − D) F₂`.
The source's potential `H = ∫_{x₀*}^{x₀} U − h` with `Δ_x h = ∂₀ U(x₀*, ·)` is not constructed; the
solvability on open sets it needs enters through the splitting, which rests on `D f = g` on open
sets (`FunctionTheory/DiracSolvabilityOpen.lean`).

For `U = u` real, [BDS02, Corollary 1, p. 1560] gives a conjugate that is a vector at every point
(`exists_conjugateHarmonic_smooth_vector`), `V = P − u` for the monogenic primitive `P` of `(∂₀ − D) u` built with
`ψ = u(0, ·) + D φ`, `Δ φ = ∂₀ u(0, ·)` real (`smoothCKMonogenicOnNhd_integral_add`): the scalar part of `P` is
`∫₀ᵗ ∂₀ u + u(0, ·) = u`, and `(∂₀ − D) u`, `u` and `D φ` have no part of grade above `1`. This is the source's
potential `H = ∫ u − φ` in the form `V = −D H` takes on the primitive.
-/

noncomputable section

open Filter Topology Set InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

/-- `D` of the slices in coordinates. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    euclideanCliffordCoordinateEquiv n (smoothCKSpatialDirac F p) =
      ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (ckCoordinates F) p ((0 : ℝ), standardBasisVector j)) := by
  have h := euclideanCliffordCoordinateEquiv_smoothCKDirac hF
  rw [smoothCKDirac, map_add, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF] at h
  exact add_left_cancel h

/-- Coordinates of a difference. -/
theorem ckCoordinates_sub (F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => F q - G q) = ckCoordinates F - ckCoordinates G := by
  funext q; simp [ckCoordinates]

/-- Coordinates of a real multiple. -/
theorem ckCoordinates_smul (c : ℝ) (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => c • F q) = c • ckCoordinates F := by
  funext q; simp [ckCoordinates]

/-- `∂₀` is additive at points of differentiability. -/
theorem smoothCKTimeDerivative_sub_apply {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKTimeDerivative (fun q => F q - G q) p =
      smoothCKTimeDerivative F p - smoothCKTimeDerivative G p := by
  have hFG : DifferentiableAt ℝ (ckCoordinates (fun q => F q - G q)) p := by
    rw [ckCoordinates_sub]; exact hF.sub hG
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_sub, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hFG,
    euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF,
    euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hG, ckCoordinates_sub,
    fderiv_sub hF hG]
  rfl

/-- `D` of the slices is additive at points of differentiability. -/
theorem smoothCKSpatialDirac_sub_apply {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKSpatialDirac (fun q => F q - G q) p =
      smoothCKSpatialDirac F p - smoothCKSpatialDirac G p := by
  have hFG : DifferentiableAt ℝ (ckCoordinates (fun q => F q - G q)) p := by
    rw [ckCoordinates_sub]; exact hF.sub hG
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_sub, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hFG,
    euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hF,
    euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hG, ← Finset.sum_sub_distrib,
    ckCoordinates_sub, fderiv_sub hF hG]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_apply, map_sub]

/-- **Smooth conjugate harmonic functions** [BDS02, Theorem 1, p. 1559], in the CK model,
`n + 1 ≥ 2`: for `U` with harmonic coordinates on an open `Ω ⊆ ℝ × ℝ^{n+1}` containing with each
`(t, x)` the segment from `(0, x)` — the source's normal domains with `x₀* = 0` — there is `V`, harmonic
on `Ω`, with the system [BDS02, (7), p. 1558]
`∂₀ V + D U = 0`, `D V + ∂₀ U = 0`, and `U + V` monogenic. With `U = F₁ + F₂`, `F₁` monogenic and `F₂`
conjugate-monogenic (`exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero`),
`V = F₁ − F₂`. -/
theorem exists_conjugateHarmonic_smooth (hn : 2 ≤ n + 1) {Ω : Set (ℝ × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {U : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      HarmonicOnNhd (ckCoordinates V ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω) ∧
      SmoothCKMonogenicOnNhd (fun p => U p + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0 := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hUF⟩ :=
    exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero hn hΩ hseg hU
  have hUfun : U = fun p => F₁ p + F₂ p := funext hUF
  have hF₂fun : F₂ = fun p => U p - F₁ p := funext fun p => by rw [hUF p, add_sub_cancel_left]
  obtain ⟨hs₁, hD₁⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hF₁
  have hdU : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates U) p := fun p hp => by
    have hy : (ckSpaceEquiv (n + 1)).symm p ∈ ckSpaceEquiv (n + 1) ⁻¹' Ω := by simpa using hp
    have h := (contDiffAt_of_harmonicAt_pi (by omega) (hU _ hy)).comp p
      (ckSpaceEquiv (n + 1)).symm.contDiff.contDiffAt
    rw [show (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) ∘ (ckSpaceEquiv (n + 1)).symm =
      ckCoordinates U from funext fun x => by simp] at h
    exact h.differentiableAt (by simp)
  have hd₁ : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates F₁) p := fun p hp =>
    (hs₁.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hd₂ : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates F₂) p := fun p hp => by
    rw [hF₂fun, ckCoordinates_sub]; exact (hdU p hp).sub (hd₁ p hp)
  refine ⟨fun p => F₁ p - F₂ p, ?_, ?_, fun p hp => ?_⟩
  · -- `V = 2 F₁ − U`
    have hV : ckCoordinates (fun p => F₁ p - F₂ p) ∘ ckSpaceEquiv (n + 1) =
        (2 : ℝ) • (ckCoordinates F₁ ∘ ckSpaceEquiv (n + 1)) - ckCoordinates U ∘ ckSpaceEquiv (n + 1) := by
      funext y
      simp only [Function.comp_apply, ckCoordinates, Pi.sub_apply, Pi.smul_apply, hF₂fun, map_sub]
      rw [two_smul]; abel
    rw [hV]
    exact ((harmonicOnNhd_ckCoordinates_comp hΩ hF₁).const_smul).sub hU
  · have h2 : (fun p => U p + (F₁ p - F₂ p)) = fun p => (2 : ℝ) • F₁ p := by
      funext p; rw [hUF p, two_smul]; abel
    rw [h2]
    exact hF₁.const_smul hΩ 2
  · have e₁ : smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p = 0 := hD₁ hp
    have e₂ : smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p = 0 := hF₂ p hp
    have hT : smoothCKTimeDerivative F₂ p = smoothCKTimeDerivative U p - smoothCKTimeDerivative F₁ p := by
      rw [hF₂fun]; exact smoothCKTimeDerivative_sub_apply (hdU p hp) (hd₁ p hp)
    have hS : smoothCKSpatialDirac F₂ p = smoothCKSpatialDirac U p - smoothCKSpatialDirac F₁ p := by
      rw [hF₂fun]; exact smoothCKSpatialDirac_sub_apply (hdU p hp) (hd₁ p hp)
    rw [smoothCKTimeDerivative_sub_apply (hd₁ p hp) (hd₂ p hp),
      smoothCKSpatialDirac_sub_apply (hd₁ p hp) (hd₂ p hp)]
    constructor
    · calc smoothCKTimeDerivative F₁ p - smoothCKTimeDerivative F₂ p + smoothCKSpatialDirac U p
          = (smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p) -
              (smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p) := by rw [hS]; abel
        _ = 0 := by rw [e₁, e₂, sub_zero]
    · calc smoothCKSpatialDirac F₁ p - smoothCKSpatialDirac F₂ p + smoothCKTimeDerivative U p
          = (smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p) +
              (smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p) := by rw [hT]; abel
        _ = 0 := by rw [e₁, e₂, add_zero]

/-- **The conjugate is unique up to a function monogenic in `x` and constant in `x₀`**
[BDS02, p. 1558]: two solutions `V`, `V'` of [BDS02, (7)] for the same `U` differ by `W = V − V'` with
`∂₀ W = 0` and `D W = 0`. -/
theorem smoothCKTimeDerivative_sub_eq_zero_of_conjugate
    {U V V' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hV : DifferentiableAt ℝ (ckCoordinates V) p) (hV' : DifferentiableAt ℝ (ckCoordinates V') p)
    (h₁ : smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0)
    (h₁' : smoothCKTimeDerivative V' p + smoothCKSpatialDirac U p = 0)
    (h₂ : smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0)
    (h₂' : smoothCKSpatialDirac V' p + smoothCKTimeDerivative U p = 0) :
    smoothCKTimeDerivative (fun q => V q - V' q) p = 0 ∧
      smoothCKSpatialDirac (fun q => V q - V' q) p = 0 := by
  rw [smoothCKTimeDerivative_sub_apply hV hV', smoothCKSpatialDirac_sub_apply hV hV']
  constructor
  · rw [eq_neg_of_add_eq_zero_left h₁, eq_neg_of_add_eq_zero_left h₁', sub_self]
  · rw [eq_neg_of_add_eq_zero_left h₂, eq_neg_of_add_eq_zero_left h₂', sub_self]

/-! ## The vector-valued conjugate of a real harmonic function [BDS02, Corollary 1] -/

section Vector

open scoped ContDiff

/-- The coordinates of `1`: `e_∅`. -/
theorem euclideanCliffordCoordinateEquiv_one (n : ℕ) :
    euclideanCliffordCoordinateEquiv n 1 = Pi.single ∅ 1 := by
  classical
  rw [← euclideanCliffordBasis_empty]
  funext s
  rw [show euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n ∅) s =
      (euclideanCliffordBasis n).repr (euclideanCliffordBasis n ∅) s from rfl, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-- The coordinates of `eᵢ`: `e_{{i}}`. -/
theorem euclideanCliffordCoordinateEquiv_ι_standardBasisVector {n : ℕ} (i : Fin n) :
    euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      Pi.single {i} 1 := by
  classical
  rw [← euclideanCliffordBasis_singleton]
  funext s
  rw [show euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n {i}) s =
      (euclideanCliffordBasis n).repr (euclideanCliffordBasis n {i}) s from rfl, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-- `∂ᵢ (c 1) = (∂ᵢ c) 1` for a real function `c`. -/
theorem smoothPartial_smul_one {n : ℕ} (c : EuclideanPoint n → ℝ) (i : Fin n) (x : EuclideanPoint n) :
    smoothPartial i (fun y => c y • (1 : EuclideanCliffordAlgebra n)) x =
      deriv (fun t => c (Function.update x i t)) (x i) • (1 : EuclideanCliffordAlgebra n) := by
  classical
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothPartial, LinearEquiv.apply_symm_apply, map_smul, euclideanCliffordCoordinateEquiv_one]
  funext s
  simp only [map_smul, euclideanCliffordCoordinateEquiv_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **`D` of a real function is a vector**: its coordinates off the singletons vanish. -/
theorem euclideanCliffordCoordinateEquiv_smoothDirac_smul_one {n : ℕ} (c : EuclideanPoint n → ℝ)
    (x : EuclideanPoint n) {s : Finset (Fin n)} (hs : s.card ≠ 1) :
    euclideanCliffordCoordinateEquiv n (smoothDirac (fun y => c y • (1 : EuclideanCliffordAlgebra n)) x) s = 0 := by
  classical
  simp only [smoothDirac, smoothPartial_smul_one, smul_eq_mul, mul_smul_comm, mul_one, map_sum, map_smul,
    euclideanCliffordCoordinateEquiv_ι_standardBasisVector, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right (fun h => hs (by rw [h, Finset.card_singleton])), mul_zero]

/-- The coordinates of `∂₀ (u 1)` for a real `u`: `∂₀u` at `∅`, `0` elsewhere. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one {n : ℕ} (u : ℝ × EuclideanPoint n → ℝ)
    (p : ℝ × EuclideanPoint n) (s : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra n)) p) s =
      if s = ∅ then deriv (fun t => u (t, p.2)) p.1 else 0 := by
  classical
  rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  simp only [map_smul, euclideanCliffordCoordinateEquiv_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The scalar part commutes with the Laplacian** at a point where the coordinates are `C²`. -/
theorem smoothLaplacian_cliffordScalarCoord_smul_one {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n}
    (hf : ContDiffAt ℝ 2 (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv n).symm x)) :
    smoothLaplacian (fun y => cliffordScalarCoord n (f y) • (1 : EuclideanCliffordAlgebra n)) x =
      cliffordScalarCoord n (smoothLaplacian f x) • (1 : EuclideanCliffordAlgebra n) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n,
      L = (ContinuousLinearMap.proj (∅ : Finset (Fin n))).smulRight (Pi.single ∅ 1 : EuclideanCliffordCoordinates n) :=
    ⟨_, rfl⟩
  have hsc : ∀ a : EuclideanCliffordAlgebra n, cliffordScalarCoord n a = euclideanCliffordCoordinateEquiv n a ∅ :=
    fun a => rfl
  have hcomp : cliffordCoordinatesL2 (fun y => cliffordScalarCoord n (f y) • (1 : EuclideanCliffordAlgebra n)) =
      L ∘ cliffordCoordinatesL2 f := by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, hL, hsc, euclideanCliffordCoordinateEquiv_one]
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothLaplacian, LinearEquiv.apply_symm_apply, hcomp, hf.laplacian_CLM_comp_left, map_smul,
    euclideanCliffordCoordinateEquiv_one, hL, hsc, smoothLaplacian, LinearEquiv.apply_symm_apply]
  rfl

/-- **The vector-valued conjugate of a real harmonic function** [BDS02, Corollary 1, p. 1560], `n + 1 ≥ 2`: for `u`
real and harmonic on an open `Ω` containing with each `(t, x)` the segment from `(0, x)`, there is `V`, a vector at
every point of `Ω`, solving [BDS02, (7)] with `U = u`, and `u + V` is monogenic. As the source, `V = P − u` for the
monogenic primitive `P = ∫₀ᵗ (∂₀ − D) u + ψ` of `(∂₀ − D) u` with `ψ = u(0, ·) + D φ`, `Δ φ = ∂₀ u(0, ·)` real: the
scalar part of `P` is `u`, and no part of higher grade occurs. -/
theorem exists_conjugateHarmonic_smooth_vector (hn : 2 ≤ n + 1) {Ω : Set (ℝ × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {u : ℝ × EuclideanPoint (n + 1) → ℝ}
    (hu : HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1))) ∘
      ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ p ∈ Ω, ∀ s : Finset (Fin (n + 1)), s.card ≠ 1 → euclideanCliffordCoordinateEquiv (n + 1) (V p) s = 0) ∧
      SmoothCKMonogenicOnNhd (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1)) + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p +
          smoothCKSpatialDirac (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 ∧
        smoothCKSpatialDirac V p +
          smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 := by
  classical
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      U = fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1)) := ⟨_, rfl⟩
  rw [← hUdef] at hu ⊢
  set 𝔈' := euclideanCliffordCoordinateEquiv (n + 1)
  -- smoothness of `U`
  have hsmU : ∀ p ∈ Ω, ContDiffAt ℝ ∞ (ckCoordinates U) p := fun p hp => by
    have hy : (ckSpaceEquiv (n + 1)).symm p ∈ ckSpaceEquiv (n + 1) ⁻¹' Ω := by simpa using hp
    have h := (contDiffAt_of_harmonicAt_pi (by omega) (hu _ hy)).comp p
      (ckSpaceEquiv (n + 1)).symm.contDiff.contDiffAt
    rwa [show (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) ∘ (ckSpaceEquiv (n + 1)).symm = ckCoordinates U from
      funext fun x => by simp] at h
  have hdU : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates U) p := fun p hp =>
    (hsmU p hp).differentiableAt (by simp)
  have hUs : ContDiffOn ℝ ∞ (ckCoordinates U) Ω := fun p hp => (hsmU p hp).contDiffWithinAt
  have hU0 : ∀ q, 𝔈' (U q) ∅ = u q := fun q => by
    simp [hUdef, 𝔈', euclideanCliffordCoordinateEquiv_one]
  have hUs' : ∀ q (s : Finset (Fin (n + 1))), s ≠ ∅ → 𝔈' (U q) s = 0 := fun q s hs => by
    simp [hUdef, 𝔈', euclideanCliffordCoordinateEquiv_one, hs]
  -- `G = (∂₀ − D) U`, monogenic
  obtain ⟨G, hGdef⟩ : ∃ G, G = smoothCKConjugateDirac U := ⟨_, rfl⟩
  have hG : SmoothCKMonogenicOnNhd G Ω := hGdef ▸ smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) hΩ hu
  -- the slice
  obtain ⟨Ω₀, hΩ₀def⟩ : ∃ Ω₀ : Set (EuclideanPoint (n + 1)), Ω₀ = (fun x => ((0 : ℝ), x)) ⁻¹' Ω := ⟨_, rfl⟩
  have hΩ₀ : IsOpen Ω₀ := hΩ₀def ▸ hΩ.preimage (continuous_const.prodMk continuous_id)
  have hsl : ContDiffOn ℝ ∞ (fun x : EuclideanPoint (n + 1) => ((0 : ℝ), x)) Ω₀ :=
    (contDiffOn_const.prodMk contDiffOn_id)
  have hslm : MapsTo (fun x : EuclideanPoint (n + 1) => ((0 : ℝ), x)) Ω₀ Ω := fun x hx => by
    rw [hΩ₀def] at hx; exact hx
  -- `h = ∂₀ U(0, ·)`, scalar and smooth
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun x => smoothCKTimeDerivative U ((0 : ℝ), x) := ⟨_, rfl⟩
  have hhs : CliffordSmoothOn h Ω₀ := by
    rw [cliffordSmoothOn_iff]
    have hfd : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (ckCoordinates U) q ((1 : ℝ), (0 : EuclideanPoint (n + 1)))) Ω :=
      (ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : EuclideanPoint (n + 1)))).contDiff.comp_contDiffOn
        (hUs.fderiv_of_isOpen hΩ (by simp))
    refine (hfd.comp hsl hslm).congr fun x hx => ?_
    simp only [cliffordCoordinates_apply, hhdef, Function.comp_apply]
    exact euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdU _ (hslm hx))
  have hhscal : ∀ x, cliffordScalarCoord (n + 1) (h x) • (1 : EuclideanCliffordAlgebra (n + 1)) = h x := fun x => by
    apply 𝔈'.injective
    funext s
    have h1 := euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one u ((0 : ℝ), x) s
    have h0 := euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one u ((0 : ℝ), x) ∅
    rw [← hUdef] at h1 h0
    simp only [map_smul, euclideanCliffordCoordinateEquiv_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      hhdef, 𝔈']
    rw [show cliffordScalarCoord (n + 1) (smoothCKTimeDerivative U ((0 : ℝ), x)) =
      euclideanCliffordCoordinateEquiv (n + 1) (smoothCKTimeDerivative U ((0 : ℝ), x)) ∅ from rfl, h0, h1]
    split_ifs <;> simp_all
  -- `φ` real with `Δ φ = h`
  obtain ⟨φt, hφts, hφtΔ⟩ := exists_smoothLaplacian_eqOn_of_cliffordSmoothOn hn hΩ₀ hhs
  obtain ⟨φ, hφdef⟩ : ∃ φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      φ = fun x => cliffordScalarCoord (n + 1) (φt x) • (1 : EuclideanCliffordAlgebra (n + 1)) := ⟨_, rfl⟩
  have hφs : CliffordSmoothOn φ Ω₀ := by
    rw [cliffordSmoothOn_iff]
    have : cliffordCoordinates φ = fun x => (cliffordCoordinates φt x ∅) • 𝔈' 1 := by
      funext x; simp [hφdef, cliffordCoordinates_apply, 𝔈']; rfl
    rw [this]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) ∅).contDiff.comp_contDiffOn
      hφts).smul contDiffOn_const
  have hφΔ : EqOn (smoothLaplacian φ) h Ω₀ := fun x hx => by
    have hc : ContDiffAt ℝ 2 (cliffordCoordinatesL2 φt) ((euclideanSpaceEquiv (n + 1)).symm x) := by
      have h0 : ContDiffAt ℝ ∞ (cliffordCoordinates φt) x := hφts.contDiffAt (hΩ₀.mem_nhds hx)
      have h1 : ContDiffAt ℝ 2 (cliffordCoordinates φt) (euclideanSpaceEquiv (n + 1)
          ((euclideanSpaceEquiv (n + 1)).symm x)) := by
        rw [ContinuousLinearEquiv.apply_symm_apply]; exact h0.of_le (by simp)
      exact h1.comp ((euclideanSpaceEquiv (n + 1)).symm x) (euclideanSpaceEquiv (n + 1)).contDiff.contDiffAt
    rw [hφdef, smoothLaplacian_cliffordScalarCoord_smul_one hc, hφtΔ hx, hhscal]
  -- `ψ = U(0, ·) + D φ`
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      ψ = fun x => U ((0 : ℝ), x) + smoothDirac φ x := ⟨_, rfl⟩
  have hU0s : CliffordSmoothOn (fun x => U ((0 : ℝ), x)) Ω₀ := by
    rw [cliffordSmoothOn_iff]
    exact hUs.comp hsl hslm
  have hDφs : CliffordSmoothOn (smoothDirac φ) Ω₀ := hφs.smoothDirac hΩ₀
  have hψs : CliffordSmoothOn ψ ((fun x => ((0 : ℝ), x)) ⁻¹' Ω) := by
    rw [← hΩ₀def, hψdef]
    exact hU0s.add hDφs
  have hψD : ∀ x ∈ (fun x => ((0 : ℝ), x)) ⁻¹' Ω, smoothDirac ψ x = -G ((0 : ℝ), x) := by
    intro x hx
    rw [← hΩ₀def] at hx
    have hd1 : DifferentiableAt ℝ (cliffordCoordinates fun y => U ((0 : ℝ), y)) x :=
      (hU0s.contDiffAt (hΩ₀.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (cliffordCoordinates (smoothDirac φ)) x :=
      (hDφs.contDiffAt (hΩ₀.mem_nhds hx)).differentiableAt (by simp)
    rw [hψdef, smoothDirac_add_apply hd1 hd2, hφs.smoothDirac_smoothDirac_eqOn hΩ₀ hx, Pi.neg_apply, hφΔ hx,
      hGdef, smoothCKConjugateDirac, hhdef]
    simp only [smoothCKSpatialDirac]
    abel
  -- the primitive
  obtain ⟨hPm, hPt⟩ := smoothCKMonogenicOnNhd_integral_add hΩ hseg hG hψs hψD
  set P := fun p : ℝ × EuclideanPoint (n + 1) => (𝔈').symm ((∫ s in (0 : ℝ)..p.1, ckCoordinates G (s, p.2)) +
    cliffordCoordinates ψ p.2) with hPdef
  obtain ⟨hPs, hPD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hPm
  have hdP : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates P) p := fun p hp =>
    (hPs.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  refine ⟨fun p => P p - U p, fun p hp s hs => ?_, ?_, fun p hp => ?_⟩
  · -- `V` is a vector
    obtain ⟨t, x⟩ := p
    have hsegp : ∀ r ∈ uIcc (0 : ℝ) t, (r, x) ∈ Ω := fun r hr => hseg (t, x) hp r hr
    have hGc : ContinuousOn (ckCoordinates G) Ω :=
      ((smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hG).1.continuousOn
    have hGseg : ContinuousOn (fun r => ckCoordinates G (r, x)) (uIcc 0 t) :=
      hGc.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => hsegp r hr
    have hint : IntervalIntegrable (fun r => ckCoordinates G (r, x)) MeasureTheory.volume 0 t :=
      hGseg.intervalIntegrable
    -- the coordinates of `G`
    have hGcoord : ∀ q, ckCoordinates G q s =
        (if s = ∅ then deriv (fun r => u (r, q.2)) q.1 else 0) := fun q => by
      have h1 := euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one u q s
      rw [← hUdef] at h1
      have h2 : 𝔈' (smoothCKSpatialDirac U q) s = 0 := by
        rw [smoothCKSpatialDirac, hUdef]
        exact euclideanCliffordCoordinateEquiv_smoothDirac_smul_one (fun y => u (q.1, y)) q.2 hs
      simp only [ckCoordinates, hGdef, smoothCKConjugateDirac, map_sub, Pi.sub_apply]
      rw [h1, show euclideanCliffordCoordinateEquiv (n + 1) (smoothCKSpatialDirac U q) s = 0 from h2, sub_zero]
    have hψcoord : 𝔈' (ψ x) s = 𝔈' (U ((0 : ℝ), x)) s := by
      have h3 : 𝔈' (smoothDirac φ x) s = 0 := by
        rw [hφdef]
        exact euclideanCliffordCoordinateEquiv_smoothDirac_smul_one (fun y => cliffordScalarCoord (n + 1) (φt y)) x hs
      rw [hψdef]
      simp only [map_add, Pi.add_apply]
      rw [h3, add_zero]
    have hPcoord : 𝔈' (P (t, x)) s = (∫ r in (0 : ℝ)..t, ckCoordinates G (r, x) s) + 𝔈' (U ((0 : ℝ), x)) s := by
      rw [hPdef]
      simp only [LinearEquiv.apply_symm_apply, Pi.add_apply]
      have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) s).intervalIntegral_comp_comm
        hint
      simp only [ContinuousLinearMap.proj_apply] at hc
      rw [← hc, cliffordCoordinates_apply, hψcoord]
    simp only [map_sub, Pi.sub_apply]
    rw [hPcoord]
    by_cases hs0 : s = ∅
    · subst hs0
      have hfun : (fun r => ckCoordinates G (r, x) ∅) = fun r => deriv (fun r' => u (r', x)) r :=
        funext fun r => by rw [hGcoord]; simp
      have hint0 : IntervalIntegrable (fun r => ckCoordinates G (r, x) ∅) MeasureTheory.volume 0 t :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) ∅).continuous.comp_continuousOn
          hGseg).intervalIntegrable
      have hftc : ∫ r in (0 : ℝ)..t, ckCoordinates G (r, x) ∅ = u (t, x) - u (0, x) := by
        rw [hfun] at hint0 ⊢
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => u (r, x)) (fun r hr => ?_) hint0
        have h1 : DifferentiableAt ℝ (fun q => ckCoordinates U q ∅) (r, x) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) ∅).differentiableAt).comp
            (r, x) (hdU _ (hsegp r hr))
        have hl : DifferentiableAt ℝ (fun r' : ℝ => (r', x)) r :=
          differentiableAt_id.prodMk (differentiableAt_const x)
        have h2 := h1.comp r hl
        have hd : DifferentiableAt ℝ (fun r' => u (r', x)) r := by
          refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r' => ?_)
          simp only [Function.comp_apply, ckCoordinates]
          exact (hU0 _).symm
        exact hd.hasDerivAt
      rw [hftc, hU0, hU0]
      ring
    · simp only [hGcoord, hs0, ite_false, intervalIntegral.integral_zero, zero_add, hUs' _ _ hs0, sub_self]
  · have : (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1)) + (fun p => P p - U p) p) = P :=
      funext fun p => by simp only [hUdef]; abel
    rw [this]; exact hPm
  · have hT := smoothCKTimeDerivative_sub_apply (hdP p hp) (hdU p hp)
    have hS := smoothCKSpatialDirac_sub_apply (hdP p hp) (hdU p hp)
    have hD0 : smoothCKTimeDerivative P p + smoothCKSpatialDirac P p = 0 := hPD hp
    have hGp : G p = smoothCKTimeDerivative U p - smoothCKSpatialDirac U p := by rw [hGdef]; rfl
    rw [hT, hS, hPt p hp]
    constructor
    · rw [hGp]; abel
    · rw [eq_neg_of_add_eq_zero_right hD0, hPt p hp, hGp]; abel

end Vector

end CliffordAnalysis
