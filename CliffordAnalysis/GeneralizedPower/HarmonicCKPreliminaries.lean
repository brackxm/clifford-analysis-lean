/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.RadialVariable
public import CliffordAnalysis.Smooth.Rodrigues

/-!
# Preliminaries on the vector variable and on functions of axial type

[DG26, §2, pp. 6–7]. The source's `m` is the library's `n`; points of `ℝ^{n+1}` are pairs
`(x₀, x)`, the vector `x` is `CliffordAlgebra.ι (euclideanQuadraticForm n) x`, `r = |x|`
(`euclideanNorm`) and `ω = x/r`.

* **[DG26, Lemma 2.8, (2.4), p. 6]**, the Laplacian of the powers of the vector variable:
  `Δₓ(x^{2p}) = −4p(n/2 + p − 1) x^{2p−2}` (`smoothLaplacian_ι_pow_two_mul`) and
  `Δₓ(x^{2p+1}) = −4p(n/2 + p) x^{2p−1}` (`smoothLaplacian_ι_pow_two_mul_add_one`). The source
  states them for `p ≥ 1`; they hold for `p = 0` too, both sides vanishing. The proof here is
  the polynomial one, `Δ = −∂ₓ²` (`polynomialDirac_sq`) and `∂ₓ(x^{t+1}) = −κ(t+1) xᵗ`
  (`polynomialDirac_polynomialPositionPower_even`, `…_odd`), not the source's route through
  (2.5); (2.5), `Δ(|x|^{2ℓ} H_k) = 2ℓ(2ℓ + n − 2 + 2k)|x|^{2ℓ−2} H_k`, is the radial-power lemma
  `smoothLaplacian_rpow_smul_of_homogeneous` (`Spherical/Kelvin.lean`), off the origin.
* **[DG26, Lemma 2.12, p. 7]**, the operators on a function of axial type
  `f(x₀ + x) = α(x₀, r) + ω β(x₀, r)`, the library's `axialPolarMul n α β (fun _ => 1)`
  (`axialPolarMul_one_apply`), at a point off the axis, for `α`, `β` of class `C¹` (`C²` for the
  Laplacian) near `(x₀, r)`:
  - (2.8) `𝒟f = (∂₀α − ∂_rβ − (n − 1)/r β) + ω (∂₀β + ∂_rα)` (`smoothCKDirac_axialPolarMul_one`);
  - `𝒟̄f = (∂₀α + ∂_rβ + (n − 1)/r β) + ω (∂₀β − ∂_rα)`
    (`smoothCKConjugateDirac_axialPolarMul_one`);
  - (2.9), corrected: `Δf = (∂₀²α + ∂_r²α + (n − 1)/r ∂_rα) + ω (∂₀²β + ∂_r²β + (n − 1) ∂_r(β/r))`
    (`smoothCKLaplacian_axialPolarMul_one`).
* **[DG26, Theorem 2.10, (2.7), p. 7]**, the Vekua system: if `𝒟f = 0` at a point off the axis,
  then `∂₀α − ∂_rβ = (n − 1)/r β` and `∂₀β + ∂_rα = 0` at `(x₀, r)`
  (`vekua_of_smoothCKDirac_axialPolarMul_one`).

All three formulas of Lemma 2.12 are the case `Q = 1`, `λ = 0` of the formulas of
`Axial/RadialVariable.lean` for `(u + ωv) Q` (`smoothCKDirac_radialAxialMul`,
`smoothCKTimeDerivative_radialAxialMul`, `smoothCKLaplacian_radialAxialMul_of_contDiffOn_two`),
read in the variables `(x₀, r) ∈ ℝ × ℝ` through `(Fin 2 → ℝ) ≃ ℝ × ℝ`.

## Departures from the source

* **(2.9) is misprinted.** The source prints
  `Δf = ∂₀²α + ∂₀²β + ∂_r²α + ω∂_r²β + (2/r) ∂_rα + (m − 1) ω ∂_r(β/r)`: the term `∂₀²β` lacks
  its factor `ω`, and `2/r` should be `(m − 1)/r` (they agree only for `m = 3`). The printed formula fails for `n = 2`, `α(x₀, r) = r²`, `β = 0`, where
  `f = |x|²` has `Δf = 2n = 4` and the printed right side is `6`
  (`not_smoothCKLaplacian_axialPolarMul_one_eq_printed`).
* The source's hypotheses are those of "a function of axial type"; here `α`, `β` are `C¹` (`C²`
  for the Laplacian) near the point `(x₀, |x|)`, `x ≠ 0`, and nothing is assumed elsewhere. On
  the axis `ω` is undefined and the formulas are not stated.
* Theorem 2.10 is stated for an axially monogenic `f` (Definition 2.9); the proof needs only
  `𝒟f = 0` at the point, with `α`, `β` of class `C¹` near `(x₀, r)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Lemma 2.8: the Laplacian of the powers of `x` -/

private theorem realize_positionPower_one (j : ℕ) :
    cliffordPolynomialRealize n (polynomialPositionPower j 1) = fun y => ιₙ y ^ j := by
  funext y
  rw [cliffordPolynomialRealize_polynomialPositionPower,
    show (1 : CliffordPolynomial n) = CliffordPolynomial.ofClifford 1 from rfl,
    cliffordPolynomialRealize_ofClifford_one, mul_one]

private theorem one_mem_homogeneous_zero : (1 : CliffordPolynomial n) ∈
    homogeneousCliffordSubmodule n 0 :=
  ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).1

private theorem polynomialMonogenic_one' : PolynomialMonogenic (1 : CliffordPolynomial n) :=
  ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).2

/-- `∂ₓ²(x^{t+2}) = κ(t+2) κ(t+1) xᵗ`, `κ` the constants of `positionPowerDiracConstant` in
degree `0`. -/
private theorem polynomialDirac_polynomialDirac_positionPower (t : ℕ) :
    polynomialDirac (polynomialDirac (polynomialPositionPower (t + 2) (1 : CliffordPolynomial n))) =
      (positionPowerDiracConstant n 0 (t + 2) * positionPowerDiracConstant n 0 (t + 1)) •
        polynomialPositionPower t 1 := by
  rw [polynomialDirac_polynomialPositionPower_succ one_mem_homogeneous_zero
      polynomialMonogenic_one',
    ← polynomialDiracLinearMap_apply, map_neg, map_smul, polynomialDiracLinearMap_apply,
    polynomialDirac_polynomialPositionPower_succ one_mem_homogeneous_zero polynomialMonogenic_one',
    smul_neg, neg_neg, smul_smul]

/-- `Δₓ(x^{t+2}) = −κ(t+2) κ(t+1) xᵗ`. -/
private theorem smoothLaplacian_ι_pow_add_two (t : ℕ) (x : EuclideanPoint n) :
    smoothLaplacian (fun y => ιₙ y ^ (t + 2)) x =
      (-(positionPowerDiracConstant n 0 (t + 2) * positionPowerDiracConstant n 0 (t + 1))) •
        ιₙ x ^ t := by
  rw [← realize_positionPower_one, smoothLaplacian_cliffordPolynomialRealize,
    ← neg_neg (polynomialLaplacian _), ← polynomialDirac_sq,
    polynomialDirac_polynomialDirac_positionPower, map_neg, map_smul, Pi.neg_apply,
    Pi.smul_apply, realize_positionPower_one, neg_smul]

/-- `Δₓ` kills the constants. -/
private theorem smoothLaplacian_ι_pow_zero (x : EuclideanPoint n) :
    smoothLaplacian (fun y => ιₙ y ^ 0) x = 0 := by
  rw [← realize_positionPower_one, smoothLaplacian_cliffordPolynomialRealize,
    ← neg_neg (polynomialLaplacian _), ← polynomialDirac_sq]
  change cliffordPolynomialRealize n (-polynomialDirac (polynomialDirac 1)) x = 0
  rw [polynomialMonogenic_one', ← polynomialDiracLinearMap_apply, map_zero]
  simp

/-- **[DG26, Lemma 2.8, (2.4), p. 6], even powers**: `Δₓ(x^{2p}) = c(n, 2p) x^{2p−2}` with
`c(n, 2p) = −4p(n/2 + p − 1)`. The source states it for `p ≥ 1`; at `p = 0` both sides vanish. -/
theorem smoothLaplacian_ι_pow_two_mul (p : ℕ) (x : EuclideanPoint n) :
    smoothLaplacian (fun y => ιₙ y ^ (2 * p)) x =
      (-4 * p * ((n : ℝ) / 2 + p - 1)) • ιₙ x ^ (2 * p - 2) := by
  rcases p with _ | p
  · simpa using smoothLaplacian_ι_pow_zero x
  rw [show 2 * (p + 1) = 2 * p + 2 by ring, smoothLaplacian_ι_pow_add_two,
    show 2 * p + 2 - 2 = 2 * p by omega]
  congr 1
  have h2 : ¬ ¬ Even (2 * p + 2) := not_not.2 ⟨p + 1, by ring⟩
  have h1 : ¬ Even (2 * p + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one p)
  simp only [positionPowerDiracConstant, not_not.1 h2, h1, ↓reduceIte]
  push_cast
  ring

/-- **[DG26, Lemma 2.8, (2.4), p. 6], odd powers**: `Δₓ(x^{2p+1}) = c(n, 2p+1) x^{2p−1}` with
`c(n, 2p+1) = −4p(n/2 + p)`. The source states it for `p ≥ 1`; at `p = 0` both sides vanish. -/
theorem smoothLaplacian_ι_pow_two_mul_add_one (p : ℕ) (x : EuclideanPoint n) :
    smoothLaplacian (fun y => ιₙ y ^ (2 * p + 1)) x =
      (-4 * p * ((n : ℝ) / 2 + p)) • ιₙ x ^ (2 * p - 1) := by
  rcases p with _ | p
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_smul]
    rw [← realize_positionPower_one,
      smoothLaplacian_cliffordPolynomialRealize, ← neg_neg (polynomialLaplacian _),
      ← polynomialDirac_sq, polynomialDirac_polynomialPositionPower_succ
        one_mem_homogeneous_zero polynomialMonogenic_one']
    change cliffordPolynomialRealize n (-polynomialDirac (-(_ • (1 : CliffordPolynomial n)))) x = 0
    rw [← polynomialDiracLinearMap_apply, map_neg (polynomialDiracLinearMap (n := n)),
      map_smul, polynomialDiracLinearMap_apply, polynomialMonogenic_one']
    simp
  rw [show 2 * (p + 1) + 1 = (2 * p + 1) + 2 by ring, smoothLaplacian_ι_pow_add_two,
    show 2 * (p + 1) - 1 = 2 * p + 1 by omega]
  congr 1
  have h2 : ¬ Even (2 * p + 1 + 2) := Nat.not_even_iff_odd.mpr ⟨p + 1, by ring⟩
  have h1 : Even (2 * p + 1 + 1) := ⟨p + 1, by ring⟩
  simp only [positionPowerDiracConstant, h2, h1, ↓reduceIte]
  push_cast
  ring

/-! ## Lemma 2.12: the operators on a function of axial type -/

/-- **A function of axial type** [DG26, Lemma 2.12, p. 7]: `axialPolarMul n α β (fun _ => 1)` is
`f(x₀ + x) = α(x₀, r) + ω β(x₀, r)`, `r = |x|`, `ω = x/r`. -/
theorem axialPolarMul_one_apply (A B : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    axialPolarMul n A B (fun _ => 1) p =
      A (p.1, euclideanNorm p.2) • (1 : EuclideanCliffordAlgebra n) +
        B (p.1, euclideanNorm p.2) • ιₙ ((euclideanNorm p.2)⁻¹ • p.2) := by
  simp only [axialPolarMul, mul_one, euclideanNorm]

local notation "𝕃" => ContinuousLinearEquiv.finTwoArrow ℝ ℝ

private theorem finTwoArrow_radialPlanePoint (a b : ℝ) : 𝕃 (radialPlanePoint a b) = (a, b) := by
  simp [radialPlanePoint]

private theorem coordDeriv_zero_comp (g : ℝ × ℝ → ℝ) :
    coordDeriv 0 (g ∘ 𝕃) = axialTimeDeriv g ∘ 𝕃 := by
  funext t
  show fderiv ℝ (g ∘ 𝕃) t (Pi.single 0 1) = fderiv ℝ g (𝕃 t) (1, 0)
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  simp

private theorem coordDeriv_one_comp (g : ℝ × ℝ → ℝ) :
    coordDeriv 1 (g ∘ 𝕃) = axialRadialDeriv g ∘ 𝕃 := by
  funext t
  show fderiv ℝ (g ∘ 𝕃) t (Pi.single 1 1) = fderiv ℝ g (𝕃 t) (0, 1)
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  simp

private theorem radialAxialMul_comp (A B : ℝ × ℝ → ℝ) :
    radialAxialMul n (A ∘ 𝕃) (B ∘ 𝕃) (fun _ => 1) = axialPolarMul n A B (fun _ => 1) := by
  funext p
  simp [radialAxialMul, axialPolarMul, map_smul]

/-- `C^k` near a point of the half plane `r > 0` gives an open set of `Fin 2 → ℝ` in `r > 0`
on which both coefficients are `C^k`. -/
private theorem exists_open_contDiffOn {k : ℕ} {α β : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : 0 < q.2)
    (hα : ContDiffAt ℝ k α q) (hβ : ContDiffAt ℝ k β q) :
    ∃ Ξ : Set (Fin 2 → ℝ), IsOpen Ξ ∧ (∀ t ∈ Ξ, 0 < t 1) ∧ radialPlanePoint q.1 q.2 ∈ Ξ ∧
      ContDiffOn ℝ k (α ∘ 𝕃) Ξ ∧ ContDiffOn ℝ k (β ∘ 𝕃) Ξ := by
  obtain ⟨u, hu, hαu⟩ := hα.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨v, hv, hβv⟩ := hβ.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨u', hu'u, hu'o, hqu'⟩ := mem_nhds_iff.1 hu
  obtain ⟨v', hv'v, hv'o, hqv'⟩ := mem_nhds_iff.1 hv
  set W : Set (ℝ × ℝ) := u' ∩ v' ∩ {w | 0 < w.2} with hW
  have hWo : IsOpen W := (hu'o.inter hv'o).inter (isOpen_lt continuous_const continuous_snd)
  refine ⟨𝕃 ⁻¹' W, hWo.preimage (ContinuousLinearEquiv.continuous _), fun t ht => ?_, ?_,
    (hαu.mono (t := W) fun w hw => hu'u hw.1.1).comp
      (ContinuousLinearEquiv.contDiff _).contDiffOn (Set.mapsTo_preimage _ _),
    (hβv.mono (t := W) fun w hw => hv'v hw.1.2).comp
      (ContinuousLinearEquiv.contDiff _).contDiffOn (Set.mapsTo_preimage _ _)⟩
  · simpa using ht.2
  · show 𝕃 (radialPlanePoint q.1 q.2) ∈ W
    rw [finTwoArrow_radialPlanePoint]
    exact ⟨⟨hqu', hqv'⟩, hq⟩

/-- **[DG26, Lemma 2.12, (2.8), p. 7], the Cauchy–Riemann operator on a function of axial
type**: at `x ≠ 0`, for `α`, `β` of class `C¹` near `(x₀, r)`, `r = |x|`, `ω = x/r`,

`𝒟[α + ωβ] = (∂₀α − ∂_rβ − (n − 1)/r β) + ω (∂₀β + ∂_rα)`. -/
theorem smoothCKDirac_axialPolarMul_one {α β : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 1 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 1 β (p.1, euclideanNorm p.2)) :
    smoothCKDirac (axialPolarMul n α β fun _ => 1) p =
      (axialTimeDeriv α (p.1, euclideanNorm p.2) - axialRadialDeriv β (p.1, euclideanNorm p.2) -
          ((n : ℝ) - 1) / euclideanNorm p.2 * β (p.1, euclideanNorm p.2)) •
          (1 : EuclideanCliffordAlgebra n) +
        (axialTimeDeriv β (p.1, euclideanNorm p.2) + axialRadialDeriv α (p.1, euclideanNorm p.2)) •
          ιₙ ((euclideanNorm p.2)⁻¹ • p.2) := by
  obtain ⟨Ξ, hΞ, hpos, hpΞ, hu, hv⟩ :=
    exists_open_contDiffOn (q := (p.1, euclideanNorm p.2)) (euclideanNorm_pos_of_ne_zero hp) hα hβ
  have h := smoothCKDirac_radialAxialMul hΞ hpos hu hv (lam := ((0 : ℕ) : ℝ)) smoothMonogenic_one
    smoothEuler_one (show p ∈ radialAxialDomain n Ξ from hpΞ)
  rw [radialAxialMul_comp] at h
  rw [h]
  simp only [radialAxialMul, coordDeriv_zero_comp, coordDeriv_one_comp, Function.comp_apply,
    finTwoArrow_radialPlanePoint, mul_one, map_smul]
  simp only [euclideanNorm, radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 2
  push_cast
  ring

/-- `∂₀[α + ωβ] = ∂₀α + ω ∂₀β` at `x ≠ 0`, for `α`, `β` of class `C¹` near `(x₀, r)`. -/
private theorem smoothCKTimeDerivative_axialPolarMul_one {α β : ℝ × ℝ → ℝ}
    {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 1 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 1 β (p.1, euclideanNorm p.2)) :
    smoothCKTimeDerivative (axialPolarMul n α β fun _ => 1) p =
      axialTimeDeriv α (p.1, euclideanNorm p.2) • (1 : EuclideanCliffordAlgebra n) +
        axialTimeDeriv β (p.1, euclideanNorm p.2) • ιₙ ((euclideanNorm p.2)⁻¹ • p.2) := by
  obtain ⟨Ξ, hΞ, hpos, hpΞ, hu, hv⟩ :=
    exists_open_contDiffOn (q := (p.1, euclideanNorm p.2)) (euclideanNorm_pos_of_ne_zero hp) hα hβ
  have h := smoothCKTimeDerivative_radialAxialMul hΞ hpos hu hv (fun _ => 1)
    (show p ∈ radialAxialDomain n Ξ from hpΞ)
  rw [radialAxialMul_comp, coordDeriv_zero_comp, coordDeriv_zero_comp, radialAxialMul_comp] at h
  rw [h, axialPolarMul_one_apply]

/-- **[DG26, Lemma 2.12, p. 7], the conjugate Cauchy–Riemann operator on a function of axial
type**: at `x ≠ 0`, for `α`, `β` of class `C¹` near `(x₀, r)`,

`𝒟̄[α + ωβ] = (∂₀α + ∂_rβ + (n − 1)/r β) + ω (∂₀β − ∂_rα)`. -/
theorem smoothCKConjugateDirac_axialPolarMul_one {α β : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 1 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 1 β (p.1, euclideanNorm p.2)) :
    smoothCKConjugateDirac (axialPolarMul n α β fun _ => 1) p =
      (axialTimeDeriv α (p.1, euclideanNorm p.2) + axialRadialDeriv β (p.1, euclideanNorm p.2) +
          ((n : ℝ) - 1) / euclideanNorm p.2 * β (p.1, euclideanNorm p.2)) •
          (1 : EuclideanCliffordAlgebra n) +
        (axialTimeDeriv β (p.1, euclideanNorm p.2) - axialRadialDeriv α (p.1, euclideanNorm p.2)) •
          ιₙ ((euclideanNorm p.2)⁻¹ • p.2) := by
  have hc : smoothCKConjugateDirac (axialPolarMul n α β fun _ => 1) p =
      (2 : ℝ) • smoothCKTimeDerivative (axialPolarMul n α β fun _ => 1) p -
        smoothCKDirac (axialPolarMul n α β fun _ => 1) p := by
    simp only [smoothCKConjugateDirac, smoothCKDirac]
    module
  rw [hc, smoothCKDirac_axialPolarMul_one hp hα hβ,
    smoothCKTimeDerivative_axialPolarMul_one hp hα hβ]
  module

/-- `∂_r (β/r)` read through `Fin 2 → ℝ`. -/
private theorem derivInvCoord_one_comp (g : ℝ × ℝ → ℝ) :
    derivInvCoord 1 (g ∘ 𝕃) = axialRadialDeriv (fun q => g q / q.2) ∘ 𝕃 := by
  rw [derivInvCoord, ← coordDeriv_one_comp]
  rfl

/-- **[DG26, Lemma 2.12, (2.9), p. 7], corrected: the Laplacian on a function of axial type**:
at `x ≠ 0`, for `α`, `β` of class `C²` near `(x₀, r)`,

`Δ[α + ωβ] = (∂₀²α + ∂_r²α + (n − 1)/r ∂_rα) + ω (∂₀²β + ∂_r²β + (n − 1) ∂_r(β/r))`.

The printed (2.9) has `2/r` for `(n − 1)/r` and `∂₀²β` without `ω`; it fails
(`not_smoothCKLaplacian_axialPolarMul_one_eq_printed`). -/
theorem smoothCKLaplacian_axialPolarMul_one {α β : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 2 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 2 β (p.1, euclideanNorm p.2)) :
    smoothCKLaplacian (axialPolarMul n α β fun _ => 1) p =
      (axialTimeDeriv (axialTimeDeriv α) (p.1, euclideanNorm p.2) +
          axialRadialDeriv (axialRadialDeriv α) (p.1, euclideanNorm p.2) +
          ((n : ℝ) - 1) / euclideanNorm p.2 * axialRadialDeriv α (p.1, euclideanNorm p.2)) •
          (1 : EuclideanCliffordAlgebra n) +
        (axialTimeDeriv (axialTimeDeriv β) (p.1, euclideanNorm p.2) +
            axialRadialDeriv (axialRadialDeriv β) (p.1, euclideanNorm p.2) +
            ((n : ℝ) - 1) * axialRadialDeriv (fun q => β q / q.2) (p.1, euclideanNorm p.2)) •
          ιₙ ((euclideanNorm p.2)⁻¹ • p.2) := by
  obtain ⟨Ξ, hΞ, hpos, hpΞ, hu, hv⟩ :=
    exists_open_contDiffOn (q := (p.1, euclideanNorm p.2)) (euclideanNorm_pos_of_ne_zero hp) hα hβ
  have h := smoothCKLaplacian_radialAxialMul_of_contDiffOn_two hΞ hpos hu hv
    (lam := ((0 : ℕ) : ℝ)) smoothMonogenic_one smoothEuler_one
    (show p ∈ radialAxialDomain n Ξ from hpΞ)
  rw [radialAxialMul_comp] at h
  rw [h]
  simp only [radialAxialMul, planeRadialLaplacian, planarLaplacian, invCoordDeriv,
    coordDeriv_zero_comp, coordDeriv_one_comp, Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, finTwoArrow_radialPlanePoint, mul_one, map_smul]
  simp only [planeRadialLaplacian', planarLaplacian, derivInvCoord_one_comp, coordDeriv_zero_comp,
    coordDeriv_one_comp, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    finTwoArrow_radialPlanePoint]
  simp only [euclideanNorm, radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

/-- **[DG26, Theorem 2.10, (2.7), p. 7], the Vekua system**: if `𝒟[α + ωβ] = 0` at `x ≠ 0`,
for `α`, `β` of class `C¹` near `(x₀, r)`, `r = |x|`, then at `(x₀, r)`

`∂₀α − ∂_rβ = (n − 1)/r β`,   `∂₀β + ∂_rα = 0`.

The source assumes `f` axially monogenic (Definition 2.9); only `𝒟f = 0` at the point enters.
For `SmoothCKMonogenicAt f p`, its second conjunct is the hypothesis. -/
theorem vekua_of_smoothCKDirac_axialPolarMul_one {α β : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 1 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 1 β (p.1, euclideanNorm p.2))
    (hf : smoothCKDirac (axialPolarMul n α β fun _ => 1) p = 0) :
    axialTimeDeriv α (p.1, euclideanNorm p.2) - axialRadialDeriv β (p.1, euclideanNorm p.2) =
        ((n : ℝ) - 1) / euclideanNorm p.2 * β (p.1, euclideanNorm p.2) ∧
      axialTimeDeriv β (p.1, euclideanNorm p.2) + axialRadialDeriv α (p.1, euclideanNorm p.2) =
        0 := by
  rw [smoothCKDirac_axialPolarMul_one hp hα hβ] at hf
  have hr := euclideanNorm_pos_of_ne_zero hp
  have hw : euclideanNormSq ((euclideanNorm p.2)⁻¹ • p.2) = 1 := by
    rw [euclideanNormSq_smul, ← sq_euclideanNorm, inv_pow, inv_mul_cancel₀ (by positivity)]
  have h := eq_zero_of_smul_add_smul_ι_mul_eq_zero hw
    (one_ne_zero (α := EuclideanCliffordAlgebra n))
    (c := axialTimeDeriv α (p.1, euclideanNorm p.2) - axialRadialDeriv β (p.1, euclideanNorm p.2) -
      ((n : ℝ) - 1) / euclideanNorm p.2 * β (p.1, euclideanNorm p.2))
    (d := axialTimeDeriv β (p.1, euclideanNorm p.2) + axialRadialDeriv α (p.1, euclideanNorm p.2))
    (by rw [mul_one]; exact hf)
  exact ⟨sub_eq_zero.1 h.1, h.2⟩

/-- The point `(0, e₁)` of `ℝ³`. -/
private theorem euclideanNorm_single : euclideanNorm (Pi.single 0 1 : EuclideanPoint 2) = 1 := by
  simp [euclideanNorm, euclideanNormSq, Fin.sum_univ_two]

private theorem axialTimeDeriv_snd_sq :
    axialTimeDeriv (fun q : ℝ × ℝ => q.2 ^ 2) = fun _ => 0 := by
  funext ⟨t, s⟩
  exact axialTimeDeriv_eq_of_hasDerivAt (by fun_prop) (by simpa using hasDerivAt_const t (s ^ 2))

private theorem axialRadialDeriv_snd_sq :
    axialRadialDeriv (fun q : ℝ × ℝ => q.2 ^ 2) = fun q => 2 * q.2 := by
  funext ⟨t, s⟩
  exact axialRadialDeriv_eq_of_hasDerivAt (by fun_prop) (by simpa using hasDerivAt_pow 2 s)

private theorem axialRadialDeriv_two_mul_snd :
    axialRadialDeriv (fun q : ℝ × ℝ => 2 * q.2) = fun _ => 2 := by
  funext ⟨t, s⟩
  exact axialRadialDeriv_eq_of_hasDerivAt (by fun_prop)
    (by simpa using (hasDerivAt_id s).const_mul 2)

/-- **The printed (2.9) is false** [DG26, Lemma 2.12, (2.9), p. 7]: the source prints
`Δf = ∂₀²α + ∂₀²β + ∂_r²α + ω∂_r²β + (2/r) ∂_rα + (n − 1) ω ∂_r(β/r)`. For `n = 2`,
`α(x₀, r) = r²`, `β = 0`, at `(0, e₁)` the function is `|x|²`, with Laplacian `2n = 4`, while the
printed right side is `2 + 2 · 2 = 6`. -/
theorem not_smoothCKLaplacian_axialPolarMul_one_eq_printed :
    ¬ ∀ (α β : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint 2), ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
      p.2 ≠ 0 →
      smoothCKLaplacian (axialPolarMul 2 α β fun _ => 1) p =
        (axialTimeDeriv (axialTimeDeriv α) (p.1, euclideanNorm p.2) +
            axialTimeDeriv (axialTimeDeriv β) (p.1, euclideanNorm p.2) +
            axialRadialDeriv (axialRadialDeriv α) (p.1, euclideanNorm p.2) +
            2 / euclideanNorm p.2 * axialRadialDeriv α (p.1, euclideanNorm p.2)) •
            (1 : EuclideanCliffordAlgebra 2) +
          (axialRadialDeriv (axialRadialDeriv β) (p.1, euclideanNorm p.2) +
              ((2 : ℝ) - 1) * axialRadialDeriv (fun q => β q / q.2) (p.1, euclideanNorm p.2)) •
            CliffordAlgebra.ι (euclideanQuadraticForm 2) ((euclideanNorm p.2)⁻¹ • p.2) := by
  intro h
  have hp : (Pi.single 0 1 : EuclideanPoint 2) ≠ 0 := fun h0 => by
    simpa using congrFun h0 0
  have hα : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.2 ^ 2) := contDiff_snd.pow 2
  have h1 := h (fun q => q.2 ^ 2) (fun _ => 0) (0, Pi.single 0 1) hα contDiff_const hp
  rw [smoothCKLaplacian_axialPolarMul_one (p := ((0 : ℝ), (Pi.single 0 1 : EuclideanPoint 2))) hp
    (hα.contDiffAt.of_le (by simp)) contDiffAt_const] at h1
  simp only [euclideanNorm_single, axialTimeDeriv_snd_sq, axialRadialDeriv_snd_sq,
    axialRadialDeriv_two_mul_snd, zero_div, axialTimeDeriv_zero,
    axialRadialDeriv_zero] at h1
  norm_num at h1

end CliffordAnalysis
