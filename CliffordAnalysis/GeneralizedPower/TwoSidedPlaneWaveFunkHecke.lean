/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedPlaneWave
public import CliffordAnalysis.Harmonic.InframonogenicBasic

/-!
# Theorem 5 of [PSS17b]: the closed form

[PSS17b, pp. 10–12]. Funk–Hecke's formula [PSS17b, Theorem 4] is
`integral_comp_inner_mul_sphericalHarmonic_of_integrableOn` (`Spherical/FunkHeckeIntegrable.lean`),
for Clifford-valued harmonics `sphereIntegral_comp_inner_smul_sphereRestrict`
(`Spherical/MonogenicFunkHecke.lean`); with `σ_{m−1} C_j(1)⁻¹ ∫ F C_j (1 − t²)^{(m−3)/2}` the
Funk–Hecke constant `λ_j(F)` for `m ≥ 3` (`funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn`).

For `Pₖ,ₗ` a homogeneous left monogenic polynomial of degree `k` with values in the `l`-vectors,
`μₗ = (−1)ˡ(2l − m)`:

* `polynomialHarmonic_polynomialRightPosition` — **`Pₖ,ₗ x` is harmonic** [PSS17b, p. 11]
  (`x Pₖ,ₗ` is `polynomialHarmonic_polynomialPosition`);
* `smoothLaplacian_position_mul_position`, `two_smul_smoothDirac_mul_position` —
  **`Δₓ(x Pₖ,ₗ x) = 2∂ₓ(Pₖ,ₗ x) = 2μₗ Pₖ,ₗ`** [PSS17b, p. 11];
* `smoothLaplacian_normSq_smul` — **`Δₓ(|x|² Pₖ,ₗ) = 2(2k + m) Pₖ,ₗ`** [PSS17b, p. 11];
* `twoSidedFischerHarmonic`, `twoSidedFischerHarmonic_mem`, `realize_position_mul_position` —
  **(18)**: `x Pₖ,ₗ x = (x Pₖ,ₗ x − |x|² μₗ/(2k + m) Pₖ,ₗ) + |x|² μₗ/(2k + m) Pₖ,ₗ`, the first
  bracket homogeneous harmonic of degree `k + 2`;
* `gegenbauerPlaneWaveTransform`, `gegenbauerPlaneWaveTransformC` — `C_j(1)⁻¹ ∫_{−1}^{1}
  g(x₀, rt) C_j(t)(1 − t²)^{(m−3)/2} dt`, real and complex; `twoSidedPlaneWaveA`,
  `twoSidedPlaneWaveB`, `twoSidedPlaneWaveD` — **`A_h`, `B_h = C_h`, `D_h` as printed** [PSS17b,
  p. 11];
* `twoSidedPlaneWaveRe_eq_twoSidedAxialMul`, `twoSidedPlaneWaveIm_eq_twoSidedAxialMul` —
  **[PSS17b, Theorem 5], the closed form**: for `m ≥ 3`, `h` holomorphic on `Ξ` as in
  `TwoSidedPlaneWave.lean`, at every `(x₀, x) ∈ Ω` with `x ≠ 0`,
  `Re I_h = Re A_h Pₖ,ₗ + Re B_h x Pₖ,ₗ + Re B_h Pₖ,ₗ x + Re D_h x Pₖ,ₗ x` and the same for `Im`;
  with `TwoSidedPlaneWave.lean` both parts are axial two-sided monogenic.

## The argument

The paper's: `I₁, I₂, I₃` by Funk–Hecke for the harmonics `Pₖ,ₗ`, `x Pₖ,ₗ`, `Pₖ,ₗ x`; `I₄` by (18)
and Funk–Hecke in degrees `k + 2` and `k`. The harmonicity is checked on the realized functions:
`Δ(f x) = 2f∂ₓ + (Δf)x` (`smoothLaplacian_mul_position`) and `Δ(x g) = 2∂ₓg + xΔg`.

## Departures from the source

* `m ≥ 3`, so that `C_k = C_k^{(m−2)/2}` and the weight `(1 − t²)^{(m−3)/2}` are those of
  Funk–Hecke's formula (as in [PS15]); the identity is stated off the axis `x = 0`, where `r^{−k}`
  is defined.
* `I_h` is stated by its real and imaginary parts (`TwoSidedPlaneWave.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Realizations -/

private theorem realize_polynomialRightPosition (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRightPosition F) y =
      cliffordPolynomialRealize m F y * ιₘ y := by
  have hrev : ∀ (G : CliffordPolynomial m) (z : EuclideanPoint m),
      cliffordPolynomialRealize m (polynomialReverse G) z =
        CliffordAlgebra.reverse (cliffordPolynomialRealize m G z) := fun G z =>
    (congrFun (smoothReverse_cliffordPolynomialRealize G) z).symm
  have h := polynomialReverse_polynomialPosition (polynomialReverse F)
  rw [polynomialReverse_polynomialReverse] at h
  rw [← h, hrev, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    CliffordAlgebra.reverse.map_mul, hrev, CliffordAlgebra.reverse_reverse,
    CliffordAlgebra.reverse_ι]

private theorem realize_polynomialRadiusSq (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRadiusSq F) y =
      euclideanNormSq y • cliffordPolynomialRealize m F y := by
  rw [polynomialRadiusSq_apply, map_neg, Pi.neg_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, cliffordPolynomialRealize_polynomialPosition, smoothPosition, ← mul_assoc,
    ι_mul_ι_self, smul_mul_assoc, one_mul, neg_smul, neg_neg]

private theorem polynomialRightPosition_mem_homogeneous' {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    polynomialRightPosition P ∈ homogeneousCliffordSubmodule m (k + 1) := by
  have h := polynomialReverse_polynomialPosition (polynomialReverse P)
  rw [polynomialReverse_polynomialReverse] at h
  rw [← h]
  exact polynomialReverse_mem_homogeneous
    (polynomialPosition_mem_homogeneous (polynomialReverse_mem_homogeneous hP))

/-! ## [PSS17b, p. 11]: the harmonic polynomials -/

section Harmonic

variable {k l : ℕ} {Pp : CliffordPolynomial m}

private theorem realize_harmonic (hPp : Pp ∈ homogeneousMonogenicSubmodule m k) :
    smoothLaplacian (cliffordPolynomialRealize m Pp) = 0 := by
  rw [smoothLaplacian_cliffordPolynomialRealize,
    PolynomialMonogenic.polynomialHarmonic Pp ((mem_homogeneousMonogenicSubmodule Pp).1 hPp).2,
    map_zero]

/-- **`Pₖ,ₗ x` is harmonic** [PSS17b, p. 11]: `Δ(Pₖ,ₗ x) = 2 Pₖ,ₗ∂ₓ + (ΔPₖ,ₗ) x = 0`, `Pₖ,ₗ` being
right monogenic. -/
theorem polynomialHarmonic_polynomialRightPosition (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) :
    PolynomialHarmonic (polynomialRightPosition Pp) := by
  have hT := isHomogeneousTwoSided_realize hPp hgr
  change polynomialLaplacian _ = 0
  apply cliffordPolynomialRealize_injective m
  rw [← smoothLaplacian_cliffordPolynomialRealize, map_zero]
  have e : cliffordPolynomialRealize m (polynomialRightPosition Pp) =
      fun y => cliffordPolynomialRealize m Pp y * ιₘ y :=
    funext (realize_polynomialRightPosition Pp)
  rw [e, smoothLaplacian_mul_position hT.smooth, hT.rightDirac, realize_harmonic hPp]
  funext y
  simp

/-- `Pₖ,ₗ x ∈ H(k + 1)`. -/
theorem polynomialRightPosition_mem_homogeneousHarmonic
    (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) :
    polynomialRightPosition Pp ∈ homogeneousHarmonicSubmodule m (k + 1) :=
  (mem_homogeneousHarmonicSubmodule _).2
    ⟨polynomialRightPosition_mem_homogeneous' ((mem_homogeneousMonogenicSubmodule Pp).1 hPp).1,
      polynomialHarmonic_polynomialRightPosition hPp hgr⟩

/-- **`Δₓ(x Pₖ,ₗ x) = 2∂ₓ(Pₖ,ₗ x)`** [PSS17b, p. 11]. -/
theorem smoothLaplacian_position_mul_position (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (y : EuclideanPoint m) :
    smoothLaplacian (fun z => ιₘ z * cliffordPolynomialRealize m Pp z * ιₘ z) y =
      (2 : ℝ) • smoothDirac (fun z => cliffordPolynomialRealize m Pp z * ιₘ z) y := by
  have e : (fun z => ιₘ z * cliffordPolynomialRealize m Pp z * ιₘ z) =
      smoothPosition (cliffordPolynomialRealize m (polynomialRightPosition Pp)) := by
    funext z
    rw [smoothPosition, realize_polynomialRightPosition, mul_assoc]
  have e' : (fun z => cliffordPolynomialRealize m Pp z * ιₘ z) =
      cliffordPolynomialRealize m (polynomialRightPosition Pp) :=
    (funext (realize_polynomialRightPosition Pp)).symm
  have hΔ : smoothLaplacian (cliffordPolynomialRealize m (polynomialRightPosition Pp)) = 0 := by
    rw [smoothLaplacian_cliffordPolynomialRealize,
      polynomialHarmonic_polynomialRightPosition hPp hgr, map_zero]
  rw [e, smoothLaplacian_smoothPosition (cliffordPolynomialRealize_smooth _), hΔ, e']
  simp [smoothPosition]

/-- **`2∂ₓ(Pₖ,ₗ x) = 2μₗ Pₖ,ₗ`** [PSS17b, p. 11], `μₗ = (−1)ˡ(2l − m)`. -/
theorem two_smul_smoothDirac_mul_position (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) (y : EuclideanPoint m) :
    (2 : ℝ) • smoothDirac (fun z => cliffordPolynomialRealize m Pp z * ιₘ z) y =
      (2 * twoSidedMu m l) • cliffordPolynomialRealize m Pp y := by
  rw [(isHomogeneousTwoSided_realize hPp hgr).smoothDirac_mul_ι, smul_smul, twoSidedMu]

/-- **`Δₓ(|x|² Pₖ,ₗ) = 2(2k + m) Pₖ,ₗ`** [PSS17b, p. 11]. -/
theorem smoothLaplacian_normSq_smul (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (y : EuclideanPoint m) :
    smoothLaplacian (fun z => euclideanNormSq z • cliffordPolynomialRealize m Pp z) y =
      (2 * (2 * k + m : ℝ)) • cliffordPolynomialRealize m Pp y := by
  have e : (fun z => euclideanNormSq z • cliffordPolynomialRealize m Pp z) =
      cliffordPolynomialRealize m (polynomialRadiusSq Pp) :=
    (funext (realize_polynomialRadiusSq Pp)).symm
  obtain ⟨hh, hmono⟩ := (mem_homogeneousMonogenicSubmodule Pp).1 hPp
  have h0 : polynomialRadiusSq (0 : CliffordPolynomial m) = 0 := by
    rw [polynomialRadiusSq_apply]; simp [polynomialPosition]
  rw [e, smoothLaplacian_cliffordPolynomialRealize, polynomialLaplacian_radiusSq_of_homogeneous hh,
    PolynomialMonogenic.polynomialHarmonic Pp hmono, h0, zero_add, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ (2 * k + m), smul_smul, map_smul, Pi.smul_apply]
  congr 1
  push_cast
  ring

/-- **The harmonic part of `x Pₖ,ₗ x` in (18)** [PSS17b, p. 11]:
`x Pₖ,ₗ x − |x|² μₗ/(2k + m) Pₖ,ₗ`. -/
def twoSidedFischerHarmonic (m k l : ℕ) (P : CliffordPolynomial m) : CliffordPolynomial m :=
  polynomialPosition (polynomialRightPosition P) -
    (twoSidedMu m l / (2 * k + m)) • polynomialRadiusSq P

/-- **(18)**: `x Pₖ,ₗ x = (x Pₖ,ₗ x − |x|² μₗ/(2k + m) Pₖ,ₗ) + |x|² μₗ/(2k + m) Pₖ,ₗ`, realized. -/
theorem realize_position_mul_position (P : CliffordPolynomial m) (k l : ℕ) (y : EuclideanPoint m) :
    ιₘ y * cliffordPolynomialRealize m P y * ιₘ y =
      cliffordPolynomialRealize m (twoSidedFischerHarmonic m k l P) y +
        (twoSidedMu m l / (2 * k + m) * euclideanNormSq y) • cliffordPolynomialRealize m P y := by
  rw [twoSidedFischerHarmonic, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
    cliffordPolynomialRealize_polynomialPosition, smoothPosition, realize_polynomialRightPosition,
    realize_polynomialRadiusSq, smul_smul, mul_assoc]
  abel

/-- **(18): the first bracket is homogeneous harmonic of degree `k + 2`** [PSS17b, p. 11]:
`Δ(x Pₖ,ₗ x) = 2μₗ Pₖ,ₗ = μₗ/(2k + m) Δ(|x|² Pₖ,ₗ)`, `m > 0`. -/
theorem twoSidedFischerHarmonic_mem (hm : 0 < m) (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l) :
    twoSidedFischerHarmonic m k l Pp ∈ homogeneousHarmonicSubmodule m (k + 2) := by
  obtain ⟨hh, -⟩ := (mem_homogeneousMonogenicSubmodule Pp).1 hPp
  refine (mem_homogeneousHarmonicSubmodule _).2 ⟨?_, ?_⟩
  · exact Submodule.sub_mem _ (polynomialPosition_mem_homogeneous
      (polynomialRightPosition_mem_homogeneous' hh)) (Submodule.smul_of_tower_mem _ _
        (polynomialRadiusSq_mem_homogeneous hh))
  · have e1 : cliffordPolynomialRealize m (polynomialPosition (polynomialRightPosition Pp)) =
        fun y => ιₘ y * cliffordPolynomialRealize m Pp y * ιₘ y := by
      funext y
      rw [cliffordPolynomialRealize_polynomialPosition, smoothPosition,
        realize_polynomialRightPosition, mul_assoc]
    have e2 : cliffordPolynomialRealize m (polynomialRadiusSq Pp) =
        fun y => euclideanNormSq y • cliffordPolynomialRealize m Pp y :=
      funext (realize_polynomialRadiusSq Pp)
    change polynomialLaplacian _ = 0
    apply cliffordPolynomialRealize_injective m
    have hneg : twoSidedFischerHarmonic m k l Pp = polynomialPosition (polynomialRightPosition Pp) +
        (-(twoSidedMu m l / (2 * k + m))) • polynomialRadiusSq Pp := by
      rw [twoSidedFischerHarmonic]; module
    rw [map_zero, hneg, polynomialLaplacian_add,
      polynomialLaplacian_real_smul, map_add, map_smul, ← smoothLaplacian_cliffordPolynomialRealize,
      ← smoothLaplacian_cliffordPolynomialRealize, e1, e2]
    funext y
    rw [Pi.add_apply, Pi.smul_apply, smoothLaplacian_position_mul_position hPp hgr,
      two_smul_smoothDirac_mul_position hPp hgr, smoothLaplacian_normSq_smul hPp, smul_smul,
      ← add_smul]
    have hpos : (2 * k + m : ℝ) ≠ 0 := by positivity
    have h0 : 2 * twoSidedMu m l + -(twoSidedMu m l / (2 * k + m)) * (2 * (2 * k + m)) = 0 := by
      field_simp; ring
    rw [h0, zero_smul]
    rfl

end Harmonic

/-! ## The coefficients `A_h`, `B_h`, `D_h` -/

/-- **`T_j[g](x₀, r) = C_j(1)⁻¹ ∫_{−1}^{1} g(x₀, rt) C_j(t)(1 − t²)^{(m−3)/2} dt`**,
`C_j = C_j^{(m−2)/2}`, at `s = (x₀, r)`: the integrals of [PSS17b, Theorem 5] for a real `g`. -/
def gegenbauerPlaneWaveTransform (m j : ℕ) (g : (Fin 2 → ℝ) → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1)⁻¹ *
    ∫ t in (-1 : ℝ)..1, g (radialPlanePoint (s 0) (s 1 * t)) *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)

/-- **`C_j(1)⁻¹ ∫_{−1}^{1} h(x₀, rt) C_j(t)(1 − t²)^{(m−3)/2} dt`** for a complex `h`, `h(x, y)`
read as `h(x + iy)` [PSS17b, Theorem 5]. -/
def gegenbauerPlaneWaveTransformC (m j : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) : ℂ :=
  ((((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1)⁻¹ : ℝ) : ℂ) *
    ∫ t in (-1 : ℝ)..1, h (planeToC (radialPlanePoint (s 0) (s 1 * t))) *
      (((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) : ℝ) : ℂ)

/-- **`A_h`** [PSS17b, Theorem 5]: `r^{−k}/(2k + m) ((2k + m − μₗ) C_k(1)⁻¹ ∫ h(x₀, rt) C_k(t) w(t) dt
+ μₗ C_{k+2}(1)⁻¹ ∫ h(x₀, rt) C_{k+2}(t) w(t) dt)`, `w(t) = (1 − t²)^{(m−3)/2}`. -/
def twoSidedPlaneWaveA (m k l : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) : ℂ :=
  (((s 1 ^ k)⁻¹ / (2 * k + m) : ℝ) : ℂ) *
    ((((2 * k + m : ℝ) - twoSidedMu m l : ℝ) : ℂ) * gegenbauerPlaneWaveTransformC m k h s +
      (twoSidedMu m l : ℂ) * gegenbauerPlaneWaveTransformC m (k + 2) h s)

/-- **`B_h = C_h`** [PSS17b, Theorem 5]: `−i r^{−k−1} C_{k+1}(1)⁻¹ ∫ h(x₀, rt) C_{k+1}(t) w(t) dt`. -/
def twoSidedPlaneWaveB (m k : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) : ℂ :=
  -I * (((s 1 ^ (k + 1))⁻¹ : ℝ) : ℂ) * gegenbauerPlaneWaveTransformC m (k + 1) h s

/-- **`D_h`** [PSS17b, Theorem 5]: `−r^{−k−2} C_{k+2}(1)⁻¹ ∫ h(x₀, rt) C_{k+2}(t) w(t) dt`. -/
def twoSidedPlaneWaveD (m k : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) : ℂ :=
  -(((s 1 ^ (k + 2))⁻¹ : ℝ) : ℂ) * gegenbauerPlaneWaveTransformC m (k + 2) h s

theorem re_twoSidedPlaneWaveA (m k l : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) :
    (twoSidedPlaneWaveA m k l h s).re = (s 1 ^ k)⁻¹ / (2 * k + m) *
      (((2 * k + m : ℝ) - twoSidedMu m l) * (gegenbauerPlaneWaveTransformC m k h s).re +
        twoSidedMu m l * (gegenbauerPlaneWaveTransformC m (k + 2) h s).re) := by
  rw [twoSidedPlaneWaveA, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

theorem re_twoSidedPlaneWaveB (m k : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) :
    (twoSidedPlaneWaveB m k h s).re =
      (s 1 ^ (k + 1))⁻¹ * (gegenbauerPlaneWaveTransformC m (k + 1) h s).im := by
  rw [twoSidedPlaneWaveB, show -I * (((s 1 ^ (k + 1))⁻¹ : ℝ) : ℂ) *
      gegenbauerPlaneWaveTransformC m (k + 1) h s = (((s 1 ^ (k + 1))⁻¹ : ℝ) : ℂ) *
        (-I * gegenbauerPlaneWaveTransformC m (k + 1) h s) by ring, Complex.re_ofReal_mul]
  simp

theorem re_twoSidedPlaneWaveD (m k : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) :
    (twoSidedPlaneWaveD m k h s).re =
      -((s 1 ^ (k + 2))⁻¹ * (gegenbauerPlaneWaveTransformC m (k + 2) h s).re) := by
  rw [twoSidedPlaneWaveD, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]

private theorem gegenbauerPlaneWaveTransformC_neg_I_mul (m j : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) :
    gegenbauerPlaneWaveTransformC m j (fun z => -I * h z) s =
      -I * gegenbauerPlaneWaveTransformC m j h s := by
  simp only [gegenbauerPlaneWaveTransformC, mul_assoc, intervalIntegral.integral_const_mul]
  ring

private theorem twoSidedPlaneWaveA_neg_I_mul (m k l : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) :
    twoSidedPlaneWaveA m k l (fun z => -I * h z) s = -I * twoSidedPlaneWaveA m k l h s := by
  simp only [twoSidedPlaneWaveA, gegenbauerPlaneWaveTransformC_neg_I_mul]
  ring

private theorem twoSidedPlaneWaveB_neg_I_mul (m k : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) :
    twoSidedPlaneWaveB m k (fun z => -I * h z) s = -I * twoSidedPlaneWaveB m k h s := by
  simp only [twoSidedPlaneWaveB, gegenbauerPlaneWaveTransformC_neg_I_mul]
  ring

private theorem twoSidedPlaneWaveD_neg_I_mul (m k : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ) :
    twoSidedPlaneWaveD m k (fun z => -I * h z) s = -I * twoSidedPlaneWaveD m k h s := by
  simp only [twoSidedPlaneWaveD, gegenbauerPlaneWaveTransformC_neg_I_mul]
  ring

/-- The weight `C_j(t)(1 − t²)^{(m−3)/2}` is continuous on `[−1, 1]` for `m ≥ 3`. -/
theorem continuousOn_gegenbauerWeight (hm : 3 ≤ m) (j : ℕ) :
    ContinuousOn (fun t : ℝ => (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
      (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)) (Icc (-1) 1) := by
  have h3 : (0 : ℝ) ≤ ((m : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact (Polynomial.continuous _).continuousOn.mul
    ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun _ _ => Or.inr h3)

/-- **The real and imaginary parts of the complex transform** are the transforms of
`u = Re h`, `v = Im h`, for `t ↦ h(x₀ + irt)` continuous on `[−1, 1]`. -/
theorem re_im_gegenbauerPlaneWaveTransformC (hm : 3 ≤ m) (j : ℕ) (h : ℂ → ℂ) (s : Fin 2 → ℝ)
    (hc : ContinuousOn (fun t : ℝ => h (planeToC (radialPlanePoint (s 0) (s 1 * t)))) (Icc (-1) 1)) :
    (gegenbauerPlaneWaveTransformC m j h s).re = gegenbauerPlaneWaveTransform m j (holPlaneRe h) s ∧
      (gegenbauerPlaneWaveTransformC m j h s).im =
        gegenbauerPlaneWaveTransform m j (holPlaneIm h) s := by
  have hi : IntervalIntegrable (fun t : ℝ => h (planeToC (radialPlanePoint (s 0) (s 1 * t))) *
      (((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) : ℝ) : ℂ)) volume (-1) 1 :=
    (hc.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gegenbauerWeight hm j))
      ).intervalIntegrable_of_Icc (by norm_num)
  simp only [gegenbauerPlaneWaveTransformC, gegenbauerPlaneWaveTransform, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  rw [← reCLM_apply, ← imCLM_apply, ← reCLM.intervalIntegral_comp_comm hi,
    ← imCLM.intervalIntegral_comp_comm hi]
  simp only [reCLM_apply, imCLM_apply, Complex.re_mul_ofReal, Complex.im_mul_ofReal, holPlaneRe,
    holPlaneIm, mul_assoc]
  refine ⟨?_, ?_⟩ <;> trivial

/-! ## The Funk–Hecke step -/

/-- `σ_{m−1}⁻¹ λ_j(F) = C_j(1)⁻¹ ∫ F C_j (1 − t²)^{(m−3)/2}` for `F` continuous, `m ≥ 3`. -/
private theorem inv_mul_funkHeckeCoefficient (hm : 3 ≤ m) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (j : ℕ) :
    ((sphereMeasure (m - 1)).real univ)⁻¹ * funkHeckeCoefficient m j F =
      ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1)⁻¹ *
        ∫ t in (-1 : ℝ)..1, F t * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) := by
  have hσ : (sphereMeasure (m - 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hC : (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1 ≠ 0 :=
    (gegenbauerPolynomial_eval_one_pos hm j).ne'
  rw [funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn hm hF j, ← mul_assoc,
    inv_mul_cancel₀ hσ, one_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  field_simp

/-- **Funk–Hecke for Clifford-valued harmonics, normalized** [PSS17b, Theorem 4]:
`σ_{m−1}⁻¹ ∫ F(⟨w, η⟩) H(w) dS(w) = C_j(1)⁻¹ ∫ F C_j (1 − t²)^{(m−3)/2} · H(η)`. -/
private theorem inv_smul_sphereIntegral_funkHecke (hm : 3 ≤ m) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) {j : ℕ} {H : CliffordPolynomial m}
    (hH : H ∈ homogeneousHarmonicSubmodule m j) (η : unitSphere m) :
    ((sphereMeasure (m - 1)).real univ)⁻¹ •
        sphereIntegral (fun w => F (inner ℝ (w : EuclideanSpace ℝ (Fin m)) η) • sphereRestrict m H w) =
      (((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1)⁻¹ *
        ∫ t in (-1 : ℝ)..1, F t * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)) • sphereRestrict m H η := by
  rw [sphereIntegral_comp_inner_smul_sphereRestrict hF hH η, smul_smul,
    inv_mul_funkHeckeCoefficient hm hF]

private theorem integrable_comp_inner_smul (η : unitSphere m) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (Q : CliffordPolynomial m) :
    Integrable (sphereCoordinates fun w =>
      F (inner ℝ (w : EuclideanSpace ℝ (Fin m)) η) • sphereRestrict m Q w) (sphereMeasure m) :=
  integrable_sphereCoordinates (continuous_sphereCoordinates_smul_sphereRestrict
    (hF.comp_continuous (continuous_subtype_val.inner continuous_const)
      fun w => inner_unitSphere_mem_Icc w η) Q)

private theorem integrable_sphereCoordinates_add {F G : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure m))
    (hG : Integrable (sphereCoordinates G) (sphereMeasure m)) :
    Integrable (sphereCoordinates fun w => F w + G w) (sphereMeasure m) := by
  have e : sphereCoordinates (fun w => F w + G w) = sphereCoordinates F + sphereCoordinates G :=
    funext fun w => by simp [sphereCoordinates_apply]
  rw [e]; exact hF.add hG

private theorem integrable_sphereCoordinates_sub {F G : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure m))
    (hG : Integrable (sphereCoordinates G) (sphereMeasure m)) :
    Integrable (sphereCoordinates fun w => F w - G w) (sphereMeasure m) := by
  have e : sphereCoordinates (fun w => F w - G w) = sphereCoordinates F - sphereCoordinates G :=
    funext fun w => by simp [sphereCoordinates_apply]
  rw [e]; exact hF.sub hG

private theorem integrable_sphereCoordinates_rsmul {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure m)) (c : ℝ) :
    Integrable (sphereCoordinates fun w => c • F w) (sphereMeasure m) := by
  have e : sphereCoordinates (fun w => c • F w) = c • sphereCoordinates F :=
    funext fun w => by simp [sphereCoordinates_apply]
  rw [e]; exact hF.smul c

/-! ## [PSS17b, Theorem 5]: the closed form -/

/-- **[PSS17b, Theorem 5], the real part**: for `m ≥ 3`, `h` holomorphic on `Ξ ⊆ ℂ`
invariant under `x₀ + iy ↦ x₀ + isy`, `s ∈ [−1, 1]`, and `Pₖ,ₗ` homogeneous left monogenic of
degree `k` with values in the `l`-vectors, at every `(x₀, x)` with `x₀ + i|x| ∈ Ξ` and `x ≠ 0`,
`Re I_h = Re A_h Pₖ,ₗ + Re B_h x Pₖ,ₗ + Re B_h Pₖ,ₗ x + Re D_h x Pₖ,ₗ x`. -/
theorem twoSidedPlaneWaveRe_eq_twoSidedAxialMul (hm : 3 ≤ m) {Ξc : Set ℂ}
    (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, (z.re : ℂ) + ((a * z.im : ℝ) : ℂ) * I ∈ Ξc)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) {k l : ℕ} {Pp : CliffordPolynomial m}
    (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc)) (hx : p.2 ≠ 0) :
    twoSidedPlaneWaveRe m h (cliffordPolynomialRealize m Pp) p =
      twoSidedAxialMul m (fun s => (twoSidedPlaneWaveA m k l h s).re)
        (fun s => (twoSidedPlaneWaveB m k h s).re) (fun s => (twoSidedPlaneWaveB m k h s).re)
        (fun s => (twoSidedPlaneWaveD m k h s).re) (cliffordPolynomialRealize m Pp) p := by
  obtain ⟨x₀, x⟩ := p
  have hm0 : 0 < m := by omega
  obtain ⟨η, hη⟩ := exists_eq_sqrt_normSq_smul_spherePoint hm0 x
  obtain ⟨r, hr_def⟩ : ∃ r, r = √(euclideanNormSq x) := ⟨_, rfl⟩
  have hr : 0 < r := hr_def ▸ sqrt_euclideanNormSq_pos hx
  have hηr : x = r • spherePoint η := by rw [hr_def]; exact hη
  obtain ⟨c, hc⟩ : ∃ c, c = twoSidedMu m l / (2 * k + m) := ⟨_, rfl⟩
  -- the profiles `u(x₀, r ·)`, `v(x₀, r ·)`
  have hp' : (x₀ : ℂ) + (r : ℂ) * I ∈ Ξc := by
    have : planeToC (radialPlanePoint x₀ (√(euclideanNormSq x))) ∈ Ξc := hp
    rwa [planeToC_radialPlanePoint, ← hr_def] at this
  have hmaps : MapsTo (fun a : ℝ => planeToC (radialPlanePoint x₀ (r * a))) (Icc (-1) 1) Ξc :=
    fun a ha => by
      have := hinv _ hp' a ha
      show planeToC (radialPlanePoint x₀ (r * a)) ∈ Ξc
      rw [planeToC_radialPlanePoint]
      simpa [mul_comm] using this
  have hcz : ContinuousOn (fun a : ℝ => h (planeToC (radialPlanePoint x₀ (r * a)))) (Icc (-1) 1) := by
    refine hh.continuousOn.comp (Continuous.continuousOn ?_) hmaps
    simp only [planeToC_radialPlanePoint]
    fun_prop
  have hFu : ContinuousOn (fun a : ℝ => holPlaneRe h (radialPlanePoint x₀ (r * a))) (Icc (-1) 1) :=
    Complex.continuous_re.comp_continuousOn hcz
  have hFv : ContinuousOn (fun a : ℝ => holPlaneIm h (radialPlanePoint x₀ (r * a))) (Icc (-1) 1) :=
    Complex.continuous_im.comp_continuousOn hcz
  set Fu : ℝ → ℝ := fun a => holPlaneRe h (radialPlanePoint x₀ (r * a)) with hFu_def
  set Fv : ℝ → ℝ := fun a => holPlaneIm h (radialPlanePoint x₀ (r * a)) with hFv_def
  -- the harmonic pieces
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule Pp).1 hPp
  have hH0 : Pp ∈ homogeneousHarmonicSubmodule m k :=
    (mem_homogeneousHarmonicSubmodule Pp).2 ⟨hhom, PolynomialMonogenic.polynomialHarmonic Pp hmono⟩
  have hH1 : polynomialPosition Pp ∈ homogeneousHarmonicSubmodule m (k + 1) :=
    (mem_homogeneousHarmonicSubmodule _).2
      ⟨polynomialPosition_mem_homogeneous hhom, polynomialHarmonic_polynomialPosition hPp⟩
  have hH1' := polynomialRightPosition_mem_homogeneousHarmonic hPp hgr
  have hH2 := twoSidedFischerHarmonic_mem hm0 hPp hgr
  -- the integrand
  have hker : ∀ w : unitSphere m,
      twoSidedPlaneWaveKernel h (cliffordPolynomialRealize m Pp) (x₀, x) (spherePoint w) =
        (1 - c) • (Fu (inner ℝ (w : EuclideanSpace ℝ (Fin m)) η) • sphereRestrict m Pp w) -
          Fu (inner ℝ (w : EuclideanSpace ℝ (Fin m)) η) •
            sphereRestrict m (twoSidedFischerHarmonic m k l Pp) w +
          Fv (inner ℝ (w : EuclideanSpace ℝ (Fin m)) η) • sphereRestrict m (polynomialPosition Pp) w +
          Fv (inner ℝ (w : EuclideanSpace ℝ (Fin m)) η) •
            sphereRestrict m (polynomialRightPosition Pp) w := by
    intro w
    have hz : planeWaveVariable (spherePoint w) (x₀, x) =
        planeToC (radialPlanePoint x₀ (r * inner ℝ (w : EuclideanSpace ℝ (Fin m)) η)) := by
      rw [planeWaveVariable_apply, planeToC_radialPlanePoint, dotProduct_spherePoint_eq hη w,
        ← hr_def]
    have h3 := realize_position_mul_position Pp k l (spherePoint w)
    rw [show euclideanNormSq (spherePoint w) = 1 from euclideanNormSq_euclideanSpaceEquiv w,
      mul_one, ← hc] at h3
    simp only [twoSidedPlaneWaveKernel, hz, sphereRestrict_apply]
    rw [show euclideanSpaceEquiv m w.1 = spherePoint w from rfl,
      cliffordPolynomialRealize_polynomialPosition, smoothPosition, realize_polynomialRightPosition,
      h3]
    simp only [hFu_def, hFv_def, holPlaneRe, holPlaneIm]
    module
  -- the integral
  have hL : twoSidedPlaneWaveRe m h (cliffordPolynomialRealize m Pp) (x₀, x) =
      (1 - c) • (gegenbauerPlaneWaveTransform m k (holPlaneRe h) (radialPlanePoint x₀ r) •
          sphereRestrict m Pp η) -
        gegenbauerPlaneWaveTransform m (k + 2) (holPlaneRe h) (radialPlanePoint x₀ r) •
          sphereRestrict m (twoSidedFischerHarmonic m k l Pp) η +
        gegenbauerPlaneWaveTransform m (k + 1) (holPlaneIm h) (radialPlanePoint x₀ r) •
          sphereRestrict m (polynomialPosition Pp) η +
        gegenbauerPlaneWaveTransform m (k + 1) (holPlaneIm h) (radialPlanePoint x₀ r) •
          sphereRestrict m (polynomialRightPosition Pp) η := by
    have i0 := integrable_comp_inner_smul η hFu Pp
    have i1 := integrable_comp_inner_smul η hFu (twoSidedFischerHarmonic m k l Pp)
    have i2 := integrable_comp_inner_smul η hFv (polynomialPosition Pp)
    have i3 := integrable_comp_inner_smul η hFv (polynomialRightPosition Pp)
    rw [twoSidedPlaneWaveRe, funext hker,
      sphereIntegral_add (integrable_sphereCoordinates_add (integrable_sphereCoordinates_sub
        (integrable_sphereCoordinates_rsmul i0 _) i1) i2) i3,
      sphereIntegral_add (integrable_sphereCoordinates_sub
        (integrable_sphereCoordinates_rsmul i0 _) i1) i2,
      sphereIntegral_sub (integrable_sphereCoordinates_rsmul i0 _) i1,
      sphereIntegral_smul, smul_add, smul_add, smul_sub, smul_comm _ (1 - c),
      inv_smul_sphereIntegral_funkHecke hm hFu hH0, inv_smul_sphereIntegral_funkHecke hm hFu hH2,
      inv_smul_sphereIntegral_funkHecke hm hFv hH1, inv_smul_sphereIntegral_funkHecke hm hFv hH1']
    simp only [gegenbauerPlaneWaveTransform, radialPlanePoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hFu_def, hFv_def]
  -- the right-hand side
  have hcont : ContinuousOn (fun t : ℝ =>
      h (planeToC (radialPlanePoint ((radialPlanePoint x₀ r) 0) ((radialPlanePoint x₀ r) 1 * t))))
        (Icc (-1) 1) := by
    simpa [radialPlanePoint] using hcz
  have hA := re_im_gegenbauerPlaneWaveTransformC hm k h (radialPlanePoint x₀ r) hcont
  have hA2 := re_im_gegenbauerPlaneWaveTransformC hm (k + 2) h (radialPlanePoint x₀ r)
    hcont
  have hB := re_im_gegenbauerPlaneWaveTransformC hm (k + 1) h (radialPlanePoint x₀ r)
    hcont
  have hPx : cliffordPolynomialRealize m Pp x = r ^ k • sphereRestrict m Pp η := by
    conv_lhs => rw [hηr]
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hhom]
    rfl
  have hιx : ιₘ x = r • ιₘ (spherePoint η) := by
    conv_lhs => rw [hηr]
    rw [map_smul]
  have hHη := realize_position_mul_position Pp k l (spherePoint η)
  rw [show euclideanNormSq (spherePoint η) = 1 from euclideanNormSq_euclideanSpaceEquiv η,
    mul_one, ← hc] at hHη
  have hsR : ∀ Q : CliffordPolynomial m, sphereRestrict m Q η =
      cliffordPolynomialRealize m Q (spherePoint η) := fun Q => rfl
  rw [hL, twoSidedAxialMul]
  simp only [← hr_def, hPx, hιx, hsR, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    realize_polynomialRightPosition]
  rw [show cliffordPolynomialRealize m (twoSidedFischerHarmonic m k l Pp) (spherePoint η) =
    ιₘ (spherePoint η) * cliffordPolynomialRealize m Pp (spherePoint η) * ιₘ (spherePoint η) -
      c • cliffordPolynomialRealize m Pp (spherePoint η) by rw [hHη]; abel]
  simp only [re_twoSidedPlaneWaveA, re_twoSidedPlaneWaveB, re_twoSidedPlaneWaveD, hA.1, hA2.1,
    hB.2]
  simp only [radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_assoc]
  have hrk : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
  have hkm : (2 * k + m : ℝ) ≠ 0 := by positivity
  subst hc
  match_scalars <;> (field_simp; ring)

/-- **[PSS17b, Theorem 5], the imaginary part**: under the hypotheses of
`twoSidedPlaneWaveRe_eq_twoSidedAxialMul`,
`Im I_h = Im A_h Pₖ,ₗ + Im B_h x Pₖ,ₗ + Im B_h Pₖ,ₗ x + Im D_h x Pₖ,ₗ x`. -/
theorem twoSidedPlaneWaveIm_eq_twoSidedAxialMul (hm : 3 ≤ m) {Ξc : Set ℂ}
    (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, (z.re : ℂ) + ((a * z.im : ℝ) : ℂ) * I ∈ Ξc)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) {k l : ℕ} {Pp : CliffordPolynomial m}
    (hPp : Pp ∈ homogeneousMonogenicSubmodule m k)
    (hgr : ∀ x, cliffordPolynomialRealize m Pp x ∈ euclideanGrade m l)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc)) (hx : p.2 ≠ 0) :
    twoSidedPlaneWaveIm m h (cliffordPolynomialRealize m Pp) p =
      twoSidedAxialMul m (fun s => (twoSidedPlaneWaveA m k l h s).im)
        (fun s => (twoSidedPlaneWaveB m k h s).im) (fun s => (twoSidedPlaneWaveB m k h s).im)
        (fun s => (twoSidedPlaneWaveD m k h s).im) (cliffordPolynomialRealize m Pp) p := by
  rw [twoSidedPlaneWaveIm, twoSidedPlaneWaveRe_eq_twoSidedAxialMul hm hinv
    (show DifferentiableOn ℂ (fun z => -I * h z) Ξc from (differentiableOn_const (-I)).mul hh)
    hPp hgr hp hx]
  simp only [twoSidedPlaneWaveA_neg_I_mul, twoSidedPlaneWaveB_neg_I_mul,
    twoSidedPlaneWaveD_neg_I_mul]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, neg_neg]

end CliffordAnalysis
