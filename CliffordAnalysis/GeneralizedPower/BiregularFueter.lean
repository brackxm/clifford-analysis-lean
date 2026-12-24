/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterHigherOrder
public import CliffordAnalysis.FunctionTheory.CK.CKBiregular
public import ClassicalAnalysis.Calculus.BiplanarVekua
public import CliffordAnalysis.CKSmooth.Leibniz
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic

/-!
# Fueter's theorem for biregular functions

[PS11]: functions `F(x, y)` of two paravector variables `x = (x₀, x⃗)`, `y = (y₀, y⃗)` of
`ℝ^{m+1}`, with values in `Cl_{0,m}`, of the form

`F = A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν`  (`biRadialMul`),

`A, …, D` real functions of `(x₀, r, y₀, ρ)` (`biRadialPoint`), `r = |x⃗|`, `ρ = |y⃗|`,
`ω = x⃗/r`, `ν = y⃗/ρ`, and `Pₖ,ₗ(x⃗, y⃗)` homogeneous biregular of degree `(k, l)`
(`IsHomogeneousBiregular`), on `Ω = {(x, y) : (x₀, r, y₀, ρ) ∈ Ξ}` (`biRadialDomain`), `Ξ` open in
`ℝ⁴` off `r = 0` and `ρ = 0`. Biregular means `∂ₓF = 0` and `F∂_y = 0` (`IsSmoothCKBiregularOn`,
read in the library's [BP84] form `IsCKBiregular` through the splitting `ℝ^{m+1} ≅ ℝ × ℝᵐ`,
`IsSmoothCKBiregularOn.isCKBiregular`).

* **Slices.** For fixed `y`, `F(·, y) = (A + ωB) Q₁ + (C + ωD) Q₂` with `Q₁ = Pₖ,ₗ(·, y⃗)` and
  `Q₂ = Pₖ,ₗ(·, y⃗) ν` homogeneous monogenic of degree `k` (`biRadialMul_slice_left`); for fixed
  `x`, `F(x, ·)` is the reversion of `(A + νC) Q₁' + (B + νD) Q₂'` with `Q₁' = rev Pₖ,ₗ(x⃗, ·)`,
  `Q₂' = rev Pₖ,ₗ(x⃗, ·) ω` homogeneous monogenic of degree `l` (`biRadialMul_slice_right`). The
  one-variable theory of `Axial/RadialVariable.lean` applies slice by slice.
* **[PS11, Lemma 2]** (`biLaplacianX_biRadialMul`, `biLaplacianX_iterate_biRadialMul`,
  `biLaplacianY_biRadialMul`, `biLaplacianY_iterate_biRadialMul`): `Δₓ` acts on the
  coefficients as `∂²ₓ₀ + ∂²ᵣ + (2k + m − 1) D_r` on `A`, `C` and with `D^r` on `B`, `D`; `Δ_y`
  as `∂²_{y₀} + ∂²_ρ + (2l + m − 1) D_ρ` on `A`, `B` and with `D^ρ` on `C`, `D`; for coefficients
  harmonic in the plane concerned, `Δₓⁿ` multiplies by `∏ⱼ (2k + m − (2j − 1))` and applies
  `D_r(n)`, `D^r(n)`.
* **[PS11, Lemma 3]** (`isCKBiregular_biRadialMul`, `C¹` coefficients;
  `isSmoothCKBiregularOn_biRadialMul`, smooth ones): the eight Vekua-type equations give
  biregularity; on each slice they are the Vekua system of weight `m + 2k`, resp. `m + 2l`.
* **[PS11, Theorem 2]** (`isSmoothCKBiregularOn_biLaplacian_iterate_biRadialMul`): for odd
  `m = 2M + 1` and `u₁, v₁, u₂, v₂` subject to the Cauchy–Riemann systems of §3
  (`BiCauchyRiemannOn`), `Δₓ^{k+M} Δ_y^{l+M} F` is biregular; the closed form
  `(2k + m − 1)!! (2l + m − 1)!! (A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν)`
  (`biLaplacian_iterate_biRadialMul_eqOn`) and the Vekua systems of the coefficients
  (`BiCauchyRiemannOn.vekua`) are the proof's.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm m)

/-! ## Homogeneous biregular polynomials -/

/-- **`Pₖ,ₗ(x⃗, y⃗)` homogeneous biregular of degree `(k, l)`** on `ℝᵐ × ℝᵐ` [PS11, §2]:
`∂ₓ Pₖ,ₗ = Pₖ,ₗ ∂_y = 0` and `Pₖ,ₗ(t₁x⃗, t₂y⃗) = t₁ᵏ t₂ˡ Pₖ,ₗ(x⃗, y⃗)`, for a smooth `Pₖ,ₗ` (a
smooth function homogeneous of degree `(k, l)` for all real scalings is a polynomial). -/
structure IsHomogeneousBiregular (k l : ℕ)
    (P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop where
  contDiff : ContDiff ℝ ∞ fun q => 𝔈 m (P q)
  dirac : ∀ y, smoothDirac (fun x => P (x, y)) = 0
  rightDirac : ∀ x, smoothRightDirac (fun y => P (x, y)) = 0
  homogeneous : ∀ (a b : ℝ) (x y : EuclideanPoint m),
    P (a • x, b • y) = (a ^ k * b ^ l) • P (x, y)

namespace IsHomogeneousBiregular

variable {k l : ℕ} {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
  (hP : IsHomogeneousBiregular k l P)
include hP

/-- `x⃗ ↦ Pₖ,ₗ(x⃗, y⃗) c` is smooth monogenic, homogeneous of degree `k`. -/
private theorem data_left (y : EuclideanPoint m) (c : EuclideanCliffordAlgebra m) :
    SmoothMonogenic (fun x => P (x, y) * c) ∧
      ∀ x, smoothEuler (fun x => P (x, y) * c) x = (k : ℝ) • (P (x, y) * c) := by
  have h1 : ContDiff ℝ ∞ fun x => 𝔈 m (P (x, y)) :=
    hP.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have h2 : CliffordSmooth fun x => P (x, y) * c :=
    contDiff_euclideanCliffordCoordinateEquiv_mul h1 contDiff_const
  refine ⟨⟨h2, funext fun x => ?_⟩, fun x => ?_⟩
  · rw [smoothDirac_mul_const_apply ((h1.differentiable (by simp)) x), hP.dirac y]
    simp
  · refine smoothEuler_eq_smul_of_homogeneous (fun t _ => ?_) ((h2.differentiable (by simp)) x)
    have h := hP.homogeneous t 1 x y
    rw [one_smul, one_pow, mul_one] at h
    rw [h, smul_mul_assoc, Real.rpow_natCast]

/-- `y⃗ ↦ rev Pₖ,ₗ(x⃗, y⃗) c` is smooth monogenic, homogeneous of degree `l`. -/
private theorem data_right (x : EuclideanPoint m) (c : EuclideanCliffordAlgebra m) :
    SmoothMonogenic (fun y => rev (P (x, y)) * c) ∧
      ∀ y, smoothEuler (fun y => rev (P (x, y)) * c) y = (l : ℝ) • (rev (P (x, y)) * c) := by
  have h0 : ContDiff ℝ ∞ fun y => 𝔈 m (P (x, y)) :=
    hP.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have h1 : ContDiff ℝ ∞ fun y => 𝔈 m (rev (P (x, y))) := by
    have e := cliffordCoordinates_comp_linearMap (CliffordAlgebra.reverse :
      EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) fun y => P (x, y)
    rw [show (fun y => 𝔈 m (rev (P (x, y)))) = cliffordCoordinates fun y => rev (P (x, y))
      from rfl, e]
    exact (cliffordCoordinateMap _).contDiff.comp h0
  have h2 : CliffordSmooth fun y => rev (P (x, y)) * c :=
    contDiff_euclideanCliffordCoordinateEquiv_mul h1 contDiff_const
  refine ⟨⟨h2, funext fun y => ?_⟩, fun y => ?_⟩
  · rw [smoothDirac_mul_const_apply ((h1.differentiable (by simp)) y)]
    have hd : DifferentiableAt ℝ (cliffordCoordinates fun y => P (x, y)) y :=
      (h0.differentiable (by simp)) y
    have h := smoothRightDirac_apply_eq_reverse hd
    rw [hP.rightDirac x, Pi.zero_apply] at h
    have h' := congrArg CliffordAlgebra.reverse h
    rw [map_zero, CliffordAlgebra.reverse_reverse] at h'
    change smoothDirac (smoothReverse fun y => P (x, y)) y * c = 0
    rw [← h', zero_mul]
  · refine smoothEuler_eq_smul_of_homogeneous (fun t _ => ?_) ((h2.differentiable (by simp)) y)
    have h := hP.homogeneous 1 t x y
    rw [one_smul, one_pow, one_mul] at h
    rw [h, map_smul, smul_mul_assoc, Real.rpow_natCast]

end IsHomogeneousBiregular

/-! ## The functions `A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν` -/

/-- The point `(x₀, r, y₀, ρ)`, `r = |x⃗|`, `ρ = |y⃗|`. -/
def biRadialPoint (p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m)) : Fin 4 → ℝ :=
  ![p.1.1, √(euclideanNormSq p.1.2), p.2.1, √(euclideanNormSq p.2.2)]

/-- **The domain** `Ω = {(x, y) : (x₀, r, y₀, ρ) ∈ Ξ}`. -/
def biRadialDomain (m : ℕ) (Ξ : Set (Fin 4 → ℝ)) :
    Set ((ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m)) :=
  {p | biRadialPoint p ∈ Ξ}

/-- **The function** `A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν` of [PS11, Lemma 3], the
coefficients evaluated at `(x₀, r, y₀, ρ)`, `ω = x⃗/r`, `ν = y⃗/ρ`. -/
def biRadialMul (m : ℕ) (A B C D : (Fin 4 → ℝ) → ℝ)
    (P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m)
    (p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m)) : EuclideanCliffordAlgebra m :=
  A (biRadialPoint p) • P (p.1.2, p.2.2) +
    B (biRadialPoint p) • (((√(euclideanNormSq p.1.2))⁻¹ •
      CliffordAlgebra.ι (euclideanQuadraticForm m) p.1.2) * P (p.1.2, p.2.2)) +
    C (biRadialPoint p) • (P (p.1.2, p.2.2) * ((√(euclideanNormSq p.2.2))⁻¹ •
      CliffordAlgebra.ι (euclideanQuadraticForm m) p.2.2)) +
    D (biRadialPoint p) • (((√(euclideanNormSq p.1.2))⁻¹ •
      CliffordAlgebra.ι (euclideanQuadraticForm m) p.1.2) * P (p.1.2, p.2.2) *
      ((√(euclideanNormSq p.2.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) p.2.2))

private theorem continuous_biRadialPoint : Continuous (biRadialPoint (m := m)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.fst
  · exact ((contDiff_euclideanNormSq (k := 1)).continuous.comp continuous_fst.snd).sqrt
  · exact continuous_snd.fst
  · exact ((contDiff_euclideanNormSq (k := 1)).continuous.comp continuous_snd.snd).sqrt

private theorem isOpen_biRadialDomain {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) :
    IsOpen (biRadialDomain m Ξ) :=
  hΞ.preimage continuous_biRadialPoint

/-- **The slices in `x`**: `F(·, y) = (A + ωB) Pₖ,ₗ(·, y⃗) + (C + ωD) Pₖ,ₗ(·, y⃗) ν`. -/
private theorem biRadialMul_slice_left (A B C D : (Fin 4 → ℝ) → ℝ)
    (P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m)
    (q : ℝ × EuclideanPoint m) :
    (fun x => biRadialMul m A B C D P (x, q)) = fun x =>
      radialAxialMul m (fun t => A (biplaneFst q.1 (√(euclideanNormSq q.2)) t))
        (fun t => B (biplaneFst q.1 (√(euclideanNormSq q.2)) t)) (fun x' => P (x', q.2)) x +
      radialAxialMul m (fun t => C (biplaneFst q.1 (√(euclideanNormSq q.2)) t))
        (fun t => D (biplaneFst q.1 (√(euclideanNormSq q.2)) t))
        (fun x' => P (x', q.2) * ((√(euclideanNormSq q.2))⁻¹ • ιₘ q.2)) x := by
  funext x
  have e : biplaneFst q.1 (√(euclideanNormSq q.2))
      (radialPlanePoint x.1 (√(euclideanNormSq x.2))) = biRadialPoint (x, q) := by
    funext i; fin_cases i <;> rfl
  simp only [biRadialMul, radialAxialMul, e, add_mul, smul_mul_assoc, one_mul, mul_assoc]
  module

/-- **The slices in `y`**: `F(x, ·)` is the reversion of
`(A + νC) rev Pₖ,ₗ(x⃗, ·) + (B + νD) rev Pₖ,ₗ(x⃗, ·) ω`. -/
private theorem biRadialMul_slice_right (A B C D : (Fin 4 → ℝ) → ℝ)
    (P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m)
    (q : ℝ × EuclideanPoint m) :
    (fun y => biRadialMul m A B C D P (q, y)) = fun y => rev (
      radialAxialMul m (fun t => A (biplaneSnd q.1 (√(euclideanNormSq q.2)) t))
        (fun t => C (biplaneSnd q.1 (√(euclideanNormSq q.2)) t)) (fun y' => rev (P (q.2, y'))) y +
      radialAxialMul m (fun t => B (biplaneSnd q.1 (√(euclideanNormSq q.2)) t))
        (fun t => D (biplaneSnd q.1 (√(euclideanNormSq q.2)) t))
        (fun y' => rev (P (q.2, y')) * ((√(euclideanNormSq q.2))⁻¹ • ιₘ q.2)) y) := by
  funext y
  have e : biplaneSnd q.1 (√(euclideanNormSq q.2))
      (radialPlanePoint y.1 (√(euclideanNormSq y.2))) = biRadialPoint (q, y) := by
    funext i; fin_cases i <;> rfl
  simp only [biRadialMul, radialAxialMul, e, map_add, CliffordAlgebra.reverse.map_mul, map_smul,
    CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse.map_one, CliffordAlgebra.reverse_reverse,
    mul_add, smul_mul_assoc, mul_smul_comm, mul_one, mul_assoc]
  module

/-! ## The Laplacians in `x` and in `y` -/

/-- `Δₓ`, the Laplacian of `ℝ^{m+1}` in the variable `x`. -/
def biLaplacianX (F : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m)
    (p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m)) : EuclideanCliffordAlgebra m :=
  smoothCKLaplacian (fun x => F (x, p.2)) p.1

/-- `Δ_y`, the Laplacian of `ℝ^{m+1}` in the variable `y`. -/
def biLaplacianY (F : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m)
    (p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m)) : EuclideanCliffordAlgebra m :=
  smoothCKLaplacian (fun y => F (p.1, y)) p.2

private theorem biLaplacianX_iterate_slice (n : ℕ)
    (F : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m)
    (q : ℝ × EuclideanPoint m) :
    (fun x => (biLaplacianX^[n] F) (x, q)) = smoothCKLaplacian^[n] fun x => F (x, q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

private theorem biLaplacianY_iterate_slice (n : ℕ)
    (F : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m)
    (q : ℝ × EuclideanPoint m) :
    (fun y => (biLaplacianY^[n] F) (q, y)) = smoothCKLaplacian^[n] fun y => F (q, y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

private theorem biLaplacianX_iterate_apply_slice (n : ℕ)
    (F : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m)
    (x q : ℝ × EuclideanPoint m) :
    (biLaplacianX^[n] F) (x, q) = (smoothCKLaplacian^[n] fun x => F (x, q)) x :=
  congrFun (biLaplacianX_iterate_slice n F q) x

private theorem biLaplacianY_iterate_apply_slice (n : ℕ)
    (F : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m)
    (q y : ℝ × EuclideanPoint m) :
    (biLaplacianY^[n] F) (q, y) = (smoothCKLaplacian^[n] fun y => F (q, y)) y :=
  congrFun (biLaplacianY_iterate_slice n F q) y

/-- `Δₓⁿ` only sees `F` on the open set `Ω`. -/
private theorem biLaplacianX_iterate_congr
    {Ω : Set ((ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m))}
    (hΩ : IsOpen Ω)
    {F G : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m}
    (h : EqOn F G Ω) (n : ℕ) : EqOn (biLaplacianX^[n] F) (biLaplacianX^[n] G) Ω := by
  rintro ⟨x, q⟩ hp
  rw [biLaplacianX_iterate_apply_slice, biLaplacianX_iterate_apply_slice]
  exact smoothCKLaplacian_iterate_congr (hΩ.preimage (continuous_id.prodMk continuous_const))
    (fun x' hx' => h hx') n hp

/-- `Δ` commutes with the reversion at a point where `G` is `C²`. -/
private theorem smoothCKLaplacian_reverse_apply
    {G : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {p : ℝ × EuclideanPoint m} (hG : ContDiffAt ℝ 2 (ckCoordinates G) p) :
    smoothCKLaplacian (fun q => rev (G q)) p = rev (smoothCKLaplacian G p) := by
  have ht : smoothCKTimeDerivative (fun q => rev (G q)) =
      fun q => rev (smoothCKTimeDerivative G q) := funext (smoothCKTimeDerivative_reverse G)
  have hs : ContDiffAt ℝ 2 (fun x : EuclideanPoint m => ckCoordinates G (p.1, x)) p.2 :=
    ContDiffAt.comp (g := ckCoordinates G) (f := fun x : EuclideanPoint m => (p.1, x)) p.2 hG
      (contDiff_const.prodMk contDiff_id).contDiffAt
  rw [smoothCKLaplacian, smoothCKLaplacian, ht, smoothCKTimeDerivative_reverse, map_add]
  congr 1
  exact smoothLaplacian_comp_linearMap_apply CliffordAlgebra.reverse hs

/-- `Δⁿ` commutes with the reversion on an open set where all `ΔⁱG` are smooth. -/
private theorem smoothCKLaplacian_iterate_reverse_eqOn
    {G : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {V : Set (ℝ × EuclideanPoint m)}
    (hV : IsOpen V) (hG : ∀ i, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[i] G)) V)
    (n : ℕ) :
    EqOn (smoothCKLaplacian^[n] fun q => rev (G q)) (fun q => rev (smoothCKLaplacian^[n] G q))
      V := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      smoothCKLaplacian_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hV.mem_nhds hp))]
    exact smoothCKLaplacian_reverse_apply (((hG n).contDiffAt (hV.mem_nhds hp)).of_le (by simp))

/-! ## [PS11, Lemma 2] -/

section LemmaTwo

variable {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) {k l : ℕ}
  {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
  (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ ∞ A Ξ)
  (hB : ContDiffOn ℝ ∞ B Ξ) (hC : ContDiffOn ℝ ∞ C Ξ) (hD : ContDiffOn ℝ ∞ D Ξ)

include hΞ hP hA hB hC hD

/-- `Δₓⁿ F` on a slice, through the one-variable axial theory. -/
private theorem biLaplacianX_iterate_apply (h₁ : ∀ t ∈ Ξ, 0 < t 1) {x q : ℝ × EuclideanPoint m}
    (hp : (x, q) ∈ biRadialDomain m Ξ) (n : ℕ) :
    (biLaplacianX^[n] (biRadialMul m A B C D P)) (x, q) =
      radialAxialMul m ((planeRadialLaplacian (m + 2 * (k : ℝ) - 1))^[n]
          fun t => A (biplaneFst q.1 (√(euclideanNormSq q.2)) t))
        ((planeRadialLaplacian' (m + 2 * (k : ℝ) - 1))^[n]
          fun t => B (biplaneFst q.1 (√(euclideanNormSq q.2)) t)) (fun x' => P (x', q.2)) x +
      radialAxialMul m ((planeRadialLaplacian (m + 2 * (k : ℝ) - 1))^[n]
          fun t => C (biplaneFst q.1 (√(euclideanNormSq q.2)) t))
        ((planeRadialLaplacian' (m + 2 * (k : ℝ) - 1))^[n]
          fun t => D (biplaneFst q.1 (√(euclideanNormSq q.2)) t))
        (fun x' => P (x', q.2) * ((√(euclideanNormSq q.2))⁻¹ • ιₘ q.2)) x := by
  set e := biplaneFst q.1 (√(euclideanNormSq q.2))
  have hS : IsOpen (e ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneFst _ _).continuous
  have hSpos : ∀ t ∈ e ⁻¹' Ξ, 0 < t 1 := fun t ht => h₁ _ ht
  have hV := isOpen_radialAxialDomain (m := m) hS hSpos
  have hx : x ∈ radialAxialDomain m (e ⁻¹' Ξ) := hp
  obtain ⟨hQ₁, hE₁⟩ := hP.data_left q.2 1
  simp only [mul_one] at hQ₁ hE₁
  obtain ⟨hQ₂, hE₂⟩ := hP.data_left q.2 ((√(euclideanNormSq q.2))⁻¹ • ιₘ q.2)
  have sA := contDiffOn_comp_biplaneFst (a := q.1) (b := √(euclideanNormSq q.2)) hA
  have sB := contDiffOn_comp_biplaneFst (a := q.1) (b := √(euclideanNormSq q.2)) hB
  have sC := contDiffOn_comp_biplaneFst (a := q.1) (b := √(euclideanNormSq q.2)) hC
  have sD := contDiffOn_comp_biplaneFst (a := q.1) (b := √(euclideanNormSq q.2)) hD
  rw [biLaplacianX_iterate_apply_slice, biRadialMul_slice_left,
    smoothCKLaplacian_iterate_add_eqOn hV
      (contDiffOn_smoothCKLaplacian_iterate_radialAxialMul hS hSpos sA sB hQ₁ hE₁)
      (contDiffOn_smoothCKLaplacian_iterate_radialAxialMul hS hSpos sC sD hQ₂ hE₂) n hx]
  beta_reduce
  rw [smoothCKLaplacian_iterate_radialAxialMul hS hSpos sA sB hQ₁ hE₁ n hx,
    smoothCKLaplacian_iterate_radialAxialMul hS hSpos sC sD hQ₂ hE₂ n hx]

/-- `Δ_yⁿ F` on a slice, through the reversion and the one-variable axial theory. -/
private theorem biLaplacianY_iterate_apply (h₃ : ∀ t ∈ Ξ, 0 < t 3) {q y : ℝ × EuclideanPoint m}
    (hp : (q, y) ∈ biRadialDomain m Ξ) (n : ℕ) :
    (biLaplacianY^[n] (biRadialMul m A B C D P)) (q, y) = rev (
      radialAxialMul m ((planeRadialLaplacian (m + 2 * (l : ℝ) - 1))^[n]
          fun t => A (biplaneSnd q.1 (√(euclideanNormSq q.2)) t))
        ((planeRadialLaplacian' (m + 2 * (l : ℝ) - 1))^[n]
          fun t => C (biplaneSnd q.1 (√(euclideanNormSq q.2)) t)) (fun y' => rev (P (q.2, y'))) y +
      radialAxialMul m ((planeRadialLaplacian (m + 2 * (l : ℝ) - 1))^[n]
          fun t => B (biplaneSnd q.1 (√(euclideanNormSq q.2)) t))
        ((planeRadialLaplacian' (m + 2 * (l : ℝ) - 1))^[n]
          fun t => D (biplaneSnd q.1 (√(euclideanNormSq q.2)) t))
        (fun y' => rev (P (q.2, y')) * ((√(euclideanNormSq q.2))⁻¹ • ιₘ q.2)) y) := by
  set e := biplaneSnd q.1 (√(euclideanNormSq q.2))
  have hS : IsOpen (e ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneSnd _ _).continuous
  have hSpos : ∀ t ∈ e ⁻¹' Ξ, 0 < t 1 := fun t ht => h₃ _ ht
  have hV := isOpen_radialAxialDomain (m := m) hS hSpos
  have hy : y ∈ radialAxialDomain m (e ⁻¹' Ξ) := hp
  obtain ⟨hQ₁, hE₁⟩ := hP.data_right q.2 1
  simp only [mul_one] at hQ₁ hE₁
  obtain ⟨hQ₂, hE₂⟩ := hP.data_right q.2 ((√(euclideanNormSq q.2))⁻¹ • ιₘ q.2)
  have sA := contDiffOn_comp_biplaneSnd (a := q.1) (b := √(euclideanNormSq q.2)) hA
  have sB := contDiffOn_comp_biplaneSnd (a := q.1) (b := √(euclideanNormSq q.2)) hB
  have sC := contDiffOn_comp_biplaneSnd (a := q.1) (b := √(euclideanNormSq q.2)) hC
  have sD := contDiffOn_comp_biplaneSnd (a := q.1) (b := √(euclideanNormSq q.2)) hD
  have h₁ := contDiffOn_smoothCKLaplacian_iterate_radialAxialMul hS hSpos sA sC hQ₁ hE₁
  have h₂ := contDiffOn_smoothCKLaplacian_iterate_radialAxialMul hS hSpos sB sD hQ₂ hE₂
  have hadd := smoothCKLaplacian_iterate_add_eqOn hV h₁ h₂
  have hG : ∀ i, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[i] fun y =>
      radialAxialMul m (fun t => A (e t)) (fun t => C (e t)) (fun y' => rev (P (q.2, y'))) y +
      radialAxialMul m (fun t => B (e t)) (fun t => D (e t))
        (fun y' => rev (P (q.2, y')) * ((√(euclideanNormSq q.2))⁻¹ • ιₘ q.2)) y))
      (radialAxialDomain m (e ⁻¹' Ξ)) := fun i =>
    ((h₁ i).add (h₂ i)).congr fun p hp => by
      simp only [ckCoordinates]
      rw [hadd i hp, map_add]
  rw [biLaplacianY_iterate_apply_slice, biRadialMul_slice_right,
    smoothCKLaplacian_iterate_reverse_eqOn hV hG n hy]
  beta_reduce
  rw [hadd n hy]
  beta_reduce
  rw [smoothCKLaplacian_iterate_radialAxialMul hS hSpos sA sC hQ₁ hE₁ n hy,
    smoothCKLaplacian_iterate_radialAxialMul hS hSpos sB sD hQ₂ hE₂ n hy]

end LemmaTwo

/-! ### The plane operators on the slices -/

section SliceOperators

variable {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) {h : (Fin 4 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ)
  (a b : ℝ)
include hΞ hh

private theorem slice_fst_step (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0) (c : ℝ) :
    EqOn (planeRadialLaplacian c fun t => h (biplaneFst a b t)) (fun t =>
      (coordDeriv 0 (coordDeriv 0 h) + coordDeriv 1 (coordDeriv 1 h) + c • invCoordDeriv 1 h)
        (biplaneFst a b t)) (biplaneFst a b ⁻¹' Ξ) ∧
    EqOn (planeRadialLaplacian' c fun t => h (biplaneFst a b t)) (fun t =>
      (coordDeriv 0 (coordDeriv 0 h) + coordDeriv 1 (coordDeriv 1 h) + c • derivInvCoord 1 h)
        (biplaneFst a b t)) (biplaneFst a b ⁻¹' Ξ) := by
  obtain ⟨i₁, i₂⟩ := iterate_comp_biplaneFst (a := a) (b := b) hΞ hh h₁ 1
  simp only [Function.iterate_one] at i₁ i₂
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;>
  simp only [planeRadialLaplacian, planeRadialLaplacian', Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, planarLaplacian_comp_biplaneFst hΞ hh ht, i₁ ht, i₂ ht]

private theorem slice_snd_step (h₃ : ∀ t ∈ Ξ, t 3 ≠ 0) (c : ℝ) :
    EqOn (planeRadialLaplacian c fun t => h (biplaneSnd a b t)) (fun t =>
      (coordDeriv 2 (coordDeriv 2 h) + coordDeriv 3 (coordDeriv 3 h) + c • invCoordDeriv 3 h)
        (biplaneSnd a b t)) (biplaneSnd a b ⁻¹' Ξ) ∧
    EqOn (planeRadialLaplacian' c fun t => h (biplaneSnd a b t)) (fun t =>
      (coordDeriv 2 (coordDeriv 2 h) + coordDeriv 3 (coordDeriv 3 h) + c • derivInvCoord 3 h)
        (biplaneSnd a b t)) (biplaneSnd a b ⁻¹' Ξ) := by
  obtain ⟨i₁, i₂⟩ := iterate_comp_biplaneSnd (a := a) (b := b) hΞ hh h₃ 1
  simp only [Function.iterate_one] at i₁ i₂
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;>
  simp only [planeRadialLaplacian, planeRadialLaplacian', Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, planarLaplacian_comp_biplaneSnd hΞ hh ht, i₁ ht, i₂ ht]

private theorem slice_fst_iterate (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0)
    (hharm : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 h) t + coordDeriv 1 (coordDeriv 1 h) t = 0)
    (c : ℝ) (n : ℕ) :
    EqOn ((planeRadialLaplacian c)^[n] fun t => h (biplaneFst a b t))
      (fun t => (lemmaTwoCoeff c n • (invCoordDeriv 1)^[n] h) (biplaneFst a b t))
      (biplaneFst a b ⁻¹' Ξ) ∧
    EqOn ((planeRadialLaplacian' c)^[n] fun t => h (biplaneFst a b t))
      (fun t => (lemmaTwoCoeff c n • (derivInvCoord 1)^[n] h) (biplaneFst a b t))
      (biplaneFst a b ⁻¹' Ξ) := by
  have hS : IsOpen (biplaneFst a b ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneFst a b).continuous
  obtain ⟨c₁, c₂⟩ := planeRadialLaplacian_iterate_eqOn_of_harmonic hS (fun t ht => h₁ _ ht)
    (contDiffOn_comp_biplaneFst hh) (fun t ht => by
      rw [planarLaplacian_comp_biplaneFst hΞ hh ht]; exact hharm _ ht) c n
  obtain ⟨i₁, i₂⟩ := iterate_comp_biplaneFst (a := a) (b := b) hΞ hh h₁ n
  exact ⟨fun t ht => by rw [c₁ ht]; beta_reduce; rw [i₁ ht]; rfl,
    fun t ht => by rw [c₂ ht]; beta_reduce; rw [i₂ ht]; rfl⟩

private theorem slice_snd_iterate (h₃ : ∀ t ∈ Ξ, t 3 ≠ 0)
    (hharm : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 h) t + coordDeriv 3 (coordDeriv 3 h) t = 0)
    (c : ℝ) (n : ℕ) :
    EqOn ((planeRadialLaplacian c)^[n] fun t => h (biplaneSnd a b t))
      (fun t => (lemmaTwoCoeff c n • (invCoordDeriv 3)^[n] h) (biplaneSnd a b t))
      (biplaneSnd a b ⁻¹' Ξ) ∧
    EqOn ((planeRadialLaplacian' c)^[n] fun t => h (biplaneSnd a b t))
      (fun t => (lemmaTwoCoeff c n • (derivInvCoord 3)^[n] h) (biplaneSnd a b t))
      (biplaneSnd a b ⁻¹' Ξ) := by
  have hS : IsOpen (biplaneSnd a b ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneSnd a b).continuous
  obtain ⟨c₁, c₂⟩ := planeRadialLaplacian_iterate_eqOn_of_harmonic hS (fun t ht => h₃ _ ht)
    (contDiffOn_comp_biplaneSnd hh) (fun t ht => by
      rw [planarLaplacian_comp_biplaneSnd hΞ hh ht]; exact hharm _ ht) c n
  obtain ⟨i₁, i₂⟩ := iterate_comp_biplaneSnd (a := a) (b := b) hΞ hh h₃ n
  exact ⟨fun t ht => by rw [c₁ ht]; beta_reduce; rw [i₁ ht]; rfl,
    fun t ht => by rw [c₂ ht]; beta_reduce; rw [i₂ ht]; rfl⟩

/-- The Vekua-type system in `z₁` passes to the slices. -/
private theorem vekua_comp_biplaneFst {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) (c : ℝ)
    (e₁ : ∀ t ∈ Ξ, coordDeriv 0 h t - coordDeriv 1 g t = c / t 1 * g t)
    (e₂ : ∀ t ∈ Ξ, coordDeriv 0 g t + coordDeriv 1 h t = 0) :
    (∀ t ∈ biplaneFst a b ⁻¹' Ξ, coordDeriv 0 (fun t => h (biplaneFst a b t)) t -
        coordDeriv 1 (fun t => g (biplaneFst a b t)) t = c / t 1 * g (biplaneFst a b t)) ∧
    (∀ t ∈ biplaneFst a b ⁻¹' Ξ, coordDeriv 0 (fun t => g (biplaneFst a b t)) t +
        coordDeriv 1 (fun t => h (biplaneFst a b t)) t = 0) := by
  have hh1 : ContDiffOn ℝ 1 h Ξ := hh.of_le (by simp)
  have hg1 : ContDiffOn ℝ 1 g Ξ := hg.of_le (by simp)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [coordDeriv_comp_biplaneFst hΞ hh1 0 ht, coordDeriv_comp_biplaneFst hΞ hg1 1 ht]
    exact e₁ _ ht
  · rw [coordDeriv_comp_biplaneFst hΞ hg1 0 ht, coordDeriv_comp_biplaneFst hΞ hh1 1 ht]
    exact e₂ _ ht

/-- The Vekua-type system in `z₂` passes to the slices. -/
private theorem vekua_comp_biplaneSnd {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) (c : ℝ)
    (e₁ : ∀ t ∈ Ξ, coordDeriv 2 h t - coordDeriv 3 g t = c / t 3 * g t)
    (e₂ : ∀ t ∈ Ξ, coordDeriv 2 g t + coordDeriv 3 h t = 0) :
    (∀ t ∈ biplaneSnd a b ⁻¹' Ξ, coordDeriv 0 (fun t => h (biplaneSnd a b t)) t -
        coordDeriv 1 (fun t => g (biplaneSnd a b t)) t = c / t 1 * g (biplaneSnd a b t)) ∧
    (∀ t ∈ biplaneSnd a b ⁻¹' Ξ, coordDeriv 0 (fun t => g (biplaneSnd a b t)) t +
        coordDeriv 1 (fun t => h (biplaneSnd a b t)) t = 0) := by
  have hh1 : ContDiffOn ℝ 1 h Ξ := hh.of_le (by simp)
  have hg1 : ContDiffOn ℝ 1 g Ξ := hg.of_le (by simp)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [coordDeriv_comp_biplaneSnd hΞ hh1 0 ht, coordDeriv_comp_biplaneSnd hΞ hg1 1 ht]
    exact e₁ _ ht
  · rw [coordDeriv_comp_biplaneSnd hΞ hg1 0 ht, coordDeriv_comp_biplaneSnd hΞ hh1 1 ht]
    exact e₂ _ ht

end SliceOperators

/-! ### [PS11, Lemma 2] -/

section LemmaTwoStatements

variable {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) {k l : ℕ}
  {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
  (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ ∞ A Ξ)
  (hB : ContDiffOn ℝ ∞ B Ξ) (hC : ContDiffOn ℝ ∞ C Ξ) (hD : ContDiffOn ℝ ∞ D Ξ)

private theorem cast_coeff (k : ℕ) : ((m : ℝ) + 2 * (k : ℝ) - 1) = 2 * k + m - 1 := by ring

include hΞ hP hA hB hC hD

/-- **The proof of [PS11, Lemma 2], `Δₓ`**: on `Ω`, `Δₓ F` is the function of the same form with
coefficients `(∂²ₓ₀ + ∂²ᵣ + (2k + m − 1) D_r(1))` of `A`, `C` and
`(∂²ₓ₀ + ∂²ᵣ + (2k + m − 1) D^r(1))` of `B`, `D`. -/
theorem biLaplacianX_biRadialMul (h₁ : ∀ t ∈ Ξ, 0 < t 1) :
    EqOn (biLaplacianX (biRadialMul m A B C D P)) (biRadialMul m
      (coordDeriv 0 (coordDeriv 0 A) + coordDeriv 1 (coordDeriv 1 A) +
        (2 * k + m - 1 : ℝ) • invCoordDeriv 1 A)
      (coordDeriv 0 (coordDeriv 0 B) + coordDeriv 1 (coordDeriv 1 B) +
        (2 * k + m - 1 : ℝ) • derivInvCoord 1 B)
      (coordDeriv 0 (coordDeriv 0 C) + coordDeriv 1 (coordDeriv 1 C) +
        (2 * k + m - 1 : ℝ) • invCoordDeriv 1 C)
      (coordDeriv 0 (coordDeriv 0 D) + coordDeriv 1 (coordDeriv 1 D) +
        (2 * k + m - 1 : ℝ) • derivInvCoord 1 D) P) (biRadialDomain m Ξ) := by
  rintro ⟨x, q⟩ hp
  have h := biLaplacianX_iterate_apply hΞ hP hA hB hC hD h₁ hp 1
  rw [Function.iterate_one] at h
  have h₁' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (h₁ t ht).ne'
  rw [h, congrFun (biRadialMul_slice_left _ _ _ _ P q) x, cast_coeff]
  have hx : x ∈ radialAxialDomain m (biplaneFst q.1 (√(euclideanNormSq q.2)) ⁻¹' Ξ) := hp
  congr 1
  · exact radialAxialMul_congr (slice_fst_step hΞ hA _ _ h₁' _).1
      (slice_fst_step hΞ hB _ _ h₁' _).2 _ hx
  · exact radialAxialMul_congr (slice_fst_step hΞ hC _ _ h₁' _).1
      (slice_fst_step hΞ hD _ _ h₁' _).2 _ hx

/-- **[PS11, Lemma 2], `Δₓⁿ`**: for coefficients harmonic in `(x₀, r)`, on `Ω`,
`Δₓⁿ F = d(n) (D_r(n){A} Pₖ,ₗ + D^r(n){B} ω Pₖ,ₗ + D_r(n){C} Pₖ,ₗ ν + D^r(n){D} ω Pₖ,ₗ ν)` with
`d(n) = ∏ⱼ₌₁ⁿ (2k + m − (2j − 1))` (`lemmaTwoCoeff (2k + m − 1) n`). -/
theorem biLaplacianX_iterate_biRadialMul (h₁ : ∀ t ∈ Ξ, 0 < t 1)
    (hAh : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 A) t + coordDeriv 1 (coordDeriv 1 A) t = 0)
    (hBh : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 B) t + coordDeriv 1 (coordDeriv 1 B) t = 0)
    (hCh : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 C) t + coordDeriv 1 (coordDeriv 1 C) t = 0)
    (hDh : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 D) t + coordDeriv 1 (coordDeriv 1 D) t = 0)
    (n : ℕ) :
    EqOn (biLaplacianX^[n] (biRadialMul m A B C D P)) (biRadialMul m
      (lemmaTwoCoeff (2 * k + m - 1) n • (invCoordDeriv 1)^[n] A)
      (lemmaTwoCoeff (2 * k + m - 1) n • (derivInvCoord 1)^[n] B)
      (lemmaTwoCoeff (2 * k + m - 1) n • (invCoordDeriv 1)^[n] C)
      (lemmaTwoCoeff (2 * k + m - 1) n • (derivInvCoord 1)^[n] D) P) (biRadialDomain m Ξ) := by
  rintro ⟨x, q⟩ hp
  have h₁' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (h₁ t ht).ne'
  rw [biLaplacianX_iterate_apply hΞ hP hA hB hC hD h₁ hp n,
    congrFun (biRadialMul_slice_left _ _ _ _ P q) x, cast_coeff]
  have hx : x ∈ radialAxialDomain m (biplaneFst q.1 (√(euclideanNormSq q.2)) ⁻¹' Ξ) := hp
  congr 1
  · exact radialAxialMul_congr (slice_fst_iterate hΞ hA _ _ h₁' hAh _ n).1
      (slice_fst_iterate hΞ hB _ _ h₁' hBh _ n).2 _ hx
  · exact radialAxialMul_congr (slice_fst_iterate hΞ hC _ _ h₁' hCh _ n).1
      (slice_fst_iterate hΞ hD _ _ h₁' hDh _ n).2 _ hx

/-- **The proof of [PS11, Lemma 2], `Δ_y`**: on `Ω`, `Δ_y F` is the function of the same form
with coefficients `(∂²_{y₀} + ∂²_ρ + (2l + m − 1) D_ρ(1))` of `A`, `B` and
`(∂²_{y₀} + ∂²_ρ + (2l + m − 1) D^ρ(1))` of `C`, `D`. -/
theorem biLaplacianY_biRadialMul (h₃ : ∀ t ∈ Ξ, 0 < t 3) :
    EqOn (biLaplacianY (biRadialMul m A B C D P)) (biRadialMul m
      (coordDeriv 2 (coordDeriv 2 A) + coordDeriv 3 (coordDeriv 3 A) +
        (2 * l + m - 1 : ℝ) • invCoordDeriv 3 A)
      (coordDeriv 2 (coordDeriv 2 B) + coordDeriv 3 (coordDeriv 3 B) +
        (2 * l + m - 1 : ℝ) • invCoordDeriv 3 B)
      (coordDeriv 2 (coordDeriv 2 C) + coordDeriv 3 (coordDeriv 3 C) +
        (2 * l + m - 1 : ℝ) • derivInvCoord 3 C)
      (coordDeriv 2 (coordDeriv 2 D) + coordDeriv 3 (coordDeriv 3 D) +
        (2 * l + m - 1 : ℝ) • derivInvCoord 3 D) P) (biRadialDomain m Ξ) := by
  rintro ⟨q, y⟩ hp
  have h := biLaplacianY_iterate_apply hΞ hP hA hB hC hD h₃ hp 1
  rw [Function.iterate_one] at h
  have h₃' : ∀ t ∈ Ξ, t 3 ≠ 0 := fun t ht => (h₃ t ht).ne'
  rw [h, congrFun (biRadialMul_slice_right _ _ _ _ P q) y, cast_coeff]
  have hy : y ∈ radialAxialDomain m (biplaneSnd q.1 (√(euclideanNormSq q.2)) ⁻¹' Ξ) := hp
  congr 2
  · exact radialAxialMul_congr (slice_snd_step hΞ hA _ _ h₃' _).1
      (slice_snd_step hΞ hC _ _ h₃' _).2 _ hy
  · exact radialAxialMul_congr (slice_snd_step hΞ hB _ _ h₃' _).1
      (slice_snd_step hΞ hD _ _ h₃' _).2 _ hy

/-- **[PS11, Lemma 2], `Δ_yⁿ`**: for coefficients harmonic in `(y₀, ρ)`, on `Ω`,
`Δ_yⁿ F = d(n) (D_ρ(n){A} Pₖ,ₗ + D_ρ(n){B} ω Pₖ,ₗ + D^ρ(n){C} Pₖ,ₗ ν + D^ρ(n){D} ω Pₖ,ₗ ν)` with
`d(n) = ∏ⱼ₌₁ⁿ (2l + m − (2j − 1))`. -/
theorem biLaplacianY_iterate_biRadialMul (h₃ : ∀ t ∈ Ξ, 0 < t 3)
    (hAh : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 A) t + coordDeriv 3 (coordDeriv 3 A) t = 0)
    (hBh : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 B) t + coordDeriv 3 (coordDeriv 3 B) t = 0)
    (hCh : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 C) t + coordDeriv 3 (coordDeriv 3 C) t = 0)
    (hDh : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 D) t + coordDeriv 3 (coordDeriv 3 D) t = 0)
    (n : ℕ) :
    EqOn (biLaplacianY^[n] (biRadialMul m A B C D P)) (biRadialMul m
      (lemmaTwoCoeff (2 * l + m - 1) n • (invCoordDeriv 3)^[n] A)
      (lemmaTwoCoeff (2 * l + m - 1) n • (invCoordDeriv 3)^[n] B)
      (lemmaTwoCoeff (2 * l + m - 1) n • (derivInvCoord 3)^[n] C)
      (lemmaTwoCoeff (2 * l + m - 1) n • (derivInvCoord 3)^[n] D) P) (biRadialDomain m Ξ) := by
  rintro ⟨q, y⟩ hp
  have h₃' : ∀ t ∈ Ξ, t 3 ≠ 0 := fun t ht => (h₃ t ht).ne'
  rw [biLaplacianY_iterate_apply hΞ hP hA hB hC hD h₃ hp n,
    congrFun (biRadialMul_slice_right _ _ _ _ P q) y, cast_coeff]
  have hy : y ∈ radialAxialDomain m (biplaneSnd q.1 (√(euclideanNormSq q.2)) ⁻¹' Ξ) := hp
  congr 2
  · exact radialAxialMul_congr (slice_snd_iterate hΞ hA _ _ h₃' hAh _ n).1
      (slice_snd_iterate hΞ hC _ _ h₃' hCh _ n).2 _ hy
  · exact radialAxialMul_congr (slice_snd_iterate hΞ hB _ _ h₃' hBh _ n).1
      (slice_snd_iterate hΞ hD _ _ h₃' hDh _ n).2 _ hy

end LemmaTwoStatements

/-! ## Biregular functions -/

/-- **Biregular functions** [PS11, Definition 1] on `Ω ⊆ ℝ^{m+1} × ℝ^{m+1}`, each variable split as
`(x₀, x⃗)`: `F` is smooth on `Ω`, `∂ₓF = 0` and `F∂_y = 0` there. -/
def IsSmoothCKBiregularOn
    (F : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m)
    (Ω : Set ((ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m))) : Prop :=
  ContDiffOn ℝ ∞ (fun p => 𝔈 m (F p)) Ω ∧
    ∀ p ∈ Ω, smoothCKDirac (fun x => F (x, p.2)) p.1 = 0 ∧
      smoothCKRightDirac (fun y => F (p.1, y)) p.2 = 0

namespace IsSmoothCKBiregularOn

variable {F G : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) → EuclideanCliffordAlgebra m}
  {Ω : Set ((ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m))}

/-- Biregularity on an open set passes to a function equal there. -/
theorem congr (hΩ : IsOpen Ω) (hF : IsSmoothCKBiregularOn F Ω) (h : EqOn F G Ω) :
    IsSmoothCKBiregularOn G Ω := by
  refine ⟨hF.1.congr fun p hp => by simp only [h hp], fun p hp => ⟨?_, ?_⟩⟩
  · have hev : (fun x => G (x, p.2)) =ᶠ[𝓝 p.1] fun x => F (x, p.2) :=
      ((continuous_id.prodMk continuous_const).tendsto p.1).eventually
        ((h.eventuallyEq_of_mem (hΩ.mem_nhds hp)).symm)
    rw [smoothCKDirac_congr_of_eventuallyEq hev]
    exact (hF.2 p hp).1
  · have hev : (fun y => G (p.1, y)) =ᶠ[𝓝 p.2] fun y => F (p.1, y) :=
      ((continuous_const.prodMk continuous_id).tendsto p.2).eventually
        ((h.eventuallyEq_of_mem (hΩ.mem_nhds hp)).symm)
    rw [smoothCKRightDirac_congr_of_eventuallyEq hev]
    exact (hF.2 p hp).2

/-- **Biregular in the library's sense** [BP84, Definition 1.1]: through the splitting
`ℝ^{m+1} ≅ ℝ × ℝᵐ` of both variables, a `C¹` function `F` on an open `Ω` with `∂ₓF = F∂_y = 0`
there is `IsCKBiregular`. -/
theorem _root_.CliffordAnalysis.isCKBiregular_comp_ckPointEquiv (hΩ : IsOpen Ω)
    (hF₁ : ContDiffOn ℝ 1 (fun p => 𝔈 m (F p)) Ω)
    (hF₂ : ∀ p ∈ Ω, smoothCKDirac (fun x => F (x, p.2)) p.1 = 0 ∧
      smoothCKRightDirac (fun y => F (p.1, y)) p.2 = 0) :
    IsCKBiregular {p : EuclideanPoint (m + 1) × EuclideanPoint (m + 1) |
        (ckPointEquiv m p.1, ckPointEquiv m p.2) ∈ Ω}
      (fun p => F (ckPointEquiv m p.1, ckPointEquiv m p.2)) := by
  have hσ : ContDiff ℝ ∞ fun p : EuclideanPoint (m + 1) × EuclideanPoint (m + 1) =>
      (ckPointEquiv m p.1, ckPointEquiv m p.2) :=
    ((ckPointEquiv m).contDiff.comp contDiff_fst).prodMk
      ((ckPointEquiv m).contDiff.comp contDiff_snd)
  have hG : ContDiffOn ℝ 1 (fun p : EuclideanPoint (m + 1) × EuclideanPoint (m + 1) =>
      𝔈 m (F (ckPointEquiv m p.1, ckPointEquiv m p.2)))
      {p | (ckPointEquiv m p.1, ckPointEquiv m p.2) ∈ Ω} :=
    hF₁.comp (hσ.of_le (by simp)).contDiffOn fun p hp => hp
  have hat : ∀ p ∈ Ω, ContDiffAt ℝ 1 (fun q => 𝔈 m (F q)) p := fun p hp =>
    hF₁.contDiffAt (hΩ.mem_nhds hp)
  refine ⟨fun y => ?_, fun x => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx => hx
  · exact hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => hx
  · have hd : DifferentiableAt ℝ (ckCoordinates fun x' => F (x', ckPointEquiv m p.2))
        (ckPointEquiv m p.1) :=
      ((hat _ hp).comp (ckPointEquiv m p.1)
        (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
    rw [ckPointDirac_comp_ckPointEquiv (F := fun x' => F (x', ckPointEquiv m p.2)) hd]
    exact (hF₂ _ hp).1
  · have h2 : ContDiffAt ℝ 1 (ckCoordinates fun y' => F (ckPointEquiv m p.1, y'))
        (ckPointEquiv m p.2) := (hat _ hp).comp (ckPointEquiv m p.2)
          (contDiff_const.prodMk contDiff_id).contDiffAt
    have hd : DifferentiableAt ℝ (ckCoordinates fun y' => rev (F (ckPointEquiv m p.1, y')))
        (ckPointEquiv m p.2) := by
      have e : (ckCoordinates fun y' => rev (F (ckPointEquiv m p.1, y'))) = fun y' =>
          cliffordCoordinateMap (CliffordAlgebra.reverse : EuclideanCliffordAlgebra m →ₗ[ℝ] _)
            (ckCoordinates (fun y' => F (ckPointEquiv m p.1, y')) y') := by
        funext y'; simp [ckCoordinates, cliffordCoordinateMap_apply]
      rw [e]
      exact (cliffordCoordinateMap _).differentiableAt.comp _ (h2.differentiableAt (by simp))
    have hs : DifferentiableAt ℝ (cliffordCoordinates fun x =>
        F (ckPointEquiv m p.1, ((ckPointEquiv m p.2).1, x))) (ckPointEquiv m p.2).2 :=
      (h2.comp ((ckPointEquiv m p.2).2) (contDiff_const.prodMk contDiff_id).contDiffAt
        ).differentiableAt (by simp)
    have h3 := ckPointDirac_comp_ckPointEquiv (F := fun y' => rev (F (ckPointEquiv m p.1, y'))) hd
    have h4 : smoothCKRightDirac (fun y => F (ckPointEquiv m p.1, y)) (ckPointEquiv m p.2) = 0 :=
      (hF₂ (ckPointEquiv m p.1, ckPointEquiv m p.2) hp).2
    rw [smoothCKRightDirac_eq_reverse_smoothCKDirac (F := fun y => F (ckPointEquiv m p.1, y))
      (p := ckPointEquiv m p.2) hs] at h4
    rw [ckPointRightDirac_eq_reverse]
    beta_reduce
    rw [h3]
    exact h4

/-- **Biregular in the library's sense** [BP84, Definition 1.1]: through the splitting
`ℝ^{m+1} ≅ ℝ × ℝᵐ` of both variables, a biregular `F` on an open `Ω` is `IsCKBiregular`. -/
theorem isCKBiregular (hΩ : IsOpen Ω) (hF : IsSmoothCKBiregularOn F Ω) :
    IsCKBiregular {p : EuclideanPoint (m + 1) × EuclideanPoint (m + 1) |
        (ckPointEquiv m p.1, ckPointEquiv m p.2) ∈ Ω}
      (fun p => F (ckPointEquiv m p.1, ckPointEquiv m p.2)) :=
  isCKBiregular_comp_ckPointEquiv hΩ (hF.1.of_le (by simp)) hF.2

end IsSmoothCKBiregularOn

/-- `F = A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν` is `C^n` on `Ω` when its coefficients are. -/
private theorem contDiffOn_biRadialMul {n : ℕ∞} {Ξ : Set (Fin 4 → ℝ)} (h₁ : ∀ t ∈ Ξ, 0 < t 1)
    (h₃ : ∀ t ∈ Ξ, 0 < t 3) {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : ContDiff ℝ ∞ fun q => 𝔈 m (P q)) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ n A Ξ)
    (hB : ContDiffOn ℝ n B Ξ) (hC : ContDiffOn ℝ n C Ξ) (hD : ContDiffOn ℝ n D Ξ) :
    ContDiffOn ℝ n (fun p => 𝔈 m (biRadialMul m A B C D P p)) (biRadialDomain m Ξ) := by
  have hx : ∀ p ∈ biRadialDomain m Ξ, euclideanNormSq p.1.2 ≠ 0 := fun p hp =>
    (Real.sqrt_pos.1 (h₁ _ hp)).ne'
  have hy : ∀ p ∈ biRadialDomain m Ξ, euclideanNormSq p.2.2 ≠ 0 := fun p hp =>
    (Real.sqrt_pos.1 (h₃ _ hp)).ne'
  have hrx : ContDiffOn ℝ n (fun p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) =>
      √(euclideanNormSq p.1.2)) (biRadialDomain m Ξ) :=
    (contDiff_euclideanNormSq.comp contDiff_fst.snd).contDiffOn.sqrt hx
  have hry : ContDiffOn ℝ n (fun p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) =>
      √(euclideanNormSq p.2.2)) (biRadialDomain m Ξ) :=
    (contDiff_euclideanNormSq.comp contDiff_snd.snd).contDiffOn.sqrt hy
  have hφ : ContDiffOn ℝ n (biRadialPoint (m := m)) (biRadialDomain m Ξ) := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_fst.fst.contDiffOn
    · exact hrx
    · exact contDiff_snd.fst.contDiffOn
    · exact hry
  have hc : ∀ {g : (Fin 4 → ℝ) → ℝ}, ContDiffOn ℝ n g Ξ →
      ContDiffOn ℝ n (fun p => g (biRadialPoint p)) (biRadialDomain m Ξ) :=
    fun hg => hg.comp hφ fun _ hp => hp
  have hP' : ContDiffOn ℝ n (fun p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) =>
      𝔈 m (P (p.1.2, p.2.2))) (biRadialDomain m Ξ) :=
    ((hP.comp (contDiff_fst.snd.prodMk contDiff_snd.snd)).of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffOn
  have hω : ContDiffOn ℝ n (fun p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) =>
      𝔈 m ((√(euclideanNormSq p.1.2))⁻¹ • ιₘ p.1.2)) (biRadialDomain m Ξ) := by
    simp only [map_smul]
    exact (hrx.inv fun p hp => (h₁ _ hp).ne').smul
      ((ckVectorCoordCLM m).contDiff.comp contDiff_fst.snd).contDiffOn
  have hν : ContDiffOn ℝ n (fun p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m) =>
      𝔈 m ((√(euclideanNormSq p.2.2))⁻¹ • ιₘ p.2.2)) (biRadialDomain m Ξ) := by
    simp only [map_smul]
    exact (hry.inv fun p hp => (h₃ _ hp).ne').smul
      ((ckVectorCoordCLM m).contDiff.comp contDiff_snd.snd).contDiffOn
  have m₁ := contDiffOn_euclideanCliffordCoordinateEquiv_mul hω hP'
  have m₂ := contDiffOn_euclideanCliffordCoordinateEquiv_mul hP' hν
  have m₃ := contDiffOn_euclideanCliffordCoordinateEquiv_mul m₁ hν
  simp only [biRadialMul, map_add, map_smul]
  exact ((((hc hA).smul hP').add ((hc hB).smul m₁)).add ((hc hC).smul m₂)).add ((hc hD).smul m₃)

/-! ## [PS11, Lemma 3] -/

/-- **[PS11, Lemma 3], smooth coefficients** (the form Theorem 2 uses; `isCKBiregular_biRadialMul`
for `C¹` ones): if `A`, `B`, `C`, `D` are smooth on `Ξ` and satisfy the Vekua-type
systems `∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B`, `∂ₓ₀B + ∂ᵣA = 0`, `∂ₓ₀C − ∂ᵣD = ((2k + m − 1)/r) D`,
`∂ₓ₀D + ∂ᵣC = 0`, `∂_{y₀}A − ∂_ρC = ((2l + m − 1)/ρ) C`, `∂_{y₀}C + ∂_ρA = 0`,
`∂_{y₀}B − ∂_ρD = ((2l + m − 1)/ρ) D`, `∂_{y₀}D + ∂_ρB = 0`, then
`F = A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν` is biregular on `Ω`. -/
theorem isSmoothCKBiregularOn_biRadialMul {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (h₁ : ∀ t ∈ Ξ, 0 < t 1) (h₃ : ∀ t ∈ Ξ, 0 < t 3) {k l : ℕ}
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ ∞ A Ξ)
    (hB : ContDiffOn ℝ ∞ B Ξ) (hC : ContDiffOn ℝ ∞ C Ξ) (hD : ContDiffOn ℝ ∞ D Ξ)
    (e₁ : ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + m - 1) / t 1 * B t)
    (e₂ : ∀ t ∈ Ξ, coordDeriv 0 B t + coordDeriv 1 A t = 0)
    (e₃ : ∀ t ∈ Ξ, coordDeriv 0 C t - coordDeriv 1 D t = (2 * k + m - 1) / t 1 * D t)
    (e₄ : ∀ t ∈ Ξ, coordDeriv 0 D t + coordDeriv 1 C t = 0)
    (e₅ : ∀ t ∈ Ξ, coordDeriv 2 A t - coordDeriv 3 C t = (2 * l + m - 1) / t 3 * C t)
    (e₆ : ∀ t ∈ Ξ, coordDeriv 2 C t + coordDeriv 3 A t = 0)
    (e₇ : ∀ t ∈ Ξ, coordDeriv 2 B t - coordDeriv 3 D t = (2 * l + m - 1) / t 3 * D t)
    (e₈ : ∀ t ∈ Ξ, coordDeriv 2 D t + coordDeriv 3 B t = 0) :
    IsSmoothCKBiregularOn (biRadialMul m A B C D P) (biRadialDomain m Ξ) := by
  have hsm := contDiffOn_biRadialMul h₁ h₃ hP.contDiff hA hB hC hD
  refine ⟨hsm, ?_⟩
  rintro ⟨x, y⟩ hp
  refine ⟨?_, ?_⟩
  · -- monogenic in `x`, slice by slice
    set e := biplaneFst y.1 (√(euclideanNormSq y.2))
    have hS : IsOpen (e ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneFst _ _).continuous
    have hSpos : ∀ t ∈ e ⁻¹' Ξ, 0 < t 1 := fun t ht => h₁ _ ht
    have hV := isOpen_radialAxialDomain (m := m) hS hSpos
    have hx : x ∈ radialAxialDomain m (e ⁻¹' Ξ) := hp
    obtain ⟨hQ₁, hE₁⟩ := hP.data_left y.2 1
    simp only [mul_one] at hQ₁ hE₁
    obtain ⟨hQ₂, hE₂⟩ := hP.data_left y.2 ((√(euclideanNormSq y.2))⁻¹ • ιₘ y.2)
    obtain ⟨v₁, v₂⟩ := vekua_comp_biplaneFst hΞ hA y.1 (√(euclideanNormSq y.2)) hB _ e₁ e₂
    obtain ⟨v₃, v₄⟩ := vekua_comp_biplaneFst hΞ hC y.1 (√(euclideanNormSq y.2)) hD _ e₃ e₄
    rw [← cast_coeff] at v₁ v₃
    have hm := (smoothCKMonogenicOnNhd_radialAxialMul hS hSpos (contDiffOn_comp_biplaneFst hA)
      (contDiffOn_comp_biplaneFst hB) v₁ v₂ hQ₁ hE₁).add hV
      (smoothCKMonogenicOnNhd_radialAxialMul hS hSpos (contDiffOn_comp_biplaneFst hC)
        (contDiffOn_comp_biplaneFst hD) v₃ v₄ hQ₂ hE₂)
    rw [biRadialMul_slice_left]
    exact (hm x hx).2
  · -- right monogenic in `y`, slice by slice, through the reversion
    set e := biplaneSnd x.1 (√(euclideanNormSq x.2))
    have hS : IsOpen (e ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneSnd _ _).continuous
    have hSpos : ∀ t ∈ e ⁻¹' Ξ, 0 < t 1 := fun t ht => h₃ _ ht
    have hV := isOpen_radialAxialDomain (m := m) hS hSpos
    have hy : y ∈ radialAxialDomain m (e ⁻¹' Ξ) := hp
    obtain ⟨hQ₁, hE₁⟩ := hP.data_right x.2 1
    simp only [mul_one] at hQ₁ hE₁
    obtain ⟨hQ₂, hE₂⟩ := hP.data_right x.2 ((√(euclideanNormSq x.2))⁻¹ • ιₘ x.2)
    obtain ⟨w₁, w₂⟩ := vekua_comp_biplaneSnd hΞ hA x.1 (√(euclideanNormSq x.2)) hC _ e₅ e₆
    obtain ⟨w₃, w₄⟩ := vekua_comp_biplaneSnd hΞ hB x.1 (√(euclideanNormSq x.2)) hD _ e₇ e₈
    rw [← cast_coeff] at w₁ w₃
    have hG := (smoothCKMonogenicOnNhd_radialAxialMul hS hSpos (contDiffOn_comp_biplaneSnd hA)
      (contDiffOn_comp_biplaneSnd hC) w₁ w₂ hQ₁ hE₁).add hV
      (smoothCKMonogenicOnNhd_radialAxialMul hS hSpos (contDiffOn_comp_biplaneSnd hB)
        (contDiffOn_comp_biplaneSnd hD) w₃ w₄ hQ₂ hE₂)
    have hF : ContDiffAt ℝ ∞ (ckCoordinates fun y' => biRadialMul m A B C D P (x, y')) y :=
      (hsm.contDiffAt ((isOpen_biRadialDomain hΞ).mem_nhds hp)).comp y
        (contDiff_const.prodMk contDiff_id).contDiffAt
    rw [biRadialMul_slice_right] at hF ⊢
    refine smoothCKRightDirac_eq_zero_of_reverse hF ?_
    simp only [CliffordAlgebra.reverse_reverse]
    exact hG y hy

/-! ## [PS11, Theorem 2] -/

/-- `κ (A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν)` has coefficients `κA, κB, κC, κD`. -/
private theorem biRadialMul_smul (κ : ℝ) (A B C D : (Fin 4 → ℝ) → ℝ)
    (P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m)
    (p : (ℝ × EuclideanPoint m) × (ℝ × EuclideanPoint m)) :
    biRadialMul m (κ • A) (κ • B) (κ • C) (κ • D) P p = κ • biRadialMul m A B C D P p := by
  simp only [biRadialMul, Pi.smul_apply, smul_add, smul_smul, smul_eq_mul]

private theorem cast_odd (k M : ℕ) :
    (2 * k + ((2 * M + 1 : ℕ) : ℝ) - 1 : ℝ) = 2 * ((k + M : ℕ) : ℝ) := by
  push_cast; ring

section TheoremTwo

variable {M k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) (h₁ : ∀ t ∈ Ξ, 0 < t 1)
  (h₃ : ∀ t ∈ Ξ, 0 < t 3) {u₁ v₁ u₂ v₂ : (Fin 4 → ℝ) → ℝ} (hu₁ : ContDiffOn ℝ ∞ u₁ Ξ)
  (hv₁ : ContDiffOn ℝ ∞ v₁ Ξ) (hu₂ : ContDiffOn ℝ ∞ u₂ Ξ) (hv₂ : ContDiffOn ℝ ∞ v₂ Ξ)
  (h : BiCauchyRiemannOn Ξ u₁ v₁ u₂ v₂)
  {P : EuclideanPoint (2 * M + 1) × EuclideanPoint (2 * M + 1) →
    EuclideanCliffordAlgebra (2 * M + 1)} (hP : IsHomogeneousBiregular k l P)

include hΞ h₁ h₃ hu₁ hv₁ hu₂ hv₂ h hP

/-- **The proof of [PS11, Theorem 2], the closed form**: for `m = 2M + 1`, on `Ω`,
`Δₓ^{k+M} Δ_y^{l+M} F = (2k + m − 1)!! (2l + m − 1)!! (A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν)`,
`A = D_r(k + M) D_ρ(l + M){u₁}`, `B = D^r(k + M) D_ρ(l + M){v₁}`,
`C = D_r(k + M) D^ρ(l + M){u₂}`, `D = D^r(k + M) D^ρ(l + M){v₂}`, `(2K)!! = d(K)`. -/
theorem biLaplacian_iterate_biRadialMul_eqOn :
    EqOn (biLaplacianX^[k + M] (biLaplacianY^[l + M] (biRadialMul (2 * M + 1) u₁ v₁ u₂ v₂ P)))
      (fun p => (lemmaTwoCoeff (2 * (k + M : ℕ)) (k + M) *
          lemmaTwoCoeff (2 * (l + M : ℕ)) (l + M)) •
        biRadialMul (2 * M + 1) ((invCoordDeriv 1)^[k + M] ((invCoordDeriv 3)^[l + M] u₁))
          ((derivInvCoord 1)^[k + M] ((invCoordDeriv 3)^[l + M] v₁))
          ((invCoordDeriv 1)^[k + M] ((derivInvCoord 3)^[l + M] u₂))
          ((derivInvCoord 1)^[k + M] ((derivInvCoord 3)^[l + M] v₂)) P p)
      (biRadialDomain (2 * M + 1) Ξ) := by
  have h₁' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (h₁ t ht).ne'
  have h₃' : ∀ t ∈ Ξ, t 3 ≠ 0 := fun t ht => (h₃ t ht).ne'
  have r1 := (realizesOn_invCoordDeriv hΞ h₁').iterate (k + M)
  have r1' := (realizesOn_derivInvCoord hΞ h₁').iterate (k + M)
  have r3 := ((realizesOn_invCoordDeriv hΞ h₃').iterate (l + M)).smul
    (lemmaTwoCoeff (2 * (l + M : ℕ)) (l + M))
  have r3' := ((realizesOn_derivInvCoord hΞ h₃').iterate (l + M)).smul
    (lemmaTwoCoeff (2 * (l + M : ℕ)) (l + M))
  have sm := fun {op : ((Fin 4 → ℝ) → ℝ) → ((Fin 4 → ℝ) → ℝ)}
      {T : Module.End ℝ (smoothOnZero Ξ)} (r : RealizesOn Ξ op T) {w : (Fin 4 → ℝ) → ℝ}
      (hw : ContDiffOn ℝ ∞ w Ξ) => contDiffOn_of_eqOn (r (eqOn_smoothOnZeroOf w hw))
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h.harmonic_snd hΞ hu₁ hv₁ hu₂ hv₂
  have hY := biLaplacianY_iterate_biRadialMul hΞ hP hu₁ hv₁ hu₂ hv₂ h₃ a₁ a₂ a₃ a₄ (l + M)
  rw [cast_odd] at hY
  obtain ⟨b₁, b₂, b₃, b₄⟩ := h.harmonic_fst hΞ h₃' hu₁ hv₁ hu₂ hv₂
    (lemmaTwoCoeff (2 * (l + M : ℕ)) (l + M)) (l + M)
  have hX := biLaplacianX_iterate_biRadialMul hΞ hP (sm r3 hu₁) (sm r3 hv₁) (sm r3' hu₂)
    (sm r3' hv₂) h₁ b₁ b₂ b₃ b₄ (k + M)
  rw [cast_odd] at hX
  refine ((biLaplacianX_iterate_congr (isOpen_biRadialDomain hΞ) hY (k + M)).trans hX).trans
    fun p hp => ?_
  have hφ : biRadialPoint p ∈ Ξ := hp
  have sY := fun {w : (Fin 4 → ℝ) → ℝ} (hw : ContDiffOn ℝ ∞ w Ξ) => sm
    ((realizesOn_invCoordDeriv hΞ h₃').iterate (l + M)) hw
  have sY' := fun {w : (Fin 4 → ℝ) → ℝ} (hw : ContDiffOn ℝ ∞ w Ξ) => sm
    ((realizesOn_derivInvCoord hΞ h₃').iterate (l + M)) hw
  simp only [biRadialMul, Pi.smul_apply, r1.eqOn_const_smul _ (sY hu₁) hφ,
    r1'.eqOn_const_smul _ (sY hv₁) hφ, r1.eqOn_const_smul _ (sY' hu₂) hφ,
    r1'.eqOn_const_smul _ (sY' hv₂) hφ, smul_eq_mul]
  module

/-- **[PS11, Theorem 2]**: for `m = 2M + 1` odd, `u₁, v₁, u₂, v₂` smooth on `Ξ ⊆ ℝ²₊ × ℝ²₊` with
`u₁ + iv₁`, `u₂ + iv₂` holomorphic in `z₁` and `u₁ + iu₂`, `v₁ + iv₂` holomorphic in `z₂`,
`Δₓ^{k+M} Δ_y^{l+M} (u₁ Pₖ,ₗ + v₁ ω Pₖ,ₗ + u₂ Pₖ,ₗ ν + v₂ ω Pₖ,ₗ ν)` is biregular on
`Ω = {(x, y) : (x₀, r, y₀, ρ) ∈ Ξ}`. -/
theorem isSmoothCKBiregularOn_biLaplacian_iterate_biRadialMul :
    IsSmoothCKBiregularOn
      (biLaplacianX^[k + M] (biLaplacianY^[l + M] (biRadialMul (2 * M + 1) u₁ v₁ u₂ v₂ P)))
      (biRadialDomain (2 * M + 1) Ξ) := by
  have h₁' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (h₁ t ht).ne'
  have h₃' : ∀ t ∈ Ξ, t 3 ≠ 0 := fun t ht => (h₃ t ht).ne'
  set κ := lemmaTwoCoeff (2 * (k + M : ℕ)) (k + M) * lemmaTwoCoeff (2 * (l + M : ℕ)) (l + M)
  have r1 := (realizesOn_invCoordDeriv hΞ h₁').iterate (k + M)
  have r1' := (realizesOn_derivInvCoord hΞ h₁').iterate (k + M)
  have r3 := (realizesOn_invCoordDeriv hΞ h₃').iterate (l + M)
  have r3' := (realizesOn_derivInvCoord hΞ h₃').iterate (l + M)
  have sm := fun {op : ((Fin 4 → ℝ) → ℝ) → ((Fin 4 → ℝ) → ℝ)}
      {T : Module.End ℝ (smoothOnZero Ξ)} (r : RealizesOn Ξ op T) {w : (Fin 4 → ℝ) → ℝ}
      (hw : ContDiffOn ℝ ∞ w Ξ) => contDiffOn_of_eqOn (r (eqOn_smoothOnZeroOf w hw))
  have hA : ContDiffOn ℝ ∞ (κ • (invCoordDeriv 1)^[k + M] ((invCoordDeriv 3)^[l + M] u₁)) Ξ :=
    (sm (r1.comp r3) hu₁).const_smul κ
  have hB : ContDiffOn ℝ ∞ (κ • (derivInvCoord 1)^[k + M] ((invCoordDeriv 3)^[l + M] v₁)) Ξ :=
    (sm (r1'.comp r3) hv₁).const_smul κ
  have hC : ContDiffOn ℝ ∞ (κ • (invCoordDeriv 1)^[k + M] ((derivInvCoord 3)^[l + M] u₂)) Ξ :=
    (sm (r1.comp r3') hu₂).const_smul κ
  have hD : ContDiffOn ℝ ∞ (κ • (derivInvCoord 1)^[k + M] ((derivInvCoord 3)^[l + M] v₂)) Ξ :=
    (sm (r1'.comp r3') hv₂).const_smul κ
  obtain ⟨X₁, X₂, X₃, X₄, Y₁, Y₂, Y₃, Y₄⟩ :=
    BiCauchyRiemannOn.vekua hΞ h₁' h₃' hu₁ hv₁ hu₂ hv₂ h (k + M) (l + M)
  have d := fun (j : Fin 4) {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ξ) {t} (ht : t ∈ Ξ) =>
    show coordDeriv j (κ • f) t = κ * coordDeriv j f t by
      simp only [coordDeriv, fderiv_const_smul (differentiableAt_of_mem hΞ hf ht),
        smul_apply, smul_eq_mul]
  have sA := sm (r1.comp r3) hu₁
  have sB := sm (r1'.comp r3) hv₁
  have sC := sm (r1.comp r3') hu₂
  have sD := sm (r1'.comp r3') hv₂
  refine (isSmoothCKBiregularOn_biRadialMul hΞ h₁ h₃ hP hA hB hC hD (fun t ht => ?_)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => ?_) (fun t ht => ?_)).congr (isOpen_biRadialDomain hΞ) fun p hp => ?_
  · rw [d 0 sA ht, d 1 sB ht, Pi.smul_apply, smul_eq_mul, cast_odd, ← mul_sub, X₁ t ht]; ring
  · rw [d 0 sB ht, d 1 sA ht, ← mul_add, X₂ t ht, mul_zero]
  · rw [d 0 sC ht, d 1 sD ht, Pi.smul_apply, smul_eq_mul, cast_odd, ← mul_sub, X₃ t ht]; ring
  · rw [d 0 sD ht, d 1 sC ht, ← mul_add, X₄ t ht, mul_zero]
  · rw [d 2 sA ht, d 3 sC ht, Pi.smul_apply, smul_eq_mul, cast_odd, ← mul_sub, Y₁ t ht]; ring
  · rw [d 2 sC ht, d 3 sA ht, ← mul_add, Y₂ t ht, mul_zero]
  · rw [d 2 sB ht, d 3 sD ht, Pi.smul_apply, smul_eq_mul, cast_odd, ← mul_sub, Y₃ t ht]; ring
  · rw [d 2 sD ht, d 3 sB ht, ← mul_add, Y₄ t ht, mul_zero]
  · rw [biRadialMul_smul]
    exact (biLaplacian_iterate_biRadialMul_eqOn hΞ h₁ h₃ hu₁ hv₁ hu₂ hv₂ h hP hp).symm

end TheoremTwo

/-- **[PS11, Theorem 2], in the library's sense of biregularity**: for odd `m` and `C¹` data
(smooth by `BiCauchyRiemannOn.contDiffOn`),
`Δₓ^{k+(m−1)/2} Δ_y^{l+(m−1)/2} (u₁ Pₖ,ₗ + v₁ ω Pₖ,ₗ + u₂ Pₖ,ₗ ν + v₂ ω Pₖ,ₗ ν)` is biregular
([BP84, Definition 1.1], `IsCKBiregular`) on `Ω`, both variables read in `ℝ^{m+1}`. -/
theorem isCKBiregular_biLaplacian_iterate_biRadialMul {m : ℕ} (hm : Odd m) {k l : ℕ}
    {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) (h₁ : ∀ t ∈ Ξ, 0 < t 1) (h₃ : ∀ t ∈ Ξ, 0 < t 3)
    {u₁ v₁ u₂ v₂ : (Fin 4 → ℝ) → ℝ} (hu₁ : ContDiffOn ℝ 1 u₁ Ξ) (hv₁ : ContDiffOn ℝ 1 v₁ Ξ)
    (hu₂ : ContDiffOn ℝ 1 u₂ Ξ) (hv₂ : ContDiffOn ℝ 1 v₂ Ξ)
    (h : BiCauchyRiemannOn Ξ u₁ v₁ u₂ v₂)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) :
    IsCKBiregular {p : EuclideanPoint (m + 1) × EuclideanPoint (m + 1) |
        (ckPointEquiv m p.1, ckPointEquiv m p.2) ∈ biRadialDomain m Ξ}
      (fun p => (biLaplacianX^[k + (m - 1) / 2] (biLaplacianY^[l + (m - 1) / 2]
        (biRadialMul m u₁ v₁ u₂ v₂ P))) (ckPointEquiv m p.1, ckPointEquiv m p.2)) := by
  obtain ⟨M, rfl⟩ := hm
  rw [show (2 * M + 1 - 1) / 2 = M by omega]
  obtain ⟨su₁, sv₁, su₂, sv₂⟩ := h.contDiffOn hΞ hu₁ hv₁ hu₂ hv₂
  exact (isSmoothCKBiregularOn_biLaplacian_iterate_biRadialMul hΞ h₁ h₃ su₁ sv₁ su₂ sv₂ h
    hP).isCKBiregular (isOpen_biRadialDomain hΞ)


/-! ### The proof of [PS11, Lemma 3]: `∂ₓF` and `F∂_y` -/

section LemmaThreeProof

variable {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) {k l : ℕ}
  {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
  (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
  (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)

include hΞ hP hA hB hC hD

/-- **The proof of [PS11, Lemma 3], `∂ₓF`**: on `Ω`,
`∂ₓF = (∂ₓ₀A − ∂ᵣB − ((2k + m − 1)/r) B) Pₖ,ₗ + (∂ₓ₀B + ∂ᵣA) ω Pₖ,ₗ
  + (∂ₓ₀C − ∂ᵣD − ((2k + m − 1)/r) D) Pₖ,ₗ ν + (∂ₓ₀D + ∂ᵣC) ω Pₖ,ₗ ν`. -/
theorem smoothCKDirac_biRadialMul (h₁ : ∀ t ∈ Ξ, 0 < t 1) {x y : ℝ × EuclideanPoint m}
    (hp : (x, y) ∈ biRadialDomain m Ξ) :
    smoothCKDirac (fun x => biRadialMul m A B C D P (x, y)) x = biRadialMul m
      (fun t => coordDeriv 0 A t - coordDeriv 1 B t - (2 * k + m - 1) / t 1 * B t)
      (fun t => coordDeriv 0 B t + coordDeriv 1 A t)
      (fun t => coordDeriv 0 C t - coordDeriv 1 D t - (2 * k + m - 1) / t 1 * D t)
      (fun t => coordDeriv 0 D t + coordDeriv 1 C t) P (x, y) := by
  set e := biplaneFst y.1 (√(euclideanNormSq y.2))
  have hS : IsOpen (e ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneFst _ _).continuous
  have hSpos : ∀ t ∈ e ⁻¹' Ξ, 0 < t 1 := fun t ht => h₁ _ ht
  have hV := isOpen_radialAxialDomain (m := m) hS hSpos
  have hx : x ∈ radialAxialDomain m (e ⁻¹' Ξ) := hp
  obtain ⟨hQ₁, hE₁⟩ := hP.data_left y.2 1
  simp only [mul_one] at hQ₁ hE₁
  obtain ⟨hQ₂, hE₂⟩ := hP.data_left y.2 ((√(euclideanNormSq y.2))⁻¹ • ιₘ y.2)
  have sA := contDiffOn_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hA
  have sB := contDiffOn_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hB
  have sC := contDiffOn_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hC
  have sD := contDiffOn_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hD
  have d₁ := (contDiffOn_ckCoordinates_radialAxialMul hSpos sA sB
    hQ₁.1 |>.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero
  have d₂ := (contDiffOn_ckCoordinates_radialAxialMul hSpos sC sD
    hQ₂.1 |>.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero
  rw [biRadialMul_slice_left, congrFun (biRadialMul_slice_left _ _ _ _ P y) x,
    smoothCKDirac_add_apply d₁ d₂, smoothCKDirac_radialAxialMul hS hSpos sA sB hQ₁ hE₁ hx,
    smoothCKDirac_radialAxialMul hS hSpos sC sD hQ₂ hE₂ hx, cast_coeff]
  have c := fun {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f Ξ) (i : Fin 2) {t}
      (ht : t ∈ e ⁻¹' Ξ) =>
    coordDeriv_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hΞ hf i ht
  congr 1 <;> refine radialAxialMul_congr (fun t ht => ?_) (fun t ht => ?_) _ hx <;>
    simp only [c hA 0 ht, c hA 1 ht, c hB 0 ht, c hB 1 ht, c hC 0 ht, c hC 1 ht, c hD 0 ht,
      c hD 1 ht] <;> rfl

/-- `∂ₓ₀F = (∂ₓ₀A) Pₖ,ₗ + (∂ₓ₀B) ω Pₖ,ₗ + (∂ₓ₀C) Pₖ,ₗ ν + (∂ₓ₀D) ω Pₖ,ₗ ν` on `Ω`. -/
private theorem smoothCKTimeDerivative_biRadialMul (h₁ : ∀ t ∈ Ξ, 0 < t 1)
    {x y : ℝ × EuclideanPoint m}
    (hp : (x, y) ∈ biRadialDomain m Ξ) :
    smoothCKTimeDerivative (fun x => biRadialMul m A B C D P (x, y)) x = biRadialMul m
      (coordDeriv 0 A) (coordDeriv 0 B) (coordDeriv 0 C) (coordDeriv 0 D) P (x, y) := by
  set e := biplaneFst y.1 (√(euclideanNormSq y.2))
  have hS : IsOpen (e ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneFst _ _).continuous
  have hSpos : ∀ t ∈ e ⁻¹' Ξ, 0 < t 1 := fun t ht => h₁ _ ht
  have hV := isOpen_radialAxialDomain (m := m) hS hSpos
  have hx : x ∈ radialAxialDomain m (e ⁻¹' Ξ) := hp
  obtain ⟨hQ₁, hE₁⟩ := hP.data_left y.2 1
  simp only [mul_one] at hQ₁ hE₁
  obtain ⟨hQ₂, hE₂⟩ := hP.data_left y.2 ((√(euclideanNormSq y.2))⁻¹ • ιₘ y.2)
  have sA := contDiffOn_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hA
  have sB := contDiffOn_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hB
  have sC := contDiffOn_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hC
  have sD := contDiffOn_comp_biplaneFst (a := y.1) (b := √(euclideanNormSq y.2)) hD
  have d₁ := (contDiffOn_ckCoordinates_radialAxialMul hSpos sA sB
    hQ₁.1 |>.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero
  have d₂ := (contDiffOn_ckCoordinates_radialAxialMul hSpos sC sD
    hQ₂.1 |>.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero
  rw [biRadialMul_slice_left, congrFun (biRadialMul_slice_left _ _ _ _ P y) x,
    smoothCKTimeDerivative_add_apply d₁ d₂,
    smoothCKTimeDerivative_radialAxialMul hS hSpos sA sB _ hx,
    smoothCKTimeDerivative_radialAxialMul hS hSpos sC sD _ hx]
  congr 1 <;> exact radialAxialMul_congr (coordDeriv_comp_biplaneFst hΞ ‹_› 0)
    (coordDeriv_comp_biplaneFst hΞ ‹_› 0) _ hx

/-- **The proof of [PS11, Lemma 3], `∂ₓ⃗F`**: on `Ω`,
`∂ₓ⃗F = ∂ᵣA ω Pₖ,ₗ − (∂ᵣB + ((2k + m − 1)/r) B) Pₖ,ₗ + ∂ᵣC ω Pₖ,ₗ ν
  − (∂ᵣD + ((2k + m − 1)/r) D) Pₖ,ₗ ν`. -/
theorem smoothCKSpatialDirac_biRadialMul (h₁ : ∀ t ∈ Ξ, 0 < t 1) {x y : ℝ × EuclideanPoint m}
    (hp : (x, y) ∈ biRadialDomain m Ξ) :
    smoothCKSpatialDirac (fun x => biRadialMul m A B C D P (x, y)) x = biRadialMul m
      (fun t => -(coordDeriv 1 B t + (2 * k + m - 1) / t 1 * B t)) (coordDeriv 1 A)
      (fun t => -(coordDeriv 1 D t + (2 * k + m - 1) / t 1 * D t)) (coordDeriv 1 C) P (x, y) := by
  have h := smoothCKDirac_biRadialMul hΞ hP hA hB hC hD h₁ hp
  rw [smoothCKDirac, smoothCKTimeDerivative_biRadialMul hΞ hP hA hB hC hD h₁ hp] at h
  rw [eq_sub_of_add_eq' h]
  simp only [biRadialMul]
  module

/-- **The proof of [PS11, Lemma 3], `F∂_y`**: on `Ω`,
`F∂_y = (∂_{y₀}A − ∂_ρC − ((2l + m − 1)/ρ) C) Pₖ,ₗ + (∂_{y₀}B − ∂_ρD − ((2l + m − 1)/ρ) D) ω Pₖ,ₗ
  + (∂_{y₀}C + ∂_ρA) Pₖ,ₗ ν + (∂_{y₀}D + ∂_ρB) ω Pₖ,ₗ ν`. -/
theorem smoothCKRightDirac_biRadialMul (h₃ : ∀ t ∈ Ξ, 0 < t 3) {x y : ℝ × EuclideanPoint m}
    (hp : (x, y) ∈ biRadialDomain m Ξ) :
    smoothCKRightDirac (fun y => biRadialMul m A B C D P (x, y)) y = biRadialMul m
      (fun t => coordDeriv 2 A t - coordDeriv 3 C t - (2 * l + m - 1) / t 3 * C t)
      (fun t => coordDeriv 2 B t - coordDeriv 3 D t - (2 * l + m - 1) / t 3 * D t)
      (fun t => coordDeriv 2 C t + coordDeriv 3 A t)
      (fun t => coordDeriv 2 D t + coordDeriv 3 B t) P (x, y) := by
  set e := biplaneSnd x.1 (√(euclideanNormSq x.2))
  have hS : IsOpen (e ⁻¹' Ξ) := hΞ.preimage (contDiff_biplaneSnd _ _).continuous
  have hSpos : ∀ t ∈ e ⁻¹' Ξ, 0 < t 1 := fun t ht => h₃ _ ht
  have hV := isOpen_radialAxialDomain (m := m) hS hSpos
  have hy : y ∈ radialAxialDomain m (e ⁻¹' Ξ) := hp
  obtain ⟨hQ₁, hE₁⟩ := hP.data_right x.2 1
  simp only [mul_one] at hQ₁ hE₁
  obtain ⟨hQ₂, hE₂⟩ := hP.data_right x.2 ((√(euclideanNormSq x.2))⁻¹ • ιₘ x.2)
  have sA := contDiffOn_comp_biplaneSnd (a := x.1) (b := √(euclideanNormSq x.2)) hA
  have sB := contDiffOn_comp_biplaneSnd (a := x.1) (b := √(euclideanNormSq x.2)) hB
  have sC := contDiffOn_comp_biplaneSnd (a := x.1) (b := √(euclideanNormSq x.2)) hC
  have sD := contDiffOn_comp_biplaneSnd (a := x.1) (b := √(euclideanNormSq x.2)) hD
  have d₁ := (contDiffOn_ckCoordinates_radialAxialMul hSpos sA sC
    hQ₁.1 |>.contDiffAt (hV.mem_nhds hy)).differentiableAt one_ne_zero
  have d₂ := (contDiffOn_ckCoordinates_radialAxialMul hSpos sB sD
    hQ₂.1 |>.contDiffAt (hV.mem_nhds hy)).differentiableAt one_ne_zero
  have key : ∀ (H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m),
      DifferentiableAt ℝ (ckCoordinates H) y →
        smoothCKRightDirac (fun y => rev (H y)) y = rev (smoothCKDirac H y) := fun H hH => by
    have hs : DifferentiableAt ℝ (cliffordCoordinates fun z => rev (H (y.1, z))) y.2 := by
      have e : (cliffordCoordinates fun z => rev (H (y.1, z))) = fun z =>
          cliffordCoordinateMap (CliffordAlgebra.reverse : EuclideanCliffordAlgebra m →ₗ[ℝ] _)
            (ckCoordinates H (y.1, z)) := by
        funext z; simp [ckCoordinates, cliffordCoordinates, cliffordCoordinateMap_apply]
      rw [e]
      exact (cliffordCoordinateMap _).differentiableAt.comp _
        (DifferentiableAt.comp (g := ckCoordinates H) y.2 hH
          ((differentiableAt_const _).prodMk differentiableAt_id))
    rw [smoothCKRightDirac_eq_reverse_smoothCKDirac (F := fun y => rev (H y)) (p := y) hs]
    simp only [CliffordAlgebra.reverse_reverse]
  have hadd : DifferentiableAt ℝ (ckCoordinates fun y =>
      radialAxialMul m (fun t => A (e t)) (fun t => C (e t)) (fun y' => rev (P (x.2, y'))) y +
      radialAxialMul m (fun t => B (e t)) (fun t => D (e t))
        (fun y' => rev (P (x.2, y')) * ((√(euclideanNormSq x.2))⁻¹ • ιₘ x.2)) y) y := by
    have e' : (ckCoordinates fun y =>
        radialAxialMul m (fun t => A (e t)) (fun t => C (e t)) (fun y' => rev (P (x.2, y'))) y +
        radialAxialMul m (fun t => B (e t)) (fun t => D (e t))
          (fun y' => rev (P (x.2, y')) * ((√(euclideanNormSq x.2))⁻¹ • ιₘ x.2)) y) =
        ckCoordinates (radialAxialMul m (fun t => A (e t)) (fun t => C (e t))
          (fun y' => rev (P (x.2, y')))) +
        ckCoordinates (radialAxialMul m (fun t => B (e t)) (fun t => D (e t))
          (fun y' => rev (P (x.2, y')) * ((√(euclideanNormSq x.2))⁻¹ • ιₘ x.2))) := by
      funext q; simp [ckCoordinates]
    rw [e']
    exact d₁.add d₂
  rw [biRadialMul_slice_right, key _ hadd, congrFun (biRadialMul_slice_right _ _ _ _ P x) y]
  rw [smoothCKDirac_add_apply d₁ d₂, smoothCKDirac_radialAxialMul hS hSpos sA sC hQ₁ hE₁ hy,
    smoothCKDirac_radialAxialMul hS hSpos sB sD hQ₂ hE₂ hy, cast_coeff]
  have c := fun {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f Ξ) (i : Fin 2) {t}
      (ht : t ∈ e ⁻¹' Ξ) =>
    coordDeriv_comp_biplaneSnd (a := x.1) (b := √(euclideanNormSq x.2)) hΞ hf i ht
  congr 2 <;> refine radialAxialMul_congr (fun t ht => ?_) (fun t ht => ?_) _ hy <;>
    simp only [c hA 0 ht, c hA 1 ht, c hB 0 ht, c hB 1 ht, c hC 0 ht, c hC 1 ht, c hD 0 ht,
      c hD 1 ht] <;> rfl

end LemmaThreeProof


/-- **[PS11, Lemma 3] with `C¹` coefficients**, as the paper states it: if `A`, `B`, `C`, `D` are
`C¹` on `Ξ` and satisfy the eight Vekua-type equations, then
`F = A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν` is biregular ([BP84]'s `IsCKBiregular`) on `Ω`:
by the displays of the proof, `∂ₓF` and `F∂_y` have the residues of the systems as coefficients. -/
theorem isCKBiregular_biRadialMul {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (h₁ : ∀ t ∈ Ξ, 0 < t 1) (h₃ : ∀ t ∈ Ξ, 0 < t 3) {k l : ℕ}
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    (e₁ : ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + m - 1) / t 1 * B t)
    (e₂ : ∀ t ∈ Ξ, coordDeriv 0 B t + coordDeriv 1 A t = 0)
    (e₃ : ∀ t ∈ Ξ, coordDeriv 0 C t - coordDeriv 1 D t = (2 * k + m - 1) / t 1 * D t)
    (e₄ : ∀ t ∈ Ξ, coordDeriv 0 D t + coordDeriv 1 C t = 0)
    (e₅ : ∀ t ∈ Ξ, coordDeriv 2 A t - coordDeriv 3 C t = (2 * l + m - 1) / t 3 * C t)
    (e₆ : ∀ t ∈ Ξ, coordDeriv 2 C t + coordDeriv 3 A t = 0)
    (e₇ : ∀ t ∈ Ξ, coordDeriv 2 B t - coordDeriv 3 D t = (2 * l + m - 1) / t 3 * D t)
    (e₈ : ∀ t ∈ Ξ, coordDeriv 2 D t + coordDeriv 3 B t = 0) :
    IsCKBiregular {p : EuclideanPoint (m + 1) × EuclideanPoint (m + 1) |
        (ckPointEquiv m p.1, ckPointEquiv m p.2) ∈ biRadialDomain m Ξ}
      (fun p => biRadialMul m A B C D P (ckPointEquiv m p.1, ckPointEquiv m p.2)) := by
  refine isCKBiregular_comp_ckPointEquiv (isOpen_biRadialDomain hΞ)
    (contDiffOn_biRadialMul h₁ h₃ hP.contDiff hA hB hC hD) ?_
  rintro ⟨x, y⟩ hp
  have ht : biRadialPoint (x, y) ∈ Ξ := hp
  refine ⟨?_, ?_⟩
  · rw [smoothCKDirac_biRadialMul hΞ hP hA hB hC hD h₁ hp]
    simp only [biRadialMul, sub_eq_zero.2 (e₁ _ ht), e₂ _ ht, sub_eq_zero.2 (e₃ _ ht), e₄ _ ht,
      zero_smul, add_zero]
  · rw [smoothCKRightDirac_biRadialMul hΞ hP hA hB hC hD h₃ hp]
    simp only [biRadialMul, sub_eq_zero.2 (e₅ _ ht), e₆ _ ht, sub_eq_zero.2 (e₇ _ ht), e₈ _ ht,
      zero_smul, add_zero]

end CliffordAnalysis
