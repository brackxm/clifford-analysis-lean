/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereYDirac
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialSignLaurent

/-!
# `∂_x f_k` stays of degree `k` on the spheres `{(ρω, y)}`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` with `C^∞` coordinates on an open `Ω` whose
spheres `{(|x|ω, y)}` stay in it: on every sphere `{(ρω, y)}` of `Ω`, `ρ > 0`, the function
`ω ↦ (∂_x f_k)(ρω, y)`, `∂_x = ∑_{l ≤ a} e_l ∂_{x_l}` the block Dirac operator, is the
restriction to `S^{a−1}` of a polynomial of `T_k` — the first of the two facts behind the
commutation of `D(k)` with `∂_x` ([DSS92, II.5.2, p. 269], referring to II.1.12.2, Corollary 2).
Off the axis `f_k(w) = ∑ᵢ ∑_m aᵢₘ(|x|, y) H_{i,m}(w)` with `aᵢₘ = cᵢ(|x|, y) |x|^{−m}` and `H_{i,m}`
polynomials of `T_k` free of `y`, homogeneous in `x`; then
`∂_x (a(|x|, y) H) = (∂_ρ a / |x|) x H + a ∂_x H`, and `x H`, `∂_x H` are again of `T_k`
(`polyaxialProjection_blockPosition`, `polyaxialProjection_blockDirac`), whose restrictions to any
sphere `{(ρω, y)}` are restrictions to `S^{a−1} × {0}` (`exists_xSphereRestrictCoord_eq_one_zero`).

* `xSphereCoefficient`, `cliffordCoordinates_offAxis_eq_sum_homogeneous` — the homogeneous form of
  `f_k` off the axis.
* `axialXPart_add_smul_basis`, `axialYPart_add_smul_basis`, `hasDerivAt_norm_axialXPart`
  (`∂_{x_l} |x| = x_l/|x|`), `hasDerivAt_realize_basis` — derivatives along `x_l`.
* `xSphereCoefficientPow`, `differentiableAt_xSphereCoefficientPow`, `hasDerivAt_offAxis_basis` —
  **`∂_{x_l} f_k`** through the homogeneous form.
* `blockProjection_blockDirac_firstBlock`, `blockProjection_blockPosition_firstBlock`,
  `coords_realize_blockDirac_firstBlock`, `coords_realize_blockPosition_firstBlock`,
  `axialXPart_xSpherePoint`, `axialYPart_xSpherePoint`, `norm_axialXPart_xSpherePoint` — helpers.
* `smoothBlockDirac_offAxis_mem_xSphereDegreeC` — **`∂_x f_k` is of degree `k` on every sphere**.

## Deviations from the source

The statement is the first half of the commutation of `D(k)` with `∂_x`. The second half, that
`∂_x (f − f_k)` is orthogonal on every sphere to the restrictions of `T_k`, is not proved; with
it, `D(k) ∂_x f = ∂_x f_k`, and for `f` monogenic, `D f_k = ∂_x f_k + (∂_y f)_k
= ∂_x f_k − (∂_x f)_k = 0` (`GeneralizedTaylor/SphereYDirac.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- The coefficient `cᵢ(ρ, y) = ∑ₛ ∫ φᵢ(η)ₛ f(ρη, y)ₛ dσ(η)`. -/
def xSphereCoefficient (φ : C(unitSphere a, EuclideanCliffordCoordinates (a + b)))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (p : ℝ × EuclideanPoint b) :
    ℝ :=
  ∑ s, ∫ ω, φ ω s * 𝔈 (f (xSpherePoint p.1 p.2 ω)) s ∂sphereMeasure a

/-- **`f_k` near the sphere, through homogeneous polynomials**: with `φᵢ` the restriction of
`Π(k) Gᵢ` and `Π(k) Gᵢ(x, 0) = ∑_m H_{i,m}(x, y')` (`H_{i,m}` free of `y`, of degree `m` in `x`),
`f_k(w) = ∑ᵢ ∑_m cᵢ(|x|, y) |x|^{−m} H_{i,m}(w)` off the axis. -/
theorem cliffordCoordinates_offAxis_eq_sum_homogeneous (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    {G : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k)) → CliffordPolynomial (a + b)}
    (hG : ∀ i, xSphereDegreeBasisRep ha hb k i =
      xSphereRestrictCoord 1 0 (blockProjection (twoBlocks a b) 0 k (G i)))
    {D : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k)) → ℕ}
    {H : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k)) → ℕ → CliffordPolynomial (a + b)}
    (hHx : ∀ i m, blockEuler (firstBlock a b) (H i m) = (m : ℝ) • H i m)
    (hHy : ∀ i m, blockEuler (secondBlock a b) (H i m) = ((0 : ℕ) : ℝ) • H i m)
    (hHs : ∀ i (x : EuclideanPoint a) (y' : EuclideanPoint b),
      cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (G i))
          (Fin.append x 0) =
        ∑ m ∈ Finset.range (D i + 1), cliffordPolynomialRealize (a + b) (H i m) (Fin.append x y'))
    {w : EuclideanPoint (a + b)} (hx : ‖axialXPart w‖ ≠ 0)
    (hc : Continuous fun ω : unitSphere a =>
      𝔈 (f (xSpherePoint ‖axialXPart w‖ (axialYPart w) ω))) :
    cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k) w =
      ∑ i, ∑ m ∈ Finset.range (D i + 1),
        (xSphereCoefficient (xSphereDegreeBasisRep ha hb k i) f (‖axialXPart w‖, axialYPart w) *
          (‖axialXPart w‖ ^ m)⁻¹) • 𝔈 (cliffordPolynomialRealize (a + b) (H i m) w) := by
  rw [cliffordCoordinates_offAxisGeneralizedTaylorFunction ha hb f k hx hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  set ω₀ : unitSphere a := ⟨‖axialXPart w‖⁻¹ • axialXPart w,
    mem_sphere_zero_iff_norm.2 (norm_inv_smul_axialXPart hx)⟩ with hω₀
  have hw : Fin.append (‖axialXPart w‖ • euclideanSpaceEquiv a ω₀) (axialYPart w) = w :=
    xSpherePoint_axialXPart hx
  have hHw : ∀ m, cliffordPolynomialRealize (a + b) (H i m) w =
      (‖axialXPart w‖ ^ m) • cliffordPolynomialRealize (a + b) (H i m)
        (Fin.append (euclideanSpaceEquiv a ω₀) 0) := fun m => by
    conv_lhs => rw [← hw]
    exact cliffordPolynomialRealize_append_smul (hHx i m) (hHy i m) _ _ _
  have hφ : xSphereDegreeBasisRep ha hb k i ω₀ =
      ∑ m ∈ Finset.range (D i + 1), 𝔈 (cliffordPolynomialRealize (a + b) (H i m)
        (Fin.append (euclideanSpaceEquiv a ω₀) 0)) := by
    rw [hG i]
    simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
      xSpherePoint, one_smul, hHs i _ 0, map_sum]
  rw [hφ, Finset.smul_sum, xSphereCoefficient]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  rw [hHw m, LinearEquiv.map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hx),
    mul_one]

/-! ## Derivatives in the directions `x_l` -/

theorem axialXPart_add_smul_basis (w : EuclideanPoint (a + b)) (l : Fin a) (t : ℝ) :
    axialXPart (w + t • standardBasisVector (Fin.castAdd b l)) =
      axialXPart w + t • EuclideanSpace.single l (1 : ℝ) := by
  ext i
  by_cases h : i = l
  · subst h; simp [axialXPart, standardBasisVector]
  · simp [axialXPart, standardBasisVector, Pi.single_apply, h, Fin.castAdd_inj]

theorem axialYPart_add_smul_basis (w : EuclideanPoint (a + b)) (l : Fin a) (t : ℝ) :
    axialYPart (w + t • standardBasisVector (Fin.castAdd b l)) = axialYPart w := by
  funext j
  simp [axialYPart, standardBasisVector, (castAdd_ne_natAdd l j).symm]

/-- `∂_{x_l} |x| = x_l/|x|`. -/
theorem hasDerivAt_norm_axialXPart (w : EuclideanPoint (a + b)) (l : Fin a)
    (hx : ‖axialXPart w‖ ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖axialXPart (w + t • standardBasisVector (Fin.castAdd b l))‖)
      (w (Fin.castAdd b l) / ‖axialXPart w‖) 0 := by
  have hline : HasDerivAt (fun t : ℝ => axialXPart w + t • EuclideanSpace.single l (1 : ℝ))
      (EuclideanSpace.single l (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single l (1 : ℝ))).const_add
      (axialXPart w)
  have hsq := hline.norm_sq
  have hpos : ‖axialXPart w + (0 : ℝ) • EuclideanSpace.single l (1 : ℝ)‖ ^ 2 ≠ 0 := by
    simpa using hx
  have h := hsq.sqrt hpos
  simp only [axialXPart_add_smul_basis]
  convert h using 1
  · funext t
    rw [Real.sqrt_sq (norm_nonneg _)]
  · simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), EuclideanSpace.inner_single_right,
      one_mul]
    have : (axialXPart w) l = w (Fin.castAdd b l) := rfl
    rw [this]
    field_simp
    simp

/-- The derivative of a realized polynomial along `x_l`. -/
theorem hasDerivAt_realize_basis (P : CliffordPolynomial (a + b)) (w : EuclideanPoint (a + b))
    (l : Fin (a + b)) :
    HasDerivAt (fun t : ℝ =>
        𝔈 (cliffordPolynomialRealize (a + b) P (w + t • standardBasisVector l)))
      (𝔈 (cliffordPolynomialRealize (a + b) (polynomialPartialDerivative l P) w)) 0 := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates (cliffordPolynomialRealize (a + b) P)) w :=
    ((cliffordPolynomialRealize_smooth P).differentiable (by simp)) w
  have hline : HasDerivAt (fun t : ℝ => w + t • standardBasisVector l)
      (standardBasisVector l) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (standardBasisVector l)).const_add w
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [← cliffordCoordinates_smoothPartial_apply l _ w hd, smoothPartial_cliffordPolynomialRealize]
    at h
  exact h

/-- The coefficient `cᵢ(ρ, y) ρ^{−m}`. -/
def xSphereCoefficientPow (φ : C(unitSphere a, EuclideanCliffordCoordinates (a + b)))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (m : ℕ)
    (p : ℝ × EuclideanPoint b) : ℝ :=
  xSphereCoefficient φ f p * (p.1 ^ m)⁻¹

theorem differentiableAt_xSphereCoefficientPow {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω)
    (φ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) (m : ℕ)
    {p : ℝ × EuclideanPoint b} (hp : p ∈ xSphereParams a Ω) (hp0 : p.1 ≠ 0) :
    DifferentiableAt ℝ (xSphereCoefficientPow φ f m) p := by
  have hc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (xSphereCoefficient φ f) (xSphereParams a Ω) := by
    have h := ContDiffOn.sum (s := Finset.univ) fun s _ => contDiffOn_xSphereCoefficient hΩ hf φ s
    refine h.congr fun q _ => ?_
    simp [xSphereCoefficient]
  have h1 : DifferentiableAt ℝ (xSphereCoefficient φ f) p :=
    (hc.contDiffAt ((isOpen_xSphereParams hΩ).mem_nhds hp)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun q : ℝ × EuclideanPoint b => (q.1 ^ m)⁻¹) p :=
    ((differentiableAt_fst.pow m).inv (pow_ne_zero m hp0))
  exact h1.mul h2

section Data

variable (ha : 0 < a) (hb : 0 < b) {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
  (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω)
  (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
  (k : ℕ)
  {G : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k)) → CliffordPolynomial (a + b)}
  (hG : ∀ i, xSphereDegreeBasisRep ha hb k i =
    xSphereRestrictCoord 1 0 (blockProjection (twoBlocks a b) 0 k (G i)))
  {D : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k)) → ℕ}
  {H : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k)) → ℕ → CliffordPolynomial (a + b)}
  (hHx : ∀ i m, blockEuler (firstBlock a b) (H i m) = (m : ℝ) • H i m)
  (hHy : ∀ i m, blockEuler (secondBlock a b) (H i m) = ((0 : ℕ) : ℝ) • H i m)
  (hHs : ∀ i (x : EuclideanPoint a) (y' : EuclideanPoint b),
    cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (G i))
        (Fin.append x 0) =
      ∑ m ∈ Finset.range (D i + 1), cliffordPolynomialRealize (a + b) (H i m) (Fin.append x y'))
include hΩ hf hsym hG hHx hHy hHs

/-- **`∂_{x_l} f_k`**, through the homogeneous form: off the axis,
`∂_{x_l} f_k(w) = ∑ᵢ ∑_m (∂_{x_l} aᵢₘ) H_{i,m}(w) + aᵢₘ ∂_{x_l} H_{i,m}(w)`,
`aᵢₘ = cᵢ(|x|, y) |x|^{−m}`,
`∂_{x_l} aᵢₘ = (x_l/|x|) ∂_ρ aᵢₘ`. -/
theorem hasDerivAt_offAxis_basis {w : EuclideanPoint (a + b)} (hw : w ∈ Ω)
    (hx : ‖axialXPart w‖ ≠ 0) (l : Fin a) :
    HasDerivAt (fun t : ℝ => cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k)
        (w + t • standardBasisVector (Fin.castAdd b l)))
      (∑ i, ∑ m ∈ Finset.range (D i + 1),
        (xSphereCoefficientPow (xSphereDegreeBasisRep ha hb k i) f m
            (‖axialXPart w‖, axialYPart w) •
            𝔈 (cliffordPolynomialRealize (a + b)
              (polynomialPartialDerivative (Fin.castAdd b l) (H i m)) w) +
          fderiv ℝ (xSphereCoefficientPow (xSphereDegreeBasisRep ha hb k i) f m)
              (‖axialXPart w‖, axialYPart w) (w (Fin.castAdd b l) / ‖axialXPart w‖, 0) •
            𝔈 (cliffordPolynomialRealize (a + b) (H i m) w))) 0 := by
  set e := standardBasisVector (n := a + b) (Fin.castAdd b l) with he
  have hcl : Continuous fun t : ℝ => w + t • e := by fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), w + t • e ∈ Ω ∧ ‖axialXPart (w + t • e)‖ ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), w + t • e ∈ Ω :=
      hcl.continuousAt.preimage_mem_nhds (by simpa using hΩ.mem_nhds hw)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖axialXPart (w + t • e)‖ ≠ 0 :=
      ((continuous_norm.comp continuous_axialXPart).comp hcl).continuousAt.eventually_ne
        (by simpa using hx)
    exact h1.and h2
  have hev : (fun t : ℝ => cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k)
      (w + t • e)) =ᶠ[𝓝 0] fun t => ∑ i, ∑ m ∈ Finset.range (D i + 1),
        xSphereCoefficientPow (xSphereDegreeBasisRep ha hb k i) f m
            (‖axialXPart (w + t • e)‖, axialYPart w) •
          𝔈 (cliffordPolynomialRealize (a + b) (H i m) (w + t • e)) := by
    filter_upwards [hnear] with t ht
    have hc : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ‖axialXPart (w + t • e)‖
        (axialYPart (w + t • e)) ω)) :=
      hf.continuousOn.comp_continuous (continuous_xSpherePoint _ _) (hsym _ ht.1)
    rw [cliffordCoordinates_offAxis_eq_sum_homogeneous ha hb f k hG hHx hHy hHs ht.2 hc, he,
      axialYPart_add_smul_basis]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun m _ => ?_
  have hp : (‖axialXPart w‖, axialYPart w) ∈ xSphereParams a Ω := fun ω => hsym w hw ω
  have hA := (differentiableAt_xSphereCoefficientPow hΩ hf (xSphereDegreeBasisRep ha hb k i) m hp
    hx).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (‖axialXPart (w + t • e)‖, axialYPart w))
      (w (Fin.castAdd b l) / ‖axialXPart w‖, (0 : EuclideanPoint b)) 0 :=
    (hasDerivAt_norm_axialXPart w l hx).prodMk (hasDerivAt_const _ _)
  have h1 := hA.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h2 := hasDerivAt_realize_basis (H i m) w (Fin.castAdd b l)
  convert h1.smul h2 using 1
  · funext t
    simp [he]
  · simp [he]

end Data

/-! ## `∂_x f_k` on a sphere -/

theorem blockProjection_blockDirac_firstBlock (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (blockDirac (firstBlock a b) P) =
      blockDirac (firstBlock a b) (blockProjection (twoBlocks a b) 0 k P) :=
  polyaxialProjection_blockDirac (singleBlock_disjoint (twoBlocks a b 0))
    (fun _ => twoBlocks_nonempty ha hb 0) _ 0 P

theorem blockProjection_blockPosition_firstBlock (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (blockPosition (firstBlock a b) P) =
      blockPosition (firstBlock a b) (blockProjection (twoBlocks a b) 0 k P) :=
  polyaxialProjection_blockPosition (singleBlock_disjoint (twoBlocks a b 0))
    (fun _ => twoBlocks_nonempty ha hb 0) _ 0 P

theorem coords_realize_blockDirac_firstBlock (P : CliffordPolynomial (a + b))
    (w : EuclideanPoint (a + b)) :
    𝔈 (cliffordPolynomialRealize (a + b) (blockDirac (firstBlock a b) P) w) =
      ∑ l : Fin a, cliffordCoordMulLeft (euclideanCliffordGenerator (Fin.castAdd b l))
        (𝔈 (cliffordPolynomialRealize (a + b)
          (polynomialPartialDerivative (Fin.castAdd b l) P) w)) := by
  rw [blockDirac_apply, firstBlock, Finset.sum_map]
  simp only [map_sum, Finset.sum_apply, cliffordPolynomialRealize_clifford_smul, Pi.smul_apply,
    smul_eq_mul, cliffordCoordMulLeft_apply, Fin.castAddEmb_apply]

theorem coords_realize_blockPosition_firstBlock (P : CliffordPolynomial (a + b))
    (w : EuclideanPoint (a + b)) :
    𝔈 (cliffordPolynomialRealize (a + b) (blockPosition (firstBlock a b) P) w) =
      ∑ l : Fin a, w (Fin.castAdd b l) • cliffordCoordMulLeft (euclideanCliffordGenerator (Fin.castAdd b l))
        (𝔈 (cliffordPolynomialRealize (a + b) P w)) := by
  rw [blockPosition_apply, firstBlock, Finset.sum_map]
  simp only [map_sum, Finset.sum_apply, cliffordPolynomialRealize_clifford_smul, Pi.smul_apply,
    smul_eq_mul, cliffordCoordMulLeft_apply, Fin.castAddEmb_apply,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication, mul_smul_comm, map_smul]

theorem axialXPart_xSpherePoint (ρ : ℝ) (y : EuclideanPoint b) (ω : unitSphere a) :
    axialXPart (xSpherePoint ρ y ω) = ρ • (ω : EuclideanSpace ℝ (Fin a)) := by
  ext i
  simp [axialXPart, xSpherePoint]

theorem axialYPart_xSpherePoint (ρ : ℝ) (y : EuclideanPoint b) (ω : unitSphere a) :
    axialYPart (xSpherePoint ρ y ω) = y := by
  funext j
  simp [axialYPart, xSpherePoint]

theorem norm_axialXPart_xSpherePoint {ρ : ℝ} (hρ : 0 < ρ) (y : EuclideanPoint b)
    (ω : unitSphere a) : ‖axialXPart (xSpherePoint ρ y ω)‖ = ρ := by
  rw [axialXPart_xSpherePoint, norm_smul, Real.norm_of_nonneg hρ.le,
    mem_sphere_zero_iff_norm.1 ω.2, mul_one]

/-- **`∂_x f_k` stays of degree `k` on every sphere `{(ρω, y)}`** of `Ω`, `ρ > 0` (the first fact
behind the commutation of `D(k)` with `∂_x`, [DSS92, II.5.2, p. 269]): for `f` with `C^∞`
coordinates on an open `Ω` whose spheres `{(|x|ω, y)}` stay in it, the function
`ω ↦ (∂_x f_k)(ρω, y)` is the restriction to `S^{a−1}` of a polynomial of `T_k`. Off the axis
`f_k = ∑ᵢₘ aᵢₘ(|x|, y) H_{i,m}`, `H_{i,m}` of `T_k`, and
`∂_x (a(|x|, y) H) = (∂_ρ a/|x|) x H + a ∂_x H`, where `x H` and `∂_x H` are again of `T_k`
(`polyaxialProjection_blockPosition`, `polyaxialProjection_blockDirac`). -/
theorem smoothBlockDirac_offAxis_mem_xSphereDegreeC (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
    (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {y : EuclideanPoint b} (hS : (ρ, y) ∈ xSphereParams a Ω) :
    ∃ F ∈ xSphereDegreeC a b k, ∀ ω : unitSphere a,
      F ω = 𝔈 (smoothBlockDirac (firstBlock a b) (offAxisGeneralizedTaylorFunction ha hb f k)
        (xSpherePoint ρ y ω)) := by
  -- the data
  have hG : ∀ i, ∃ G : CliffordPolynomial (a + b), xSphereDegreeBasisRep ha hb k i =
      xSphereRestrictCoord 1 0 (blockProjection (twoBlocks a b) 0 k G) := fun i =>
    (xSphereDegreeRep_mem ha hb k (xSphereDegreeBasis ha hb k i : XSphereL2 a b)).imp
      fun _ hG => hG.symm
  choose G hG using hG
  have hDH := fun i => exists_sum_blockProjection_slice ha hb k (G i) 0
  choose D H hHh hHj hHx hHy hHs using hDH
  set A : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k)) → ℕ → ℝ × EuclideanPoint b → ℝ :=
    fun i m => xSphereCoefficientPow (xSphereDegreeBasisRep ha hb k i) f m with hA
  -- the candidate
  set F : C(unitSphere a, EuclideanCliffordCoordinates (a + b)) :=
    ∑ i, ∑ m ∈ Finset.range (D i + 1),
      (A i m (ρ, y) • xSphereRestrictCoord ρ y (blockDirac (firstBlock a b) (H i m)) +
        (fderiv ℝ (A i m) (ρ, y) (1, 0) / ρ) •
          xSphereRestrictCoord ρ y (blockPosition (firstBlock a b) (H i m))) with hF
  refine ⟨F, ?_, fun ω => ?_⟩
  · -- `x H` and `∂_x H` are of `T_k`
    have hmem : ∀ Q : CliffordPolynomial (a + b),
        blockProjection (twoBlocks a b) 0 k Q = Q →
          xSphereRestrictCoord ρ y Q ∈ xSphereDegreeC a b k :=
      fun Q hQ => by
        obtain ⟨G', hG'⟩ := exists_xSphereRestrictCoord_eq_one_zero ha hb k Q ρ y
        rw [hQ] at hG'
        exact ⟨G', by simp only [LinearMap.coe_comp, Function.comp_apply, hG']⟩
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun m _ => Submodule.add_mem _
      (Submodule.smul_mem _ _ (hmem _ ?_)) (Submodule.smul_mem _ _ (hmem _ ?_))
    · rw [blockProjection_blockDirac_firstBlock ha hb, hHj]
    · rw [blockProjection_blockPosition_firstBlock ha hb, hHj]
  · set w := xSpherePoint ρ y ω with hw
    have hρw : ‖axialXPart w‖ = ρ := norm_axialXPart_xSpherePoint hρ y ω
    have hyw : axialYPart w = y := axialYPart_xSpherePoint ρ y ω
    have hwΩ : w ∈ Ω := hS ω
    have hx : ‖axialXPart w‖ ≠ 0 := by rw [hρw]; exact hρ.ne'
    -- `f_k` is differentiable at `w`
    have hdiff : DifferentiableAt ℝ
        (cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k)) w := by
      have hS' : IsOpen {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} :=
        hΩ.inter (isOpen_ne_fun (continuous_norm.comp continuous_axialXPart) continuous_const)
      exact ((contDiffOn_offAxisGeneralizedTaylorFunction ha hb hΩ hf hsym k).contDiffAt
        (hS'.mem_nhds ⟨hwΩ, hx⟩)).differentiableAt (by simp)
    -- the partial derivatives
    have hpart : ∀ l : Fin a, 𝔈 (smoothPartial (Fin.castAdd b l)
        (offAxisGeneralizedTaylorFunction ha hb f k) w) =
        ∑ i, ∑ m ∈ Finset.range (D i + 1),
          (A i m (ρ, y) • 𝔈 (cliffordPolynomialRealize (a + b)
              (polynomialPartialDerivative (Fin.castAdd b l) (H i m)) w) +
            (w (Fin.castAdd b l) / ρ * fderiv ℝ (A i m) (ρ, y) (1, 0)) •
              𝔈 (cliffordPolynomialRealize (a + b) (H i m) w)) := by
      intro l
      have hline : HasDerivAt (fun t : ℝ => w + t • standardBasisVector (Fin.castAdd b l))
          (standardBasisVector (Fin.castAdd b l)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (standardBasisVector (n := a + b) (Fin.castAdd b l))).const_add w
      have h1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      have h2 := hasDerivAt_offAxis_basis ha hb hΩ hf hsym k (fun i => hG i) (fun i m => hHx i m)
        (fun i m => hHy i m) (fun i => hHs i) hwΩ hx l
      rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply _ _ _ hdiff,
        h1.unique h2, hρw, hyw]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      congr 2
      have hv : ((w (Fin.castAdd b l) / ρ, (0 : EuclideanPoint b)) : ℝ × EuclideanPoint b) =
          (w (Fin.castAdd b l) / ρ) • ((1 : ℝ), (0 : EuclideanPoint b)) := by simp
      rw [hv, map_smul, smul_eq_mul]
    -- the block Dirac operator
    have hD : 𝔈 (smoothBlockDirac (firstBlock a b) (offAxisGeneralizedTaylorFunction ha hb f k) w) =
        ∑ l : Fin a, cliffordCoordMulLeft (euclideanCliffordGenerator (Fin.castAdd b l))
          (𝔈 (smoothPartial (Fin.castAdd b l) (offAxisGeneralizedTaylorFunction ha hb f k) w)) := by
      simp only [smoothBlockDirac, firstBlock, Finset.sum_map, map_sum, Fin.castAddEmb_apply]
      exact Finset.sum_congr rfl fun l _ => (cliffordCoordMulLeft_apply _ _).symm
    rw [hD]
    simp only [hpart, map_sum, map_add, map_smul, hF, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.add_apply, ContinuousMap.coe_smul, Pi.smul_apply, xSphereRestrictCoord,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← coords_realize_blockDirac_firstBlock,
      coords_realize_blockPosition_firstBlock, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    congr 1
    ring

end CliffordAnalysis
