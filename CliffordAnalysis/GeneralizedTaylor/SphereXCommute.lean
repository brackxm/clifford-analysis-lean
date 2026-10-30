/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereAngular
public import CliffordAnalysis.GeneralizedTaylor.SphereYDirac

/-!
# `∂_x f_k = (∂_x f)_k` and the monogenicity of `f_k` off the axis

For `ℝ^{a+b} = ℝ^a × ℝ^b` and `f` with `C^∞` coordinates on an open `Ω` whose spheres
`{(|x|ω, y)}` stay in it: `D(k)` commutes with `∂_x` off the axis, and for `f` monogenic the
generalized Taylor function `f_k` is monogenic on `Ω` off the axis ([DSS92, II.5.2, p. 269],
referring to II.1.12.2, Corollary 2). The route: on the sphere of radius `ρ` of `ℝ^a` at fixed
`y`, `|x|² e_l = x_l x + ∑ᵢ xᵢ L_{il}(x)` writes `∂_x` through the radial derivative and the
rotation fields `L_{il}`; the radial part is handled by differentiating the orthogonality of
`f − f_k` to `T_k` in the radius, and the angular part by integration by parts on the sphere,
which turns `∑ L_{il}(xᵢ e_l Q)` into `((1 − a) x Q + |x|² ∂_x Q − x E_x Q)`, again of `T_k`.

* `xSlice`, `sliceRealize`, `fderiv_sliceRealize`, `sliceRealize_blockPosition`,
  `sliceRealize_blockDirac`, `sliceRealize_blockEuler` — the slice `y` fixed, `x ↦ (x, y)`.
* `coordPairing_coordMulLeft_generator` — a generator is skew for the pairing `[p̄ q]`.
* `norm_sq_smul_single_eq`, `norm_sq_smul_coordPairing_dirac` — **`∂_x` through radial and
  angular derivatives**: `|x|² e_l = x_l x + ∑ᵢ xᵢ L_{il}(x)`, and its paired form.
* `sum_fderiv_angularField_sliceRealize` — `∑_l ∑_i L_{il}(xᵢ e_l Q̃) =
  ((1 − a) x Q + |x|² ∂_x Q − x E_x Q)~`.
* `integral_coordPairing_dirac_eq_zero` — **`∂_x` keeps the orthogonality to `T_k`**: if
  `∫ [P̃(sω)‾ g(sω)] dσ = 0` for `P ∈ T_k` and `s` near `ρ`, then `∫ [Q̃(ρω)‾ ∂_x g(ρω)] dσ = 0`.
* `blockProjection_polynomialRightMul` — **`T_k` is a right `Cl_{0,a+b}`-module**.
* `integral_coordPairing_eq_zero_of_mem_orthogonal` — `L₂` orthogonality to the space of
  degree `k` gives the `Cl_{0,a+b}`-valued orthogonality.
* `integral_coordPairing_smoothBlockDirac_sub_eq_zero` — **`∂_x (f − f_k) ⊥ T_k`** on every
  sphere `{(ρω, y)}` of `Ω`.
* `smoothBlockDirac_offAxisGeneralizedTaylorFunction` — **`∂_x f_k = (∂_x f)_k` off the axis**.
* `smoothDirac_offAxisGeneralizedTaylorFunction_eq_zero` — **`f_k` is monogenic off the axis**
  for `f` monogenic on `Ω`.

## Deviations from the source

The source obtains the commutation of `D(k)` with `∂_x` from the polar form
`∂_x = ω(∂_ρ + ρ⁻¹ Γ_ω)` and the commutation of `D(k)` with `ω`, `∂_ρ` and `Γ_ω` on
`L₂(S^{a−1})`. Here `D(k)` is never applied to `∂_ρ f` or `Γ_ω f`: the orthogonality of
`∂_x (f − f_k)` to `T_k` is proved directly, the radial derivative entering through the derivative
in `ρ` of the pairing with `x Q` and the angular one through integration by parts along the
rotation fields `L_{il} = xᵢ ∂_l − x_l ∂ᵢ`, and `∂_x f_k` being of degree `k`
(`GeneralizedTaylor/SphereXDirac.lean`) identifies `∂_x f_k` with `(∂_x f)_k`. Monogenicity
is proved off the axis, where `f_k` is defined through `D(k)`; on the axis region the glued `f_k`
is already monogenic (`GeneralizedTaylor/AxisGlue.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-! ## The slice `y` fixed -/

/-- `v ↦ (v, 0)`. -/
def xEmbed (a b : ℕ) : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanPoint (a + b) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.append (euclideanSpaceEquiv a v) 0
      map_add' := fun v w => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun c v => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp }

theorem xEmbed_apply (v : EuclideanSpace ℝ (Fin a)) :
    xEmbed a b v = Fin.append (euclideanSpaceEquiv a v) 0 := rfl

/-- `x ↦ (x, y)`. -/
def xSlice (y : EuclideanPoint b) (x : EuclideanSpace ℝ (Fin a)) : EuclideanPoint (a + b) :=
  Fin.append (euclideanSpaceEquiv a x) y

theorem xSlice_eq (y : EuclideanPoint b) (x : EuclideanSpace ℝ (Fin a)) :
    xSlice y x = xEmbed a b x + Fin.append 0 y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [xSlice, xEmbed_apply]

theorem hasFDerivAt_xSlice (y : EuclideanPoint b) (x : EuclideanSpace ℝ (Fin a)) :
    HasFDerivAt (xSlice y) (xEmbed a b) x :=
  ((xEmbed a b).hasFDerivAt.add_const _).congr_of_eventuallyEq (.of_forall (xSlice_eq y))

theorem contDiff_xSlice (y : EuclideanPoint b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (xSlice (a := a) y) := by
  rw [show xSlice (a := a) y = _ from funext (xSlice_eq y)]
  exact (xEmbed a b).contDiff.add contDiff_const

theorem xSlice_smul (s : ℝ) (y : EuclideanPoint b) (ω : unitSphere a) :
    xSlice y (s • (ω : EuclideanSpace ℝ (Fin a))) = xSpherePoint s y ω := by
  simp [xSlice, xSpherePoint]

theorem xEmbed_eq_sum (v : EuclideanSpace ℝ (Fin a)) :
    xEmbed a b v = ∑ l : Fin a, v l • standardBasisVector (Fin.castAdd b l) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [xEmbed_apply, standardBasisVector, Pi.single_apply, Fin.castAdd_inj]
  · simp [xEmbed_apply, standardBasisVector,
      (castAdd_ne_natAdd _ j).symm]

/-- A realized polynomial on the slice `y`. -/
def sliceRealize (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) : EuclideanCliffordCoordinates (a + b) :=
  𝔈 (cliffordPolynomialRealize (a + b) P (xSlice y x))

theorem contDiff_sliceRealize (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sliceRealize P y) :=
  (cliffordPolynomialRealize_smooth P).comp (contDiff_xSlice y)

/-- **Derivatives of a realized polynomial on the slice**: `P̃'(x) v = ∑_l v_l (∂_{x_l} P)~(x)`. -/
theorem fderiv_sliceRealize (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x v : EuclideanSpace ℝ (Fin a)) :
    fderiv ℝ (sliceRealize P y) x v =
      ∑ l : Fin a, v l • sliceRealize (polynomialPartialDerivative (Fin.castAdd b l) P) y x := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates (cliffordPolynomialRealize (a + b) P))
      (xSlice y x) := ((cliffordPolynomialRealize_smooth P).differentiable (by simp)) _
  have h := hd.hasFDerivAt.comp x (hasFDerivAt_xSlice y x)
  have hfun : sliceRealize P y =
      cliffordCoordinates (cliffordPolynomialRealize (a + b) P) ∘ xSlice y := rfl
  rw [hfun, h.fderiv, ContinuousLinearMap.comp_apply, xEmbed_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, ← cliffordCoordinates_smoothPartial_apply _ _ _ hd,
    smoothPartial_cliffordPolynomialRealize]
  rfl

theorem xSlice_castAdd (y : EuclideanPoint b) (x : EuclideanSpace ℝ (Fin a)) (l : Fin a) :
    xSlice y x (Fin.castAdd b l) = x l := by
  simp [xSlice]

theorem sliceRealize_blockPosition (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) :
    sliceRealize (blockPosition (firstBlock a b) P) y x =
      ∑ l : Fin a, x l • coordMulLeft (euclideanCliffordGenerator (Fin.castAdd b l))
        (sliceRealize P y x) := by
  rw [sliceRealize, coords_realize_blockPosition_firstBlock]
  simp only [xSlice_castAdd]
  rfl

theorem sliceRealize_blockDirac (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) :
    sliceRealize (blockDirac (firstBlock a b) P) y x =
      ∑ l : Fin a, coordMulLeft (euclideanCliffordGenerator (Fin.castAdd b l))
        (sliceRealize (polynomialPartialDerivative (Fin.castAdd b l) P) y x) := by
  rw [sliceRealize, coords_realize_blockDirac_firstBlock]
  rfl

theorem sliceRealize_blockEuler (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) :
    sliceRealize (blockEuler (firstBlock a b) P) y x =
      ∑ l : Fin a, x l • sliceRealize (polynomialPartialDerivative (Fin.castAdd b l) P) y x := by
  rw [sliceRealize, blockEuler_apply, firstBlock, Finset.sum_map]
  simp only [map_sum, Finset.sum_apply, Fin.castAddEmb_apply,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication, map_smul, sliceRealize,
    xSlice_castAdd]

theorem fderiv_sliceRealize_self (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) :
    fderiv ℝ (sliceRealize P y) x x = sliceRealize (blockEuler (firstBlock a b) P) y x := by
  rw [fderiv_sliceRealize, sliceRealize_blockEuler]

/-- A generator is skew for the pairing: `[p̄ (e q)] = −[(e p)‾ q]`. -/
theorem coordPairing_coordMulLeft_generator (j : Fin (a + b))
    (p q : EuclideanCliffordCoordinates (a + b)) :
    coordPairing a b p (coordMulLeft (euclideanCliffordGenerator j) q) =
      -coordPairing a b (coordMulLeft (euclideanCliffordGenerator j) p) q := by
  obtain ⟨p, rfl⟩ := (euclideanCliffordCoordinateEquiv (a + b)).surjective p
  obtain ⟨q, rfl⟩ := (euclideanCliffordCoordinateEquiv (a + b)).surjective q
  rw [coordMulLeft_apply, coordMulLeft_apply, coordPairing_apply, coordPairing_apply,
    cliffordConj_mul, cliffordConj_generator, ← map_neg]
  congr 1
  noncomm_ring

/-- `|x|² e_l = x_l x + ∑ᵢ xᵢ L_{il}(x)`, `L_{il}(x) = xᵢ e_l − x_l eᵢ`. -/
theorem norm_sq_smul_single_eq (x : EuclideanSpace ℝ (Fin a)) (l : Fin a) :
    ‖x‖ ^ 2 • EuclideanSpace.single l (1 : ℝ) =
      x l • x + ∑ i : Fin a, x i • angularField i l x := by
  ext m
  simp only [angularField, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : m = l
  · subst h
    simp only [↓reduceIte, sq]
    ring
  · simp [h]
    ring

theorem blockProjection_blockEuler_firstBlock (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (blockEuler (firstBlock a b) P) =
      blockEuler (firstBlock a b) (blockProjection (twoBlocks a b) 0 k P) :=
  polyaxialProjection_blockEuler (singleBlock_disjoint (twoBlocks a b 0))
    (fun _ => twoBlocks_nonempty ha hb 0) _ 0 P

theorem sliceRealize_add (P Q : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) :
    sliceRealize (P + Q) y x = sliceRealize P y x + sliceRealize Q y x := by
  simp [sliceRealize, map_add]

theorem sliceRealize_sub (P Q : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) :
    sliceRealize (P - Q) y x = sliceRealize P y x - sliceRealize Q y x := by
  simp [sliceRealize, map_sub]

theorem sliceRealize_smul (c : ℝ) (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) :
    sliceRealize (c • P) y x = c • sliceRealize P y x := by
  simp [sliceRealize, map_smul]

local notation "𝔐" l => coordMulLeft (euclideanCliffordGenerator (Fin.castAdd b l))

/-- **The Dirac operator `∂_x` through radial and angular derivatives**, paired: for a linear
`L` (the derivative at `x`) and `D = ∑_l e_l L(e_l)`,
`|x|² [q̄ D] = −[(x q)‾ L x] − ∑_l ∑_i [(xᵢ e_l q)‾ L(L_{il}(x))]`. -/
theorem norm_sq_smul_coordPairing_dirac (x : EuclideanSpace ℝ (Fin a))
    (L : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanCliffordCoordinates (a + b))
    (q : EuclideanCliffordCoordinates (a + b)) :
    ‖x‖ ^ 2 • coordPairing a b q (∑ l : Fin a, (𝔐 l) (L (EuclideanSpace.single l 1))) =
      -coordPairing a b (∑ l : Fin a, x l • (𝔐 l) q) (L x) -
        ∑ l : Fin a, ∑ i : Fin a,
          coordPairing a b (x i • (𝔐 l) q) (L (angularField i l x)) := by
  rw [map_sum, Finset.smul_sum]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_smul, ← map_smul, ← map_smul, norm_sq_smul_single_eq, map_add, map_add, map_add,
    map_sum, map_sum, map_sum, map_smul, map_smul, map_smul, coordPairing_coordMulLeft_generator]
  simp only [map_smul, coordPairing_coordMulLeft_generator, smul_neg, Finset.sum_neg_distrib]
  abel

theorem fderiv_sliceRealize_single (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) (l : Fin a) :
    fderiv ℝ (sliceRealize P y) x (EuclideanSpace.single l 1) =
      sliceRealize (polynomialPartialDerivative (Fin.castAdd b l) P) y x := by
  rw [fderiv_sliceRealize]
  simp [PiLp.single_apply, ite_smul]

theorem fderiv_coord_smul_sliceRealize (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x v : EuclideanSpace ℝ (Fin a)) (i l : Fin a) :
    fderiv ℝ (fun z => z i • (𝔐 l) (sliceRealize P y z)) x v =
      v i • (𝔐 l) (sliceRealize P y x) + x i • (𝔐 l) (fderiv ℝ (sliceRealize P y) x v) := by
  have hQ : DifferentiableAt ℝ (sliceRealize P y) x :=
    ((contDiff_sliceRealize P y).differentiable (by simp)) x
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.smul
    ((𝔐 l).hasFDerivAt.comp x hQ.hasFDerivAt)
  rw [show (fun z : EuclideanSpace ℝ (Fin a) => z i • (𝔐 l) (sliceRealize P y z)) =
    (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) • ⇑(𝔐 l) ∘ sliceRealize P y) from rfl, h.fderiv]
  simp [add_comm]

/-- **The angular derivatives of `xᵢ e_l Q̃`**:
`∑_l ∑_i L_{il}(xᵢ e_l Q̃) = ((1 − a) x Q + |x|² ∂_x Q − x E_x Q)~`. -/
theorem sum_fderiv_angularField_sliceRealize (P : CliffordPolynomial (a + b))
    (y : EuclideanPoint b) (x : EuclideanSpace ℝ (Fin a)) :
    ∑ l : Fin a, ∑ i : Fin a,
        fderiv ℝ (fun z => z i • (𝔐 l) (sliceRealize P y z)) x (angularField i l x) =
      sliceRealize ((1 - (a : ℝ)) • blockPosition (firstBlock a b) P +
        ‖x‖ ^ 2 • blockDirac (firstBlock a b) P -
        blockPosition (firstBlock a b) (blockEuler (firstBlock a b) P)) y x := by
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    fderiv_coord_smul_sliceRealize P y x _ i l]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← map_smul, ← map_sum]
  have hv : ∀ l : Fin a, ∑ i : Fin a, x i • angularField i l x =
      ‖x‖ ^ 2 • EuclideanSpace.single l (1 : ℝ) - x l • x := fun l => by
    rw [norm_sq_smul_single_eq]; abel
  have hc : ∀ l : Fin a, ∑ i : Fin a, (angularField i l x) i = (1 - (a : ℝ)) * x l := fun l => by
    simp [angularField, PiLp.single_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    ring
  simp only [hv, hc, map_sub, map_smul, fderiv_sliceRealize_single, fderiv_sliceRealize_self,
    sliceRealize_sub, sliceRealize_add, sliceRealize_smul, sliceRealize_blockPosition,
    sliceRealize_blockDirac, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  abel

theorem integrable_sphere_of_continuous {φ : unitSphere a → EuclideanCliffordCoordinates (a + b)}
    (hφ : Continuous φ) : Integrable φ (sphereMeasure a) :=
  hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem norm_sq_smul_sphere (ρ : ℝ) (ω : unitSphere a) :
    ‖ρ • (ω : EuclideanSpace ℝ (Fin a))‖ ^ 2 = ρ ^ 2 := by
  rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, sq_abs]

/-- The polynomials of `T_k`: `Π(k) P = P`. -/
abbrev IsXDegree (k : ℕ) (P : CliffordPolynomial (a + b)) : Prop :=
  blockProjection (twoBlocks a b) 0 k P = P

/-- **`∂_x` of a function orthogonal to `T_k` on nearby spheres** ([DSS92, II.5.2, p. 269]): let
`g` be `C¹` near the sphere of radius `ρ ≠ 0` of `ℝ^a`, and let `∫ [P̃(sω)‾ g(sω)] dσ = 0` for every
`P ∈ T_k` and every `s` near `ρ`, `P̃(x) = P(x, y)`. Then
`∫ [Q̃(ρω)‾ (∂_x g)(ρω)] dσ = 0` for every `Q ∈ T_k`, `∂_x g = ∑_l e_l ∂_{x_l} g`. -/
theorem integral_coordPairing_dirac_eq_zero (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    (y : EuclideanPoint b) {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hg : ContDiffOn ℝ 1 g U) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hS : ∀ ω : unitSphere a, ρ • (ω : EuclideanSpace ℝ (Fin a)) ∈ U)
    {W : Set ℝ} (hW : W ∈ 𝓝 ρ)
    (H : ∀ s ∈ W, ∀ P : CliffordPolynomial (a + b), IsXDegree k P →
      ∫ ω, coordPairing a b (sliceRealize P y (s • (ω : EuclideanSpace ℝ (Fin a))))
        (g (s • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a = 0)
    {Q : CliffordPolynomial (a + b)} (hQ : IsXDegree k Q) :
    ∫ ω, coordPairing a b (sliceRealize Q y (ρ • (ω : EuclideanSpace ℝ (Fin a))))
        (∑ l : Fin a, (𝔐 l) (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a)))
          (EuclideanSpace.single l 1))) ∂sphereMeasure a = 0 := by
  have hρW : ρ ∈ W := mem_of_mem_nhds hW
  -- closure of `T_k`
  have hxQ : IsXDegree k (blockPosition (firstBlock a b) Q) := by
    rw [IsXDegree, blockProjection_blockPosition_firstBlock ha hb, hQ]
  have hEQ : IsXDegree k (blockEuler (firstBlock a b) Q) := by
    rw [IsXDegree, blockProjection_blockEuler_firstBlock ha hb, hQ]
  have hExQ : IsXDegree k (blockEuler (firstBlock a b) (blockPosition (firstBlock a b) Q)) := by
    rw [IsXDegree, blockProjection_blockEuler_firstBlock ha hb, hxQ]
  have hR : IsXDegree k ((1 - (a : ℝ)) • blockPosition (firstBlock a b) Q +
      ρ ^ 2 • blockDirac (firstBlock a b) Q -
      blockPosition (firstBlock a b) (blockEuler (firstBlock a b) Q)) := by
    rw [IsXDegree, map_sub, map_add, map_smul, map_smul,
      blockProjection_blockDirac_firstBlock ha hb, blockProjection_blockPosition_firstBlock ha hb,
      blockProjection_blockPosition_firstBlock ha hb, hEQ, hQ]
  -- continuity on the sphere
  have hsc : Continuous fun ω : unitSphere a => ρ • (ω : EuclideanSpace ℝ (Fin a)) := by
    fun_prop
  have cg : Continuous fun ω : unitSphere a => g (ρ • (ω : EuclideanSpace ℝ (Fin a))) :=
    hg.continuousOn.comp_continuous hsc hS
  have cdg : Continuous fun ω : unitSphere a => fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a))) :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous hsc hS
  have cP : ∀ P : CliffordPolynomial (a + b),
      Continuous fun ω : unitSphere a => sliceRealize P y (ρ • (ω : EuclideanSpace ℝ (Fin a))) :=
    fun P => (contDiff_sliceRealize P y).continuous.comp hsc
  have hAc : ∀ i l : Fin a, Continuous (angularField (n := a) i l) := fun i l => by
    unfold angularField; fun_prop
  -- the radial term
  set u := sliceRealize (blockPosition (firstBlock a b) Q) y with hu
  have hT1 : ∫ ω, coordPairing a b (u (ρ • (ω : EuclideanSpace ℝ (Fin a))))
      (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a))) ω) ∂sphereMeasure a = 0 := by
    have hud : ContDiffOn ℝ 1 u U :=
      (contDiff_sliceRealize (blockPosition (firstBlock a b) Q) y).contDiffOn.of_le (by simp)
    have hd := hasDerivAt_integral_coordPairing_radial (u := u) hU hud hg hS
    have h0 : HasDerivAt (fun s : ℝ => ∫ ω, coordPairing a b
        (u (s • (ω : EuclideanSpace ℝ (Fin a)))) (g (s • (ω : EuclideanSpace ℝ (Fin a))))
        ∂sphereMeasure a) 0 ρ :=
      (hasDerivAt_const ρ (0 : EuclideanCliffordCoordinates (a + b))).congr_of_eventuallyEq
        (Filter.mem_of_superset hW fun s hs => H s hs _ hxQ)
    have he := hd.unique h0
    have hA : ∫ ω, coordPairing a b (fderiv ℝ u (ρ • (ω : EuclideanSpace ℝ (Fin a))) ω)
        (g (ρ • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a = 0 := by
      have hpt : ∀ ω : unitSphere a, fderiv ℝ u (ρ • (ω : EuclideanSpace ℝ (Fin a))) ω =
          ρ⁻¹ • sliceRealize (blockEuler (firstBlock a b) (blockPosition (firstBlock a b) Q)) y
            (ρ • (ω : EuclideanSpace ℝ (Fin a))) := fun ω => by
        rw [hu, ← fderiv_sliceRealize_self, map_smul, inv_smul_smul₀ hρ]
      simp only [hpt, map_smul, smul_apply]
      rw [integral_smul, H ρ hρW _ hExQ, smul_zero]
    have cdu : Continuous fun ω : unitSphere a =>
        fderiv ℝ u (ρ • (ω : EuclideanSpace ℝ (Fin a))) ω :=
      (((contDiff_sliceRealize (blockPosition (firstBlock a b) Q) y).continuous_fderiv
        (by simp)).comp hsc).clm_apply continuous_subtype_val
    have hi1 : Integrable (fun ω : unitSphere a => coordPairing a b
        (fderiv ℝ u (ρ • (ω : EuclideanSpace ℝ (Fin a))) ω)
        (g (ρ • (ω : EuclideanSpace ℝ (Fin a))))) (sphereMeasure a) :=
      integrable_sphere_of_continuous ((coordPairing a b).continuous₂.comp (cdu.prodMk cg))
    have hi2 : Integrable (fun ω : unitSphere a => coordPairing a b
        (u (ρ • (ω : EuclideanSpace ℝ (Fin a))))
        (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a))) ω)) (sphereMeasure a) :=
      integrable_sphere_of_continuous ((coordPairing a b).continuous₂.comp
        ((cP _).prodMk (cdg.clm_apply continuous_subtype_val)))
    rwa [integral_add hi1 hi2, hA, zero_add] at he
  -- the angular terms
  have hv : ∀ l i : Fin a, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin a) => z i • (𝔐 l) (sliceRealize Q y z)) := fun l i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.smul
      ((𝔐 l).contDiff.comp (contDiff_sliceRealize Q y))
  have hY : ∀ l i : Fin a, Integrable (fun ω : unitSphere a => coordPairing a b
      ((ρ • (ω : EuclideanSpace ℝ (Fin a))) i • (𝔐 l) (sliceRealize Q y
        (ρ • (ω : EuclideanSpace ℝ (Fin a)))))
      (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a)))
        (angularField i l (ρ • (ω : EuclideanSpace ℝ (Fin a)))))) (sphereMeasure a) :=
    fun l i => integrable_sphere_of_continuous ((coordPairing a b).continuous₂.comp
      ((((hv l i).continuous).comp hsc).prodMk (cdg.clm_apply ((hAc i l).comp hsc))))
  have hZ : ∀ l i : Fin a, Integrable (fun ω : unitSphere a => coordPairing a b
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin a) => z i • (𝔐 l) (sliceRealize Q y z))
        (ρ • (ω : EuclideanSpace ℝ (Fin a)))
        (angularField i l (ρ • (ω : EuclideanSpace ℝ (Fin a)))))
      (g (ρ • (ω : EuclideanSpace ℝ (Fin a))))) (sphereMeasure a) :=
    fun l i => integrable_sphere_of_continuous ((coordPairing a b).continuous₂.comp
      (((((hv l i).continuous_fderiv (by simp)).comp hsc).clm_apply
        ((hAc i l).comp hsc)).prodMk cg))
  have hS1 : ∀ l i : Fin a, ∫ ω, coordPairing a b
      ((ρ • (ω : EuclideanSpace ℝ (Fin a))) i • (𝔐 l) (sliceRealize Q y
        (ρ • (ω : EuclideanSpace ℝ (Fin a)))))
      (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a)))
        (angularField i l (ρ • (ω : EuclideanSpace ℝ (Fin a))))) ∂sphereMeasure a =
      -∫ ω, coordPairing a b
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin a) => z i • (𝔐 l) (sliceRealize Q y z))
        (ρ • (ω : EuclideanSpace ℝ (Fin a)))
        (angularField i l (ρ • (ω : EuclideanSpace ℝ (Fin a)))))
      (g (ρ • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a := fun l i =>
    integral_coordPairing_angularField (u := fun z => z i • (𝔐 l) (sliceRealize Q y z)) hU
      ((hv l i).contDiffOn.of_le (by simp)) hg hS i l
  have hZsum : ∑ l : Fin a, ∑ i : Fin a, ∫ ω, coordPairing a b
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin a) => z i • (𝔐 l) (sliceRealize Q y z))
        (ρ • (ω : EuclideanSpace ℝ (Fin a)))
        (angularField i l (ρ • (ω : EuclideanSpace ℝ (Fin a)))))
      (g (ρ • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a = 0 := by
    rw [Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun i _ => hZ l i).symm,
      ← integral_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hZ l i]
    rw [← H ρ hρW _ hR]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [← sum_apply, ← map_sum]
    rw [sum_fderiv_angularField_sliceRealize, norm_sq_smul_sphere]
  -- assembly
  have key : ∀ ω : unitSphere a, ρ ^ 2 • coordPairing a b
      (sliceRealize Q y (ρ • (ω : EuclideanSpace ℝ (Fin a))))
      (∑ l : Fin a, (𝔐 l) (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a)))
        (EuclideanSpace.single l 1))) =
      -(ρ • coordPairing a b (u (ρ • (ω : EuclideanSpace ℝ (Fin a))))
        (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a))) ω)) -
      ∑ l : Fin a, ∑ i : Fin a, coordPairing a b
        ((ρ • (ω : EuclideanSpace ℝ (Fin a))) i • (𝔐 l) (sliceRealize Q y
          (ρ • (ω : EuclideanSpace ℝ (Fin a)))))
        (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a)))
          (angularField i l (ρ • (ω : EuclideanSpace ℝ (Fin a))))) := fun ω => by
    rw [← norm_sq_smul_sphere ρ ω, norm_sq_smul_coordPairing_dirac, hu,
      sliceRealize_blockPosition, map_smul, map_smul]
  have hX : Integrable (fun ω : unitSphere a => -(ρ • coordPairing a b
      (u (ρ • (ω : EuclideanSpace ℝ (Fin a))))
      (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a))) ω))) (sphereMeasure a) :=
    integrable_sphere_of_continuous (((coordPairing a b).continuous₂.comp
      ((cP _).prodMk (cdg.clm_apply continuous_subtype_val))).const_smul ρ).neg
  have hmain : ρ ^ 2 • ∫ ω, coordPairing a b
      (sliceRealize Q y (ρ • (ω : EuclideanSpace ℝ (Fin a))))
      (∑ l : Fin a, (𝔐 l) (fderiv ℝ g (ρ • (ω : EuclideanSpace ℝ (Fin a)))
        (EuclideanSpace.single l 1))) ∂sphereMeasure a = 0 := by
    rw [← integral_smul, integral_congr_ae (Eventually.of_forall key),
      integral_sub hX (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ =>
        hY l i), integral_neg, integral_smul, hT1, smul_zero, neg_zero, zero_sub,
      integral_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hY l i,
      Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun i _ => hY l i]
    simp only [hS1, Finset.sum_neg_distrib, hZsum, neg_zero]
  exact (smul_eq_zero.mp hmain).resolve_left (pow_ne_zero 2 hρ)

/-! ## `T_k` is a right `Cl_{0,a+b}`-module -/

theorem polynomialRightMul_blockPosition {n : ℕ} (S : Finset (Fin n))
    (c : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul c (blockPosition S f) = blockPosition S (polynomialRightMul c f) := by
  simp only [blockPosition_apply, map_sum, polynomialRightMul_smul,
    polynomialRightMul_polynomialCoordinateMultiplication]

theorem polynomialRightMul_blockDirac {n : ℕ} (S : Finset (Fin n))
    (c : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul c (blockDirac S f) = blockDirac S (polynomialRightMul c f) := by
  simp only [blockDirac_apply, map_sum, polynomialRightMul_smul,
    polynomialRightMul_polynomialPartialDerivative]

theorem polynomialRightMul_blockEuler {n : ℕ} (S : Finset (Fin n))
    (c : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul c (blockEuler S f) = blockEuler S (polynomialRightMul c f) := by
  simp only [blockEuler_apply, map_sum, polynomialRightMul_polynomialPartialDerivative,
    polynomialRightMul_polynomialCoordinateMultiplication]

theorem polynomialRightMul_polynomialScalarMul {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (c : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul c (polynomialScalarMul g f) =
      polynomialScalarMul g (polynomialRightMul c f) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => rfl
  | add f g hf hg => simp only [map_add, hf, hg]

/-- **`Π(k)` commutes with right multiplication**: right multiplication commutes with `x`,
`∂_x`, `E_x` and the scalar polynomials, so it keeps the pieces `r_x^{2i} x^σ P`, `P ∈ M⁺(k)`. -/
theorem blockProjection_polynomialRightMul (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (c : EuclideanCliffordAlgebra (a + b)) (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (polynomialRightMul c P) =
      polynomialRightMul c (blockProjection (twoBlocks a b) 0 k P) := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hne : ∀ _ : Fin 1, (twoBlocks a b 0).Nonempty := fun _ => twoBlocks_nonempty ha hb 0
  refine polyaxialProjection_comm_of_mapsTo hdisj hne (polynomialRightMul c)
    (fun i s l F hF => ?_) _ P
  have hi : i = Finsupp.single 0 (i 0) :=
    Finsupp.ext fun j => by rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  have hs : s = fun _ => s 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have hF' : polynomialRightMul c F ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0)
      l := fun t => ⟨by rw [← polynomialRightMul_blockDirac, (hF t).1, map_zero],
    by rw [← polynomialRightMul_blockEuler, (hF t).2, map_smul]⟩
  have hiter : ∀ m : ℕ, polynomialRightMul c ((blockPosition (twoBlocks a b 0))^[m] F) =
      (blockPosition (twoBlocks a b 0))^[m] (polynomialRightMul c F) := fun m =>
    Function.Semiconj.iterate_right (polynomialRightMul_blockPosition _ c) m F
  have he : polynomialRightMul c (polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s F) =
      polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s (polynomialRightMul c F) := by
    rw [hi, hs, polyaxialFischerPiece_singleBlock, polyaxialFischerPiece_singleBlock,
      polynomialRightMul_polynomialScalarMul, hiter]
  rw [he]
  exact polyaxialFischerPiece_mem_degreeSpace i s hF'

/-! ## From `L₂` orthogonality to the `Cl_{0,a+b}`-valued pairing -/

/-- **`L₂` orthogonality to the space of degree `k` gives the Clifford-valued orthogonality**: for
a continuous `h` with `[h] ⊥ D(k) L₂`, `ρ ≠ 0` and `P ∈ T_k`, `∫ P̄(ρω, y) h(ω) dσ = 0`; the
`e_T`-coordinate of the integral is `⟪[P e_T], [h]⟫`, and `P e_T ∈ T_k`. -/
theorem integral_coordPairing_eq_zero_of_mem_orthogonal (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {h : C(unitSphere a, EuclideanCliffordCoordinates (a + b))}
    (hh : xSphereContinuousL2 a b h ∈ (xSphereDegreeL2 a b k)ᗮ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (y : EuclideanPoint b) {P : CliffordPolynomial (a + b)} (hP : IsXDegree k P) :
    ∫ ω, coordPairing a b (𝔈 (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω)))
      (h ω) ∂sphereMeasure a = 0 := by
  have hpc : ∀ P : CliffordPolynomial (a + b), Continuous fun ω : unitSphere a =>
      𝔈 (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω)) := fun P =>
    (cliffordPolynomialRealize_smooth P).continuous.comp (continuous_xSpherePoint ρ y)
  have hint : Integrable (fun ω => coordPairing a b
      (𝔈 (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω))) (h ω)) (sphereMeasure a) :=
    integrable_sphere_of_continuous ((coordPairing a b).continuous₂.comp
      ((hpc P).prodMk h.continuous))
  have hv : Continuous fun ω => 𝔈 ((euclideanCliffordCoordinateEquiv (a + b)).symm (h ω)) := by
    simpa using h.continuous
  funext T
  rw [show (∫ ω, coordPairing a b (𝔈 (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω)))
      (h ω) ∂sphereMeasure a) T = ContinuousLinearMap.proj (R := ℝ) T (∫ ω, coordPairing a b
      (𝔈 (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω))) (h ω) ∂sphereMeasure a)
      from rfl, ← (ContinuousLinearMap.proj (R := ℝ) T).integral_comp_comm hint]
  set P' := polynomialRightMul (euclideanCliffordMonomial (a + b) T) P with hP'
  have hP'k : IsXDegree k P' := by
    rw [IsXDegree, hP', blockProjection_polynomialRightMul ha hb, hP]
  have hin := inner_xSphereContinuousL2 (hpc P') hv
  have hmem : xSphereContinuousL2 a b ⟨_, hpc P'⟩ ∈ xSphereDegreeL2 a b k := by
    refine Submodule.le_topologicalClosure _ ?_
    rw [← xSphereDegreeSpace_eq ha hb k hρ y]
    refine ⟨P', ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, hP'k]
    rfl
  have h0 := Submodule.inner_right_of_mem_orthogonal hmem hh
  have hh' : (⟨_, hv⟩ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) = h := by
    ext ω; simp
  rw [hh', h0] at hin
  rw [Pi.zero_apply, hin, ← (scalarCoordL (a + b)).integral_comp_comm]
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    obtain ⟨q, hq⟩ := (euclideanCliffordCoordinateEquiv (a + b)).surjective (h ω)
    simp only [ContinuousLinearMap.proj_apply, ← hq, coordPairing_apply,
      euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord, LinearEquiv.symm_apply_apply,
      hP', cliffordPolynomialRealize_polynomialRightMul, cliffordConj_mul, mul_assoc]
    simp [scalarCoordL]
  · exact integrable_sphere_of_continuous (by
      have hmul : Continuous (cliffordCoordinateMul (n := a + b)) :=
        LinearMap.continuous_of_finiteDimensional _
      refine ((hmul.comp ((cliffordConjCoordinates (a + b)).continuous.comp (hpc P'))).clm_apply
        hv).congr fun ω => ?_
      simp only [Function.comp_apply, cliffordConjCoordinates_apply]
      rw [cliffordCoordinateMul_apply])

/-! ## `∂_x (f − f_k)` on the spheres `{(ρω, y)}` -/

theorem xEmbed_single (l : Fin a) :
    xEmbed a b (EuclideanSpace.single l 1) = standardBasisVector (Fin.castAdd b l) := by
  rw [xEmbed_eq_sum]
  simp [PiLp.single_apply, ite_smul]

theorem axialXPart_xSlice (y : EuclideanPoint b) (x : EuclideanSpace ℝ (Fin a)) :
    axialXPart (xSlice y x) = x := by
  ext i
  simp [axialXPart, xSlice]

/-- **`∂_x` on a slice**: `[∂_x F](x, y) = ∑_l e_l ∂_{x_l} F(·, y)`, in coordinates. -/
theorem coords_smoothBlockDirac_xSlice
    {F : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a))
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) (xSlice y x)) :
    𝔈 (smoothBlockDirac (firstBlock a b) F (xSlice y x)) =
      ∑ l : Fin a, (𝔐 l) (fderiv ℝ (cliffordCoordinates F ∘ xSlice y) x
        (EuclideanSpace.single l 1)) := by
  rw [(hF.hasFDerivAt.comp x (hasFDerivAt_xSlice y x)).fderiv, smoothBlockDirac, firstBlock,
    Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousLinearMap.comp_apply, xEmbed_single,
    ← cliffordCoordinates_smoothPartial_apply _ _ _ hF, Fin.castAddEmb_apply,
    cliffordCoordinates_apply,
    ← (euclideanCliffordCoordinateEquiv (a + b)).apply_symm_apply
      ((euclideanCliffordCoordinateEquiv (a + b)) (smoothPartial (Fin.castAdd b l) F (xSlice y x))),
    LinearEquiv.symm_apply_apply, coordMulLeft_apply]

/-- `f_k` on a sphere `{(ρω, y)}`, `ρ > 0`, is the representative of `D(k) f(ρ ·, y)`. -/
theorem offAxisGeneralizedTaylorFunction_xSpherePoint (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanPoint b) (ω : unitSphere a) :
    𝔈 (offAxisGeneralizedTaylorFunction ha hb f k (xSpherePoint ρ y ω)) =
      xSphereDegreeRep ha hb k (xSphereFunctionL2 f ρ y) ω := by
  have h1 : ‖axialXPart (xSpherePoint ρ y ω)‖ ≠ 0 := by
    rw [norm_axialXPart_xSpherePoint hρ]; exact hρ.ne'
  have hω : (⟨‖axialXPart (xSpherePoint ρ y ω)‖⁻¹ • axialXPart (xSpherePoint ρ y ω),
      mem_sphere_zero_iff_norm.2 (norm_inv_smul_axialXPart h1)⟩ : unitSphere a) = ω := by
    ext1
    change ‖axialXPart (xSpherePoint ρ y ω)‖⁻¹ • axialXPart (xSpherePoint ρ y ω) = _
    rw [norm_axialXPart_xSpherePoint hρ, axialXPart_xSpherePoint, inv_smul_smul₀ hρ.ne']
  rw [offAxisGeneralizedTaylorFunction]
  simp only [ne_eq, h1, not_false_eq_true, ↓reduceDIte, LinearEquiv.apply_symm_apply]
  rw [hω]
  simp only [norm_axialXPart_xSpherePoint hρ, axialYPart_xSpherePoint]

/-- **`∂_x (f − f_k)` is orthogonal to `T_k` on every sphere `{(ρω, y)}`** of `Ω`, `ρ > 0`
([DSS92, II.5.2, p. 269], the second fact behind the commutation of `D(k)` with `∂_x`): for `f`
with `C^∞` coordinates on an open `Ω` whose spheres `{(|x|ω, y)}` stay in it and `Q ∈ T_k`,
`∫ Q̄(ρω, y) ∂_x(f − f_k)(ρω, y) dσ = 0`. On every nearby sphere `f − f_k ⊥ T_k`
(`integral_coordPairing_eq_zero_of_mem_orthogonal`), and `∂_x` keeps this orthogonality
(`integral_coordPairing_dirac_eq_zero`). -/
theorem integral_coordPairing_smoothBlockDirac_sub_eq_zero (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
    (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {y : EuclideanPoint b} (hS : (ρ, y) ∈ xSphereParams a Ω)
    {Q : CliffordPolynomial (a + b)} (hQ : IsXDegree k Q) :
    ∫ ω, coordPairing a b (𝔈 (cliffordPolynomialRealize (a + b) Q (xSpherePoint ρ y ω)))
      (𝔈 (smoothBlockDirac (firstBlock a b)
        (fun w => f w - offAxisGeneralizedTaylorFunction ha hb f k w) (xSpherePoint ρ y ω)))
      ∂sphereMeasure a = 0 := by
  set F : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
    fun w => f w - offAxisGeneralizedTaylorFunction ha hb f k w with hFdef
  obtain ⟨Ω', hΩ'def⟩ : ∃ Ω' : Set (EuclideanPoint (a + b)),
      Ω' = {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} := ⟨_, rfl⟩
  have hΩ' : IsOpen Ω' :=
    hΩ'def ▸ hΩ.inter (isOpen_ne_fun continuous_axialXPart.norm continuous_const)
  have hFc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates F) Ω' := by
    have h : cliffordCoordinates F = cliffordCoordinates f -
        cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k) := by
      funext w
      simp [hFdef, cliffordCoordinates, map_sub]
    rw [h, hΩ'def]
    exact (hf.mono fun z hz => hz.1).sub
      (contDiffOn_offAxisGeneralizedTaylorFunction ha hb hΩ hf hsym k)
  obtain ⟨U, hUdef⟩ : ∃ U : Set (EuclideanSpace ℝ (Fin a)), U = {x | xSlice y x ∈ Ω'} :=
    ⟨_, rfl⟩
  have hU : IsOpen U := hUdef ▸ hΩ'.preimage (contDiff_xSlice y).continuous
  have hg : ContDiffOn ℝ 1 (cliffordCoordinates F ∘ xSlice y) U :=
    (hFc.comp (contDiff_xSlice y).contDiffOn fun x hx => by rw [hUdef] at hx; exact hx).of_le
      (by simp)
  have hSU : ∀ ω : unitSphere a, ρ • (ω : EuclideanSpace ℝ (Fin a)) ∈ U := fun ω => by
    rw [hUdef, Set.mem_ofPred_eq, xSlice_smul, hΩ'def]
    exact ⟨hS ω, by rw [norm_axialXPart_xSpherePoint hρ]; exact hρ.ne'⟩
  have hW : {s : ℝ | 0 < s ∧ (s, y) ∈ xSphereParams a Ω} ∈ 𝓝 ρ :=
    (isOpen_Ioi.inter ((isOpen_xSphereParams hΩ).preimage
      (continuous_id.prodMk continuous_const))).mem_nhds ⟨hρ, hS⟩
  have H : ∀ s ∈ {s : ℝ | 0 < s ∧ (s, y) ∈ xSphereParams a Ω},
      ∀ P : CliffordPolynomial (a + b), IsXDegree k P →
      ∫ ω, coordPairing a b (sliceRealize P y (s • (ω : EuclideanSpace ℝ (Fin a))))
        ((cliffordCoordinates F ∘ xSlice y) (s • (ω : EuclideanSpace ℝ (Fin a))))
        ∂sphereMeasure a = 0 := by
    rintro s ⟨hs0, hsS⟩ P hP
    have hcf : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint s y ω)) :=
      hf.continuousOn.comp_continuous (continuous_xSpherePoint s y) hsS
    have hpt : ∀ ω : unitSphere a, 𝔈 (F (xSpherePoint s y ω)) =
        𝔈 (f (xSpherePoint s y ω)) - xSphereDegreeRep ha hb k (xSphereFunctionL2 f s y) ω :=
      fun ω => by
        rw [hFdef, map_sub, offAxisGeneralizedTaylorFunction_xSpherePoint ha hb f k hs0]
    have hcF : Continuous fun ω : unitSphere a => 𝔈 (F (xSpherePoint s y ω)) :=
      (hcf.sub (xSphereDegreeRep ha hb k (xSphereFunctionL2 f s y)).continuous).congr
        fun ω => (hpt ω).symm
    have hh : xSphereContinuousL2 a b ⟨_, hcF⟩ ∈ (xSphereDegreeL2 a b k)ᗮ := by
      have he : (⟨_, hcF⟩ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) =
          ⟨_, hcf⟩ - xSphereDegreeRep ha hb k (xSphereFunctionL2 f s y) := by
        ext1 ω; exact hpt ω
      rw [he, map_sub, xSphereContinuousL2_xSphereDegreeRep,
        ← xSphereFunctionL2_of_continuous hcf]
      exact (xSphereDegreeL2 a b k).sub_starProjection_mem_orthogonal _
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
      (integral_coordPairing_eq_zero_of_mem_orthogonal ha hb hh hs0.ne' y hP)
    simp only [sliceRealize, Function.comp_apply, xSlice_smul, cliffordCoordinates_apply,
      ContinuousMap.coe_mk]
  have hmain := integral_coordPairing_dirac_eq_zero ha hb y hU hg hρ.ne' hSU hW H hQ
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) hmain
  have hd : DifferentiableAt ℝ (cliffordCoordinates F)
      (xSlice y (ρ • (ω : EuclideanSpace ℝ (Fin a)))) := by
    have hmem := hSU ω
    rw [hUdef] at hmem
    exact (hFc.contDiffAt (hΩ'.mem_nhds hmem)).differentiableAt (by simp)
  simp only
  rw [← xSlice_smul, coords_smoothBlockDirac_xSlice y _ hd]
  rfl

/-! ## `∂_x f_k = (∂_x f)_k` off the axis -/

theorem coords_smoothBlockDirac_eq_sum (S : Finset (Fin (a + b)))
    {F : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {w : EuclideanPoint (a + b)}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) w) :
    𝔈 (smoothBlockDirac S F w) = ∑ i ∈ S, coordMulLeft (euclideanCliffordGenerator i)
      (fderiv ℝ (cliffordCoordinates F) w (standardBasisVector i)) := by
  rw [smoothBlockDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cliffordCoordinates_smoothPartial_apply _ _ _ hF, cliffordCoordinates_apply,
    coordMulLeft_apply]

theorem continuousOn_coords_smoothBlockDirac (S : Finset (Fin (a + b)))
    {F : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {V : Set (EuclideanPoint (a + b))} (hV : IsOpen V)
    (hF : ContDiffOn ℝ 1 (cliffordCoordinates F) V) :
    ContinuousOn (fun w => 𝔈 (smoothBlockDirac S F w)) V := by
  have hc : ContinuousOn (fun w => ∑ i ∈ S, coordMulLeft (euclideanCliffordGenerator i)
      (fderiv ℝ (cliffordCoordinates F) w (standardBasisVector i))) V :=
    continuousOn_finsetSum _ fun i _ => (coordMulLeft _).continuous.comp_continuousOn
      ((hF.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)
  exact hc.congr fun w hw => coords_smoothBlockDirac_eq_sum S
    ((hF.contDiffAt (hV.mem_nhds hw)).differentiableAt one_ne_zero)

theorem coords_smoothBlockDirac_sub (S : Finset (Fin (a + b)))
    {F G : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {w : EuclideanPoint (a + b)}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) w)
    (hG : DifferentiableAt ℝ (cliffordCoordinates G) w) :
    𝔈 (smoothBlockDirac S (fun v => F v - G v) w) =
      𝔈 (smoothBlockDirac S F w) - 𝔈 (smoothBlockDirac S G w) := by
  have h : cliffordCoordinates (fun v => F v - G v) =
      cliffordCoordinates F - cliffordCoordinates G := by
    funext v
    simp [cliffordCoordinates, map_sub]
  have hFG : DifferentiableAt ℝ (cliffordCoordinates (fun v => F v - G v)) w := by
    rw [h]; exact hF.sub hG
  rw [coords_smoothBlockDirac_eq_sum S hFG, coords_smoothBlockDirac_eq_sum S hF,
    coords_smoothBlockDirac_eq_sum S hG, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, fderiv_sub hF hG, sub_apply, map_sub]

/-- **`∂_x f_k = (∂_x f)_k` off the axis** ([DSS92, II.5.2, p. 269], the half `∂_x` of the
commutation of `D(k)` with `∂_x + ∂_y`): for `f` with `C^∞` coordinates on an open `Ω` whose
spheres `{(|x|ω, y)}` stay in it, `∂_x f_k = (∂_x f)_k` at every point of `Ω` off the axis. On the
sphere through the point, `∂_x f_k` is of degree `k` (`smoothBlockDirac_offAxis_mem_xSphereDegreeC`)
and `∂_x f − ∂_x f_k = ∂_x (f − f_k)` is orthogonal to the space of degree `k`
(`integral_coordPairing_smoothBlockDirac_sub_eq_zero`), so `∂_x f_k` represents
`D(k) ∂_x f(ρ ·, y)`. -/
theorem smoothBlockDirac_offAxisGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
    (k : ℕ) {z : EuclideanPoint (a + b)} (hz : z ∈ Ω) (hx : ‖axialXPart z‖ ≠ 0) :
    smoothBlockDirac (firstBlock a b) (offAxisGeneralizedTaylorFunction ha hb f k) z =
      offAxisGeneralizedTaylorFunction ha hb (smoothBlockDirac (firstBlock a b) f) k z := by
  set ρ := ‖axialXPart z‖ with hρdef
  set y := axialYPart z with hydef
  have hρ : 0 < ρ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have hS : (ρ, y) ∈ xSphereParams a Ω := hsym z hz
  obtain ⟨Ω', hΩ'def⟩ : ∃ Ω' : Set (EuclideanPoint (a + b)),
      Ω' = {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} := ⟨_, rfl⟩
  have hΩ' : IsOpen Ω' :=
    hΩ'def ▸ hΩ.inter (isOpen_ne_fun continuous_axialXPart.norm continuous_const)
  have hfk : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k)) Ω' := by
    rw [hΩ'def]; exact contDiffOn_offAxisGeneralizedTaylorFunction ha hb hΩ hf hsym k
  have hmem : ∀ ω : unitSphere a, xSpherePoint ρ y ω ∈ Ω' := fun ω => by
    rw [hΩ'def]
    exact ⟨hS ω, by rw [norm_axialXPart_xSpherePoint hρ]; exact hρ.ne'⟩
  have hdf : ∀ ω : unitSphere a, DifferentiableAt ℝ (cliffordCoordinates f)
      (xSpherePoint ρ y ω) := fun ω =>
    (hf.contDiffAt (hΩ.mem_nhds (hS ω))).differentiableAt (by simp)
  have hdfk : ∀ ω : unitSphere a, DifferentiableAt ℝ
      (cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k))
      (xSpherePoint ρ y ω) := fun ω =>
    (hfk.contDiffAt (hΩ'.mem_nhds (hmem ω))).differentiableAt (by simp)
  obtain ⟨F, hFmem, hF⟩ := smoothBlockDirac_offAxis_mem_xSphereDegreeC ha hb hΩ hf hsym k hρ hS
  have cf : Continuous fun ω : unitSphere a =>
      𝔈 (smoothBlockDirac (firstBlock a b) f (xSpherePoint ρ y ω)) :=
    (continuousOn_coords_smoothBlockDirac _ hΩ (hf.of_le (by simp))).comp_continuous
      (continuous_xSpherePoint ρ y) hS
  set h : C(unitSphere a, EuclideanCliffordCoordinates (a + b)) := ⟨_, cf⟩ - F with hhdef
  have hpt : ∀ ω, h ω = 𝔈 (smoothBlockDirac (firstBlock a b)
      (fun w => f w - offAxisGeneralizedTaylorFunction ha hb f k w) (xSpherePoint ρ y ω)) :=
    fun ω => by
      rw [coords_smoothBlockDirac_sub _ (hdf ω) (hdfk ω), hhdef, ContinuousMap.sub_apply, hF]
      rfl
  -- `[h] ⊥` the space of degree `k`
  have hhv : Continuous fun ω => 𝔈 ((euclideanCliffordCoordinateEquiv (a + b)).symm (h ω)) := by
    simpa using h.continuous
  have hh : xSphereContinuousL2 a b h ∈ (xSphereDegreeL2 a b k)ᗮ := by
    rw [xSphereDegreeL2_eq ha hb k, ← xSphereDegreeSpace_eq ha hb k hρ.ne' y,
      Submodule.mem_orthogonal]
    rintro _ ⟨P, rfl⟩
    have hP : IsXDegree k (blockProjection (twoBlocks a b) 0 k P) :=
      polyaxialProjection_idem (singleBlock_disjoint (twoBlocks a b 0))
        (fun _ => twoBlocks_nonempty ha hb 0) _ P
    have hpc : Continuous fun ω : unitSphere a => 𝔈 (cliffordPolynomialRealize (a + b)
        (blockProjection (twoBlocks a b) 0 k P) (xSpherePoint ρ y ω)) :=
      (cliffordPolynomialRealize_smooth _).continuous.comp (continuous_xSpherePoint ρ y)
    have hin := inner_xSphereContinuousL2 hpc hhv
    have hh' : (⟨_, hhv⟩ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) = h := by
      ext ω; simp
    rw [hh'] at hin
    change inner ℝ (xSphereContinuousL2 a b ⟨_, hpc⟩) (xSphereContinuousL2 a b h) = 0
    rw [hin]
    have h0 := integral_coordPairing_smoothBlockDirac_sub_eq_zero ha hb hΩ hf hsym k hρ hS hP
    rw [show (0 : ℝ) = scalarCoordL (a + b) 0 from (map_zero _).symm, ← h0]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← hpt ω, ← coordPairing_apply, LinearEquiv.apply_symm_apply]
  -- `D(k) [∂_x f] = [F]`
  have hFL2 : xSphereContinuousL2 a b F ∈ xSphereDegreeL2 a b k := by
    rw [xSphereDegreeL2_eq ha hb k, ← map_xSphereDegreeC]
    exact Submodule.mem_map_of_mem hFmem
  have hD : xSphereContinuousL2 a b F = xSphereDegreeProjection k
      (xSphereFunctionL2 (smoothBlockDirac (firstBlock a b) f) ρ y) := by
    rw [xSphereFunctionL2_of_continuous cf]
    have he : (⟨_, cf⟩ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) = F + h := by
      rw [hhdef]; abel
    rw [he, map_add, map_add]
    change _ = (xSphereDegreeL2 a b k).starProjection _ +
      (xSphereDegreeL2 a b k).starProjection _
    rw [Submodule.starProjection_eq_self_iff.mpr hFL2,
      ((xSphereDegreeL2 a b k).starProjection_apply_eq_zero_iff).mpr hh, add_zero]
  have hrep := xSphereDegreeRep_eq ha hb k hD
  -- at the point
  have hz' := xSpherePoint_axialXPart hx
  set ω₀ : unitSphere a := ⟨‖axialXPart z‖⁻¹ • axialXPart z, mem_sphere_zero_iff_norm.2
    (norm_inv_smul_axialXPart hx)⟩ with hω₀
  apply (euclideanCliffordCoordinateEquiv (a + b)).injective
  rw [← hz', offAxisGeneralizedTaylorFunction_xSpherePoint ha hb _ k hρ, hrep, hF]

/-! ## Monogenicity of `f_k` off the axis -/

/-- `D = ∂_x + D_y` at a point where the coordinates are differentiable. -/
theorem smoothDirac_eq_smoothBlockDirac_add_yDirac
    (F : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) {w : EuclideanPoint (a + b)}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) w) :
    smoothDirac F w = smoothBlockDirac (firstBlock a b) F w + yDirac F w := by
  rw [smoothDirac, Fin.sum_univ_add, smoothBlockDirac, firstBlock, Finset.sum_map, yDirac]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  congr 1
  apply (euclideanCliffordCoordinateEquiv (a + b)).injective
  rw [yDerivative, LinearEquiv.apply_symm_apply, ← cliffordCoordinates_apply,
    cliffordCoordinates_smoothPartial_apply _ _ _ hF]
  rfl

theorem yDerivative_eq_deriv
    {F : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {w : EuclideanPoint (a + b)}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) w) (j : Fin b) :
    yDerivative F j w = (euclideanCliffordCoordinateEquiv (a + b)).symm
      (deriv (fun t : ℝ => cliffordCoordinates F (w + t • axisYDir a j)) 0) := by
  have hl : HasDerivAt (fun t : ℝ => w + t • axisYDir a j) (axisYDir a j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axisYDir a j)).const_add w
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [yDerivative, ← h.deriv]
  rfl

/-- `f_k` depends only on `f` on the sphere through the point. -/
theorem offAxisGeneralizedTaylorFunction_congr (ha : 0 < a) (hb : 0 < b)
    {F G : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} (k : ℕ)
    {z : EuclideanPoint (a + b)}
    (h : ∀ ω : unitSphere a, F (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω) =
      G (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) :
    offAxisGeneralizedTaylorFunction ha hb F k z =
      offAxisGeneralizedTaylorFunction ha hb G k z := by
  have he : (fun ω : unitSphere a => 𝔈 (F (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω))) =
      fun ω => 𝔈 (G (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) :=
    funext fun ω => by rw [h]
  have hL : xSphereFunctionL2 F ‖axialXPart z‖ (axialYPart z) =
      xSphereFunctionL2 G ‖axialXPart z‖ (axialYPart z) := by
    unfold xSphereFunctionL2; rw [he]
  simp only [offAxisGeneralizedTaylorFunction, hL]

theorem offAxisGeneralizedTaylorFunction_add (ha : 0 < a) (hb : 0 < b)
    (F G : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    {z : EuclideanPoint (a + b)} (hx : ‖axialXPart z‖ ≠ 0)
    (hF : Continuous fun ω : unitSphere a =>
      𝔈 (F (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)))
    (hG : Continuous fun ω : unitSphere a =>
      𝔈 (G (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω))) :
    offAxisGeneralizedTaylorFunction ha hb (fun w => F w + G w) k z =
      offAxisGeneralizedTaylorFunction ha hb F k z +
        offAxisGeneralizedTaylorFunction ha hb G k z := by
  have h := offAxisGeneralizedTaylorFunction_sum ha hb Finset.univ ![F, G] k hx
    (fun i => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

theorem offAxisGeneralizedTaylorFunction_zero (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    {z : EuclideanPoint (a + b)} (hx : ‖axialXPart z‖ ≠ 0) :
    offAxisGeneralizedTaylorFunction ha hb (fun _ => 0) k z = 0 := by
  have hc : Continuous fun ω : unitSphere a =>
      𝔈 ((fun _ : EuclideanPoint (a + b) => (0 : EuclideanCliffordAlgebra (a + b)))
        (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) := by
    simpa only [map_zero] using continuous_const
  have h := offAxisGeneralizedTaylorFunction_add ha hb (fun _ => 0) (fun _ => 0) k hx hc hc
  simp only [add_zero] at h
  exact add_eq_left.mp h.symm

/-- **`f_k` is monogenic off the axis** ([DSS92, II.5.2, p. 269]): for `f` monogenic on an open
`Ω` whose spheres `{(|x|ω, y)}` stay in it, `D f_k = 0` at every point of `Ω` off the axis:
`D f_k = ∂_x f_k + D_y f_k = (∂_x f)_k + (D_y f)_k = (D f)_k = 0`
(`smoothBlockDirac_offAxisGeneralizedTaylorFunction`, `yDirac_offAxisGeneralizedTaylorFunction`). -/
theorem smoothDirac_offAxisGeneralizedTaylorFunction_eq_zero (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
    (k : ℕ) {z : EuclideanPoint (a + b)} (hz : z ∈ Ω) (hx : ‖axialXPart z‖ ≠ 0) :
    smoothDirac (offAxisGeneralizedTaylorFunction ha hb f k) z = 0 := by
  have hf' := contDiffOn_cliffordCoordinates_of_monogenic (by omega) hΩ hf hD
  have hΩ' : IsOpen {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} :=
    hΩ.inter (isOpen_ne_fun continuous_axialXPart.norm continuous_const)
  have hfk := contDiffOn_offAxisGeneralizedTaylorFunction ha hb hΩ hf' hsym k
  have hdk : DifferentiableAt ℝ (cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k))
      z := (hfk.contDiffAt (hΩ'.mem_nhds ⟨hz, hx⟩)).differentiableAt (by simp)
  have hdf : ∀ w ∈ Ω, DifferentiableAt ℝ (cliffordCoordinates f) w := fun w hw =>
    (hf'.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hS := hsym z hz
  -- continuity of `∂_x f` and `D_y f` on the sphere
  have cx : Continuous fun ω : unitSphere a =>
      𝔈 (smoothBlockDirac (firstBlock a b) f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) :=
    (continuousOn_coords_smoothBlockDirac _ hΩ (hf'.of_le (by simp))).comp_continuous
      (continuous_xSpherePoint _ _) hS
  have hyx : ∀ w ∈ Ω, 𝔈 (yDirac f w) = 𝔈 (smoothDirac f w) -
      𝔈 (smoothBlockDirac (firstBlock a b) f w) := fun w hw => by
    rw [smoothDirac_eq_smoothBlockDirac_add_yDirac f (hdf w hw), map_add]; abel
  have cy : Continuous fun ω : unitSphere a =>
      𝔈 (yDirac f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) := by
    refine ((continuous_const (y := (0 : EuclideanCliffordCoordinates (a + b)))).sub cx).congr
      fun ω => ?_
    rw [hyx _ (hS ω), hD (hS ω)]
    simp
  -- the computation
  rw [smoothDirac_eq_smoothBlockDirac_add_yDirac _ hdk,
    smoothBlockDirac_offAxisGeneralizedTaylorFunction ha hb hΩ hf' hsym k hz hx]
  have hy : yDirac (offAxisGeneralizedTaylorFunction ha hb f k) z =
      offAxisGeneralizedTaylorFunction ha hb (yDirac f) k z := by
    rw [← yDirac_offAxisGeneralizedTaylorFunction ha hb hΩ hf' hsym k hz hx, yDirac]
    simp only [yDerivative_eq_deriv hdk]
  rw [hy, ← offAxisGeneralizedTaylorFunction_add ha hb _ _ k hx cx cy,
    offAxisGeneralizedTaylorFunction_congr ha hb (G := fun _ => 0) k fun ω => ?_,
    offAxisGeneralizedTaylorFunction_zero ha hb k hx]
  rw [← smoothDirac_eq_smoothBlockDirac_add_yDirac f (hdf _ (hS ω))]
  exact hD (hS ω)

end CliffordAnalysis
