/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereXCommute
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# `Γ_x` on the spheres `{(ρω, y)}` and the decay of `D(k)`

For `ℝ^{a+b} = ℝ^a × ℝ^b`: the spherical Dirac operator `Γ_x` of the block `x`, on functions of `x`
with values in `Cl_{0,a+b}`, `y` fixed, is symmetric for the pairing `[p̄ q]` on the spheres of
`ℝ^a`, and `Γ_x (Γ_x − (a − 1))` is `k (k + a − 1)` on `T_k`; so `D(k)` of a smooth function
decays faster than every power of `k` ([DSS92, II.2.3.4, (2.7), p. 238; II.5.2, p. 269], the
argument of [BDS82, 28.9 (ii′), p. 221] on the spheres `{(ρω, y)}`).

* `xCasimir`, `xCasimir_of_isXDegree` — **`Γ_x (Γ_x − (a − 1)) = k (k + a − 1)` on `T_k`**: `Γ_x`
  is `−k` on `r^{2i} P` and `k + a − 1` on `r^{2i} x P`, `P ∈ M⁺(k)`.
* `sliceGamma`, `sliceGamma_sliceRealize` — `Γ_x g = −½ ∑_{i,j} eᵢ e_j L_{ij} g` on functions of
  `x`; on a polynomial of the slice it is the polynomial `Γ_x = −x ∂_x − E_x`.
* `coordPairing_cliffordCoordMulLeft_two`, `integral_coordPairing_sliceGamma` — **`Γ_x` is symmetric**:
  `∫ [(Γ_x v)‾ w] dσ = ∫ [v̄ Γ_x w] dσ` for `v`, `w` of class `C¹` near the sphere.
* `sliceCasimir`, `integral_coordPairing_sliceCasimir_iterate`,
  `sliceCasimir_iterate_sliceRealize` — the same for the powers of `Γ_x (Γ_x − (a − 1))`.
* `norm_xSphereDegreeProjection_mul_le` — **the decay of `D(k)`**:
  `‖D(k)[g(ρ ·)]‖ (k (k + a − 1))^s ≤ ‖[(Γ_x (Γ_x − (a − 1)))^s g (ρ ·)]‖`.
* `exists_norm_sphereGeneralizedTaylorFunction_mul_le` — for `f` smooth on `Ω`,
  `‖f_k(ρ ·, y)‖ (k (k + a − 1))^s` is bounded in `k` on every sphere `{(ρω, y)}` of `Ω`.

## Deviations from the source

The source reads the decay through the eigenvalues of `Γ_ω` on `L₂(S^{a−1})`; here only the
symmetry of `Γ_x` on smooth functions and its eigenvalues on `T_k` are used, through the operator
`Γ_x (Γ_x − (a − 1))`, which has the single eigenvalue `k (k + a − 1)` on the whole space of
degree `k`. The bound is in `L₂`; a pointwise bound for the space of degree `k` is not proved
here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

local notation "𝔐" l => cliffordCoordMulLeft (euclideanCliffordGenerator (Fin.castAdd b l))

/-! ## `Γ_x (Γ_x − (a − 1))` on `T_k` -/

theorem card_firstBlock : (firstBlock a b).card = a := by
  simp [firstBlock]

/-- The operator `Γ_x (Γ_x − (a − 1))` on polynomials, `Γ_x` the spherical Dirac operator of the
block `x`. -/
def xCasimir (a b : ℕ) : CliffordPolynomial (a + b) →ₗ[ℝ] CliffordPolynomial (a + b) :=
  blockAngular (firstBlock a b) ∘ₗ blockAngular (firstBlock a b) -
    ((a : ℝ) - 1) • blockAngular (firstBlock a b)

/-- **`Γ_x (Γ_x − (a − 1)) = k (k + a − 1)` on `T_k`** ([DSS92, II.2.3.4, (2.7), p. 238]): `Γ_x`
is `−k` on the pieces `r^{2i} P`, `P ∈ M⁺(k)`, and `k + a − 1` on the pieces `r^{2i} x P`. -/
theorem xCasimir_of_isXDegree (ha : 0 < a) (hb : 0 < b) {k : ℕ} {Q : CliffordPolynomial (a + b)}
    (hQ : IsXDegree k Q) :
    xCasimir a b Q = ((k : ℝ) * (k + a - 1)) • Q := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hne : ∀ _ : Fin 1, (twoBlocks a b 0).Nonempty := fun _ => twoBlocks_nonempty ha hb 0
  have hcomm : ∀ P, blockProjection (twoBlocks a b) 0 k (xCasimir a b P) =
      xCasimir a b (blockProjection (twoBlocks a b) 0 k P) := fun P => by
    have h1 : ∀ P, blockProjection (twoBlocks a b) 0 k (blockAngular (firstBlock a b) P) =
        blockAngular (firstBlock a b) (blockProjection (twoBlocks a b) 0 k P) := fun P =>
      polyaxialProjection_blockAngular hdisj hne _ 0 P
    simp only [xCasimir, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_sub, map_smul, h1]
  rw [← hQ, ← hcomm]
  refine polyaxialFischer_induction hdisj hne (motive := fun P =>
    blockProjection (twoBlocks a b) 0 k (xCasimir a b P) =
      ((k : ℝ) * (k + a - 1)) • blockProjection (twoBlocks a b) 0 k P)
    (fun i s l F hF => ?_) (by simp) (fun P R hP hR => by
      rw [map_add, map_add, hP, hR, map_add, smul_add]) Q
  have hA := blockAngular_polyaxialFischerPiece hdisj l (fun j => (hF j).1) (fun j => (hF j).2)
    i s 0
  have h20 : twoBlocks a b 0 = firstBlock a b := rfl
  simp only [h20] at hA
  have hX : xCasimir a b (polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s F) =
      ((l 0 : ℝ) * (l 0 + a - 1)) •
        polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s F := by
    simp only [xCasimir, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, h20]
    rw [hA, LinearMap.map_smul_of_tower, hA, smul_smul, smul_smul, ← sub_smul, card_firstBlock]
    congr 1
    rcases Bool.eq_false_or_eq_true (s 0) with h | h <;> simp [h] <;> ring
  rw [hX, LinearMap.map_smul_of_tower]
  simp only [blockProjection]
  rw [polyaxialProjection_piece hdisj hne _ l i s hF]
  split_ifs with hl
  · have : l 0 = k := congrFun hl 0
    rw [this]
  · simp

/-! ## `Γ_x` on functions of `x`, `y` fixed -/

theorem cliffordCoordMulLeft_generator_generator (i j : Fin a) (v : EuclideanCliffordCoordinates (a + b)) :
    (𝔐 j) ((𝔐 i) v) = -(𝔐 i) ((𝔐 j) v) - (if i = j then (2 : ℝ) • v else 0) := by
  obtain ⟨p, rfl⟩ := (euclideanCliffordCoordinateEquiv (a + b)).surjective v
  simp only [cliffordCoordMulLeft_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← mul_assoc, euclideanCliffordGenerator_sq]
    rw [← map_neg, ← map_smul, ← map_sub]
    congr 1
    rw [two_smul]; noncomm_ring
  · have h := euclideanCliffordGenerator_anticommute (n := a + b)
      (i := Fin.castAdd b i) (j := Fin.castAdd b j) (fun h => hij (Fin.castAdd_inj.mp h))
    simp only [hij, ↓reduceIte, sub_zero, ← map_neg]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← neg_mul]
    congr 1
    exact eq_neg_of_add_eq_zero_right h

@[deprecated (since := "2026-11-18")] alias coordMulLeft_generator_generator :=
  cliffordCoordMulLeft_generator_generator

/-- **The spherical Dirac operator `Γ_x` on functions of `x`**:
`Γ_x g = −½ ∑_{i,j} eᵢ e_j L_{ij} g`, `L_{ij} = xᵢ ∂_j − x_j ∂ᵢ` ([DSS92, II.1.12.1, eq. (1.39)(iv),
p. 215]). -/
def sliceGamma (g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b))
    (x : EuclideanSpace ℝ (Fin a)) : EuclideanCliffordCoordinates (a + b) :=
  -((1 : ℝ) / 2) • ∑ i : Fin a, ∑ j : Fin a,
    (𝔐 i) ((𝔐 j) (fderiv ℝ g x (angularField i j x)))

theorem sliceRealize_neg (P : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) : sliceRealize (-P) y x = -sliceRealize P y x := by
  simp [sliceRealize, map_neg]

/-- **`Γ_x` of a polynomial on the slice is the slice of `Γ_x P`**: `−x ∂_x − E_x = Γ_x`. -/
theorem sliceGamma_sliceRealize (Q : CliffordPolynomial (a + b)) (y : EuclideanPoint b)
    (x : EuclideanSpace ℝ (Fin a)) :
    sliceGamma (sliceRealize Q y) x =
      sliceRealize (blockAngular (firstBlock a b) Q) y x := by
  set D : Fin a → EuclideanCliffordCoordinates (a + b) := fun m =>
    sliceRealize (polynomialPartialDerivative (Fin.castAdd b m) Q) y x with hD
  have hL : ∀ i j : Fin a, fderiv ℝ (sliceRealize Q y) x (angularField i j x) =
      x i • D j - x j • D i := fun i j => by
    rw [fderiv_sliceRealize]
    simp [hD, angularField, PiLp.single_apply, sub_smul, Finset.sum_sub_distrib, ite_smul]
  have hT2 : ∑ i : Fin a, ∑ j : Fin a, x j • (𝔐 i) ((𝔐 j) (D i)) =
      -(∑ i : Fin a, ∑ j : Fin a, x i • (𝔐 i) ((𝔐 j) (D j))) -
        (2 : ℝ) • ∑ i : Fin a, x i • D i := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun v => x i • v) (cliffordCoordMulLeft_generator_generator i j (D j))]
    simp only [smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, smul_ite,
      smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.smul_sum, smul_smul,
      mul_comm]
  rw [sliceGamma, blockAngular_apply, sliceRealize_sub, sliceRealize_neg,
    sliceRealize_blockPosition, sliceRealize_blockEuler, sliceRealize_blockDirac]
  simp only [hL, map_sub, map_smul, Finset.sum_sub_distrib, hT2, map_sum, Finset.smul_sum]
  simp only [hD, ← Finset.smul_sum]
  module

theorem angularField_swap (i j : Fin a) (x : EuclideanSpace ℝ (Fin a)) :
    angularField j i x = -angularField i j x := by
  simp only [angularField]; abel

/-- `eᵢ e_j` is adjoint to `e_j eᵢ` for the pairing `[p̄ q]`. -/
theorem coordPairing_cliffordCoordMulLeft_two (i j : Fin a) (p q : EuclideanCliffordCoordinates (a + b)) :
    coordPairing a b ((𝔐 i) ((𝔐 j) p)) q = coordPairing a b p ((𝔐 j) ((𝔐 i) q)) := by
  rw [← neg_neg (coordPairing a b ((𝔐 i) ((𝔐 j) p)) q),
    ← coordPairing_cliffordCoordMulLeft_generator, ← coordPairing_cliffordCoordMulLeft_generator]

@[deprecated (since := "2026-11-18")] alias coordPairing_coordMulLeft_two :=
  coordPairing_cliffordCoordMulLeft_two

theorem contDiffOn_sliceGamma {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sliceGamma g) U := by
  have hd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) U :=
    hg.fderiv_of_isOpen hU (by simp)
  have hA : ∀ i j : Fin a, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (angularField (n := a) i j) :=
    fun i j => by unfold angularField; fun_prop
  unfold sliceGamma
  apply ContDiffOn.const_smul
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact ((𝔐 i).contDiff.comp_contDiffOn ((𝔐 j).contDiff.comp_contDiffOn
    (hd.clm_apply (hA i j).contDiffOn)))

/-- **`Γ_x` is symmetric for the pairing on the spheres of `ℝ^a`** ([DSS92, II.1.12; BDS82,
28.9 (ii′), p. 221]): for `v`, `w` of class `C¹` near the sphere of radius `r`,
`∫ [(Γ_x v)‾ w] dσ = ∫ [v̄ Γ_x w] dσ`; `eᵢ e_j` is adjoint to `e_j eᵢ` and `L_{ij}` is skew. -/
theorem integral_coordPairing_sliceGamma {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {v w : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hv : ContDiffOn ℝ 1 v U) (hw : ContDiffOn ℝ 1 w U) {r : ℝ}
    (hS : ∀ ω : unitSphere a, r • (ω : EuclideanSpace ℝ (Fin a)) ∈ U) :
    ∫ ω, coordPairing a b (sliceGamma v (r • (ω : EuclideanSpace ℝ (Fin a))))
        (w (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a =
      ∫ ω, coordPairing a b (v (r • (ω : EuclideanSpace ℝ (Fin a))))
        (sliceGamma w (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a := by
  have hdv : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hdw : ∀ x ∈ U, DifferentiableAt ℝ w x := fun x hx =>
    (hw.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  set h : Fin a → Fin a → EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b) :=
    fun i j x => coordPairing a b (v x) ((𝔐 j) ((𝔐 i) (w x))) with hhdef
  have hMM : ∀ i j : Fin a, ContDiff ℝ 1 fun q : EuclideanCliffordCoordinates (a + b) =>
      (𝔐 j) ((𝔐 i) q) := fun i j => ((𝔐 j).comp (𝔐 i)).contDiff
  have hh : ∀ i j, ContDiffOn ℝ 1 (h i j) U := fun i j =>
    ((coordPairing a b).contDiff.comp_contDiffOn hv).clm_apply
      ((hMM i j).comp_contDiffOn hw)
  have hderiv : ∀ i j, ∀ x ∈ U, ∀ d, fderiv ℝ (h i j) x d =
      coordPairing a b (fderiv ℝ v x d) ((𝔐 j) ((𝔐 i) (w x))) +
        coordPairing a b (v x) ((𝔐 j) ((𝔐 i) (fderiv ℝ w x d))) := fun i j x hx d => by
    have hw' := (((𝔐 j).comp (𝔐 i)).hasFDerivAt.comp x (hdw x hx).hasFDerivAt)
    have h2 := ((coordPairing a b).hasFDerivAt.comp x (hdv x hx).hasFDerivAt).clm_apply hw'
    rw [show h i j = fun y => ((⇑(coordPairing a b) ∘ v) y)
      ((⇑((𝔐 j).comp (𝔐 i)) ∘ w) y) from rfl, h2.fderiv]
    simp [add_comm]
  -- the pointwise identity
  have hpt : ∀ x ∈ U, coordPairing a b (sliceGamma v x) (w x) -
      coordPairing a b (v x) (sliceGamma w x) =
      -((1 : ℝ) / 2) • ∑ i : Fin a, ∑ j : Fin a, fderiv ℝ (h i j) x (angularField i j x) :=
    fun x hx => by
      simp only [hderiv _ _ x hx, sliceGamma, map_smul, map_sum, smul_apply, sum_apply,
        coordPairing_cliffordCoordMulLeft_two, Finset.sum_add_distrib, smul_add]
      have hswap : ∑ i : Fin a, ∑ j : Fin a,
          coordPairing a b (v x) ((𝔐 i) ((𝔐 j) (fderiv ℝ w x (angularField i j x)))) =
          -∑ i : Fin a, ∑ j : Fin a,
            coordPairing a b (v x) ((𝔐 j) ((𝔐 i) (fderiv ℝ w x (angularField i j x)))) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [angularField_swap i j]
        simp only [map_neg]
      rw [hswap]
      module
  -- integration
  have hsc : Continuous fun ω : unitSphere a => r • (ω : EuclideanSpace ℝ (Fin a)) := by
    fun_prop
  have hAc : ∀ i j : Fin a, Continuous (angularField (n := a) i j) := fun i j => by
    unfold angularField; fun_prop
  have cGam : ∀ g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b),
      ContDiffOn ℝ 1 g U → ContinuousOn (sliceGamma g) U := fun g hg => by
    have hd := hg.continuousOn_fderiv_of_isOpen hU le_rfl
    unfold sliceGamma
    refine ContinuousOn.smul (continuousOn_const (c := -((1 : ℝ) / 2))) ?_
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (𝔐 i).continuous.comp_continuousOn
      ((𝔐 j).continuous.comp_continuousOn (hd.clm_apply (hAc i j).continuousOn))
  have hint : ∀ F : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b),
      ContinuousOn F U → Integrable (fun ω : unitSphere a =>
        F (r • (ω : EuclideanSpace ℝ (Fin a)))) (sphereMeasure a) := fun F hF =>
    integrable_sphere_of_continuousOn hF hS
  have i1 := hint (fun x => coordPairing a b (sliceGamma v x) (w x))
    (((coordPairing a b).continuous.comp_continuousOn (cGam v hv)).clm_apply hw.continuousOn)
  have i2 := hint (fun x => coordPairing a b (v x) (sliceGamma w x))
    (((coordPairing a b).continuous.comp_continuousOn hv.continuousOn).clm_apply (cGam w hw))
  have iD : ∀ i j : Fin a, Integrable (fun ω : unitSphere a =>
      fderiv ℝ (h i j) (r • (ω : EuclideanSpace ℝ (Fin a)))
        (angularField i j (r • (ω : EuclideanSpace ℝ (Fin a))))) (sphereMeasure a) :=
    fun i j => hint (fun x => fderiv ℝ (h i j) x (angularField i j x))
      (((hh i j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply (hAc i j).continuousOn)
  have hzero : ∀ i j : Fin a, ∫ ω, fderiv ℝ (h i j) (r • (ω : EuclideanSpace ℝ (Fin a)))
      (angularField i j (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a = 0 :=
    fun i j => by
      by_cases hij : i = j
      · subst hij; simp [angularField_self]
      · exact integral_fderiv_angularField_eq_zero hU (hh i j) hS hij
  rw [← sub_eq_zero, ← integral_sub i1 i2,
    integral_congr_ae (Eventually.of_forall fun ω => hpt _ (hS ω)), integral_smul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iD i j]
  simp only [integral_finsetSum _ fun j _ => iD _ j, hzero, Finset.sum_const_zero, smul_zero]

/-! ## `Γ_x (Γ_x − (a − 1))` on functions and the decay of `D(k)` -/

/-- `Γ_x (Γ_x − (a − 1))` on functions of `x`. -/
def sliceCasimir (g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)) :
    EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b) :=
  fun x => sliceGamma (sliceGamma g) x - ((a : ℝ) - 1) • sliceGamma g x

theorem contDiffOn_sliceCasimir {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sliceCasimir g) U :=
  (contDiffOn_sliceGamma hU (contDiffOn_sliceGamma hU hg)).sub
    ((contDiffOn_sliceGamma hU hg).const_smul _)

theorem contDiffOn_sliceCasimir_iterate {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) (s : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sliceCasimir^[s] g) U := by
  induction s with
  | zero => exact hg
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_sliceCasimir hU ih

/-- `Γ_x (Γ_x − (a − 1))` is symmetric for the pairing on the spheres of `ℝ^a`. -/
theorem integral_coordPairing_sliceCasimir {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {v w : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v U)
    (hw : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w U) {r : ℝ}
    (hS : ∀ ω : unitSphere a, r • (ω : EuclideanSpace ℝ (Fin a)) ∈ U) :
    ∫ ω, coordPairing a b (sliceCasimir v (r • (ω : EuclideanSpace ℝ (Fin a))))
        (w (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a =
      ∫ ω, coordPairing a b (v (r • (ω : EuclideanSpace ℝ (Fin a))))
        (sliceCasimir w (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a := by
  have h1 : ∀ g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U → ContDiffOn ℝ 1 g U :=
    fun g hg => hg.of_le (by simp)
  have hGv := contDiffOn_sliceGamma hU hv
  have hGw := contDiffOn_sliceGamma hU hw
  have hint : ∀ F G : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U →
      Integrable (fun ω : unitSphere a => coordPairing a b
        (F (r • (ω : EuclideanSpace ℝ (Fin a)))) (G (r • (ω : EuclideanSpace ℝ (Fin a)))))
        (sphereMeasure a) := fun F G hF hG =>
    integrable_sphere_of_continuousOn (F := fun x => coordPairing a b (F x) (G x))
      (((coordPairing a b).continuous.comp_continuousOn hF.continuousOn).clm_apply
        hG.continuousOn) hS
  simp only [sliceCasimir, map_sub, map_smul, sub_apply, smul_apply]
  have i1 : Integrable (fun ω : unitSphere a => ((a : ℝ) - 1) • coordPairing a b
      (sliceGamma v (r • (ω : EuclideanSpace ℝ (Fin a)))) (w (r • (ω : EuclideanSpace ℝ (Fin a)))))
      (sphereMeasure a) := (hint _ _ hGv hw).smul ((a : ℝ) - 1)
  have i2 : Integrable (fun ω : unitSphere a => ((a : ℝ) - 1) • coordPairing a b
      (v (r • (ω : EuclideanSpace ℝ (Fin a)))) (sliceGamma w (r • (ω : EuclideanSpace ℝ (Fin a)))))
      (sphereMeasure a) := (hint _ _ hv hGw).smul ((a : ℝ) - 1)
  rw [integral_sub (hint _ _ (contDiffOn_sliceGamma hU hGv) hw) i1,
    integral_sub (hint _ _ hv (contDiffOn_sliceGamma hU hGw)) i2,
    integral_smul, integral_smul,
    integral_coordPairing_sliceGamma hU (h1 _ hGv) (h1 _ hw) hS,
    integral_coordPairing_sliceGamma hU (h1 _ hv) (h1 _ hGw) hS,
    integral_coordPairing_sliceGamma hU (h1 _ hv) (h1 _ hw) hS]

theorem integral_coordPairing_sliceCasimir_iterate {U : Set (EuclideanSpace ℝ (Fin a))}
    (hU : IsOpen U) {r : ℝ} (hS : ∀ ω : unitSphere a, r • (ω : EuclideanSpace ℝ (Fin a)) ∈ U)
    (s : ℕ) : ∀ {v w : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)},
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v U → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w U →
    ∫ ω, coordPairing a b ((sliceCasimir^[s] v) (r • (ω : EuclideanSpace ℝ (Fin a))))
        (w (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a =
      ∫ ω, coordPairing a b (v (r • (ω : EuclideanSpace ℝ (Fin a))))
        ((sliceCasimir^[s] w) (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a := by
  induction s with
  | zero => intro v w _ _; rfl
  | succ s ih =>
    intro v w hv hw
    rw [Function.iterate_succ_apply, ih (contDiffOn_sliceCasimir hU hv) hw,
      integral_coordPairing_sliceCasimir hU hv (contDiffOn_sliceCasimir_iterate hU hw s) hS,
      ← Function.iterate_succ_apply' sliceCasimir]

theorem sliceGamma_sliceRealize_eq (Q : CliffordPolynomial (a + b)) (y : EuclideanPoint b) :
    sliceGamma (sliceRealize Q y) = sliceRealize (blockAngular (firstBlock a b) Q) y :=
  funext (sliceGamma_sliceRealize Q y)

theorem sliceCasimir_sliceRealize (Q : CliffordPolynomial (a + b)) (y : EuclideanPoint b) :
    sliceCasimir (sliceRealize Q y) = sliceRealize (xCasimir a b Q) y := by
  funext x
  simp only [sliceCasimir, sliceGamma_sliceRealize_eq, xCasimir, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, sliceRealize_sub, sliceRealize_smul]

theorem sliceCasimir_iterate_sliceRealize (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {Q : CliffordPolynomial (a + b)} (hQ : IsXDegree k Q) (y : EuclideanPoint b) (s : ℕ) :
    sliceCasimir^[s] (sliceRealize Q y) =
      sliceRealize ((((k : ℝ) * (k + a - 1)) ^ s) • Q) y := by
  induction s with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_smul]
  | succ s ih =>
    have hQs : IsXDegree k ((((k : ℝ) * (k + a - 1)) ^ s) • Q) := by
      rw [IsXDegree, map_smul, hQ]
    rw [Function.iterate_succ_apply', ih, sliceCasimir_sliceRealize,
      xCasimir_of_isXDegree ha hb hQs, smul_smul, pow_succ, mul_comm]

/-- The inner product of `L₂(S^{a−1}; Cl_{0,a+b})` with a restriction of a polynomial, through
the pairing on the slice. -/
theorem inner_xSphereRestrictCoord (Q : CliffordPolynomial (a + b)) {ρ : ℝ} (y : EuclideanPoint b)
    (G : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) :
    inner ℝ (xSphereContinuousL2 a b (xSphereRestrictCoord ρ y Q)) (xSphereContinuousL2 a b G) =
      scalarCoordL (a + b) (∫ ω, coordPairing a b
        (sliceRealize Q y (ρ • (ω : EuclideanSpace ℝ (Fin a)))) (G ω) ∂sphereMeasure a) := by
  have hpc : Continuous fun ω : unitSphere a =>
      𝔈 (cliffordPolynomialRealize (a + b) Q (xSpherePoint ρ y ω)) :=
    (cliffordPolynomialRealize_smooth Q).continuous.comp (continuous_xSpherePoint ρ y)
  have hv : Continuous fun ω => 𝔈 ((euclideanCliffordCoordinateEquiv (a + b)).symm (G ω)) := by
    simpa using G.continuous
  have h := inner_xSphereContinuousL2 hpc hv
  have hG : (⟨_, hv⟩ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) = G := by
    ext ω; simp
  rw [hG] at h
  change inner ℝ (xSphereContinuousL2 a b ⟨_, hpc⟩) (xSphereContinuousL2 a b G) = _
  rw [h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [sliceRealize, xSlice_smul, ← coordPairing_apply, LinearEquiv.apply_symm_apply]

/-- **The decay of `D(k)`** ([DSS92, II.2.3.4, (2.7), p. 238; BDS82, 28.9 (ii′), p. 221]): for `g`
smooth near the sphere of radius `ρ ≠ 0` of `ℝ^a` and every `s`,
`‖D(k)[g(ρ ·)]‖ (k (k + a − 1))^s ≤ ‖[(Γ_x (Γ_x − (a − 1)))^s g (ρ ·)]‖`: `D(k)[g(ρ ·)]` is the
restriction of a `Q ∈ T_k`, on which `Γ_x (Γ_x − (a − 1)) = k (k + a − 1)`, and the operator is
symmetric. -/
theorem norm_xSphereDegreeProjection_mul_le (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) {ρ : ℝ} (hρ : ρ ≠ 0) (y : EuclideanPoint b)
    (hS : ∀ ω : unitSphere a, ρ • (ω : EuclideanSpace ℝ (Fin a)) ∈ U) (s : ℕ)
    {G G' : C(unitSphere a, EuclideanCliffordCoordinates (a + b))}
    (hG : ∀ ω, G ω = g (ρ • (ω : EuclideanSpace ℝ (Fin a))))
    (hG' : ∀ ω, G' ω = (sliceCasimir^[s] g) (ρ • (ω : EuclideanSpace ℝ (Fin a)))) :
    ‖xSphereDegreeProjection k (xSphereContinuousL2 a b G)‖ * ((k : ℝ) * (k + a - 1)) ^ s ≤
      ‖xSphereContinuousL2 a b G'‖ := by
  set u := xSphereContinuousL2 a b G with hu
  set Pu := xSphereDegreeProjection k u with hPu
  have hlam : 0 ≤ ((k : ℝ) * (k + a - 1)) ^ s := by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    exact pow_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) s
  have hmem : Pu ∈ xSphereDegreeL2 a b k :=
    (xSphereDegreeL2 a b k).starProjection_apply_mem u
  rw [xSphereDegreeL2_eq ha hb k, ← xSphereDegreeSpace_eq ha hb k hρ y] at hmem
  obtain ⟨P, hP⟩ := hmem
  set Q := blockProjection (twoBlocks a b) 0 k P with hQdef
  have hQ : IsXDegree k Q :=
    polyaxialProjection_idem (singleBlock_disjoint (twoBlocks a b 0))
      (fun _ => twoBlocks_nonempty ha hb 0) _ P
  have hPQ : Pu = xSphereContinuousL2 a b (xSphereRestrictCoord ρ y Q) := hP.symm
  -- `‖Pu‖² = ⟪Pu, u⟫`
  have hsq : ‖Pu‖ ^ 2 = inner ℝ Pu u := by
    have h0 : inner ℝ Pu (u - Pu) = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        ((xSphereDegreeL2 a b k).starProjection_apply_mem u)
        ((xSphereDegreeL2 a b k).sub_starProjection_mem_orthogonal u)
    rw [inner_sub_right, sub_eq_zero] at h0
    rw [h0, real_inner_self_eq_norm_sq]
  -- the symmetry
  have hsym : ((k : ℝ) * (k + a - 1)) ^ s * inner ℝ Pu u =
      inner ℝ Pu (xSphereContinuousL2 a b G') := by
    rw [hPQ, inner_xSphereRestrictCoord, inner_xSphereRestrictCoord, ← smul_eq_mul,
      ← map_smul, ← integral_smul]
    congr 1
    have hQs := integral_coordPairing_sliceCasimir_iterate (b := b) hU hS s
      ((contDiff_sliceRealize Q y).contDiffOn) hg
    rw [sliceCasimir_iterate_sliceRealize ha hb hQ y s] at hQs
    simp only [hG, hG']
    rw [← hQs]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [sliceRealize_smul, map_smul, smul_apply]
  have hle := real_inner_le_norm Pu (xSphereContinuousL2 a b G')
  rw [← hsym, ← hsq] at hle
  rcases eq_or_lt_of_le (norm_nonneg Pu) with h | h
  · rw [← h, zero_mul]; exact norm_nonneg _
  · nlinarith

/-- **Rapid decay of `f_k` in `L₂` on every sphere** ([DSS92, II.5.2, p. 269; BDS82, 28.9 (ii′),
p. 221]): for `f` with `C^∞` coordinates on an open `Ω` and a sphere `{(ρω, y)}`, `ρ ≠ 0`, of
`Ω`, for every `s` there is `C` with `‖f_k(ρ ·, y)‖ (k (k + a − 1))^s ≤ C` for all `k`. -/
theorem exists_norm_sphereGeneralizedTaylorFunction_mul_le (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω) {ρ : ℝ} (hρ : ρ ≠ 0)
    {y : EuclideanPoint b} (hS : (ρ, y) ∈ xSphereParams a Ω) (s : ℕ) :
    ∃ C : ℝ, ∀ k : ℕ,
      ‖sphereGeneralizedTaylorFunction f k ρ y‖ * ((k : ℝ) * (k + a - 1)) ^ s ≤ C := by
  obtain ⟨U, hUdef⟩ : ∃ U : Set (EuclideanSpace ℝ (Fin a)), U = {x | xSlice y x ∈ Ω} :=
    ⟨_, rfl⟩
  have hU : IsOpen U := by
    rw [hUdef]; exact hΩ.preimage (contDiff_xSlice y).continuous
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f ∘ xSlice y) U :=
    hf.comp (contDiff_xSlice y).contDiffOn fun x hx => by rw [hUdef] at hx; exact hx
  have hSU : ∀ ω : unitSphere a, ρ • (ω : EuclideanSpace ℝ (Fin a)) ∈ U := fun ω => by
    rw [hUdef, Set.mem_ofPred_eq, xSlice_smul]; exact hS ω
  have hsc : Continuous fun ω : unitSphere a => ρ • (ω : EuclideanSpace ℝ (Fin a)) := by
    fun_prop
  have cG : Continuous fun ω : unitSphere a =>
      (cliffordCoordinates f ∘ xSlice y) (ρ • (ω : EuclideanSpace ℝ (Fin a))) :=
    hg.continuousOn.comp_continuous hsc hSU
  have cG' : Continuous fun ω : unitSphere a =>
      (sliceCasimir^[s] (cliffordCoordinates f ∘ xSlice y)) (ρ • (ω : EuclideanSpace ℝ (Fin a))) :=
    (contDiffOn_sliceCasimir_iterate hU hg s).continuousOn.comp_continuous hsc hSU
  refine ⟨‖xSphereContinuousL2 a b ⟨_, cG'⟩‖, fun k => ?_⟩
  have hcf : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω)) := by
    refine cG.congr fun ω => ?_
    simp [xSlice_smul, cliffordCoordinates_apply]
  have he : xSphereFunctionL2 f ρ y = xSphereContinuousL2 a b ⟨_, cG⟩ := by
    rw [xSphereFunctionL2_of_continuous hcf]
    congr 1
  rw [sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection ha hb f k hρ y, he]
  exact norm_xSphereDegreeProjection_mul_le ha hb k hU hg hρ y hSU s (fun _ => rfl) (fun _ => rfl)

end CliffordAnalysis
