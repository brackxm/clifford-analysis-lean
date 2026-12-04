/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Coefficient.ChainGrade
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.EndpointCoefficientBridge

@[expose] public section

/-!
# The actual Clifford Abel-kernel chain gives the scalar cap coefficient

These statements compute the grade-four coordinate of the explicit ball
Abel kernel, including its three radial denominators and five sphere-area
normalizations. The differential operator uses actual real derivatives.
No identification with a moving-domain Szegő derivative is assumed here.
-/

noncomputable section

open ClassicalAnalysis.SzegoDiagonals

open ClassicalAnalysis

namespace CliffordAnalysis.SzegoDiagonals.ExistingChainCoefficient

open CliffordAnalysis ExistingClifford ExistingChainGrade
open EndpointDifferentiation CapCoefficient FiniteCoefficient

theorem leftShift_const_mul (c q : ℝ) (f : ℝ → ℝ → ℝ) :
    leftShift q (fun x y => c * f x y) = fun x y => c * leftShift q f x y := by
  funext x y
  simp only [leftShift, leftEuler, deriv_const_mul_field]
  ring

theorem rightShift_const_mul (c q : ℝ) (f : ℝ → ℝ → ℝ) :
    rightShift q (fun x y => c * f x y) = fun x y => c * rightShift q f x y := by
  funext x y
  simp only [rightShift, rightEuler, deriv_const_mul_field]
  ring

theorem mixedShift_const_mul (c q : ℝ) (f : ℝ → ℝ → ℝ) :
    mixedShift q (fun x y => c * f x y) = fun x y => c * mixedShift q f x y := by
  funext x y
  simp only [mixedShift, leftEuler, rightEuler, deriv_const_mul_field]
  ring

/-- Pulling a real constant through all four literal Euler factors needs no
additional differentiability premise. -/
theorem fourOperator_const_mul (c q : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    fourOperator q (fun x y z => c * f x y z) x y z =
      c * fourOperator q f x y z := by
  unfold fourOperator
  simp_rw [rightShift_const_mul, mixedShift_const_mul, leftShift_const_mul]

variable {m : ℕ}

/-- The explicit Clifford ball Abel kernel in distance coordinates. On unit
vectors the denominator is `1 - 2*r*dot(u,v) + r^2`. -/
def abelKernel (σ : ℝ) (u v : EuclideanPoint m) (r : ℝ) :
    EuclideanCliffordAlgebra m :=
  (σ⁻¹ * radialDenominator (euclideanNormSq (u - v)) r ^ (-((m : ℝ) / 2))) •
    (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm m) u *
      CliffordAlgebra.ι (euclideanQuadraticForm m) v))

/-- The two constant endpoint factors and three interior Abel kernels of
one ordered four-operator chain. -/
def abelChain (σ : ℝ) (u : Configuration m) (x y z : ℝ) :
    EuclideanCliffordAlgebra m :=
  (σ ^ 2)⁻¹ •
    (abelKernel σ (u 0) (u 1) x * abelKernel σ (u 1) (u 2) y *
      abelKernel σ (u 2) (u 3) z)

theorem distanceSq_eq_normSq_sub (u : Configuration m) (i j : Fin 4) :
    distanceSq u i j = euclideanNormSq (u i - u j) := rfl

theorem radialDenominator_normSq_sub (u v : EuclideanPoint m)
    (hu : euclideanNormSq u = 1) (hv : euclideanNormSq v = 1) (r : ℝ) :
    radialDenominator (euclideanNormSq (u - v)) r =
      1 - 2 * r * (∑ i, u i * v i) + r ^ 2 := by
  have hd : euclideanNormSq (u - v) = 2 - 2 * (∑ i, u i * v i) := by
    simp only [euclideanNormSq, Pi.sub_apply] at hu hv ⊢
    simp_rw [sub_sq, mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, hv]
    ring
  rw [radialDenominator, hd]
  ring

/-- The distance-coordinate kernel is exactly the usual ball-kernel formula
on unit vectors, with the Clifford product in the upstream order. -/
theorem abelKernel_eq_ball_formula (σ : ℝ) (u v : EuclideanPoint m)
    (hu : euclideanNormSq u = 1) (hv : euclideanNormSq v = 1) (r : ℝ) :
    abelKernel σ u v r =
      (σ⁻¹ * (1 - 2 * r * (∑ i, u i * v i) + r ^ 2) ^ (-((m : ℝ) / 2))) •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm m) u *
          CliffordAlgebra.ι (euclideanQuadraticForm m) v)) := by
  rw [abelKernel, radialDenominator_normSq_sub u v hu hv]

theorem gradeFour_abelChain (hm : 4 ≤ m) (σ : ℝ) (u : Configuration m)
    (_hu : ∀ i, euclideanNormSq (u i) = 1) (x y z : ℝ) :
    gradeFourCoefficient m hm (abelChain σ u x y z) =
      ((firstMinor hm u).det / σ ^ 5) *
        threeEdgeFactor (distanceSq u 0 1) (distanceSq u 1 2)
          (distanceSq u 2 3) ((m : ℝ) / 2) x y z := by
  simp only [abelChain, abelKernel, smul_mul_assoc, mul_smul_comm, smul_smul,
    map_smul, three_edge_gradeFour_configuration_unrestricted hm u x y z, smul_eq_mul,
    threeEdgeFactor, radialFactor, Real.rpow_one, Real.rpow_zero, one_mul,
    distanceSq_eq_normSq_sub, div_eq_mul_inv]
  unfold CapCoefficient.firstMinor
  ring

/-- The grade-four coordinate of an actual explicit Clifford kernel chain,
after all four genuine radial Euler differentiations, is precisely Q_m
times its oriented minor and sphere-area normalization. -/
theorem fourOperator_gradeFour_abelChain (hm : 4 ≤ m) (σ : ℝ)
    (u : Configuration m) (hu : ∀ i, euclideanNormSq (u i) = 1)
    (h01 : u 0 ≠ u 1) (h12 : u 1 ≠ u 2) (h23 : u 2 ≠ u 3) :
    fourOperator ((m : ℝ) - 1)
      (fun x y z => gradeFourCoefficient m hm (abelChain σ u x y z)) 1 1 1 =
      (firstMinor hm u).det *
        chainCoefficient m (distanceSq u 0 1) (distanceSq u 1 2)
          (distanceSq u 2 3) / σ ^ 5 := by
  simp_rw [gradeFour_abelChain hm σ u hu]
  rw [fourOperator_const_mul,
    ← EndpointCoefficientBridge.chainCoefficient_eq_fourOperator m
      (lt_of_le_of_ne (distanceSq_nonneg u 0 1) (Ne.symm (distanceSq_ne_zero h01)))
      (lt_of_le_of_ne (distanceSq_nonneg u 1 2) (Ne.symm (distanceSq_ne_zero h12)))
      (lt_of_le_of_ne (distanceSq_nonneg u 2 3) (Ne.symm (distanceSq_ne_zero h23)))]
  ring

/-- The order `o` as a function `Fin 4 → Fin 4`. -/
def orderFunction (o : Order4) : Fin 4 → Fin 4 :=
  ![o.1, o.2.1, o.2.2.1, o.2.2.2]

/-- The configuration `u` relabeled by the order `o`, `i ↦ u (o i)`. -/
def orderedConfiguration (u : Configuration m) (o : Order4) : Configuration m :=
  fun i => u (orderFunction o i)

set_option maxRecDepth 4096 in
theorem orderFunction_injective : ∀ o ∈ orders, Function.Injective (orderFunction o) := by
  decide

/-- A permutation of `Fin 4` agreeing with the order `o`, built from three transpositions. -/
def orderPerm (o : Order4) : Equiv.Perm (Fin 4) :=
  let p := Equiv.swap 0 o.1
  let q := Equiv.swap 1 (p o.2.1)
  p * q * Equiv.swap 2 (q (p o.2.2.1))

set_option maxRecDepth 4096 in
theorem orderPerm_apply : ∀ o ∈ orders, ∀ i, orderPerm o i = orderFunction o i := by
  decide

set_option maxRecDepth 4096 in
theorem orderPerm_sign : ∀ o ∈ orders, ((orderPerm o).sign : ℤ) = orderSign o := by
  decide

theorem det_order_rows (M : Matrix (Fin 4) (Fin 4) ℝ) {o : Order4} (ho : o ∈ orders) :
    Matrix.det (fun i j => M (orderFunction o i) j) = (orderSign o : ℝ) * M.det := by
  change (Matrix.of (fun i j => M (orderFunction o i) j)).det = _
  have hs : ((orderPerm o).sign : ℝ) = (orderSign o : ℝ) := by
    exact_mod_cast orderPerm_sign o ho
  simpa only [Matrix.submatrix, orderPerm_apply o ho, hs, id_eq] using
    Matrix.det_permute (orderPerm o) M

theorem firstMinor_orderedConfiguration (hm : 4 ≤ m) (u : Configuration m)
    {o : Order4} (ho : o ∈ orders) :
    (CapCoefficient.firstMinor hm (orderedConfiguration u o)).det =
      (orderSign o : ℝ) * (CapCoefficient.firstMinor hm u).det := by
  exact det_order_rows (CapCoefficient.firstMinor hm u) ho

/-- The differentiated scalar coordinate of one ordered explicit chain. -/
def orderedChainCoefficient (hm : 4 ≤ m) (σ : ℝ) (u : Configuration m)
    (o : Order4) : ℝ :=
  fourOperator ((m : ℝ) - 1)
    (fun x y z => gradeFourCoefficient m hm
      (abelChain σ (orderedConfiguration u o) x y z)) 1 1 1

theorem orderedChainCoefficient_eq (hm : 4 ≤ m) (σ : ℝ) (u : Configuration m)
    (hu : ∀ i, euclideanNormSq (u i) = 1) (hinj : Function.Injective u)
    {o : Order4} (ho : o ∈ orders) :
    orderedChainCoefficient hm σ u o =
      (CapCoefficient.firstMinor hm u).det * ((orderSign o : ℝ) *
        chainCoefficient m (distanceSq u o.1 o.2.1)
          (distanceSq u o.2.1 o.2.2.1) (distanceSq u o.2.2.1 o.2.2.2)) / σ ^ 5 := by
  have hi : Function.Injective (orderedConfiguration u o) :=
    hinj.comp (orderFunction_injective o ho)
  rw [orderedChainCoefficient, fourOperator_gradeFour_abelChain hm σ
    (orderedConfiguration u o) (fun i => hu (orderFunction o i))
    (hi.ne (by decide : (0 : Fin 4) ≠ 1))
    (hi.ne (by decide : (1 : Fin 4) ≠ 2))
    (hi.ne (by decide : (2 : Fin 4) ≠ 3)),
    firstMinor_orderedConfiguration hm u ho]
  change (orderSign o : ℝ) * (CapCoefficient.firstMinor hm u).det *
      chainCoefficient m (distanceSq u o.1 o.2.1)
        (distanceSq u o.2.1 o.2.2.1) (distanceSq u o.2.2.1 o.2.2.2) / σ ^ 5 = _
  ring

/-- Reversal preserves the actual differentiated ordered coefficient
on separated configurations; this is not an assumption about its integral. -/
theorem orderedChainCoefficient_reverse (hm : 4 ≤ m) (σ : ℝ)
    (u : Configuration m) (hu : ∀ i, euclideanNormSq (u i) = 1)
    (hinj : Function.Injective u) {o : Order4} (ho : o ∈ orders) :
    orderedChainCoefficient hm σ u (reverseOrder o) =
      orderedChainCoefficient hm σ u o := by
  rw [orderedChainCoefficient_eq hm σ u hu hinj (reverseOrder_mem_orders o ho),
    orderedChainCoefficient_eq hm σ u hu hinj ho,
    signedChain_reverse (distanceSq u) (distanceSq_comm u)
      (chainCoefficient m) (chainCoefficient_reverse m) o ho]

/-- All 24 explicitly differentiated Clifford kernel chains sum to exactly
the integrand already used by the cap localization proof. -/
theorem sum_orderedChainCoefficient_eq_integrand (hm : 4 ≤ m) (σ : ℝ)
    (u : Configuration m) (hu : ∀ i, euclideanNormSq (u i) = 1)
    (hinj : Function.Injective u) :
    (orders.map (orderedChainCoefficient hm σ u)).sum = integrand hm σ u := by
  have heq : orders.map (orderedChainCoefficient hm σ u) =
      orders.map (fun o => (CapCoefficient.firstMinor hm u).det *
        ((orderSign o : ℝ) * chainCoefficient m (distanceSq u o.1 o.2.1)
          (distanceSq u o.2.1 o.2.2.1) (distanceSq u o.2.2.1 o.2.2.2)) / σ ^ 5) := by
    apply List.map_congr_left
    intro o ho
    exact orderedChainCoefficient_eq hm σ u hu hinj ho
  rw [heq]
  unfold integrand alternatingCoefficient
  generalize orders = l
  induction l with
  | nil => simp
  | cons o l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- The final algebra-and-calculus identity on actual upstream sphere
points, with their Euclidean coordinates and pairwise distinctness. -/
theorem sum_orderedChainCoefficient_sphere (hm : 4 ≤ m) (σ : ℝ)
    (u : Fin 4 → unitSphere m) (hinj : Function.Injective u) :
    (orders.map (orderedChainCoefficient hm σ (ExistingCenters.configuration u))).sum =
      integrand hm σ (ExistingCenters.configuration u) := by
  exact sum_orderedChainCoefficient_eq_integrand hm σ (ExistingCenters.configuration u)
    (fun i => euclideanNormSq_euclideanSpaceEquiv (u i))
    (ExistingCenters.configuration_injective_of_injective hinj)

end CliffordAnalysis.SzegoDiagonals.ExistingChainCoefficient
