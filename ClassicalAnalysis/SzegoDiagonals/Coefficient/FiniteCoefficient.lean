/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact finite coefficient calculations for the Szegő counterexample draft

This module proves the finite rational calculation in dimension four and the
formal weighted permutation identity used in all dimensions. It contains no
`sorry`. It does not identify these expressions with derivatives of an actual
Szegő kernel; that analytic identification is a separate obligation.

Indices 0, 1, 2, 3 correspond to the manuscript's centers v₁, v₂, v₃, v₄.
Distances in `sqDistance` are **squared** distances.
-/

noncomputable section

namespace ClassicalAnalysis.SzegoDiagonals.FiniteCoefficient

/-- Ordered quadruples of center labels. -/
abbrev Order4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- The four labels of an ordered quadruple, as a list. -/
def labels (o : Order4) : List (Fin 4) :=
  [o.1, o.2.1, o.2.2.1, o.2.2.2]

/-- Lexicographic enumeration of all orders of four distinct labels. -/
def orders : List Order4 :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1),
   (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2),
   (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0),
   (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1),
   (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

theorem orders_length : orders.length = 24 := by rfl

theorem orders_nodup : orders.Nodup := by decide

/-- The list includes every permutation and includes no non-permutations. -/
theorem orders_complete :
    orders.toFinset = Finset.univ.filter (fun o : Order4 => (labels o).Nodup) := by
  decide

/-- The six possible inversions determine the sign, rather than a table of
preassigned signs. -/
def inversionCount (o : Order4) : ℕ :=
  (if o.1 > o.2.1 then 1 else 0) +
  (if o.1 > o.2.2.1 then 1 else 0) +
  (if o.1 > o.2.2.2 then 1 else 0) +
  (if o.2.1 > o.2.2.1 then 1 else 0) +
  (if o.2.1 > o.2.2.2 then 1 else 0) +
  (if o.2.2.1 > o.2.2.2 then 1 else 0)

/-- The sign `(−1)^inv(o)` of an order, with `inv(o)` its number of inversions. -/
def orderSign (o : Order4) : ℤ := (-1) ^ inversionCount o

/-- Reversal pairs the 24 orders into twelve two-element classes. -/
def reverseOrder (o : Order4) : Order4 :=
  (o.2.2.2, o.2.2.1, o.2.1, o.1)

/-- The representative in each reversal class has first label smaller
than last label. -/
def halfOrders : List Order4 :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1),
   (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2),
   (1, 2, 0, 3), (1, 3, 0, 2), (2, 0, 1, 3), (2, 1, 0, 3)]

theorem halfOrders_length : halfOrders.length = 12 := rfl

set_option maxRecDepth 4096 in
theorem halfOrders_subset : ∀ o ∈ halfOrders, o ∈ orders := by decide

set_option maxRecDepth 4096 in
theorem orders_perm_reversal :
    List.Perm orders (halfOrders ++ halfOrders.map reverseOrder) := by
  decide

set_option maxRecDepth 4096 in
theorem orderSign_reverse : ∀ o ∈ orders, orderSign (reverseOrder o) = orderSign o := by
  decide

set_option maxRecDepth 4096 in
theorem reverseOrder_mem_orders : ∀ o ∈ orders, reverseOrder o ∈ orders := by
  decide

/-- A signed three-edge chain is reversal invariant whenever the edge data
are undirected and the chain function is invariant under reversal. -/
theorem signedChain_reverse {X : Type*} (e : Fin 4 → Fin 4 → X)
    (he : ∀ i j, e i j = e j i)
    (F : X → X → X → ℝ) (hF : ∀ a b c, F c b a = F a b c)
    (o : Order4) (ho : o ∈ orders) :
    (orderSign (reverseOrder o) : ℝ) *
      F (e (reverseOrder o).1 (reverseOrder o).2.1)
        (e (reverseOrder o).2.1 (reverseOrder o).2.2.1)
        (e (reverseOrder o).2.2.1 (reverseOrder o).2.2.2) =
      (orderSign o : ℝ) * F (e o.1 o.2.1) (e o.2.1 o.2.2.1)
        (e o.2.2.1 o.2.2.2) := by
  rw [orderSign_reverse o ho]
  simp only [reverseOrder]
  rw [he o.2.2.2 o.2.2.1, he o.2.2.1 o.2.1, he o.2.1 o.1, hF]

/-- A reversal-invariant ordered sum can be computed on just twelve
representatives. The original enumeration and its signs are unchanged. -/
theorem sum_orders_of_reverse_invariant {R : Type*} [AddCommMonoid R]
    (f : Order4 → R) (h : ∀ o ∈ orders, f (reverseOrder o) = f o) :
    (orders.map f).sum = (halfOrders.map f).sum + (halfOrders.map f).sum := by
  have heq : halfOrders.map (f ∘ reverseOrder) = halfOrders.map f := by
    apply List.map_congr_left
    intro o ho
    exact h o (halfOrders_subset o ho)
  calc
    (orders.map f).sum = ((halfOrders ++ halfOrders.map reverseOrder).map f).sum :=
      (orders_perm_reversal.map f).sum_eq
    _ = _ := by rw [List.map_append, List.sum_append, List.map_map, heq]

/-- Squared distances of the selected four centers. Their geometric
identification is separate from this finite expression. -/
def sqDistance (i j : Fin 4) : ℚ :=
  if i = j then 0
  else if i = 3 then
    if j = 0 then 1 else if j = 1 then 4 / 3 else 5 / 3
  else if j = 3 then
    if i = 0 then 1 else if i = 1 then 4 / 3 else 5 / 3
  else 2

/-- The manuscript's coefficient Q_m at m = 4. -/
def Q4 (a b c : ℚ) : ℚ :=
  4 * (4 / (a * c) - 4 / b) / (a * b * c) ^ 2

/-- The signed sum over the 24 orders of `Q4` evaluated at the squared distances of consecutive
centers, the dimension-four coefficient. -/
def signedSum4 : ℚ :=
  (orders.map fun o =>
    (orderSign o : ℚ) *
      Q4 (sqDistance o.1 o.2.1)
         (sqDistance o.2.1 o.2.2.1)
         (sqDistance o.2.2.1 o.2.2.2)).sum

set_option maxRecDepth 4096 in
/-- Exact sum of all 24 signed ordered chains. -/
theorem signedSum4_eq : signedSum4 = 81 / 250 := by
  norm_num [signedSum4, orders, orderSign, inversionCount, Q4, sqDistance]

theorem signedSum4_pos : 0 < signedSum4 := by
  rw [signedSum4_eq]
  norm_num

theorem oneChain4_eq : Q4 2 2 (5 / 3) = -9 / 125 := by
  norm_num [Q4]

theorem signedSum4_real : (signedSum4 : ℝ) = 81 / 250 := by
  norm_num [signedSum4_eq]

/-- The endpoint-center determinant factor times the finite chain sum. -/
def pointCoefficient4 : ℝ := (Real.sqrt 22 / 6) * (signedSum4 : ℝ)

theorem pointCoefficient4_eq :
    pointCoefficient4 = 27 * Real.sqrt 22 / 500 := by
  rw [pointCoefficient4, signedSum4_real]
  ring

theorem pointCoefficient4_pos : 0 < pointCoefficient4 := by
  rw [pointCoefficient4_eq]
  positivity

/-- `σ` is the surface area factor. No analytic limit claim is built into
this definition. -/
def normalizedCoefficient4 (σ : ℝ) : ℝ := pointCoefficient4 / σ ^ 5

theorem normalizedCoefficient4_eq (σ : ℝ) :
    normalizedCoefficient4 σ = 27 * Real.sqrt 22 / (500 * σ ^ 5) := by
  rw [normalizedCoefficient4, pointCoefficient4_eq, div_div]

theorem normalizedCoefficient4_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < normalizedCoefficient4 σ := by
  exact div_pos pointCoefficient4_pos (pow_pos hσ 5)

theorem sphereNormalizedCoefficient4_pos :
    0 < normalizedCoefficient4 (2 * Real.pi ^ 2) := by
  apply normalizedCoefficient4_pos
  positivity

/-- The fourth center is a unit vector, verified in coordinates. -/
theorem fourthCenter_unit :
    (1 / 2 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2 + (1 / 6 : ℝ) ^ 2 +
      (Real.sqrt 22 / 6) ^ 2 = 1 := by
  have hs : (Real.sqrt (22 : ℝ)) ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  nlinarith

/-! ## Formal weighted identity for arbitrary dimension

The variables U,V,W,Z stand for A^(-p), B^(-p), C^(-p), 2^(-p).
The following identity is a rational identity in independent variables;
substitution of real powers and the analytic kernel formula are separate.
-/

/-- Algebraic endpoint reduction of the logarithmic-moment calculation.
The differential identities that give these moments are not assumed here. -/
theorem endpointMoment (m x n : ℝ) :
    ((1 - m / 2) ^ 2 - m * x) +
      (n + 2 * (m - 1)) * (1 - m / 2) +
      (m - 1) * n + (m - 1) ^ 2 =
    (m / 2) * (n + m / 2 - 2 * x) := by
  ring

/-- Algebraic final reduction of the differential multiplier. -/
theorem radialMomentMultiplier (m x y z : ℝ) :
    (m / 2) ^ 2 *
      (((m / 2) ^ 2 - m * y) +
        (m - 2 * x - 2 * z) * (-(m / 2)) +
        (m / 2 - 2 * x) * (m / 2 - 2 * z)) =
      m ^ 2 / 4 * (4 * x * z - m * y) := by
  ring

/-- Squared distances of a four-point configuration: `A`, `B`, `C` from the last point to the
first three, `2` between distinct points among the first three, `0` on the diagonal. -/
def generalDistance (A B C : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if i = 3 then
    if j = 0 then A else if j = 1 then B else C
  else if j = 3 then
    if i = 0 then A else if i = 1 then B else C
  else 2

/-- Edge weights of a four-point configuration: `U`, `V`, `W` on the edges to the last point,
`Z` on the edges among the first three, `0` on the diagonal. -/
def generalWeight (U V W Z : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if i = 3 then
    if j = 0 then U else if j = 1 then V else W
  else if j = 3 then
    if i = 0 then U else if i = 1 then V else W
  else Z

/-- Edge data on a four-vertex configuration with three identical base
edges and three possibly distinct edges incident to the fourth vertex.
The data need not be real numbers: distances and weights can be paired. -/
def starEdge {X : Type*} (zero A B C D : X) (i j : Fin 4) : X :=
  if i = j then zero
  else if i = 3 then
    if j = 0 then A else if j = 1 then B else C
  else if j = 3 then
    if i = 0 then A else if i = 1 then B else C
  else D

theorem starEdge_comm {X : Type*} (zero A B C D : X) (i j : Fin 4) :
    starEdge zero A B C D i j = starEdge zero A B C D j i := by
  fin_cases i <;> fin_cases j <;> simp [starEdge]

set_option maxRecDepth 4096 in
/-- The alternating chain sum depends only on the six oriented choices
of two incident edges. Terms with the distinguished vertex at an endpoint
cancel. Reversal supplies the factor two. No kernel formula is needed. -/
theorem sum_orders_starEdge {X : Type*} (zero A B C D : X)
    (F : X → X → X → ℝ) (hF : ∀ a b c, F c b a = F a b c) :
    (orders.map fun o => (orderSign o : ℝ) *
      F (starEdge zero A B C D o.1 o.2.1)
        (starEdge zero A B C D o.2.1 o.2.2.1)
        (starEdge zero A B C D o.2.2.1 o.2.2.2)).sum =
      2 * (F D A C - F D C A + F D B A - F D A B + F D C B - F D B C) := by
  rw [sum_orders_of_reverse_invariant]
  · norm_num [halfOrders, orderSign, inversionCount, starEdge]
    rw [hF D B A, hF D C A, hF D A B]
    ring
  · exact signedChain_reverse (starEdge zero A B C D)
      (starEdge_comm zero A B C D) F hF

/-- Applying a function to edge data commutes with the common
four-vertex edge assignment. -/
theorem starEdge_map {X Y : Type*} (f : X → Y) (zero A B C D : X) (i j : Fin 4) :
    f (starEdge zero A B C D i j) =
      starEdge (f zero) (f A) (f B) (f C) (f D) i j := by
  unfold starEdge
  split_ifs <;> rfl

/-- Squared center distances and edge weights are undirected. -/
theorem generalDistance_comm (A B C : ℝ) (i j : Fin 4) :
    generalDistance A B C i j = generalDistance A B C j i := by
  exact starEdge_comm (0 : ℝ) A B C 2 i j

theorem generalWeight_comm (U V W Z : ℝ) (i j : Fin 4) :
    generalWeight U V W Z i j = generalWeight U V W Z j i := by
  exact starEdge_comm (0 : ℝ) U V W Z i j

/-- The two components of the edge data are squared distance and weight. -/
def weightedChainValue (m : ℝ) (a b c : ℝ × ℝ) : ℝ :=
  (m ^ 2 / 4) * (4 / (a.1 * c.1) - m / b.1) * a.2 * b.2 * c.2

theorem weightedChainValue_reverse (m : ℝ) (a b c : ℝ × ℝ) :
    weightedChainValue m c b a = weightedChainValue m a b c := by
  unfold weightedChainValue
  rw [mul_comm c.1 a.1]
  ring

/-- Swapping the two incident edges isolates one reciprocal difference.
The identity is valid for total real inversion, even at zero. -/
theorem weightedChainValue_swap (m : ℝ) (d a b : ℝ × ℝ) :
    weightedChainValue m d a b - weightedChainValue m d b a =
      (m ^ 2 / 4) * (m + 4 / d.1) * d.2 * a.2 * b.2 *
        (1 / b.1 - 1 / a.1) := by
  simp only [weightedChainValue, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The alternating weighted coefficient for an arbitrary common base
length D: only the reciprocal differences of incident lengths survive. -/
theorem sum_orders_weightedStar_eq (m A B C D U V W Z : ℝ) :
    (orders.map fun o => (orderSign o : ℝ) *
      weightedChainValue m
        (starEdge (0,0) (A,U) (B,V) (C,W) (D,Z) o.1 o.2.1)
        (starEdge (0,0) (A,U) (B,V) (C,W) (D,Z) o.2.1 o.2.2.1)
        (starEdge (0,0) (A,U) (B,V) (C,W) (D,Z) o.2.2.1 o.2.2.2)).sum =
      m ^ 2 / 2 * (m + 4 / D) * Z *
        ((1 / A - 1 / B) * U * V -
         (1 / A - 1 / C) * U * W +
         (1 / B - 1 / C) * V * W) := by
  rw [sum_orders_starEdge (0,0) (A,U) (B,V) (C,W) (D,Z)
    (weightedChainValue m) (weightedChainValue_reverse m)]
  calc
    _ = 2 * ((weightedChainValue m (D,Z) (A,U) (C,W) -
              weightedChainValue m (D,Z) (C,W) (A,U)) +
             (weightedChainValue m (D,Z) (B,V) (A,U) -
              weightedChainValue m (D,Z) (A,U) (B,V)) +
             (weightedChainValue m (D,Z) (C,W) (B,V) -
              weightedChainValue m (D,Z) (B,V) (C,W))) := by ring
    _ = _ := by
      simp only [weightedChainValue_swap]
      ring

/-- The signed sum over the 24 orders of the chain coefficient
`(m²/4)(4/(d₀₁ d₂₃) − m/d₁₂)` times the edge weights of the chain, in dimension `m`. -/
def weightedSum (m A B C U V W Z : ℝ) : ℝ :=
  (orders.map fun o =>
    (orderSign o : ℝ) * (m ^ 2 / 4) *
      (4 / (generalDistance A B C o.1 o.2.1 *
             generalDistance A B C o.2.2.1 o.2.2.2) -
       m / generalDistance A B C o.2.1 o.2.2.1) *
      generalWeight U V W Z o.1 o.2.1 *
      generalWeight U V W Z o.2.1 o.2.2.1 *
      generalWeight U V W Z o.2.2.1 o.2.2.2).sum

/-- The legacy weighted sum is the paired-edge specialization with base length two. -/
theorem weightedSum_eq_starEdge (m A B C U V W Z : ℝ) :
    weightedSum m A B C U V W Z =
      (orders.map fun o => (orderSign o : ℝ) *
        weightedChainValue m
          (starEdge (0,0) (A,U) (B,V) (C,W) (2,Z) o.1 o.2.1)
          (starEdge (0,0) (A,U) (B,V) (C,W) (2,Z) o.2.1 o.2.2.1)
          (starEdge (0,0) (A,U) (B,V) (C,W) (2,Z) o.2.2.1 o.2.2.2)).sum := by
  have hp (i j : Fin 4) :
      starEdge ((0,0) : ℝ × ℝ) (A,U) (B,V) (C,W) (2,Z) i j =
        (generalDistance A B C i j, generalWeight U V W Z i j) := by
    apply Prod.ext
    · exact starEdge_map Prod.fst (0,0) (A,U) (B,V) (C,W) (2,Z) i j
    · exact starEdge_map Prod.snd (0,0) (A,U) (B,V) (C,W) (2,Z) i j
  unfold weightedSum
  congr 1
  apply List.map_congr_left
  intro o ho
  simp only [hp, weightedChainValue]
  ring

set_option maxRecDepth 4096 in
/-- Cancellation at the three equal base edges leaves three reciprocal
differences. Unlike the common-denominator form this identity holds even
when a formal distance is zero, since inversion in Lean is total. -/
theorem weightedSum_eq_reciprocal (m A B C U V W Z : ℝ) :
    weightedSum m A B C U V W Z =
      m ^ 2 * (m + 2) * Z / 2 *
        ((1 / A - 1 / B) * U * V -
         (1 / A - 1 / C) * U * W +
         (1 / B - 1 / C) * V * W) := by
  rw [weightedSum_eq_starEdge, sum_orders_weightedStar_eq]
  have hscale : m ^ 2 / 2 * (m + 4 / 2) * Z = m ^ 2 * (m + 2) * Z / 2 := by
    ring
  rw [hscale]

set_option maxRecDepth 4096 in
theorem weightedSum_eq (m A B C U V W Z : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    weightedSum m A B C U V W Z =
      m ^ 2 * (m + 2) * Z / 2 *
        ((B - A) * U * V / (A * B) -
         (C - A) * U * W / (A * C) +
         (C - B) * V * W / (B * C)) := by
  have hdiff (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
      1 / x - 1 / y = (y - x) / (x * y) := by
    field_simp [hx, hy]
  rw [weightedSum_eq_reciprocal, hdiff A B hA hB, hdiff A C hA hC,
    hdiff B C hB hC]
  ring

/-- Common-denominator identity; X,Y,Z can later be positive real powers. -/
theorem commonDenominator (A B C X Y Z : ℝ)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    (B - A) / (X * Y) - (C - A) / (X * Z) + (C - B) / (Y * Z) =
      ((B - A) * Z - (C - A) * Y + (C - B) * X) / (X * Y * Z) := by
  field_simp [hX, hY, hZ]

/-- The alternating numerator is a product of positive spacings and the
difference of consecutive secant slopes. -/
theorem dividedDifference (A B C fA fB fC : ℝ)
    (hAB : B - A ≠ 0) (hBC : C - B ≠ 0) :
    (B - A) * fC - (C - A) * fB + (C - B) * fA =
      (B - A) * (C - B) *
        ((fC - fB) / (C - B) - (fB - fA) / (B - A)) := by
  field_simp [hAB, hBC]
  ring

/-- A useful general positivity lemma after strict convexity supplies the
secant-slope inequality. The strict convexity input is an explicit hypothesis. -/
theorem alternatingNumerator_pos (A B C fA fB fC : ℝ)
    (hAB : A < B) (hBC : B < C)
    (hslopes : (fB - fA) / (B - A) < (fC - fB) / (C - B)) :
    0 < (B - A) * fC - (C - A) * fB + (C - B) * fA := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hCB : 0 < C - B := sub_pos.mpr hBC
  rw [dividedDifference A B C fA fB fC (ne_of_gt hBA) (ne_of_gt hCB)]
  exact mul_pos (mul_pos hBA hCB) (sub_pos.mpr hslopes)

-- Inspect the trusted dependencies after building this module.

end ClassicalAnalysis.SzegoDiagonals.FiniteCoefficient
