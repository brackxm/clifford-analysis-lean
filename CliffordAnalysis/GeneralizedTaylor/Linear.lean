/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.PolyaxialUniqueness

/-!
# The generalized Taylor and polyaxial maps are linear

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f`, `g` monogenic on an open set containing
`B(0, R)`: the maps `f ↦ f_k` (`GeneralizedTaylor/Series.lean`), `f ↦ Π_{(k)} f`
(`Polyaxial/PolyaxialExpansion.lean`) and `f ↦ T_k(f)` (`GeneralizedTaylor/Coefficient.lean`) are
linear — [DSS92, II.5.2, p. 269, and II.2.3.3, p. 237], where `Π(k)` and `Π_{(k)}` are linear
operators.

* `monogenic_add`, `monogenic_smul` — sums and real multiples of monogenic functions are monogenic.
* `taylorPolynomial_add`, `taylorPolynomial_smul` — the Taylor polynomials at `0` are linear in `f`.
* `generalizedTaylorFunction_smul`, `polyaxialComponent_smul`, `generalizedTaylorCoefficient_smul` —
  **`(c f)_k = c f_k`, `Π_{(k)}(c f) = c Π_{(k)} f`, `T_k(c f) = c T_k(f)`**, identities of
  functions on all of `ℝ^{a+b}`: a constant factor passes through every `tsum`.
* `generalizedTaylorFunction_add_apply`, `polyaxialComponent_add_apply`,
  `generalizedTaylorCoefficient_add` — **`(f + g)_k = f_k + g_k`, `Π_{(k)}(f + g) = Π_{(k)} f +
  Π_{(k)} g` on `B(0, R)`, and `T_k(f + g) = T_k(f) + T_k(g)`** at the points `(x, y)` with
  `(0, y) ∈ B(0, R)`: the series converge there (the bounds of
  `exists_norm_blockProjection_taylorPolynomial_le` and
  `exists_norm_polyaxialProjection_taylorPolynomial_le`); off the ball a `tsum` of a sum need not
  split.

The proofs are those of the differences in `GeneralizedTaylor/Uniqueness.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

/-! ## Monogenic functions and their Taylor polynomials -/

/-- The sum of two monogenic functions is monogenic. -/
theorem monogenic_add {n : ℕ} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hDf : Set.EqOn (smoothDirac f) 0 Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hDg : Set.EqOn (smoothDirac g) 0 Ω) :
    CliffordContDiffOn 2 (fun y => f y + g y) Ω ∧
      Set.EqOn (smoothDirac fun y => f y + g y) 0 Ω := by
  have hc : cliffordCoordinates (fun y => f y + g y) =
      cliffordCoordinates f + cliffordCoordinates g := by
    funext y; simp [cliffordCoordinates, map_add]
  refine ⟨by unfold CliffordContDiffOn; rw [hc]; exact hf.add hg, fun x hx => ?_⟩
  have hdf : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    CliffordContDiffOn.differentiableAt
      (show CliffordContDiffOn 1 f Ω from hf.of_le (by norm_num)) hΩ hx
  have hdg : DifferentiableAt ℝ (cliffordCoordinates g) x :=
    CliffordContDiffOn.differentiableAt
      (show CliffordContDiffOn 1 g Ω from hg.of_le (by norm_num)) hΩ hx
  rw [smoothDirac_add_apply hdf hdg, hDf hx, hDg hx]
  simp

/-- A real multiple of a monogenic function is monogenic. -/
theorem monogenic_smul {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) (c : ℝ) :
    CliffordContDiffOn 2 (fun y => c • f y) Ω ∧ Set.EqOn (smoothDirac fun y => c • f y) 0 Ω := by
  have hc : cliffordCoordinates (fun y => c • f y) = c • cliffordCoordinates f := by
    funext y; simp [cliffordCoordinates, map_smul]
  refine ⟨by unfold CliffordContDiffOn; rw [hc]; exact hf.const_smul c, fun x hx => ?_⟩
  have hdf : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    CliffordContDiffOn.differentiableAt
      (show CliffordContDiffOn 1 f Ω from hf.of_le (by norm_num)) hΩ hx
  rw [smoothDirac_const_smul_apply hdf, hD hx]
  simp

/-- **The Taylor polynomials are additive** for monogenic functions, `n ≥ 2`. -/
theorem taylorPolynomial_add {n : ℕ} (hn : 2 ≤ n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hDf : Set.EqOn (smoothDirac f) 0 Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hDg : Set.EqOn (smoothDirac g) 0 Ω) (h0 : euclideanSpaceEquiv n 0 ∈ Ω) (d : ℕ) :
    taylorPolynomial (fun y => f y + g y) 0 d =
      taylorPolynomial f 0 d + taylorPolynomial g 0 d := by
  have hsmooth : ∀ {u : EuclideanPoint n → EuclideanCliffordAlgebra n}, CliffordContDiffOn 2 u Ω →
      Set.EqOn (smoothDirac u) 0 Ω → ContDiffAt ℝ d (cliffordCoordinatesL2 u) 0 := fun hu hDu =>
    (contDiffAt_of_harmonicAt_pi hn (hu.harmonicOnNhd hΩ hDu 0 h0)).of_le (by exact_mod_cast le_top)
  have hc : cliffordCoordinatesL2 (fun y => f y + g y) =
      cliffordCoordinatesL2 f + cliffordCoordinatesL2 g := by
    funext y; simp [cliffordCoordinatesL2, cliffordCoordinates, map_add]
  refine cliffordPolynomialRealize_injective n ?_
  rw [map_add, cliffordPolynomialRealize_taylorPolynomial,
    cliffordPolynomialRealize_taylorPolynomial,
    cliffordPolynomialRealize_taylorPolynomial, ← smul_add]
  congr 1
  funext x
  simp only [cliffordTaylorTerm, hc, iteratedFDeriv_add_apply (hsmooth hf hDf) (hsmooth hg hDg),
    add_apply, map_add, Pi.add_apply]

/-- **The Taylor polynomials are homogeneous**: `(c f)_d = c f_d` for monogenic `f`, `n ≥ 2`. -/
theorem taylorPolynomial_smul {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) (h0 : euclideanSpaceEquiv n 0 ∈ Ω) (c : ℝ) (d : ℕ) :
    taylorPolynomial (fun y => c • f y) 0 d = c • taylorPolynomial f 0 d := by
  have hsmooth : ContDiffAt ℝ d (cliffordCoordinatesL2 f) 0 :=
    (contDiffAt_of_harmonicAt_pi hn (hf.harmonicOnNhd hΩ hD 0 h0)).of_le (by exact_mod_cast le_top)
  have hc : cliffordCoordinatesL2 (fun y => c • f y) = c • cliffordCoordinatesL2 f := by
    funext y; simp [cliffordCoordinatesL2, cliffordCoordinates, map_smul]
  refine cliffordPolynomialRealize_injective n ?_
  rw [map_smul, cliffordPolynomialRealize_taylorPolynomial,
    cliffordPolynomialRealize_taylorPolynomial,
    smul_comm]
  congr 1
  funext x
  simp only [cliffordTaylorTerm, hc, iteratedFDeriv_const_smul_apply hsmooth,
    smul_apply, map_smul, Pi.smul_apply]

/-! ## Real multiples -/

section Smul

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
  (h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω)
include ha hb hΩ hf hD h0

/-- **`(c f)_k = c f_k`** ([DSS92, II.5.2, p. 269]), an identity of functions. -/
theorem generalizedTaylorFunction_smul (c : ℝ) (k : ℕ) :
    generalizedTaylorFunction (fun y => c • f y) k =
      fun y => c • generalizedTaylorFunction f k y := by
  have hn : 2 ≤ a + b := by omega
  funext x
  refine (euclideanCliffordCoordinateEquiv (a + b)).injective ?_
  have h := cliffordCoordinatesL2_generalizedTaylorFunction (fun y => c • f y) k
    ((euclideanSpaceEquiv (a + b)).symm x)
  have h' :=
    cliffordCoordinatesL2_generalizedTaylorFunction f k ((euclideanSpaceEquiv (a + b)).symm x)
  simp only [cliffordCoordinatesL2, cliffordCoordinates,
    ContinuousLinearEquiv.apply_symm_apply] at h h'
  rw [h, map_smul, h', ← tsum_const_smul'' c]
  congr 1
  funext d
  rw [taylorPolynomial_smul hn hΩ hf hD h0, map_smul, map_smul]
  simp [map_smul]

/-- **`Π_{(k)}(c f) = c Π_{(k)} f`** ([DSS92, II.2.3.3, p. 237]), an identity of functions. -/
theorem polyaxialComponent_smul (c : ℝ) (k : Fin 2 → ℕ) :
    polyaxialComponent (fun y => c • f y) k = fun y => c • polyaxialComponent f k y := by
  have hn : 2 ≤ a + b := by omega
  funext x
  refine (euclideanCliffordCoordinateEquiv (a + b)).injective ?_
  have h := cliffordCoordinatesL2_polyaxialComponent (fun y => c • f y) k
    ((euclideanSpaceEquiv (a + b)).symm x)
  have h' := cliffordCoordinatesL2_polyaxialComponent f k ((euclideanSpaceEquiv (a + b)).symm x)
  simp only [cliffordCoordinatesL2, cliffordCoordinates,
    ContinuousLinearEquiv.apply_symm_apply] at h h'
  rw [h, map_smul, h', ← tsum_const_smul'' c]
  congr 1
  funext d
  rw [taylorPolynomial_smul hn hΩ hf hD h0, map_smul, map_smul]
  simp [map_smul]

/-- **`T_k(c f) = c T_k(f)`** ([DSS92, II.5.1, Definition 5.1.4, p. 268]), an identity of
functions. -/
theorem generalizedTaylorCoefficient_smul (c : ℝ) (k : ℕ) :
    generalizedTaylorCoefficient (fun y => c • f y) k = c • generalizedTaylorCoefficient f k := by
  funext z s
  simp only [generalizedTaylorCoefficient, generalizedTaylorFunction_smul ha hb hΩ hf hD h0,
    Pi.smul_apply, smul_eq_mul, cliffordCoordinates_apply, map_smul]
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

end Smul

/-! ## Sums -/

section Add

variable (ha : 0 < a) (hb : 0 < b)
  {f g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hDf : Set.EqOn (smoothDirac f) 0 Ω)
  (hg : CliffordContDiffOn 2 g Ω) (hDg : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hDf hg hDg hB

/-- **The generalized Taylor functions are additive** on `B(0, R)`, in coordinates. -/
theorem cliffordCoordinatesL2_generalizedTaylorFunction_add (k : ℕ)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (generalizedTaylorFunction (fun y => f y + g y) k) v =
      cliffordCoordinatesL2 (generalizedTaylorFunction f k) v +
        cliffordCoordinatesL2 (generalizedTaylorFunction g k) v := by
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  have hsum : ∀ {u : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)},
      CliffordContDiffOn 2 u Ω → Set.EqOn (smoothDirac u) 0 Ω →
      Summable fun d => cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (blockProjection (twoBlocks a b) 0 k (taylorPolynomial u 0 d))) v := fun hu hDu => by
    obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_blockProjection_taylorPolynomial_le ha hb hΩ hu
      hDu hB (r := ‖v‖) (mem_ball_zero_iff.1 hv)
    refine Summable.of_norm_bounded (Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (a + b + 1) hq0 hq1).mul_left C))
      fun d => hbd k d v le_rfl
  rw [cliffordCoordinatesL2_generalizedTaylorFunction,
    cliffordCoordinatesL2_generalizedTaylorFunction,
    cliffordCoordinatesL2_generalizedTaylorFunction, ← (hsum hf hDf).tsum_add (hsum hg hDg)]
  congr 1
  funext d
  rw [taylorPolynomial_add hn hΩ hf hDf hg hDg h0, map_add, map_add]
  simp [cliffordCoordinatesL2, cliffordCoordinates, map_add]

/-- **`(f + g)_k = f_k + g_k`** on `B(0, R)` ([DSS92, II.5.2, p. 269]). -/
theorem generalizedTaylorFunction_add_apply (k : ℕ) {x : EuclideanPoint (a + b)}
    (hx : (euclideanSpaceEquiv (a + b)).symm x ∈ ball 0 R) :
    generalizedTaylorFunction (fun y => f y + g y) k x =
      generalizedTaylorFunction f k x + generalizedTaylorFunction g k x := by
  refine (euclideanCliffordCoordinateEquiv (a + b)).injective ?_
  have h := cliffordCoordinatesL2_generalizedTaylorFunction_add ha hb hΩ hf hDf hg hDg hB k hx
  simp only [cliffordCoordinatesL2, cliffordCoordinates,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, map_add]

/-- **The polyaxial components are additive** on `B(0, R)`, in coordinates. -/
theorem cliffordCoordinatesL2_polyaxialComponent_add (k : Fin 2 → ℕ)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (polyaxialComponent (fun y => f y + g y) k) v =
      cliffordCoordinatesL2 (polyaxialComponent f k) v +
        cliffordCoordinatesL2 (polyaxialComponent g k) v := by
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  have hsum : ∀ {u : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)},
      CliffordContDiffOn 2 u Ω → Set.EqOn (smoothDirac u) 0 Ω →
      Summable fun d => cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (polyaxialProjection (twoBlocks a b) k (taylorPolynomial u 0 d))) v := fun hu hDu => by
    obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
      exists_norm_polyaxialProjection_taylorPolynomial_le ha hb hΩ hu hDu hB (r := ‖v‖)
        (mem_ball_zero_iff.1 hv)
    refine Summable.of_norm_bounded (Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (a + b) hq0 hq1).mul_left C)) fun d => hbd k d v le_rfl
  rw [cliffordCoordinatesL2_polyaxialComponent, cliffordCoordinatesL2_polyaxialComponent,
    cliffordCoordinatesL2_polyaxialComponent, ← (hsum hf hDf).tsum_add (hsum hg hDg)]
  congr 1
  funext d
  rw [taylorPolynomial_add hn hΩ hf hDf hg hDg h0, map_add, map_add]
  simp [cliffordCoordinatesL2, cliffordCoordinates, map_add]

/-- **`Π_{(k)}(f + g) = Π_{(k)} f + Π_{(k)} g`** on `B(0, R)` ([DSS92, II.2.3.3, p. 237]). -/
theorem polyaxialComponent_add_apply (k : Fin 2 → ℕ) {x : EuclideanPoint (a + b)}
    (hx : (euclideanSpaceEquiv (a + b)).symm x ∈ ball 0 R) :
    polyaxialComponent (fun y => f y + g y) k x =
      polyaxialComponent f k x + polyaxialComponent g k x := by
  refine (euclideanCliffordCoordinateEquiv (a + b)).injective ?_
  have h := cliffordCoordinatesL2_polyaxialComponent_add ha hb hΩ hf hDf hg hDg hB k hx
  simp only [cliffordCoordinatesL2, cliffordCoordinates,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, map_add]

/-- **The generalized Taylor coefficients are additive**: `T_k(f + g) = T_k(f) + T_k(g)` at the
points `(x, y)` with `(0, y) ∈ B(0, R)`. -/
theorem generalizedTaylorCoefficient_add (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R) :
    generalizedTaylorCoefficient (fun y => f y + g y) k z =
      generalizedTaylorCoefficient f k z + generalizedTaylorCoefficient g k z := by
  obtain ⟨hfg, hDfg⟩ := monogenic_add hΩ hf hDf hg hDg
  have h1 := tendsto_generalizedTaylorCoefficient ha hb hΩ hfg hDfg hB k hz
  have h2 := (tendsto_generalizedTaylorCoefficient ha hb hΩ hf hDf hB k hz).add
    (tendsto_generalizedTaylorCoefficient ha hb hΩ hg hDg hB k hz)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have hcont : Continuous fun t : ℝ =>
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) t z) := by
    have : (fun t : ℝ => (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) t z)) =
        fun t => (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) +
          t • (euclideanSpaceEquiv (a + b)).symm (z - blockScale (firstBlock a b) 0 z) := by
      funext t; rw [blockScale_eq_add_smul, map_add, map_smul]
    rw [this]; fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) t z) ∈ ball 0 R :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)
  filter_upwards [nhdsWithin_le_nhds hev] with t ht
  have h := cliffordCoordinatesL2_generalizedTaylorFunction_add ha hb hΩ hf hDf hg hDg hB k ht
  simp only [cliffordCoordinatesL2, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [← smul_add, h]

end Add

end CliffordAnalysis
