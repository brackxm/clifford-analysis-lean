/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.Boundary
public import CliffordAnalysis.GeneralizedTaylor.EigenTaylor
public import CliffordAnalysis.Spherical.Polyaxial.BiSphereSupBound
public import CliffordAnalysis.Harmonic.SphericalExpansion
public import CliffordAnalysis.Harmonic.SphericalMonogenicSeries
public import CliffordAnalysis.Harmonic.DerivativeConvergence

/-!
# The polyaxial expansion of a monogenic function on a ball

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set containing the ball
`B(0, R)`, the projections `Π_{(k)}` of the polyaxial decomposition, applied to the Taylor
polynomials `f_d` of `f` at `0`, give monogenic functions `Π_{(k)} f = ∑_d Π_{(k)} f_d` on `B(0, R)`,
and `f = ∑_{(k)} Π_{(k)} f` there, uniformly on compact subsets — [DSS92, II.2.3.3, Theorem,
pp. 237–238] on a ball about the origin.

The source passes from `L₂` convergence to uniform convergence on compacta through its
Theorem 0.2.10. Here the double series `∑_{d, (k)} Π_{(k)} f_d` is shown to converge absolutely and
locally uniformly instead:

* `polyaxialSupConst_le` — the constant of the pointwise bound for `Π_{(k)}`
  (`Spherical/Polyaxial/BiSphereSupBound.lean`) grows like `(k₁ + k₂ + 2)^{a+b}`, through
  `dim H_j(n) ≤ (j + 1)ⁿ`.
* `exists_eq_biSphereRadialPoint`, `norm_cliffordCoordinatesL2_polyaxialProjection_le` — every
  `x ∈ ℝ^{a+b}` is `(ρ₁ω₁, ρ₂ω₂)` with all `(ρ₁η₁, ρ₂η₂)` of norm `|x|`, so
  `|(Π_{(k)} P)(x)| ≤ K_{(k)} √Σ(S) √(2^{a+b}) sup_{|y| ≤ r} |P(y)|` for `|x| ≤ r`.
* `exists_norm_polyaxialProjection_taylorPolynomial_le` — for `r < R`,
  `|(Π_{(k)} f_d)(x)| ≤ C (d + 2)^{a+b} q^d` on `B̄(0, r)`, `q < 1`, and `Π_{(k)} f_d = 0` for
  `d < k₁ + k₂` (`polyaxialProjection_eq_zero_of_lt`); the majorant is summable over `(d, (k))`
  (`summable_polyaxialMajorant`).
* `taylorPolynomial_spec`, `polyaxialComponent` — the Taylor polynomials `f_d`
  (`GeneralizedTaylor/EigenTaylor.lean`) are spherical monogenics, and `Π_{(k)} f = ∑_d Π_{(k)}
  f_d`.
* `tendstoLocallyUniformlyOn_polyaxialComponent`, `polyaxialComponent_monogenic` — the series
  converges locally uniformly on `B(0, R)`, and `Π_{(k)} f` is monogenic there (Weierstrass).
* `hasSum_polyaxialComponent`, `tendstoLocallyUniformlyOn_sum_polyaxialComponent` — **the polyaxial
  expansion** `f = ∑_{(k)} Π_{(k)} f` on `B(0, R)`, pointwise and uniformly on compact subsets.

Values are compared through their coordinates (`cliffordCoordinatesL2`), with the sup norm.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

variable {a b : ℕ}

/-! ## The constant grows polynomially -/

/-- `√(dim H_j(n)/σ_n) ≤ (j + 1)ⁿ / √σ_n`. -/
theorem sphericalHarmonicSupConst_le {n : ℕ} (hn : 0 < n) (j : ℕ) :
    sphericalHarmonicSupConst n j ≤
      ((j : ℝ) + 1) ^ n / Real.sqrt ((sphereMeasure n).real Set.univ) := by
  rw [sphericalHarmonicSupConst, Real.sqrt_div' _ (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ n := one_le_pow₀ (by linarith [j.cast_nonneg (α := ℝ)])
  have hd : (Module.finrank ℝ (sphericalHarmonicLp n j) : ℝ) ≤ ((j : ℝ) + 1) ^ n := by
    exact_mod_cast finrank_sphericalHarmonicLp_le hn j
  rw [Real.sqrt_le_left (by linarith)]
  calc (Module.finrank ℝ (sphericalHarmonicLp n j) : ℝ) ≤ ((j : ℝ) + 1) ^ n := hd
    _ ≤ (((j : ℝ) + 1) ^ n) ^ 2 := by nlinarith

/-- **The constant of the pointwise bound grows polynomially in `(k)`**:
`∑_σ √(dim H_{k₁+σ₁}(a)/σ_a) √(dim H_{k₂+σ₂}(b)/σ_b) ≤ c (k₁ + k₂ + 2)^{a+b}`. -/
theorem polyaxialSupConst_le (ha : 0 < a) (hb : 0 < b) (k : Fin 2 → ℕ) :
    polyaxialSupConst a b k ≤
      4 / (Real.sqrt ((sphereMeasure a).real Set.univ) *
        Real.sqrt ((sphereMeasure b).real Set.univ)) * ((k 0 + k 1 : ℕ) + 2 : ℝ) ^ (a + b) := by
  set c := 4 / (Real.sqrt ((sphereMeasure a).real Set.univ) *
    Real.sqrt ((sphereMeasure b).real Set.univ))
  set K : ℝ := ((k 0 + k 1 : ℕ) + 2 : ℝ)
  have hK : ∀ i : Fin 2, ∀ s : Bool, ((k i + s.toNat : ℕ) : ℝ) + 1 ≤ K := fun i s => by
    have : k i + s.toNat ≤ k 0 + k 1 + 1 := by
      fin_cases i <;> cases s <;> simp <;> omega
    have h : k i + s.toNat + 1 ≤ k 0 + k 1 + 2 := by omega
    simp only [K]
    exact_mod_cast h
  have hterm : ∀ σ : Fin 2 → Bool, sphericalHarmonicSupConst a (k 0 + (σ 0).toNat) *
      sphericalHarmonicSupConst b (k 1 + (σ 1).toNat) ≤ c / 4 * K ^ (a + b) := fun σ => by
    have h1 := sphericalHarmonicSupConst_le ha (k 0 + (σ 0).toNat)
    have h2 := sphericalHarmonicSupConst_le hb (k 1 + (σ 1).toNat)
    have hp1 : ((((k 0 + (σ 0).toNat : ℕ) : ℝ) + 1)) ^ a ≤ K ^ a :=
      pow_le_pow_left₀ (by positivity) (hK 0 (σ 0)) a
    have hp2 : ((((k 1 + (σ 1).toNat : ℕ) : ℝ) + 1)) ^ b ≤ K ^ b :=
      pow_le_pow_left₀ (by positivity) (hK 1 (σ 1)) b
    calc _ ≤ ((((k 0 + (σ 0).toNat : ℕ) : ℝ) + 1)) ^ a /
            Real.sqrt ((sphereMeasure a).real Set.univ) *
          (((((k 1 + (σ 1).toNat : ℕ) : ℝ) + 1)) ^ b /
            Real.sqrt ((sphereMeasure b).real Set.univ)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ K ^ a / Real.sqrt ((sphereMeasure a).real Set.univ) *
          (K ^ b / Real.sqrt ((sphereMeasure b).real Set.univ)) := by
          gcongr
      _ = c / 4 * K ^ (a + b) := by
          simp only [c, pow_add]; field_simp
  calc polyaxialSupConst a b k ≤ ∑ _σ : Fin 2 → Bool, c / 4 * K ^ (a + b) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = c * K ^ (a + b) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp [Fintype.card_bool]
        ring

/-! ## Points of `ℝ^{a+b}` on products of spheres -/

/-- `(ρ₁ω₁, ρ₂ω₂) = (ρ₁ ω₁, ρ₂ ω₂)` as a concatenation. -/
theorem biSphereRadialPoint_eq_append (ρ : Fin 2 → ℝ) (p : unitSphere a × unitSphere b) :
    biSphereRadialPoint ρ p =
      Fin.append (ρ 0 • euclideanSpaceEquiv a p.1) (ρ 1 • euclideanSpaceEquiv b p.2) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [biSphereRadialPoint, blockScale, biSpherePoint, twoBlocks, castAdd_mem_firstBlock,
      castAdd_not_mem_secondBlock]
  · simp [biSphereRadialPoint, blockScale, biSpherePoint, twoBlocks, natAdd_not_mem_firstBlock,
      natAdd_mem_secondBlock]

/-- `|(u, w)|² = |u|² + |w|²`. -/
theorem norm_sq_symm_append (u : EuclideanPoint a) (w : EuclideanPoint b) :
    ‖(euclideanSpaceEquiv (a + b)).symm (Fin.append u w)‖ ^ 2 =
      ‖(euclideanSpaceEquiv a).symm u‖ ^ 2 + ‖(euclideanSpaceEquiv b).symm w‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, euclideanSpaceEquiv, Fin.sum_univ_add]

/-- **Every point of `ℝ^{a+b}` is `(ρ₁ω₁, ρ₂ω₂)`**, `0 < a`, `0 < b`, with `ρ₁² + ρ₂² = |x|²`, so every
point `(ρ₁η₁, ρ₂η₂)` has the norm of `x`. -/
theorem exists_eq_biSphereRadialPoint (ha : 0 < a) (hb : 0 < b) (v : EuclideanSpace ℝ (Fin (a + b))) :
    ∃ (ρ : Fin 2 → ℝ) (p : unitSphere a × unitSphere b),
      euclideanSpaceEquiv (a + b) v = biSphereRadialPoint ρ p ∧
      ∀ p', ‖(euclideanSpaceEquiv (a + b)).symm (biSphereRadialPoint ρ p')‖ = ‖v‖ := by
  set u : EuclideanPoint a := fun i => euclideanSpaceEquiv (a + b) v (Fin.castAdd b i)
  set w : EuclideanPoint b := fun j => euclideanSpaceEquiv (a + b) v (Fin.natAdd a j)
  have hv : euclideanSpaceEquiv (a + b) v = Fin.append u w := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [u, w]
  obtain ⟨η₁, h₁⟩ := exists_eq_norm_smul_unitSphere ha ((euclideanSpaceEquiv a).symm u)
  obtain ⟨η₂, h₂⟩ := exists_eq_norm_smul_unitSphere hb ((euclideanSpaceEquiv b).symm w)
  set ρ : Fin 2 → ℝ := ![‖(euclideanSpaceEquiv a).symm u‖, ‖(euclideanSpaceEquiv b).symm w‖]
  have hu : u = ρ 0 • euclideanSpaceEquiv a η₁ := by
    rw [← map_smul]
    change u = euclideanSpaceEquiv a (‖(euclideanSpaceEquiv a).symm u‖ • (η₁ : EuclideanSpace ℝ (Fin a)))
    rw [← h₁, ContinuousLinearEquiv.apply_symm_apply]
  have hw : w = ρ 1 • euclideanSpaceEquiv b η₂ := by
    rw [← map_smul]
    change w = euclideanSpaceEquiv b (‖(euclideanSpaceEquiv b).symm w‖ • (η₂ : EuclideanSpace ℝ (Fin b)))
    rw [← h₂, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨ρ, (η₁, η₂), by rw [hv, biSphereRadialPoint_eq_append, ← hu, ← hw], fun p' => ?_⟩
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have hv' : v = (euclideanSpaceEquiv (a + b)).symm (Fin.append u w) := by
    rw [← hv]; simp
  rw [biSphereRadialPoint_eq_append, norm_sq_symm_append, hv', norm_sq_symm_append, ← map_smul,
    ← map_smul, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
    norm_smul, norm_smul]
  have h1 : ‖(p'.1 : EuclideanSpace ℝ (Fin a))‖ = 1 := by simp
  have h2 : ‖(p'.2 : EuclideanSpace ℝ (Fin b))‖ = 1 := by simp
  simp [ρ, h1, h2]

/-! ## `Π_{(k)}` at a point of a ball -/

/-- **`Π_{(k)} P` at a point of a ball, by `P` on the ball**, `0 < a`, `0 < b`: if
`|P(y)| ≤ M` for `|y| ≤ r`, then `|(Π_{(k)} P)(x)| ≤ K_{(k)} √Σ(S) √(2^{a+b}) M` for `|x| ≤ r`,
`K_{(k)}` the constant of `norm_biSphereRadialRestrictCoord_polyaxialProjection_le` and `|·|` the
sup norm of the coordinates: `x = (ρ₁ω₁, ρ₂ω₂)`, and all points `(ρ₁η₁, ρ₂η₂)` have the norm of `x`. -/
theorem norm_cliffordCoordinatesL2_polyaxialProjection_le (ha : 0 < a) (hb : 0 < b)
    (k : Fin 2 → ℕ) (P : CliffordPolynomial (a + b)) {r M : ℝ}
    (hM : ∀ y : EuclideanSpace ℝ (Fin (a + b)), ‖y‖ ≤ r →
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) P) y‖ ≤ M)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : ‖v‖ ≤ r) :
    ‖cliffordCoordinatesL2
        (cliffordPolynomialRealize (a + b) (polyaxialProjection (twoBlocks a b) k P)) v‖ ≤
      polyaxialSupConst a b k *
        (Real.sqrt ((biSphereMeasure a b).real Set.univ) * (Real.sqrt (2 ^ (a + b)) * M)) := by
  obtain ⟨ρ, p, hvp, hnorm⟩ := exists_eq_biSphereRadialPoint ha hb v
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM v hv)
  have hval : ∀ (Q : CliffordPolynomial (a + b)) (p' : unitSphere a × unitSphere b),
      biSphereRadialRestrictCoord ρ Q p' = cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) Q)
        ((euclideanSpaceEquiv (a + b)).symm (biSphereRadialPoint ρ p')) := fun Q p' => by
    simp [biSphereRadialRestrictCoord, cliffordCoordinatesL2, cliffordCoordinates]
  have hL2 : ‖biSphereRadialRestrictL2 ρ P‖ ≤
      Real.sqrt ((biSphereMeasure a b).real Set.univ) * (Real.sqrt (2 ^ (a + b)) * M) := by
    have h := Lp.norm_le_of_ae_bound (μ := biSphereMeasure a b) (f := biSphereRadialRestrictL2 ρ P)
      (C := Real.sqrt (2 ^ (a + b)) * M) (by positivity) (by
        change ∀ᵐ q ∂biSphereMeasure a b,
          ‖biSphereContinuousL2 a b (biSphereRadialRestrictCoord ρ P) q‖ ≤ _
        filter_upwards [biSphereContinuousL2_ae_eq (biSphereRadialRestrictCoord ρ P)] with q hq
        rw [hq]
        refine (norm_cliffordCoordinatesEuclideanEquiv_le _).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        rw [hval]
        exact hM _ ((hnorm q).le.trans hv))
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [measureUnivNNReal, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
      ENNReal.coe_toNNReal_eq_toReal, Measure.real]
    norm_num
  calc _ = ‖biSphereRadialRestrictCoord ρ (polyaxialProjection (twoBlocks a b) k P) p‖ := by
        rw [hval, ← hvp, ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖cliffordCoordinatesEuclideanEquiv (a + b)
          (biSphereRadialRestrictCoord ρ (polyaxialProjection (twoBlocks a b) k P) p)‖ :=
        norm_le_norm_cliffordCoordinatesEuclideanEquiv _
    _ ≤ polyaxialSupConst a b k * ‖biSphereRadialRestrictL2 ρ P‖ :=
        norm_biSphereRadialRestrictCoord_polyaxialProjection_le ha hb ρ k P p
    _ ≤ _ := mul_le_mul_of_nonneg_left hL2
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ## The Taylor terms and the components `Π_{(k)} f` -/

/-- `∑_d (d + 2)^p q^d` converges for `0 ≤ q < 1`. -/
theorem summable_add_two_pow_mul_geometric (p : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable fun d : ℕ => ((d : ℝ) + 2) ^ p * q ^ d := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_)
    (((summable_pow_mul_geometric_of_norm_lt_one p hq').add
      (summable_geometric_of_lt_one hq0 hq)).mul_left (3 ^ p))
  have h : ((d : ℝ) + 2) ^ p ≤ 3 ^ p * ((d : ℝ) ^ p + 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · norm_num
      · simp only [Nat.cast_zero, zero_add, zero_pow hp.ne']
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) p]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      calc ((d : ℝ) + 2) ^ p ≤ (3 * d) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = 3 ^ p * (d : ℝ) ^ p := mul_pow _ _ _
        _ ≤ 3 ^ p * ((d : ℝ) ^ p + 1) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) p]
  calc ((d : ℝ) + 2) ^ p * q ^ d ≤ 3 ^ p * ((d : ℝ) ^ p + 1) * q ^ d :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = 3 ^ p * ((d : ℝ) ^ p * q ^ d + q ^ d) := by ring

variable {n : ℕ}

/-- The Taylor polynomials `f_d = D^d f(0)(x, …, x)/d!` of a monogenic function are spherical
monogenics of degree `d`. -/
theorem taylorPolynomial_spec (hn : 2 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) (h0 : euclideanSpaceEquiv n 0 ∈ Ω) (d : ℕ) :
    taylorPolynomial f 0 d ∈ homogeneousMonogenicSubmodule n d ∧
      ∀ v, cliffordCoordinatesL2 (cliffordPolynomialRealize n (taylorPolynomial f 0 d)) v =
        ((d.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 d) v := by
  obtain ⟨Q, hQ, hQr⟩ := exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn hΩ hf hD h0 d
  have heq : taylorPolynomial f 0 d = ((d.factorial : ℝ))⁻¹ • Q := by
    refine cliffordPolynomialRealize_injective n ?_
    rw [cliffordPolynomialRealize_taylorPolynomial, map_smul, hQr]
  refine ⟨heq ▸ Submodule.smul_mem _ _ hQ, fun v => ?_⟩
  rw [cliffordPolynomialRealize_taylorPolynomial]
  simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **The component `Π_{(k)} f`** of a function on `ℝ^{a+b}`: `∑_d Π_{(k)} f_d`, `f_d` its Taylor
polynomials at `0` ([DSS92, II.2.3.3, p. 237], `Π_{(k)}` applied termwise), in coordinates. -/
def polyaxialComponent (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b))
    (k : Fin 2 → ℕ) : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
  fun x => (euclideanCliffordCoordinateEquiv (a + b)).symm (∑' d, cliffordCoordinatesL2
    (cliffordPolynomialRealize (a + b) (polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d)))
    ((euclideanSpaceEquiv (a + b)).symm x))

theorem cliffordCoordinatesL2_polyaxialComponent
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : Fin 2 → ℕ)
    (v : EuclideanSpace ℝ (Fin (a + b))) :
    cliffordCoordinatesL2 (polyaxialComponent f k) v = ∑' d, cliffordCoordinatesL2
      (cliffordPolynomialRealize (a + b) (polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d)))
      v := by
  simp [cliffordCoordinatesL2, cliffordCoordinates, polyaxialComponent]

/-- **The terms of the double series are geometrically small**, `0 < a`, `0 < b`: for `f`
monogenic on `Ω ⊇ B(0, R)` and `r < R` there are `C ≥ 0` and `0 ≤ q < 1` with
`|(Π_{(k)} f_d)(x)| ≤ C (d + 2)^{a+b} q^d` for `|x| ≤ r`, and `Π_{(k)} f_d = 0` for
`d < k₁ + k₂`: the Taylor terms are at most `B (r/ρ)^d` on `B̄(0, r)`, `r < ρ < R`
(`exists_summable_norm_cliffordTaylorTerm_le` and homogeneity), and the constant of
`norm_cliffordCoordinatesL2_polyaxialProjection_le` grows polynomially (`polyaxialSupConst_le`). -/
theorem exists_norm_polyaxialProjection_taylorPolynomial_le (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    {r : ℝ} (hr : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (k : Fin 2 → ℕ) (d : ℕ) (v : EuclideanSpace ℝ (Fin (a + b))),
      ‖v‖ ≤ r → ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d))) v‖ ≤
        if k 0 + k 1 ≤ d then C * ((d : ℝ) + 2) ^ (a + b) * q ^ d else 0 := by
  have hn : 2 ≤ a + b := by omega
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, 0, le_rfl, le_rfl, one_pos, fun k d v hv =>
      absurd (norm_nonneg v) (not_le.2 (hv.trans_lt hr0))⟩
  have hR : 0 < R := hr0.trans_lt hr
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  set ρ := (r + R) / 2
  have hρ : r < ρ := by simp only [ρ]; linarith
  have hρR : ρ < R := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := hr0.trans_lt hρ
  obtain ⟨C', hC', hC'b⟩ := exists_summable_norm_cliffordTaylorTerm_le hn hΩ hf hD hB hρR (y₀ := 0)
  have hC'0 : ∀ d, 0 ≤ C' d := fun d => (norm_nonneg _).trans (hC'b d 0 (by simp [hρ0.le]))
  set B := ∑' d, C' d
  have hB' : ∀ d, C' d ≤ B := fun d => hC'.le_tsum d fun j _ => hC'0 j
  set q := r / ρ
  have hq0 : 0 ≤ q := div_nonneg hr0 hρ0.le
  have hq1 : q < 1 := (div_lt_one hρ0).2 hρ
  -- the Taylor terms on `B̄(0, r)`
  have hT : ∀ d (y : EuclideanSpace ℝ (Fin (a + b))), ‖y‖ ≤ r →
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (taylorPolynomial f 0 d)) y‖ ≤
        q ^ d * B := fun d y hy => by
    rw [(taylorPolynomial_spec hn hΩ hf hD h0 d).2]
    obtain ⟨w, hw, rfl⟩ : ∃ w : EuclideanSpace ℝ (Fin (a + b)), ‖w‖ ≤ ρ ∧ y = q • w := by
      rcases hr0.eq_or_lt with hr00 | hrpos
      · refine ⟨0, by simp [hρ0.le], ?_⟩
        rw [← hr00] at hy
        simpa using norm_le_zero_iff.1 hy
      · refine ⟨(ρ / r) • y, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ0 hrpos)]
          calc ρ / r * ‖y‖ ≤ ρ / r * r := mul_le_mul_of_nonneg_left hy (div_pos hρ0 hrpos).le
            _ = ρ := div_mul_cancel₀ _ hrpos.ne'
        · rw [smul_smul, show q * (ρ / r) = 1 by simp only [q]; field_simp, one_smul]
    rw [cliffordCoordinatesL2_cliffordTaylorTerm_smul, smul_comm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hq0 d)]
    refine mul_le_mul_of_nonneg_left ((?_ : _ ≤ C' d).trans (hB' d)) (pow_nonneg hq0 d)
    simpa using hC'b d w (by simpa using hw)
  set c := 4 / (Real.sqrt ((sphereMeasure a).real Set.univ) * Real.sqrt ((sphereMeasure b).real Set.univ))
  set A := Real.sqrt ((biSphereMeasure a b).real Set.univ) * Real.sqrt (2 ^ (a + b))
  have hc : 0 ≤ c := by positivity
  have hA : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := tsum_nonneg hC'0
  refine ⟨c * A * B, q, by positivity, hq0, hq1, fun k d v hv => ?_⟩
  split_ifs with hkd
  · have h := norm_cliffordCoordinatesL2_polyaxialProjection_le ha hb k (taylorPolynomial f 0 d)
      (hT d) hv
    have hK := polyaxialSupConst_le ha hb k
    have hKd : ((k 0 + k 1 : ℕ) + 2 : ℝ) ^ (a + b) ≤ ((d : ℝ) + 2) ^ (a + b) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hkd 2) _
    calc _ ≤ polyaxialSupConst a b k * (Real.sqrt ((biSphereMeasure a b).real Set.univ) *
          (Real.sqrt (2 ^ (a + b)) * (q ^ d * B))) := h
      _ = polyaxialSupConst a b k * (A * B * q ^ d) := by ring
      _ ≤ c * ((k 0 + k 1 : ℕ) + 2 : ℝ) ^ (a + b) * (A * B * q ^ d) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ c * ((d : ℝ) + 2) ^ (a + b) * (A * B * q ^ d) := by gcongr
      _ = c * A * B * ((d : ℝ) + 2) ^ (a + b) * q ^ d := by ring
  · rw [polyaxialProjection_eq_zero_of_lt ha hb
      ((mem_homogeneousMonogenicSubmodule _).1 (taylorPolynomial_spec hn hΩ hf hD h0 d).1).1
      (not_le.1 hkd)]
    simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- The majorant of the double series is summable: `∑_{d, (k) : k₁+k₂ ≤ d} C (d + 2)^p q^d < ∞`. -/
theorem summable_polyaxialMajorant (p : ℕ) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable fun x : ℕ × (Fin 2 → ℕ) =>
      if x.2 0 + x.2 1 ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ p * q ^ x.1 else 0 := by
  classical
  have hnn : 0 ≤ fun x : ℕ × (Fin 2 → ℕ) =>
      if x.2 0 + x.2 1 ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ p * q ^ x.1 else 0 := fun x => by
    dsimp only; split_ifs <;> positivity
  set T : ℕ → Finset (Fin 2 → ℕ) := fun d => Fintype.piFinset fun _ => Finset.range (d + 1)
  have hT : ∀ d (k : Fin 2 → ℕ), k ∉ T d → ¬ (k 0 + k 1 ≤ d) := fun d k hk hkd => hk (by
    simp only [T, Fintype.mem_piFinset, Finset.mem_range]
    intro i; fin_cases i <;> simp <;> omega)
  have hzero : ∀ d (k : Fin 2 → ℕ), k ∉ T d →
      (if k 0 + k 1 ≤ d then C * ((d : ℝ) + 2) ^ p * q ^ d else 0) = 0 := fun d k hk => by
    simp [hT d k hk]
  refine (summable_prod_of_nonneg hnn).2 ⟨fun d => summable_of_ne_finset_zero (s := T d) (hzero d),
    ?_⟩
  refine Summable.of_nonneg_of_le (fun d => tsum_nonneg fun k => hnn (d, k)) (fun d => ?_)
    ((summable_add_two_pow_mul_geometric (p + 2) hq0 hq).mul_left C)
  rw [tsum_eq_sum (s := T d) (hzero d)]
  calc ∑ k ∈ T d, (if k 0 + k 1 ≤ d then C * ((d : ℝ) + 2) ^ p * q ^ d else 0)
      ≤ ∑ _k ∈ T d, C * ((d : ℝ) + 2) ^ p * q ^ d := Finset.sum_le_sum fun k _ => by
        split_ifs <;> [exact le_rfl; positivity]
    _ = ((d : ℝ) + 1) ^ 2 * (C * ((d : ℝ) + 2) ^ p * q ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [T, Fintype.card_piFinset, sq]
    _ ≤ ((d : ℝ) + 2) ^ 2 * (C * ((d : ℝ) + 2) ^ p * q ^ d) := by
        gcongr; linarith
    _ = C * (((d : ℝ) + 2) ^ (p + 2) * q ^ d) := by ring

/-- The two blocks cover the coordinates. -/
theorem twoBlocks_cover (i : Fin (a + b)) : ∃ j, i ∈ twoBlocks a b j :=
  Fin.addCases (fun i => ⟨0, by simpa [twoBlocks] using castAdd_mem_firstBlock i⟩)
    (fun j => ⟨1, by simpa [twoBlocks] using natAdd_mem_secondBlock j⟩) i

/-- The Taylor polynomial `f_d` is the finite sum `∑_{(k)} Π_{(k)} f_d`, at every point. -/
theorem hasSum_polyaxialProjection_taylorPolynomial (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (d : ℕ)
    (v : EuclideanSpace ℝ (Fin (a + b))) :
    HasSum (fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d))) v)
      (cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (taylorPolynomial f 0 d)) v) := by
  classical
  obtain ⟨hfin, hsum⟩ := polyaxialProjection_finsum (twoBlocks_disjoint a b)
    (twoBlocks_nonempty ha hb) (taylorPolynomial f 0 d)
  set s := hfin.toFinset
  have hs : ∀ k ∉ s, polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d) = 0 := fun k hk => by
    simpa [s] using hk
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := s) (f := fun k => cliffordCoordinatesL2
    (cliffordPolynomialRealize (a + b) (polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d))) v)
    fun k hk => by simp [hs k hk, cliffordCoordinatesL2, cliffordCoordinates]
  have hT : ∑ k ∈ s, polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d) =
      taylorPolynomial f 0 d :=
    (finsum_eq_sum_of_support_subset _ (fun k hk => by simpa [s] using hk)).symm.trans hsum
  convert h using 1
  conv_lhs => rw [← hT]
  simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]

section Expansion

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- **`∑_d Π_{(k)} f_d` converges locally uniformly on `B(0, R)`** to `Π_{(k)} f`, in coordinates. -/
theorem tendstoLocallyUniformlyOn_polyaxialComponent (k : Fin 2 → ℕ) :
    TendstoLocallyUniformlyOn (fun N v => ∑ d ∈ Finset.range N, cliffordCoordinatesL2
        (cliffordPolynomialRealize (a + b) (polyaxialProjection (twoBlocks a b) k
          (taylorPolynomial f 0 d))) v)
      (cliffordCoordinatesL2 (polyaxialComponent f k)) atTop (ball 0 R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
    exists_norm_polyaxialProjection_taylorPolynomial_le ha hb hΩ hf hD hB hr
  have hu : Summable fun d : ℕ =>
      if k 0 + k 1 ≤ d then C * ((d : ℝ) + 2) ^ (a + b) * q ^ d else 0 :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (a + b) hq0 hq1).mul_left C)
  refine ((tendstoUniformlyOn_tsum_nat hu fun d v hv => hbd k d v
    (mem_ball_zero_iff.1 hv).le).congr_right fun v _ => ?_).mono hKr
  exact (cliffordCoordinatesL2_polyaxialComponent f k v).symm

/-- **`Π_{(k)} f` is monogenic on `B(0, R)`** ([DSS92, II.2.3.3, Theorem, p. 237]): a locally
uniform limit of the monogenic polynomials `∑_{d<N} Π_{(k)} f_d` (Weierstrass). -/
theorem polyaxialComponent_monogenic (k : Fin 2 → ℕ) :
    CliffordContDiffOn 2 (polyaxialComponent f k)
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R) ∧
      Set.EqOn (smoothDirac (polyaxialComponent f k)) 0
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R) := by
  have hn : 2 ≤ a + b := by omega
  set e := euclideanSpaceEquiv (a + b)
  have hΩ' : IsOpen (e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) :=
    isOpen_ball.preimage e.symm.continuous
  have hΩe : e ⁻¹' (e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) = ball 0 R := by
    ext v; simp [e]
  rcases le_or_gt R 0 with hR | hR
  · have hempty : e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (a + b))) R = ∅ := by
      ext x; simp [ball_eq_empty.2 hR]
    rw [hempty]
    exact ⟨fun x hx => absurd hx (Set.notMem_empty x), fun x hx => absurd hx (Set.notMem_empty x)⟩
  have h0 : e 0 ∈ Ω := hB (mem_ball_self hR)
  set F : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) := fun d =>
    cliffordPolynomialRealize (a + b) (polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d))
  have hF : ∀ d, CliffordContDiffOn 2 (F d) (e.symm ⁻¹' ball 0 R) ∧
      Set.EqOn (smoothDirac (F d)) 0 (e.symm ⁻¹' ball 0 R) := fun d => by
    have hm : PolynomialMonogenic (polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d)) :=
      polynomialMonogenic_polyaxialProjection (twoBlocks_disjoint a b) (twoBlocks_nonempty ha hb)
        twoBlocks_cover k ((mem_homogeneousMonogenicSubmodule _).1
          (taylorPolynomial_spec hn hΩ hf hD h0 d).1).2
    obtain ⟨hs, hd⟩ := polynomialMonogenic_realize_smoothMonogenic hm
    exact ⟨(hs.cliffordContDiff 2).contDiffOn, fun x _ => by
      change smoothDirac (F d) x = 0
      rw [show F d = _ from rfl, hd]; rfl⟩
  refine (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ' hF ?_).1
  rw [hΩe]
  refine (tendstoLocallyUniformlyOn_polyaxialComponent ha hb hΩ hf hD hB k).congr fun N v _ => ?_
  simp [F, cliffordCoordinatesL2, cliffordCoordinates, map_sum]

/-- **The polyaxial expansion `f = ∑_{(k)} Π_{(k)} f` on `B(0, R)`** ([DSS92, II.2.3.3, Theorem,
pp. 237–238]), pointwise, in coordinates: the double series `∑_{d, (k)} Π_{(k)} f_d` converges
absolutely (`exists_norm_polyaxialProjection_taylorPolynomial_le`), summing first over `(k)` gives
the Taylor series of `f`, and summing first over `d` gives the `Π_{(k)} f`. -/
theorem hasSum_polyaxialComponent {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    HasSum (fun k => cliffordCoordinatesL2 (polyaxialComponent f k) v)
      (cliffordCoordinatesL2 f v) := by
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_polyaxialProjection_taylorPolynomial_le ha hb hΩ
    hf hD hB (r := ‖v‖) (mem_ball_zero_iff.1 hv)
  set φ : ℕ × (Fin 2 → ℕ) → EuclideanCliffordCoordinates (a + b) := fun x =>
    cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
      (polyaxialProjection (twoBlocks a b) x.2 (taylorPolynomial f 0 x.1))) v
  have hφ : Summable φ := Summable.of_norm_bounded
    (summable_polyaxialMajorant (a + b) hC hq0 hq1) fun x => hbd x.2 x.1 v le_rfl
  -- summing over `(k)` first: the Taylor series
  have h1 := hφ.hasSum.prod_fiberwise fun d =>
    hasSum_polyaxialProjection_taylorPolynomial ha hb f d v
  have htaylor : HasSum (fun d =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (taylorPolynomial f 0 d)) v)
      (cliffordCoordinatesL2 f v) := by
    have h := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hf hD hB (y₀ := 0) hv
    simp only [sub_zero] at h
    exact h.congr_fun fun d => (taylorPolynomial_spec hn hΩ hf hD h0 d).2 v
  have htot : ∑' x, φ x = cliffordCoordinatesL2 f v := h1.unique htaylor
  -- summing over `d` first: the components
  have hψ : Summable (φ ∘ Prod.swap) :=
    (Equiv.prodComm (Fin 2 → ℕ) ℕ).summable_iff.2 hφ
  have h2 := hψ.hasSum.prod_fiberwise fun k => by
    have := (hψ.prod_factor k).hasSum
    rwa [show (∑' d, (φ ∘ Prod.swap) (k, d)) = cliffordCoordinatesL2 (polyaxialComponent f k) v from
      (cliffordCoordinatesL2_polyaxialComponent f k v).symm] at this
  rwa [show ∑' x, (φ ∘ Prod.swap) x = ∑' x, φ x from
    (Equiv.prodComm (Fin 2 → ℕ) ℕ).tsum_eq φ, htot] at h2

/-- **The polyaxial expansion converges locally uniformly on `B(0, R)`** ([DSS92, II.2.3.3,
Theorem, pp. 237–238]): the partial sums `∑_{(k) ∈ s} Π_{(k)} f` converge to `f` uniformly on every
compact subset of the ball, along finite sets `s` of indices. -/
theorem tendstoLocallyUniformlyOn_sum_polyaxialComponent :
    TendstoLocallyUniformlyOn
      (fun s : Finset (Fin 2 → ℕ) => fun v => ∑ k ∈ s, cliffordCoordinatesL2 (polyaxialComponent f k) v)
      (cliffordCoordinatesL2 f) atTop (ball 0 R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
    exists_norm_polyaxialProjection_taylorPolynomial_le ha hb hΩ hf hD hB hr
  set m : ℕ × (Fin 2 → ℕ) → ℝ := fun x =>
    if x.2 0 + x.2 1 ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ (a + b) * q ^ x.1 else 0
  have hm := summable_polyaxialMajorant (a + b) hC hq0 hq1
  have hm' : Summable (m ∘ Prod.swap) := (Equiv.prodComm (Fin 2 → ℕ) ℕ).summable_iff.2 hm
  have hbound : ∀ k, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) r,
      ‖cliffordCoordinatesL2 (polyaxialComponent f k) v‖ ≤ ∑' d, (m ∘ Prod.swap) (k, d) := by
    intro k v hv
    have hle : ∀ d, ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d))) v‖ ≤ (m ∘ Prod.swap) (k, d) :=
      fun d => hbd k d v (mem_ball_zero_iff.1 hv).le
    rw [cliffordCoordinatesL2_polyaxialComponent]
    exact tsum_of_norm_bounded (hm'.prod_factor k).hasSum hle
  refine ((tendstoUniformlyOn_tsum hm'.prod hbound).congr_right fun v hv => ?_).mono hKr
  exact (hasSum_polyaxialComponent ha hb hΩ hf hD hB (ball_subset_ball hr.le hv)).tsum_eq

end Expansion

end CliffordAnalysis
