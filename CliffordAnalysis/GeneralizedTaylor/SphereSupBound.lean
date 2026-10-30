/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereDecay
public import CliffordAnalysis.Spherical.Polyaxial.BiSphereSupBound

/-!
# A pointwise bound for the space of degree `k` on `S^{a−1}`

For `ℝ^{a+b} = ℝ^a × ℝ^b`: the continuous functions of degree `k` on `S^{a−1}` (the restrictions
to `S^{a−1} × {0}` of the polynomials of `T_k`) are bounded pointwise by their norm in
`L₂(S^{a−1}; Cl_{0,a+b})`, with a constant polynomial in `k` — the single-sphere case of the
estimate behind [DSS92, II.2.3, p. 237] (`Spherical/Polyaxial/BiSphereSupBound.lean` for two spheres).

* `inner_xSphereContinuousL2_eq_integral` — the inner product, coordinatewise.
* `xPiece`, `exists_xSphereRestrictCoord_blockProjection` — on `S^{a−1} × {0}`,
  `Π(k) P = G₀ + x G₁` with `G₀`, `G₁ ∈ M⁺(k)` (`r_x² = 1` there).
* `sliceFirst_coordinate_xPiece_mem`, `sum_sq_xSphereRestrictCoord_xPiece_le` — the coordinates
  of `x^σ G` are spherical harmonics of degree `k + σ` in `x`, so
  `∑_s (x^σ G)_s(ω)² ≤ (dim H_{k+σ}(a)/σ_a) ‖(x^σ G)|_S‖²`.
* `inner_xPiece_false_true` — the two pieces are orthogonal.
* `norm_apply_le_of_mem_xSphereDegreeC` — **the pointwise bound**:
  `|F(ω)| ≤ (√(dim H_k(a)/σ_a) + √(dim H_{k+1}(a)/σ_a)) ‖[F]‖`.

## Deviations from the source

None in substance; the source uses the estimate for the polyaxial projections on products of
spheres, here it is stated for the one sphere `S^{a−1}` with `y` frozen at `0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory MvPolynomial

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- The inner product of `L₂(S^{a−1}; Cl_{0,a+b})` on continuous functions, coordinatewise. -/
theorem inner_xSphereContinuousL2_eq_integral
    (F G : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) :
    inner ℝ (xSphereContinuousL2 a b F) (xSphereContinuousL2 a b G) =
      ∫ ω, ∑ s, F ω s * G ω s ∂sphereMeasure a := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [xSphereContinuousL2_ae_eq F, xSphereContinuousL2_ae_eq G] with ω h₁ h₂
  rw [h₁, h₂, inner_cliffordCoordinatesEuclideanEquiv]

/-- `x^σ G`, `σ ∈ {0, 1}`. -/
def xPiece (σ : Bool) (G : CliffordPolynomial (a + b)) : CliffordPolynomial (a + b) :=
  (blockPosition (firstBlock a b))^[σ.toNat] G

theorem blockPositionMonomial_single (σ : Bool) (G : CliffordPolynomial (a + b)) :
    blockPositionMonomial (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => σ) G = xPiece σ G := by
  simp [blockPositionMonomial, blockPositionProd, List.finRange_succ, xPiece]
  rfl

theorem xSphereRestrictCoord_apply_apply (P : CliffordPolynomial (a + b)) (ω : unitSphere a)
    (s : Finset (Fin (a + b))) :
    xSphereRestrictCoord 1 (0 : EuclideanPoint b) P ω s =
      scalarSphereRestrict a (sliceFirst 0 (cliffordPolynomialCoordinate (a + b) P s)) ω := by
  simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]
  simp [scalarSphereRestrict, eval_sliceFirst, xSpherePoint]

/-- **The pointwise bound for a piece**: for `G ∈ M⁺(k)` (in `x`),
`∑_s (x^σ G)_s(ω)² ≤ (dim H_{k+σ}(a)/σ_a) ‖(x^σ G)|_{S^{a−1} × {0}}‖²`, the coordinates of
`x^σ G` being spherical harmonics of degree `k + σ` in `x`. -/
theorem sum_sq_xSphereRestrictCoord_xPiece_le {k : ℕ} {G : CliffordPolynomial (a + b)}
    (hG : G ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k)
    (σ : Bool) (ω : unitSphere a) :
    ∑ s, xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece σ G) ω s ^ 2 ≤
      sphericalHarmonicSupConst a (k + σ.toNat) ^ 2 *
        ‖xSphereContinuousL2 a b (xSphereRestrictCoord 1 0 (xPiece σ G))‖ ^ 2 := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hD : ∀ j, blockDirac ((fun _ : Fin 1 => twoBlocks a b 0) j) G = 0 := fun j => (hG j).1
  have hE : ∀ j, blockEuler ((fun _ : Fin 1 => twoBlocks a b 0) j) G =
      (((fun _ : Fin 1 => k) j : ℕ) : ℝ) • G := fun j => (hG j).2
  have hq : ∀ s, sliceFirst 0 (cliffordPolynomialCoordinate (a + b) (xPiece σ G) s) ∈
      scalarHarmonicSubmodule a (k + σ.toNat) := fun s => by
    have h1 := blockDirac_blockDirac_blockPositionMonomial _ hdisj _ hD hE (fun _ => σ) 0
    have h2 := blockEuler_blockPositionMonomial _ hdisj _ hE (fun _ => σ) 0
    rw [blockPositionMonomial_single] at h1 h2
    exact sliceFirst_coordinate_mem_scalarHarmonicSubmodule h1 h2 s 0
  rw [← real_inner_self_eq_norm_sq, inner_xSphereContinuousL2_eq_integral,
    integral_finsetSum _ fun s _ => ?_, Finset.mul_sum]
  · refine Finset.sum_le_sum fun s _ => ?_
    simp only [xSphereRestrictCoord_apply_apply, ← sq]
    exact sq_scalarSphereRestrict_le (hq s) ω
  · have hc := (continuous_apply s).comp
      (xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece σ G)).continuous
    exact (hc.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sliceFirst_coordinate_xPiece_mem {k : ℕ} {G : CliffordPolynomial (a + b)}
    (hG : G ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k)
    (σ : Bool) (s : Finset (Fin (a + b))) :
    sliceFirst 0 (cliffordPolynomialCoordinate (a + b) (xPiece σ G) s) ∈
      scalarHarmonicSubmodule a (k + σ.toNat) := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hD : ∀ j, blockDirac ((fun _ : Fin 1 => twoBlocks a b 0) j) G = 0 := fun j => (hG j).1
  have hE : ∀ j, blockEuler ((fun _ : Fin 1 => twoBlocks a b 0) j) G =
      (((fun _ : Fin 1 => k) j : ℕ) : ℝ) • G := fun j => (hG j).2
  have h1 := blockDirac_blockDirac_blockPositionMonomial _ hdisj _ hD hE (fun _ => σ) 0
  have h2 := blockEuler_blockPositionMonomial _ hdisj _ hE (fun _ => σ) 0
  rw [blockPositionMonomial_single] at h1 h2
  exact sliceFirst_coordinate_mem_scalarHarmonicSubmodule h1 h2 s 0

/-- The pieces of degree `k` and `k + 1` are orthogonal on `S^{a−1}`. -/
theorem inner_xPiece_false_true {k : ℕ} {G G' : CliffordPolynomial (a + b)}
    (hG : G ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k)
    (hG' : G' ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) :
    inner ℝ (xSphereContinuousL2 a b (xSphereRestrictCoord 1 (0 : EuclideanPoint b)
        (xPiece false G)))
      (xSphereContinuousL2 a b (xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece true G'))) =
      0 := by
  rw [inner_xSphereContinuousL2_eq_integral, integral_finsetSum _ fun s _ => ?_]
  · refine Finset.sum_eq_zero fun s _ => ?_
    simp only [xSphereRestrictCoord_apply_apply]
    exact integral_scalarSphereRestrict_mul_eq_zero_of_ne
      (sliceFirst_coordinate_xPiece_mem hG false s) (sliceFirst_coordinate_xPiece_mem hG' true s)
      (by simp)
  · have hc := (continuous_apply s).comp
      (xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece false G)).continuous
    have hc' := (continuous_apply s).comp
      (xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece true G')).continuous
    exact (hc.mul hc').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem xPiece_add (σ : Bool) (G G' : CliffordPolynomial (a + b)) :
    xPiece σ (G + G') = xPiece σ G + xPiece σ G' := by
  cases σ <;> simp [xPiece, map_add]

theorem xPiece_zero (σ : Bool) : xPiece σ (0 : CliffordPolynomial (a + b)) = 0 := by
  cases σ <;> simp [xPiece]

/-- **On `S^{a−1} × {0}`, `Π(k) P = G₀ + x G₁`** with `G₀`, `G₁ ∈ M⁺(k)`: `r_x² = 1` there. -/
theorem exists_xSphereRestrictCoord_blockProjection (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (P : CliffordPolynomial (a + b)) :
    ∃ G : Bool → CliffordPolynomial (a + b),
      (∀ σ, G σ ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      xSphereRestrictCoord 1 (0 : EuclideanPoint b) (blockProjection (twoBlocks a b) 0 k P) =
        ∑ σ : Bool, xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece σ (G σ)) := by
  classical
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hne : ∀ _ : Fin 1, (twoBlocks a b 0).Nonempty := fun _ => twoBlocks_nonempty ha hb 0
  refine polyaxialFischer_induction hdisj hne (motive := fun P => ∃ G : Bool →
      CliffordPolynomial (a + b),
      (∀ σ, G σ ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      xSphereRestrictCoord 1 (0 : EuclideanPoint b) (blockProjection (twoBlocks a b) 0 k P) =
        ∑ σ : Bool, xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece σ (G σ)))
    (fun i s l F hF => ?_) ⟨fun _ => 0, fun _ => zero_mem _, by simp [xPiece_zero]⟩
    (fun P Q ⟨G, hG, h⟩ ⟨G', hG', h'⟩ => ⟨G + G', fun σ => add_mem (hG σ) (hG' σ), by
      simp only [map_add, h, h', Pi.add_apply, xPiece_add, Finset.sum_add_distrib]⟩) P
  have hi : i = Finsupp.single 0 (i 0) := by
    refine Finsupp.ext fun j => ?_
    rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  have hs : s = fun _ => s 0 := funext fun j => by rw [Subsingleton.elim j 0]
  simp only [blockProjection]
  rw [polyaxialProjection_piece hdisj hne _ l i s hF]
  split_ifs with hl
  · subst hl
    refine ⟨fun σ => if σ = s 0 then F else 0, fun σ => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hF
      · exact zero_mem _
    · simp only [apply_ite, xPiece_zero, map_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [hi, hs, polyaxialFischerPiece_singleBlock]
      ext ω t
      simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have h20 : twoBlocks a b 0 = firstBlock a b := rfl
      rw [cliffordPolynomialRealize_polynomialScalarMul, map_pow, h20,
        eval_xSpherePoint_blockRadiusSq, one_pow, one_smul]
      rfl
  · exact ⟨fun _ => 0, fun _ => zero_mem _, by simp [xPiece_zero]⟩

/-- **The pointwise bound for the space of degree `k` on `S^{a−1}`** ([DSS92, II.2.3, p. 237;
the estimate of `norm_biSphereRestrictCoord_polyaxialProjection_le` for one sphere]): every `F`
of `xSphereDegreeC a b k` has
`|F(ω)| ≤ (√(dim H_k(a)/σ_a) + √(dim H_{k+1}(a)/σ_a)) ‖[F]‖`, `|·|` the Euclidean norm of the
coordinates. -/
theorem norm_apply_le_of_mem_xSphereDegreeC (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {F : C(unitSphere a, EuclideanCliffordCoordinates (a + b))} (hF : F ∈ xSphereDegreeC a b k)
    (ω : unitSphere a) :
    ‖cliffordCoordinatesEuclideanEquiv (a + b) (F ω)‖ ≤
      (sphericalHarmonicSupConst a k + sphericalHarmonicSupConst a (k + 1)) *
        ‖xSphereContinuousL2 a b F‖ := by
  obtain ⟨P, rfl⟩ := hF
  obtain ⟨G, hG, hsum⟩ := exists_xSphereRestrictCoord_blockProjection ha hb k P
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [hsum]
  set u : Bool → XSphereL2 a b := fun σ =>
    xSphereContinuousL2 a b (xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece σ (G σ)))
    with hu
  have hU : xSphereContinuousL2 a b (∑ σ : Bool, xSphereRestrictCoord 1 (0 : EuclideanPoint b)
      (xPiece σ (G σ))) = u false + u true := by
    rw [map_sum, Fintype.sum_bool]
    exact add_comm _ _
  have horth : inner ℝ (u false) (u true) = 0 := inner_xPiece_false_true (hG false) (hG true)
  have hσ : ∀ σ, ‖u σ‖ ≤ ‖u false + u true‖ := fun σ => by
    have h2 : ‖u false + u true‖ ^ 2 = ‖u false‖ ^ 2 + ‖u true‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, horth,
        real_inner_comm (u false) (u true), horth]
      ring
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    cases σ <;> nlinarith [sq_nonneg ‖u false‖, sq_nonneg ‖u true‖]
  have hC : ∀ l, 0 ≤ sphericalHarmonicSupConst a l := fun _ => Real.sqrt_nonneg _
  have hw : ∀ σ : Bool, ‖cliffordCoordinatesEuclideanEquiv (a + b)
      (xSphereRestrictCoord 1 (0 : EuclideanPoint b) (xPiece σ (G σ)) ω)‖ ≤
      sphericalHarmonicSupConst a (k + σ.toNat) * ‖u σ‖ := fun σ => by
    have h := sum_sq_xSphereRestrictCoord_xPiece_le (hG σ) σ ω
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (hC _) (norm_nonneg _)) two_ne_zero,
      ← real_inner_self_eq_norm_sq, inner_cliffordCoordinatesEuclideanEquiv]
    simp only [← sq]
    calc _ ≤ _ := h
      _ = _ := by rw [hu]; ring
  rw [hU, ContinuousMap.coe_sum, Finset.sum_apply, map_sum, Fintype.sum_bool]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ sphericalHarmonicSupConst a (k + 1) * ‖u false + u true‖ +
        sphericalHarmonicSupConst a k * ‖u false + u true‖ := by
      refine add_le_add ?_ ?_
      · exact (hw true).trans (mul_le_mul_of_nonneg_left (hσ true) (hC _))
      · simpa using (hw false).trans (mul_le_mul_of_nonneg_left (hσ false) (hC _))
    _ = _ := by ring

end CliffordAnalysis
