/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentBall
public import CliffordAnalysis.Polyaxial.Block.BlockRadialSeries

/-!
# The toroidal Laurent family of a monogenic function

For `f` monogenic near `B(0, R)` in `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, this file assembles the radial
coefficients `G_{σ,i}` of the pieces `x^σ A^σ_{(k)}` of `f` ([DSS92, II.2.3.4, p. 239]) into
building blocks indexed by the toroidal index `γ ∈ ℤᴺ` ([DSS92, II.2.4.3, p. 242]), and shows
that `f` is the sum over the orders of the radial sums they define, off the block axes, and, for
blocks of size 2, that they satisfy (2.14) as vector equations in `M⁺_{(k)}`. With
`Polyaxial/Toroidal/ToroidalLaurentBall.lean` (a family satisfying (2.14) with coefficients `C²` across the
axes and a convergent sum over the orders defines a monogenic function on the ball) this is the
correspondence between monogenic functions and toroidal Laurent families, up to the regularity of
the family at the block axes.

* `hasSum_polyRadialSum_polySignRadialCoeff` — **`f` is the sum of its radial sums** off the
  block axes in `B(0, R)`: `f = ∑_{(k)} ∑_σ x^σ ∑_i G_{σ,i}(r²) P_{k,i}`, in coordinates.
* `toroidalRadialCoeff`, `toroidalRadialCoeff_toroidalIndex`, `toroidalRadialCoeff_mem` — the
  building block `H_γ(s) = ∑_i G_{σ,i}(s) P_{k,i} ∈ M⁺_{(k)}`, `(σ, (k)) = γ⁻¹`.
* `toroidalRadialSum_toroidalRadialCoeff`, `hasSum_toroidalRadialSum` — the toroidal sum of
  the family of one order is the radial sum of that order, so
  `f = ∑_{(k)} ∑_σ x^σ H_{γ(σ, (k))}(r²)` off the axes in `B(0, R)`.
* `radialPartial_congr_pos`, `toroidalLaurent_congr_pos` — `∂_{r_j}` and (2.14) at positive
  radii only see the building blocks at positive radii.
* `toroidalLaurentVec_toroidalRadialCoeff` — **(2.14) for the family**: for `m_j = 2` the blocks
  `A_γ(r) = r^{|γ|} H_γ(r²)` satisfy (2.14) in `M⁺_{(k)}` at positive radii in the ball.

## Deviations from the source

The source does not assemble these statements. The radial coefficients are those of
`polySignRadialCoeff`, defined at positive radii only, so the family is used off the block axes;
its regularity across `s_j = 0`, in the weaker form `RadialRegular`, and the characterization are
`Polyaxial/Toroidal/ToroidalLaurentBallCharacterization.lean`. `Polyaxial/Block/BlockRadialSeries.lean` expresses
each `G_{σ,i}` as a series of polynomials, which converges in the open orthant.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-! ## `∂_{r_j}` and (2.14) at positive radii -/

/-- `∂_{r_j}` at positive radii only sees the values at positive radii. -/
theorem radialPartial_congr_pos (j : Fin N) {F G : (Fin N → ℝ) → ℝ}
    (h : ∀ ρ, (∀ l, 0 < ρ l) → F ρ = G ρ) {ρ : Fin N → ℝ} (hρ : ∀ l, 0 < ρ l) :
    radialPartial j F ρ = radialPartial j G ρ := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [lt_mem_nhds (hρ j)] with t ht
  refine h _ fun l => ?_
  by_cases hl : l = j
  · subst hl; simpa using ht
  · rw [Function.update_of_ne hl]; exact hρ l

/-- `∂_{r_j}` of vector-valued functions at positive radii only sees the values at positive
radii. -/
theorem radialPartialVec_congr_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin N) {F G : (Fin N → ℝ) → E}
    (h : ∀ ρ, (∀ l, 0 < ρ l) → F ρ = G ρ) {ρ : Fin N → ℝ} (hρ : ∀ l, 0 < ρ l) :
    radialPartialVec j F ρ = radialPartialVec j G ρ := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [lt_mem_nhds (hρ j)] with t ht
  refine h _ fun l => ?_
  by_cases hl : l = j
  · subst hl; simpa using ht
  · rw [Function.update_of_ne hl]; exact hρ l

/-- (2.14) at positive radii only sees the building blocks at positive radii. -/
theorem toroidalLaurent_congr_pos {A B : (Fin N → ℤ) → (Fin N → ℝ) → ℝ}
    (h : ∀ γ ρ, (∀ l, 0 < ρ l) → A γ ρ = B γ ρ) (γ : Fin N → ℤ) {ρ : Fin N → ℝ}
    (hρ : ∀ l, 0 < ρ l) : toroidalLaurent A γ ρ = toroidalLaurent B γ ρ := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [radialPartial_congr_pos j (h _) hρ, h _ ρ hρ]

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **`f` is the sum of its radial sums off the block axes** ([DSS92, II.2.3.3–2.3.4,
pp. 237–239]): at `x` in `B(0, R)` with all `r_j(x) > 0`,
`f(x) = ∑_{(k)} ∑_σ x^σ ∑_i G_{σ,i}(r²) P_{k,i}(x)`, in coordinates. -/
theorem hasSum_polyRadialSum_polySignRadialCoeff {v : EuclideanSpace ℝ (Fin (polyDim m))}
    (hv : v ∈ ball 0 R) (hpos : ∀ j, 0 < polyBlockRadiusSq m (euclideanSpaceEquiv _ v) j) :
    HasSum (fun k => cliffordCoordinatesL2
        (polyRadialSum m k fun σ i => polySignRadialCoeff m f σ k i) v)
      (cliffordCoordinatesL2 f v) := by
  have hx : polyBlockRadiusSq m (euclideanSpaceEquiv _ v) ∈ polyRadialDomain N R := by
    refine ⟨hpos, ?_⟩
    rw [← norm_symm_eq_sqrt_sum_polyBlockRadiusSq, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_ball_zero_iff.1 hv
  refine (hasSum_polyBlockComponent hm hn hΩ hf hD hB hv).congr_fun fun k => ?_
  rw [← sum_cliffordCoordinatesL2_polySignComponent hm hn hΩ hf hD hB k hv]
  simp only [cliffordCoordinatesL2, cliffordCoordinates, polyRadialSum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [polySignComponent_eq_sum_radialCoeff hm hn hΩ hf hD hB σ k hx, map_sum]

end Expansion

/-! ## The toroidal family -/

/-- **The toroidal building block of `f`** `H_γ(s) = ∑_i G_{σ,i}(s) P_{k,i} ∈ M⁺_{(k)}`, with
`(σ, (k)) = γ⁻¹` (`σ_j = [γ_j < 0]`, `(k)` the order of `γ`), `G_{σ,i}` the radial coefficients
of `f`. -/
def toroidalRadialCoeff (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (γ : Fin N → ℤ)
    (s : Fin N → ℝ) : CliffordPolynomial (polyDim m) :=
  ∑ i, polySignRadialCoeff m f (fun j => decide (γ j < 0)) (toroidalOrder γ) i s •
    (polySignBasis m (toroidalOrder γ) i : CliffordPolynomial (polyDim m))

/-- `H_γ(s) ∈ M⁺_{(k(γ))}`. -/
theorem toroidalRadialCoeff_mem
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (γ : Fin N → ℤ)
    (s : Fin N → ℝ) :
    toroidalRadialCoeff m f γ s ∈ blockMonogenicSubmodule (polyBlock m) (toroidalOrder γ) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.coe_mem _)

/-- `H_{γ(σ, (k))}(s) = ∑_i G_{σ,i}(s) P_{k,i}`. -/
theorem toroidalRadialCoeff_toroidalIndex
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (s : Fin N → ℝ) :
    toroidalRadialCoeff m f (toroidalIndex σ k) s =
      ∑ i, polySignRadialCoeff m f σ k i s •
        (polySignBasis m k i : CliffordPolynomial (polyDim m)) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = toroidalIndex σ k := ⟨_, rfl⟩
  have hk : toroidalOrder γ = k := by rw [hγ, toroidalOrder_toroidalIndex]
  have hs : (fun j => decide (γ j < 0)) = σ := by
    rw [hγ]; funext j; simp [toroidalIndex_neg_iff]
  rw [← hγ]
  subst hk hs
  rfl

/-- `H_{γ(σ, (k))}(s) ∈ M⁺_{(k)}`. -/
theorem toroidalRadialCoeff_toroidalIndex_mem
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (s : Fin N → ℝ) :
    toroidalRadialCoeff m f (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k := by
  rw [toroidalRadialCoeff_toroidalIndex]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.coe_mem _)

/-- The coordinates of `H_{γ(σ, (k))}(s)` in `M⁺_{(k)}` are the `G_{σ,i}(s)`. -/
theorem polySignCoordExt_toroidalRadialCoeff
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (s : Fin N → ℝ) :
    polySignCoordExt m k (toroidalRadialCoeff m f (toroidalIndex σ k) s) =
      fun i => polySignRadialCoeff m f σ k i s := by
  rw [toroidalRadialCoeff_toroidalIndex]
  have h : (∑ i, polySignRadialCoeff m f σ k i s •
      (polySignBasis m k i : CliffordPolynomial (polyDim m))) =
      ((∑ i, polySignRadialCoeff m f σ k i s • polySignBasis m k i :
        blockMonogenicSubmodule (polyBlock m) k) : CliffordPolynomial (polyDim m)) := by
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [h, polySignCoordExt_coe, ← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

/-- The toroidal sum of the family of one order is the radial sum of that order. -/
theorem toroidalRadialSum_toroidalRadialCoeff
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (k : Fin N → ℕ) :
    toroidalRadialSum m {k} (toroidalRadialCoeff m f) =
      polyRadialSum m k fun σ i => polySignRadialCoeff m f σ k i := by
  rw [toroidalRadialSum_eq_sum_polyRadialSum {k} _ fun k' hk' σ s => by
    rw [Finset.mem_singleton.1 hk']; exact toroidalRadialCoeff_toroidalIndex_mem f σ k s]
  funext y
  rw [Finset.sum_singleton]
  simp only [polySignCoordExt_toroidalRadialCoeff]

section Toroidal

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **`f` is the sum over the orders of the toroidal sums of its family** off the block axes in
`B(0, R)`: `f = ∑_{(k)} ∑_σ x^σ H_{γ(σ, (k))}(r²)`, in coordinates. -/
theorem hasSum_toroidalRadialSum {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : v ∈ ball 0 R)
    (hpos : ∀ j, 0 < polyBlockRadiusSq m (euclideanSpaceEquiv _ v) j) :
    HasSum (fun k => cliffordCoordinatesL2 (toroidalRadialSum m {k} (toroidalRadialCoeff m f)) v)
      (cliffordCoordinatesL2 f v) := by
  simp only [toroidalRadialSum_toroidalRadialCoeff]
  exact hasSum_polyRadialSum_polySignRadialCoeff hm hn hΩ hf hD hB hv hpos

attribute [local instance] blockMonogenicNormedAddCommGroup blockMonogenicNormedSpace

/-- **(2.14) for the toroidal family of a monogenic function** ([DSS92, II.2.4.3, (2.14),
p. 242]): for blocks of size `m_j = 2` and `f` monogenic near `B(0, R)`, the building blocks
`A_γ(r) = r^{|γ|} H_γ(r²)`, read in `M⁺_{(k)}`, satisfy at every `γ = γ(τ, (k))` and radii
`ρ_j > 0`, `√(∑_j ρ_j²) < R`, the vector equation

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N)} = 0`. -/
theorem toroidalLaurentVec_toroidalRadialCoeff (hm2 : ∀ j, m j = 2) (k : Fin N → ℕ)
    (τ : Fin N → Bool) {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    toroidalLaurentVec (fun γ r => polyMonogenicProj m k
      ((∏ l, r l ^ (γ l).natAbs) • toroidalRadialCoeff m f γ (fun l => r l ^ 2)))
      (toroidalIndex τ k) ρ = 0 := by
  have hpos : ∀ (σ : Fin N → Bool) (i : Fin (polySignDim m k)) (r : Fin N → ℝ),
      (∀ l, 0 < r l) → (∏ l, r l ^ (toroidalIndex σ k l).natAbs) *
        polySignRadialCoeff m f σ k i (fun l => r l ^ 2) = polySignProfile m f σ k r i := by
    intro σ i r hr
    have hsq : ∀ j, √(r j ^ 2) = r j := fun j => Real.sqrt_sq (hr j).le
    have hne : (∏ j, r j ^ (k j + (σ j).toNat)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hr j).ne'
    simp only [natAbs_toroidalIndex, polySignRadialCoeff, hsq]
    rw [← mul_assoc, show (∏ l, r l ^ ((σ l).toNat + k l)) = ∏ j, r j ^ (k j + (σ j).toNat) from
      Finset.prod_congr rfl fun l _ => by rw [add_comm], mul_inv_cancel₀ hne, one_mul]
  have hfam : ∀ j, (fun r : Fin N → ℝ => polyMonogenicProj m k ((∏ l, r l ^
      (Function.update (toroidalIndex τ k) j (-toroidalIndex τ k j - 1) l).natAbs) •
        toroidalRadialCoeff m f (Function.update (toroidalIndex τ k) j
          (-toroidalIndex τ k j - 1)) (fun l => r l ^ 2))) =
      fun r : Fin N → ℝ => ∑ i, ((∏ l, r l ^ (toroidalIndex (blockFlip j τ) k l).natAbs) *
        polySignRadialCoeff m f (blockFlip j τ) k i (fun l => r l ^ 2)) •
          polySignBasis m k i := fun j => by
    rw [← toroidalIndex_blockFlip]
    funext r
    rw [map_smul, polyMonogenicProj_apply, polySignCoordExt_toroidalRadialCoeff, Finset.smul_sum]
    simp only [smul_smul]
  -- compare with the profiles, which satisfy (2.14), at positive radii
  have hA : ∀ j, ∀ r : Fin N → ℝ, (∀ l, 0 < r l) →
      (fun r : Fin N → ℝ => polyMonogenicProj m k ((∏ l, r l ^
      (Function.update (toroidalIndex τ k) j (-toroidalIndex τ k j - 1) l).natAbs) •
        toroidalRadialCoeff m f (Function.update (toroidalIndex τ k) j
          (-toroidalIndex τ k j - 1)) (fun l => r l ^ 2))) r =
      polyMonogenicProj m k (toroidalProfile m f
        (Function.update (toroidalIndex τ k) j (-toroidalIndex τ k j - 1)) r) := by
    intro j r hr
    rw [hfam j, polyMonogenicProj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [hpos _ i r hr]
    have h := congrFun (toroidalProfile_apply_eq_sum f
      ((LinearMap.proj i).comp (polySignCoordExt m k))
      (Function.update (toroidalIndex τ k) j (-toroidalIndex τ k j - 1))
      (by rw [toroidalOrder_update, toroidalOrder_toroidalIndex])) r
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h
    rw [h]
    simp only [polySignCoordExt_coe, Module.Basis.equivFun_self, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← toroidalIndex_blockFlip]
    congr 1
    funext l
    simp [toroidalIndex_neg_iff]
  have heq : toroidalLaurentVec (fun γ r => polyMonogenicProj m k
      ((∏ l, r l ^ (γ l).natAbs) • toroidalRadialCoeff m f γ (fun l => r l ^ 2)))
      (toroidalIndex τ k) ρ = toroidalLaurentVec
        (fun γ r => polyMonogenicProj m k (toroidalProfile m f γ r)) (toroidalIndex τ k) ρ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [radialPartialVec_congr_pos j (hA j) hρ0]
    have h := hA j ρ hρ0
    beta_reduce at h ⊢
    rw [h]
  rw [heq]
  exact toroidalLaurentVec_toroidalProfile hm hn hΩ hf hD hB hm2 k τ hρ0 hρ

end Toroidal

end CliffordAnalysis
