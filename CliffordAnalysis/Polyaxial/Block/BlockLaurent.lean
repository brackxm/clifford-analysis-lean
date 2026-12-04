/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockExpansion
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialSignProjection

/-!
# The pieces `x^σ A^σ_{(k)}` of the components of a monogenic function on a ball

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` monogenic on an open set
containing `B(0, R)`, [DSS92, II.2.3.4, (2.6)–(2.7), p. 238] splits each component
`Π_{(k)} f = ∑_σ ω^σ A^σ_{(k)}`, `σ ∈ {0, 1}ᴺ`, with `A^σ_{(k)}(r_1ω_1, …, r_Nω_N) ∈ M_{(k)}` for
fixed radii, and `Γ_{ω_j}` acting on `ω^σ A^σ_{(k)}` by `−k_j` if `σ_j = 0` and `k_j + m_j − 1`
if `σ_j = 1`. Here `x^σ A^σ_{(k)}` is the termwise sum `∑_d Π^σ_{(k)} f_d` over the Taylor
polynomials of `f` at `0` (`polySignComponent`), `Π^σ_{(k)}` the sign projection of
`Spherical/Polyaxial/PolyaxialSignProjection.lean`.

* `polyaxialSignProjection_bound`, `polyaxialSignProjection_polyBlock_eq_zero_of_lt` — `Π^σ_{(k)}`
  has the pointwise bound of `Π_{(k)}` on products of spheres and kills the homogeneous
  polynomials of degree `< |k|`, so the estimates of `Polyaxial/Block/BlockExpansion.lean`
  (`exists_norm_taylorPolynomial_le_of_polySphereRadial`) apply.
* `tendstoLocallyUniformlyOn_polySignComponent` — `∑_d Π^σ_{(k)} f_d` converges locally
  uniformly on `B(0, R)`.
* `sum_cliffordCoordinatesL2_polySignComponent` — `Π_{(k)} f = ∑_σ x^σ A^σ_{(k)}` on `B(0, R)`.
* `exists_polySignComponent_polySphereRadialPoint` — **(2.6)**: on the product of spheres of
  radii `ρ_j`, `∑_j ρ_j² < R²`, `x^σ A^σ_{(k)} = ω^σ P(ω)` with `P ∈ M⁺_{(k)}`: the partial sums
  lie in the finite-dimensional, hence closed, space `{ω^σ P(ω)}` of `C(S, V)`.
* `exists_polyBlockComponent_polySphereRadialPoint` — **(2.6)–(2.7)**: at such radii
  `Π_{(k)} f = ∑_σ ω^σ P_σ(ω)`, `P_σ ∈ M⁺_{(k)}`, with
  `Γ_{ω_j}(x^σ P_σ) = ((−1)^{σ_j+1} k_j + σ_j (m_j − 1)) x^σ P_σ`.

## Deviations from the source

The domain is a ball about the origin, and `Γ_{ω_j}` is the polynomial operator `blockAngular`
applied to the representative `x^σ P_σ` of the piece at fixed radii, which agrees with
`x^σ A^σ_{(k)}` on the product of spheres of radii `ρ_j`. (2.7) for the one-block operator on
smooth functions, and the Laurent equations (2.8)–(2.9) in their Cartesian form, are
`Polyaxial/Block/BlockLaurentEquations.lean`; the polynomial form of (2.8) is
`Polynomial/PolyaxialLaurent.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-! ## The pieces `x^σ A^σ_{(k)}` of `Π_{(k)} f` -/

/-- `Π^σ_{(k)}` has the pointwise bound of `Π_{(k)}` on products of spheres. -/
theorem polyaxialSignProjection_bound (hm : ∀ j, 0 < m j) (σ : Fin N → Bool) :
    ∀ (k : Fin N → ℕ) (ρ : Fin N → ℝ) (P : CliffordPolynomial (polyDim m)) (p : PolySphere m),
      ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
          (polySphereRadialRestrictCoord m ρ (polyaxialSignProjection (polyBlock m) σ k P) p)‖ ≤
        polySupConst m k * ‖polySphereRadialRestrictL2 m ρ P‖ :=
  fun k ρ P p => norm_polySphereRadialRestrictCoord_polyaxialSignProjection_le hm ρ σ k P p

/-- `Π^σ_{(k)}` kills the homogeneous polynomials of degree `d < |k|`. -/
theorem polyaxialSignProjection_polyBlock_eq_zero_of_lt (hm : ∀ j, 0 < m j)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (d : ℕ) (Q : CliffordPolynomial (polyDim m))
    (hQ : Q ∈ homogeneousCliffordSubmodule (polyDim m) d) (hk : d < ∑ j, k j) :
    polyaxialSignProjection (polyBlock m) σ k Q = 0 := by
  rw [← polyaxialSignProjection_polyaxialProjection (polyBlock_disjoint m)
    (polyBlock_nonempty hm), polyaxialProjection_polyBlock_eq_zero_of_lt hm hQ hk, map_zero]

/-- **The piece `x^σ A^σ_{(k)}` of `Π_{(k)} f`**: `∑_d Π^σ_{(k)} f_d`, `f_d` the Taylor
polynomials of `f` at `0` ([DSS92, II.2.3.4, p. 238], `Π^σ_{(k)}` applied termwise), in
coordinates. -/
def polySignComponent (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m) :=
  fun x => (euclideanCliffordCoordinateEquiv (polyDim m)).symm (∑' d, cliffordCoordinatesL2
    (cliffordPolynomialRealize (polyDim m)
      (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d)))
    ((euclideanSpaceEquiv (polyDim m)).symm x))

theorem cliffordCoordinatesL2_polySignComponent
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (v : EuclideanSpace ℝ (Fin (polyDim m))) :
    cliffordCoordinatesL2 (polySignComponent m f σ k) v = ∑' d, cliffordCoordinatesL2
      (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) v := by
  simp [cliffordCoordinatesL2, cliffordCoordinates, polySignComponent]

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **`∑_d Π^σ_{(k)} f_d` converges locally uniformly on `B(0, R)`** to `x^σ A^σ_{(k)}`, in
coordinates. -/
theorem tendstoLocallyUniformlyOn_polySignComponent (σ : Fin N → Bool) (k : Fin N → ℕ) :
    TendstoLocallyUniformlyOn (fun L v => ∑ d ∈ Finset.range L, cliffordCoordinatesL2
        (cliffordPolynomialRealize (polyDim m) (polyaxialSignProjection (polyBlock m) σ k
          (taylorPolynomial f 0 d))) v)
      (cliffordCoordinatesL2 (polySignComponent m f σ k)) atTop (ball 0 R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_taylorPolynomial_le_of_polySphereRadial hm hn
    (fun k => polyaxialSignProjection (polyBlock m) σ k) (polyaxialSignProjection_bound hm σ)
    (polyaxialSignProjection_polyBlock_eq_zero_of_lt hm σ) hΩ hf hD hB hr
  have hu : Summable fun d : ℕ =>
      if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ polyDim m * q ^ d else 0 :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (polyDim m) hq0 hq1).mul_left C)
  refine ((tendstoUniformlyOn_tsum_nat hu fun d v hv => hbd k d v
    (mem_ball_zero_iff.1 hv).le).congr_right fun v _ => ?_).mono hKr
  exact (cliffordCoordinatesL2_polySignComponent f σ k v).symm

/-- **`Π_{(k)} f = ∑_σ x^σ A^σ_{(k)}` on `B(0, R)`** ([DSS92, II.2.3.4, p. 238]), in
coordinates. -/
theorem sum_cliffordCoordinatesL2_polySignComponent (k : Fin N → ℕ)
    {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : v ∈ ball 0 R) :
    ∑ σ, cliffordCoordinatesL2 (polySignComponent m f σ k) v =
      cliffordCoordinatesL2 (polyBlockComponent m f k) v := by
  have hs : ∀ σ : Fin N → Bool, Summable fun d => cliffordCoordinatesL2
      (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) v := fun σ => by
    obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_taylorPolynomial_le_of_polySphereRadial hm hn
      (fun k => polyaxialSignProjection (polyBlock m) σ k) (polyaxialSignProjection_bound hm σ)
      (polyaxialSignProjection_polyBlock_eq_zero_of_lt hm σ) hΩ hf hD hB
      (r := ‖v‖) (mem_ball_zero_iff.1 hv)
    have hu : Summable fun d : ℕ =>
        if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ polyDim m * q ^ d else 0 :=
      Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
        (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
        ((summable_add_two_pow_mul_geometric (polyDim m) hq0 hq1).mul_left C)
    exact Summable.of_norm_bounded hu fun d => hbd k d v le_rfl
  simp only [cliffordCoordinatesL2_polySignComponent, cliffordCoordinatesL2_polyBlockComponent]
  rw [← Summable.tsum_finsetSum fun σ _ => hs σ]
  congr 1
  funext d
  rw [← sum_polyaxialSignProjection (polyBlock_disjoint m) (polyBlock_nonempty hm)]
  simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]

/-- **(2.6) on a ball** ([DSS92, II.2.3.4, (2.6), p. 238]): on the product of spheres of radii
`ρ_j`, `∑_j ρ_j² < R²`, the piece `x^σ A^σ_{(k)}` of `Π_{(k)} f` is `ω^σ P(ω)` for some
`P ∈ M⁺_{(k)}`: the partial sums `∑_{d<L} Π^σ_{(k)} f_d` restrict to the finite-dimensional,
hence closed, space `{ω^σ P(ω) : P ∈ M⁺_{(k)}}` of `C(S, V)`
(`exists_polySphereRadialRestrictCoord_polyaxialSignProjection`), and converge uniformly on `S`
at these radii. -/
theorem exists_polySignComponent_polySphereRadialPoint (σ : Fin N → Bool) (k : Fin N → ℕ)
    (ρ : Fin N → ℝ) (hρ : Real.sqrt (∑ j, ρ j ^ 2) < R) :
    ∃ P ∈ blockMonogenicSubmodule (polyBlock m) k, ∀ ω : PolySphere m,
      polySignComponent m f σ k (polySphereRadialPoint m ρ ω) =
        cliffordPolynomialRealize (polyDim m) (blockPositionMonomial (polyBlock m) σ P)
          (polySpherePoint m ω) := by
  obtain ⟨pt, hptdef⟩ : ∃ pt : PolySphere m → EuclideanSpace ℝ (Fin (polyDim m)),
      pt = fun ω => (euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ ω) :=
    ⟨_, rfl⟩
  have hptc : Continuous pt := hptdef ▸
    (euclideanSpaceEquiv (polyDim m)).symm.continuous.comp (continuous_polySphereRadialPoint ρ)
  have hptn : ∀ ω, ‖pt ω‖ ≤ Real.sqrt (∑ j, ρ j ^ 2) := fun ω => by
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    simp only [hptdef]
    rw [polySphereRadialPoint, norm_sq_symm_polyFlattenEquiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ‖((ω j : unitSphere (m j)) : EuclideanSpace ℝ (Fin (m j)))‖ = 1 := by simp
    rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul, h1]
    simp
  have hK : Set.range pt ⊆ ball 0 R := by
    rintro _ ⟨ω, rfl⟩
    exact mem_ball_zero_iff.2 ((hptn ω).trans_lt hρ)
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (tendstoLocallyUniformlyOn_polySignComponent hm hn hΩ hf hD hB σ k) _ hK
    (isCompact_range hptc)
  have hU' := hU.comp pt
  rw [Set.preimage_range] at hU'
  rw [tendstoUniformlyOn_univ] at hU'
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)),
      G = fun L => polySphereRadialRestrictCoord m ρ (polyaxialSignProjection (polyBlock m) σ k
        (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)) := ⟨_, rfl⟩
  have hG : ∀ L ω, G L ω = ∑ d ∈ Finset.range L, cliffordCoordinatesL2
      (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) (pt ω) := by
    intro L ω
    simp [hGdef, hptdef, polySphereRadialRestrictCoord, cliffordCoordinatesL2, cliffordCoordinates,
      map_sum]
  have hGf : ∀ L, (⇑(G L)) = (fun L v => ∑ d ∈ Finset.range L, cliffordCoordinatesL2
      (cliffordPolynomialRealize (polyDim m) (polyaxialSignProjection (polyBlock m) σ k
        (taylorPolynomial f 0 d))) v) L ∘ pt := fun L => funext fun ω => hG L ω
  have hFc : Continuous (cliffordCoordinatesL2 (polySignComponent m f σ k) ∘ pt) :=
    hU'.continuous (Eventually.of_forall fun L => hGf L ▸ (G L).continuous).frequently
  have hT : Tendsto G atTop (𝓝 ⟨_, hFc⟩) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    simp only [hGf]
    exact hU'
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : blockMonogenicSubmodule (polyBlock m) k →ₗ[ℝ]
      C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)),
      Φ = (polySphereRestrictCoord m ∘ₗ polyaxialFischerPiece (polyBlock m) 0 σ) ∘ₗ
        (blockMonogenicSubmodule (polyBlock m) k).subtype := ⟨_, rfl⟩
  have hV := Submodule.isClosed_of_finiteDimensional (LinearMap.range Φ)
  have hmem : ∀ L, G L ∈ LinearMap.range Φ := fun L => by
    obtain ⟨P, hP, h⟩ := exists_polySphereRadialRestrictCoord_polyaxialSignProjection hm ρ σ k
      (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)
    exact ⟨⟨P, hP⟩, by simp only [hΦ, hGdef, h]; rfl⟩
  obtain ⟨⟨P, hP⟩, hPF⟩ := hV.mem_of_tendsto hT (Eventually.of_forall hmem)
  refine ⟨P, hP, fun ω => ?_⟩
  have h := congrArg (fun F : C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)) => F ω)
    hPF
  simp only [hΦ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    polySphereRestrictCoord_apply, polySphereRestrict_polyaxialFischerPiece,
    ContinuousMap.coe_mk] at h
  apply (euclideanCliffordCoordinateEquiv (polyDim m)).injective
  simp only [hptdef, cliffordCoordinatesL2, cliffordCoordinates, polySphereRestrict,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- **(2.6)–(2.7) for the components of a monogenic function on a ball** ([DSS92, II.2.3.4,
(2.6)–(2.7), p. 238]), `m_j ≥ 1`, `m ≥ 2`: on the product of spheres of radii `ρ_j`,
`∑_j ρ_j² < R²`, `Π_{(k)} f = ∑_σ ω^σ A^σ_{(k)}` with `A^σ_{(k)}(ρ_1·, …, ρ_N·) = P_σ|_S`,
`P_σ ∈ M⁺_{(k)}`, and `Γ_{ω_j}` acts on `x^σ P_σ` by `−k_j` (`σ_j = 0`) or `k_j + m_j − 1`
(`σ_j = 1`). -/
theorem exists_polyBlockComponent_polySphereRadialPoint (k : Fin N → ℕ) (ρ : Fin N → ℝ)
    (hρ : Real.sqrt (∑ j, ρ j ^ 2) < R) :
    ∃ P : (Fin N → Bool) → CliffordPolynomial (polyDim m),
      (∀ σ, P σ ∈ blockMonogenicSubmodule (polyBlock m) k) ∧
      (∀ σ j, blockAngular (polyBlock m j) (blockPositionMonomial (polyBlock m) σ (P σ)) =
        ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) •
          blockPositionMonomial (polyBlock m) σ (P σ)) ∧
      ∀ ω : PolySphere m, polyBlockComponent m f k (polySphereRadialPoint m ρ ω) =
        ∑ σ, cliffordPolynomialRealize (polyDim m) (blockPositionMonomial (polyBlock m) σ (P σ))
          (polySpherePoint m ω) := by
  choose P hP hval using fun σ =>
    exists_polySignComponent_polySphereRadialPoint hm hn hΩ hf hD hB σ k ρ hρ
  refine ⟨P, hP, fun σ j => ?_, fun ω => ?_⟩
  · have hcard : ((polyBlock m j).card : ℝ) = m j := by simp [polyBlock]
    rw [blockAngular_blockPositionMonomial (polyBlock m) (polyBlock_disjoint m) k
      (fun j => (hP σ j).1) (fun j => (hP σ j).2) σ j, hcard]
  · have hv : (euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ ω) ∈
        ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R := by
      refine mem_ball_zero_iff.2 (lt_of_le_of_lt (Real.le_sqrt_of_sq_le (le_of_eq ?_)) hρ)
      rw [polySphereRadialPoint, norm_sq_symm_polyFlattenEquiv]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ‖((ω j : unitSphere (m j)) : EuclideanSpace ℝ (Fin (m j)))‖ = 1 := by simp
      rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul, h1]
      simp
    have h := sum_cliffordCoordinatesL2_polySignComponent hm hn hΩ hf hD hB k hv
    simp only [cliffordCoordinatesL2, cliffordCoordinates,
      ContinuousLinearEquiv.apply_symm_apply, ← map_sum] at h
    rw [← (euclideanCliffordCoordinateEquiv (polyDim m)).injective h]
    exact Finset.sum_congr rfl fun σ _ => hval σ ω

end Expansion

end CliffordAnalysis
