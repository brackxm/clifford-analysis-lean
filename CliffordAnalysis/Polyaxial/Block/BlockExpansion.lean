/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.PolyaxialExpansion
public import CliffordAnalysis.Spherical.Polyaxial.PolySphereSupBound

/-!
# The polyaxial expansion on a ball for `N` blocks

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, with the consecutive blocks `M_j`
(`polyBlock`), and `f` monogenic on an open set containing the ball `B(0, R)`, the projections
`Π_{(k)}` of the polyaxial decomposition, applied to the Taylor polynomials `f_d` of `f` at `0`,
give monogenic functions `Π_{(k)} f = ∑_d Π_{(k)} f_d` on `B(0, R)`, and `f = ∑_{(k)} Π_{(k)} f`
there, uniformly on compact subsets — [DSS92, II.2.3.3, Theorem, pp. 237–238] on a ball about the
origin, for any number of blocks. `Polyaxial/PolyaxialExpansion.lean` is the case of two blocks
`ℝ^a × ℝ^b`; the proof is the same, on the `N`-block pointwise bound of
`Spherical/Polyaxial/PolySphereSupBound.lean`.

* `polySupConst_le` — the constant `K_{(k)}` of the pointwise bound for `Π_{(k)}` grows like
  `(|k| + 2)^m`, `|k| = k_1 + ⋯ + k_N`, through `dim H_j(n) ≤ (j + 1)ⁿ`.
* `exists_eq_polySphereRadialPoint`,
  `norm_cliffordCoordinatesL2_polyaxialProjection_polyBlock_le` — every `x ∈ ℝ^m` is `(ρ_1ω_1, …, ρ_Nω_N)` with all `(ρ_1η_1, …, ρ_Nη_N)` of norm `|x|`
  (`norm_sq_symm_polyFlattenEquiv`: `|x|² = ∑_j |x_j|²`), so
  `|(Π_{(k)} P)(x)| ≤ K_{(k)} √Σ(S) √(2^m) sup_{|y| ≤ r} |P(y)|` for `|x| ≤ r`.
* `polyaxialProjection_polyBlock_mem_homogeneous`, `polyaxialProjection_polyBlock_eq_zero_of_lt`
  — `Π_{(k)}` keeps the degree, and kills the homogeneous polynomials of degree `d < |k|`.
* `norm_cliffordCoordinatesL2_le_of_polySphereRadial`,
  `exists_norm_taylorPolynomial_le_of_polySphereRadial` — the two estimates below for any family
  `T_{(k)}` with the pointwise bound of `Π_{(k)}` on products of spheres that kills the
  homogeneous polynomials of degree `< |k|`.
* `exists_norm_polyaxialProjection_polyBlock_taylorPolynomial_le` — for `r < R`,
  `|(Π_{(k)} f_d)(x)| ≤ C (d + 2)^m q^d` on `B̄(0, r)`, `q < 1`, and `Π_{(k)} f_d = 0` for `d < |k|`;
  the majorant is summable over `(d, (k))` (`summable_polyBlockMajorant`).
* `polyBlockComponent`, `tendstoLocallyUniformlyOn_polyBlockComponent`,
  `polyBlockComponent_monogenic` — `Π_{(k)} f = ∑_d Π_{(k)} f_d` converges locally uniformly on
  `B(0, R)`, and is monogenic there (Weierstrass).
* `hasSum_polyBlockComponent`, `tendstoLocallyUniformlyOn_sum_polyBlockComponent` — **the
  polyaxial expansion** `f = ∑_{(k)} Π_{(k)} f` on `B(0, R)`, pointwise and uniformly on compact
  subsets.

Values are compared through their coordinates (`cliffordCoordinatesL2`), with the sup norm.

## Deviations from the source

The source states the theorem on any domain invariant under `Spin(m_1) × ⋯ × Spin(m_N)` and
passes from `L₂` convergence to uniform convergence on compacta through its Theorem 0.2.10
(p. 238). Here the domain is a ball about the origin, `Π_{(k)} f` is defined termwise on the
Taylor series, and the double series `∑_{d, (k)} Π_{(k)} f_d` is shown to converge absolutely and
locally uniformly instead. The hypothesis `m ≥ 2` replaces the source's `n ≥ 2` blocks; it is
what the Taylor expansion of monogenic functions needs.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-! ## The constant grows polynomially -/

/-- **The constant of the pointwise bound grows polynomially in `(k)`**, `m_j ≥ 1`:
`∑_σ ∏_j √(dim H_{k_j+σ_j}(m_j)/σ_{m_j}) ≤ 2^N / ∏_j √σ_{m_j} · (|k| + 2)^m`,
`|k| = k_1 + ⋯ + k_N`, through `dim H_j(n) ≤ (j + 1)ⁿ`. -/
theorem polySupConst_le (hm : ∀ j, 0 < m j) (k : Fin N → ℕ) :
    polySupConst m k ≤
      2 ^ N / (∏ j, Real.sqrt ((sphereMeasure (m j)).real Set.univ)) *
        (((∑ j, k j : ℕ) : ℝ) + 2) ^ polyDim m := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((∑ j, k j : ℕ) : ℝ) + 2 := ⟨_, rfl⟩
  rw [← hKdef]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∏ j, Real.sqrt ((sphereMeasure (m j)).real Set.univ) := ⟨_, rfl⟩
  rw [← hs]
  have hK : ∀ j (b : Bool), ((k j + b.toNat : ℕ) : ℝ) + 1 ≤ K := fun j b => by
    have h1 : k j ≤ ∑ j, k j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : b.toNat ≤ 1 := by cases b <;> simp
    have : k j + b.toNat + 1 ≤ ∑ j, k j + 2 := by omega
    rw [hKdef]
    exact_mod_cast this
  have hterm : ∀ σ : Fin N → Bool, ∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat) ≤
      K ^ polyDim m / s := fun σ => by
    calc ∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat)
        ≤ ∏ j, (K ^ m j / Real.sqrt ((sphereMeasure (m j)).real Set.univ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun j _ => ?_
          refine (sphericalHarmonicSupConst_le (hm j) _).trans ?_
          gcongr
          exact hK j (σ j)
      _ = K ^ polyDim m / s := by
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← polyDim_eq_sum, hs]
  calc polySupConst m k ≤ ∑ _σ : Fin N → Bool, K ^ polyDim m / s :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = 2 ^ N / s * K ^ polyDim m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ## Points of `ℝ^m` on products of spheres -/

/-- Summing over the coordinates of `ℝ^m` is summing over the blocks and their coordinates. -/
theorem sum_polyIndex {M : Type*} [AddCommMonoid M] (g : Fin (polyDim m) → M) :
    ∑ i, g i = ∑ j, ∑ r : Fin (m j), g (polyIndex m j r) := by
  rw [← Fintype.sum_sigma (fun x : (j : Fin N) × Fin (m j) => g (polyIndex m x.1 x.2))]
  refine (Fintype.sum_bijective (fun x : (j : Fin N) × Fin (m j) => polyIndex m x.1 x.2)
    ⟨fun x y h => ?_, fun i => ?_⟩ _ _ fun _ => rfl).symm
  · obtain ⟨j, r⟩ := x
    obtain ⟨j', r'⟩ := y
    obtain rfl := polyIndex_block_eq m h
    obtain rfl := polyIndex_injective m j h
    rfl
  · obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
    exact ⟨⟨j, r⟩, rfl⟩

/-- `|(x_1, …, x_N)|² = ∑_j |x_j|²`. -/
theorem norm_sq_symm_polyFlattenEquiv (x : (j : Fin N) → EuclideanPoint (m j)) :
    ‖(euclideanSpaceEquiv (polyDim m)).symm (polyFlattenEquiv m x)‖ ^ 2 =
      ∑ j, ‖(euclideanSpaceEquiv (m j)).symm (x j)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, euclideanSpaceEquiv, Real.norm_eq_abs, sq_abs]
  rw [sum_polyIndex]
  simp [polyFlattenEquiv_polyIndex]

/-- **Every point of `ℝ^m` is `(ρ_1ω_1, …, ρ_Nω_N)`**, `m_j ≥ 1`, with `∑_j ρ_j² = |x|²`, so
every point `(ρ_1η_1, …, ρ_Nη_N)` has the norm of `x`. -/
theorem exists_eq_polySphereRadialPoint (hm : ∀ j, 0 < m j)
    (v : EuclideanSpace ℝ (Fin (polyDim m))) :
    ∃ (ρ : Fin N → ℝ) (p : PolySphere m),
      euclideanSpaceEquiv (polyDim m) v = polySphereRadialPoint m ρ p ∧
      ∀ p', ‖(euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ p')‖ = ‖v‖ := by
  obtain ⟨x, hx⟩ : ∃ x : (j : Fin N) → EuclideanPoint (m j),
      x = fun j r => euclideanSpaceEquiv (polyDim m) v (polyIndex m j r) := ⟨_, rfl⟩
  have hv : euclideanSpaceEquiv (polyDim m) v = polyFlattenEquiv m x := by
    funext i
    obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
    rw [polyFlattenEquiv_polyIndex, hx]
  choose η hη using fun j => exists_eq_norm_smul_unitSphere (hm j)
    ((euclideanSpaceEquiv (m j)).symm (x j))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin N → ℝ, ρ = fun j => ‖(euclideanSpaceEquiv (m j)).symm (x j)‖ :=
    ⟨_, rfl⟩
  have hxj : x = fun j => ρ j • euclideanSpaceEquiv (m j) (η j) := by
    funext j
    rw [← map_smul, hρ, ← hη j, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨ρ, η, by rw [hv, polySphereRadialPoint, hxj], fun p' => ?_⟩
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have hv' : v = (euclideanSpaceEquiv (polyDim m)).symm (polyFlattenEquiv m x) := by
    rw [← hv]; simp
  rw [polySphereRadialPoint, norm_sq_symm_polyFlattenEquiv, hv', norm_sq_symm_polyFlattenEquiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ‖((p' j : unitSphere (m j)) : EuclideanSpace ℝ (Fin (m j)))‖ = 1 := by simp
  rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul, h1, hρ]
  simp

/-! ## `Π_{(k)}` at a point of a ball -/

/-- **An operator bounded on every product of spheres is bounded on balls**, `m_j ≥ 1`: if
`|(T P)(ρ_1ω_1, …, ρ_Nω_N)| ≤ K ‖P(ρ·)|_S‖` for all radii, and `|P(y)| ≤ M` for `|y| ≤ r`, then
`|(T P)(x)| ≤ K √Σ(S) √(2^m) M` for `|x| ≤ r`. -/
theorem norm_cliffordCoordinatesL2_le_of_polySphereRadial (hm : ∀ j, 0 < m j)
    (T : CliffordPolynomial (polyDim m) →ₗ[ℝ] CliffordPolynomial (polyDim m)) {K : ℝ}
    (hK : 0 ≤ K)
    (hT : ∀ (ρ : Fin N → ℝ) (P : CliffordPolynomial (polyDim m)) (p : PolySphere m),
      ‖cliffordCoordinatesEuclideanEquiv (polyDim m) (polySphereRadialRestrictCoord m ρ (T P) p)‖ ≤
        K * ‖polySphereRadialRestrictL2 m ρ P‖)
    (P : CliffordPolynomial (polyDim m)) {r M : ℝ}
    (hM : ∀ y : EuclideanSpace ℝ (Fin (polyDim m)), ‖y‖ ≤ r →
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) P) y‖ ≤ M)
    {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : ‖v‖ ≤ r) :
    ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (T P)) v‖ ≤
      K * (Real.sqrt ((polySphereMeasure m).real Set.univ) * (Real.sqrt (2 ^ polyDim m) * M)) := by
  obtain ⟨ρ, p, hvp, hnorm⟩ := exists_eq_polySphereRadialPoint hm v
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM v hv)
  have hval : ∀ (Q : CliffordPolynomial (polyDim m)) (p' : PolySphere m),
      polySphereRadialRestrictCoord m ρ Q p' =
        cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) Q)
          ((euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ p')) := fun Q p' => by
    simp [polySphereRadialRestrictCoord, cliffordCoordinatesL2, cliffordCoordinates]
  have hL2 : ‖polySphereRadialRestrictL2 m ρ P‖ ≤
      Real.sqrt ((polySphereMeasure m).real Set.univ) * (Real.sqrt (2 ^ polyDim m) * M) := by
    have h := Lp.norm_le_of_ae_bound (μ := polySphereMeasure m)
      (f := polySphereRadialRestrictL2 m ρ P) (C := Real.sqrt (2 ^ polyDim m) * M)
      (by positivity) (by
        change ∀ᵐ q ∂polySphereMeasure m,
          ‖polySphereContinuousL2 m (polySphereRadialRestrictCoord m ρ P) q‖ ≤ _
        filter_upwards [polySphereContinuousL2_ae_eq (polySphereRadialRestrictCoord m ρ P)]
          with q hq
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
  calc _ = ‖polySphereRadialRestrictCoord m ρ (T P) p‖ := by
        rw [hval, ← hvp, ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
          (polySphereRadialRestrictCoord m ρ (T P) p)‖ :=
        norm_le_norm_cliffordCoordinatesEuclideanEquiv _
    _ ≤ K * ‖polySphereRadialRestrictL2 m ρ P‖ := hT ρ P p
    _ ≤ _ := mul_le_mul_of_nonneg_left hL2 hK

/-- **`Π_{(k)} P` at a point of a ball, by `P` on the ball**, `m_j ≥ 1`: if `|P(y)| ≤ M` for
`|y| ≤ r`, then `|(Π_{(k)} P)(x)| ≤ K_{(k)} √Σ(S) √(2^m) M` for `|x| ≤ r`, `K_{(k)}` the constant
of `norm_polySphereRadialRestrictCoord_polyaxialProjection_le` and `|·|` the sup norm of the
coordinates: `x = (ρ_1ω_1, …, ρ_Nω_N)`, and all points `(ρ_1η_1, …, ρ_Nη_N)` have the norm of
`x`. -/
theorem norm_cliffordCoordinatesL2_polyaxialProjection_polyBlock_le (hm : ∀ j, 0 < m j)
    (k : Fin N → ℕ) (P : CliffordPolynomial (polyDim m)) {r M : ℝ}
    (hM : ∀ y : EuclideanSpace ℝ (Fin (polyDim m)), ‖y‖ ≤ r →
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) P) y‖ ≤ M)
    {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : ‖v‖ ≤ r) :
    ‖cliffordCoordinatesL2
        (cliffordPolynomialRealize (polyDim m) (polyaxialProjection (polyBlock m) k P)) v‖ ≤
      polySupConst m k *
        (Real.sqrt ((polySphereMeasure m).real Set.univ) * (Real.sqrt (2 ^ polyDim m) * M)) :=
  norm_cliffordCoordinatesL2_le_of_polySphereRadial hm _ (polySupConst_nonneg k)
    (fun ρ P p => norm_polySphereRadialRestrictCoord_polyaxialProjection_le hm ρ k P p) P hM hv

/-! ## Degrees -/

/-- The blocks cover the coordinates: `E = E_1 + ⋯ + E_N`. -/
theorem polynomialEuler_eq_sum_blockEuler_polyBlock (F : CliffordPolynomial (polyDim m)) :
    polynomialEuler F = ∑ j, blockEuler (polyBlock m j) F := by
  rw [← blockEuler_univ, ← biUnion_polyBlock m, blockEuler_apply,
    Finset.sum_biUnion fun j _ j' _ h => polyBlock_disjoint m j j' h]
  simp only [← blockEuler_apply]

/-- The blocks cover the coordinates of `ℝ^m`. -/
theorem polyBlock_cover (i : Fin (polyDim m)) : ∃ j, i ∈ polyBlock m j := by
  obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
  exact ⟨j, mem_polyBlock.2 ⟨r, rfl⟩⟩

/-- `Π_{(k)}` keeps homogeneous polynomials homogeneous of the same degree, `m_j ≥ 1`. -/
theorem polyaxialProjection_polyBlock_mem_homogeneous (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    {d : ℕ} {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ homogeneousCliffordSubmodule (polyDim m) d) :
    polyaxialProjection (polyBlock m) k P ∈ homogeneousCliffordSubmodule (polyDim m) d := by
  refine mem_homogeneous_of_polynomialEuler_eq ?_
  rw [polynomialEuler_eq_sum_blockEuler_polyBlock]
  simp only [← polyaxialProjection_blockEuler (polyBlock_disjoint m) (polyBlock_nonempty hm)]
  rw [← map_sum, ← polynomialEuler_eq_sum_blockEuler_polyBlock,
    polynomialEuler_eq_nsmul_of_mem_homogeneous hP, ← Nat.cast_smul_eq_nsmul ℝ, map_smul]

/-- **`Π_{(k)}` kills the homogeneous polynomials of degree `d < k_1 + ⋯ + k_N`**, `m_j ≥ 1`:
`Π_{(k)} Q` is homogeneous of degree `d`, and lies in the span of the pieces `r^{2i} x^σ P`,
`P ∈ M⁺_{(k)}`, which are homogeneous of degree `∑_j (2i_j + σ_j + k_j) > d`. -/
theorem polyaxialProjection_polyBlock_eq_zero_of_lt (hm : ∀ j, 0 < m j) {d : ℕ}
    {Q : CliffordPolynomial (polyDim m)} (hQ : Q ∈ homogeneousCliffordSubmodule (polyDim m) d)
    {k : Fin N → ℕ} (hk : d < ∑ j, k j) :
    polyaxialProjection (polyBlock m) k Q = 0 := by
  have hdisj := polyBlock_disjoint m
  have hne := polyBlock_nonempty hm
  have hg : polyaxialProjection (polyBlock m) k Q ∈ homogeneousCliffordSubmodule (polyDim m) d :=
    polyaxialProjection_polyBlock_mem_homogeneous hm k hQ
  have hzero : ∀ h ∈ polyaxialDegreeSpace (polyBlock m) k,
      cliffordHomogeneousComponent d h = 0 := by
    intro h hh
    refine Submodule.iSup_induction _ (motive := fun h => cliffordHomogeneousComponent d h = 0)
      hh (fun t x hx => ?_) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    obtain ⟨P, hP, rfl⟩ := hx
    have hEP := fun j =>
      blockEuler_polyaxialFischerPiece hdisj k (fun j => (hP j).2) t.1 t.2 j
    have hhom : polyaxialFischerPiece (polyBlock m) t.1 t.2 P ∈
        homogeneousCliffordSubmodule (polyDim m)
          (∑ j, (2 * t.1 j + (t.2 j).toNat + k j)) := by
      refine mem_homogeneous_of_polynomialEuler_eq ?_
      rw [polynomialEuler_eq_sum_blockEuler_polyBlock, Finset.sum_congr rfl fun j _ => hEP j,
        ← Finset.sum_smul]
      push_cast
      rfl
    rw [cliffordHomogeneousComponent_of_mem hhom]
    have hle : ∑ j, k j ≤ ∑ j, (2 * t.1 j + (t.2 j).toNat + k j) :=
      Finset.sum_le_sum fun j _ => by omega
    split_ifs with h
    · omega
    · rfl
  have h := hzero _ (polyaxialProjection_mem hdisj hne k Q)
  simpa [cliffordHomogeneousComponent_of_mem hg] using h

/-! ## The Taylor terms and the components `Π_{(k)} f` -/

/-- **The component `Π_{(k)} f`** of a function on `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`:
`∑_d Π_{(k)} f_d`, `f_d` its Taylor polynomials at `0` ([DSS92, II.2.3.3, p. 237], `Π_{(k)}`
applied termwise), in coordinates. -/
def polyBlockComponent (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (k : Fin N → ℕ) :
    EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m) :=
  fun x => (euclideanCliffordCoordinateEquiv (polyDim m)).symm (∑' d, cliffordCoordinatesL2
    (cliffordPolynomialRealize (polyDim m)
      (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d)))
    ((euclideanSpaceEquiv (polyDim m)).symm x))

theorem cliffordCoordinatesL2_polyBlockComponent
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (k : Fin N → ℕ)
    (v : EuclideanSpace ℝ (Fin (polyDim m))) :
    cliffordCoordinatesL2 (polyBlockComponent m f k) v = ∑' d, cliffordCoordinatesL2
      (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d))) v := by
  simp [cliffordCoordinatesL2, cliffordCoordinates, polyBlockComponent]

/-- **The Taylor terms of a family bounded like `Π_{(k)}` are geometrically small**, `m_j ≥ 1`,
`m ≥ 2`: for a family `T_{(k)}` with the pointwise bound of `Π_{(k)}` on products of spheres and
`T_{(k)} Q = 0` for `Q` homogeneous of degree `d < |k|`, and `f` monogenic on `Ω ⊇ B(0, R)`,
`r < R`, there are `C ≥ 0`, `0 ≤ q < 1` with `|(T_{(k)} f_d)(x)| ≤ C (d + 2)^m q^d` on
`B̄(0, r)`, and `T_{(k)} f_d = 0` for `d < |k|`. -/
theorem exists_norm_taylorPolynomial_le_of_polySphereRadial (hm : ∀ j, 0 < m j)
    (hn : 2 ≤ polyDim m)
    (T : (Fin N → ℕ) → CliffordPolynomial (polyDim m) →ₗ[ℝ] CliffordPolynomial (polyDim m))
    (hT : ∀ (k : Fin N → ℕ) (ρ : Fin N → ℝ) (P : CliffordPolynomial (polyDim m))
      (p : PolySphere m),
      ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
          (polySphereRadialRestrictCoord m ρ (T k P) p)‖ ≤
        polySupConst m k * ‖polySphereRadialRestrictL2 m ρ P‖)
    (hdeg : ∀ (k : Fin N → ℕ) (d : ℕ) (Q : CliffordPolynomial (polyDim m)),
      Q ∈ homogeneousCliffordSubmodule (polyDim m) d → d < ∑ j, k j → T k Q = 0)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
    {r : ℝ} (hr : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (k : Fin N → ℕ) (d : ℕ)
      (v : EuclideanSpace ℝ (Fin (polyDim m))),
      ‖v‖ ≤ r → ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (T k (taylorPolynomial f 0 d))) v‖ ≤
        if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ polyDim m * q ^ d else 0 := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, 0, le_rfl, le_rfl, one_pos, fun k d v hv =>
      absurd (norm_nonneg v) (not_le.2 (hv.trans_lt hr0))⟩
  have hR : 0 < R := hr0.trans_lt hr
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self hR)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (r + R) / 2 := ⟨_, rfl⟩
  have hρ : r < ρ := by rw [hρdef]; linarith
  have hρR : ρ < R := by rw [hρdef]; linarith
  have hρ0 : 0 < ρ := hr0.trans_lt hρ
  obtain ⟨C', hC', hC'b⟩ := exists_summable_norm_cliffordTaylorTerm_le hn hΩ hf hD hB hρR (y₀ := 0)
  have hC'0 : ∀ d, 0 ≤ C' d := fun d => (norm_nonneg _).trans (hC'b d 0 (by simp [hρ0.le]))
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑' d, C' d := ⟨_, rfl⟩
  have hB' : ∀ d, C' d ≤ B := fun d => hBdef ▸ hC'.le_tsum d fun j _ => hC'0 j
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = r / ρ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hqdef ▸ div_nonneg hr0 hρ0.le
  have hq1 : q < 1 := hqdef ▸ (div_lt_one hρ0).2 hρ
  have hTay : ∀ d (y : EuclideanSpace ℝ (Fin (polyDim m))), ‖y‖ ≤ r →
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (taylorPolynomial f 0 d)) y‖ ≤
        q ^ d * B := fun d y hy => by
    rw [(taylorPolynomial_spec hn hΩ hf hD h0 d).2]
    obtain ⟨w, hw, rfl⟩ : ∃ w : EuclideanSpace ℝ (Fin (polyDim m)), ‖w‖ ≤ ρ ∧ y = q • w := by
      rcases hr0.eq_or_lt with hr00 | hrpos
      · refine ⟨0, by simp [hρ0.le], ?_⟩
        rw [← hr00] at hy
        simpa using norm_le_zero_iff.1 hy
      · refine ⟨(ρ / r) • y, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ0 hrpos)]
          calc ρ / r * ‖y‖ ≤ ρ / r * r := mul_le_mul_of_nonneg_left hy (div_pos hρ0 hrpos).le
            _ = ρ := div_mul_cancel₀ _ hrpos.ne'
        · rw [smul_smul, show q * (ρ / r) = 1 by rw [hqdef]; field_simp, one_smul]
    rw [cliffordCoordinatesL2_cliffordTaylorTerm_smul, smul_comm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hq0 d)]
    refine mul_le_mul_of_nonneg_left ((?_ : _ ≤ C' d).trans (hB' d)) (pow_nonneg hq0 d)
    simpa using hC'b d w (by simpa using hw)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ,
      c = 2 ^ N / (∏ j, Real.sqrt ((sphereMeasure (m j)).real Set.univ)) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ,
      A = Real.sqrt ((polySphereMeasure m).real Set.univ) * Real.sqrt (2 ^ polyDim m) :=
    ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hcdef]; positivity
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := hBdef ▸ tsum_nonneg hC'0
  refine ⟨c * A * B, q, by positivity, hq0, hq1, fun k d v hv => ?_⟩
  split_ifs with hkd
  · have h := norm_cliffordCoordinatesL2_le_of_polySphereRadial hm (T k)
      (polySupConst_nonneg k) (hT k) (taylorPolynomial f 0 d) (hTay d) hv
    have hK := polySupConst_le hm k
    rw [← hcdef] at hK
    have hKd : (((∑ j, k j : ℕ) : ℝ) + 2) ^ polyDim m ≤ ((d : ℝ) + 2) ^ polyDim m :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hkd 2) _
    calc _ ≤ polySupConst m k * (Real.sqrt ((polySphereMeasure m).real Set.univ) *
          (Real.sqrt (2 ^ polyDim m) * (q ^ d * B))) := h
      _ = polySupConst m k * (A * B * q ^ d) := by rw [hAdef]; ring
      _ ≤ c * (((∑ j, k j : ℕ) : ℝ) + 2) ^ polyDim m * (A * B * q ^ d) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ c * ((d : ℝ) + 2) ^ polyDim m * (A * B * q ^ d) := by gcongr
      _ = c * A * B * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by ring
  · rw [hdeg k d _
      ((mem_homogeneousMonogenicSubmodule _).1 (taylorPolynomial_spec hn hΩ hf hD h0 d).1).1
      (not_le.1 hkd)]
    simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **The terms of the double series are geometrically small**, `m_j ≥ 1`, `m ≥ 2`: for `f`
monogenic on `Ω ⊇ B(0, R)` and `r < R` there are `C ≥ 0` and `0 ≤ q < 1` with
`|(Π_{(k)} f_d)(x)| ≤ C (d + 2)^m q^d` for `|x| ≤ r`, and `Π_{(k)} f_d = 0` for
`d < k_1 + ⋯ + k_N`: the Taylor terms are at most `B (r/ρ)^d` on `B̄(0, r)`, `r < ρ < R`, and the
constant of `norm_cliffordCoordinatesL2_polyaxialProjection_polyBlock_le` grows polynomially
(`polySupConst_le`). -/
theorem exists_norm_polyaxialProjection_polyBlock_taylorPolynomial_le (hm : ∀ j, 0 < m j)
    (hn : 2 ≤ polyDim m)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
    {r : ℝ} (hr : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (k : Fin N → ℕ) (d : ℕ)
      (v : EuclideanSpace ℝ (Fin (polyDim m))),
      ‖v‖ ≤ r → ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d))) v‖ ≤
        if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ polyDim m * q ^ d else 0 :=
  exists_norm_taylorPolynomial_le_of_polySphereRadial hm hn (polyaxialProjection (polyBlock m))
    (fun k ρ P p => norm_polySphereRadialRestrictCoord_polyaxialProjection_le hm ρ k P p)
    (fun _ _ _ hQ hk => polyaxialProjection_polyBlock_eq_zero_of_lt hm hQ hk) hΩ hf hD hB hr

/-- The majorant of the double series is summable:
`∑_{d, (k) : k_1+⋯+k_N ≤ d} C (d + 2)^p q^d < ∞`. -/
theorem summable_polyBlockMajorant (p : ℕ) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable fun x : ℕ × (Fin N → ℕ) =>
      if ∑ j, x.2 j ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ p * q ^ x.1 else 0 := by
  classical
  have hnn : 0 ≤ fun x : ℕ × (Fin N → ℕ) =>
      if ∑ j, x.2 j ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ p * q ^ x.1 else 0 := fun x => by
    dsimp only; split_ifs <;> positivity
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → Finset (Fin N → ℕ),
      T = fun d => Fintype.piFinset fun _ => Finset.range (d + 1) := ⟨_, rfl⟩
  have hT : ∀ d (k : Fin N → ℕ), k ∉ T d → ¬ (∑ j, k j ≤ d) := fun d k hk hkd => hk (by
    simp only [hTdef, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
    omega)
  have hzero : ∀ d (k : Fin N → ℕ), k ∉ T d →
      (if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ p * q ^ d else 0) = 0 := fun d k hk => by
    simp [hT d k hk]
  refine (summable_prod_of_nonneg hnn).2
    ⟨fun d => summable_of_ne_finset_zero (s := T d) (hzero d), ?_⟩
  refine Summable.of_nonneg_of_le (fun d => tsum_nonneg fun k => hnn (d, k)) (fun d => ?_)
    ((summable_add_two_pow_mul_geometric (p + N) hq0 hq).mul_left C)
  rw [tsum_eq_sum (s := T d) (hzero d)]
  calc ∑ k ∈ T d, (if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ p * q ^ d else 0)
      ≤ ∑ _k ∈ T d, C * ((d : ℝ) + 2) ^ p * q ^ d := Finset.sum_le_sum fun k _ => by
        split_ifs <;> [exact le_rfl; positivity]
    _ = ((d : ℝ) + 1) ^ N * (C * ((d : ℝ) + 2) ^ p * q ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul, hTdef]
        simp [Fintype.card_piFinset]
    _ ≤ ((d : ℝ) + 2) ^ N * (C * ((d : ℝ) + 2) ^ p * q ^ d) := by
        gcongr; linarith
    _ = C * (((d : ℝ) + 2) ^ (p + N) * q ^ d) := by ring

/-- The Taylor polynomial `f_d` is the finite sum `∑_{(k)} Π_{(k)} f_d`, at every point. -/
theorem hasSum_polyaxialProjection_polyBlock_taylorPolynomial (hm : ∀ j, 0 < m j)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (d : ℕ)
    (v : EuclideanSpace ℝ (Fin (polyDim m))) :
    HasSum (fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d))) v)
      (cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (taylorPolynomial f 0 d)) v) := by
  classical
  obtain ⟨hfin, hsum⟩ := polyaxialProjection_finsum (polyBlock_disjoint m)
    (polyBlock_nonempty hm) (taylorPolynomial f 0 d)
  obtain ⟨s, hsdef⟩ : ∃ s, s = hfin.toFinset := ⟨_, rfl⟩
  have hs : ∀ k ∉ s, polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d) = 0 :=
    fun k hk => by simpa [hsdef] using hk
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := s)
    (f := fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
      (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d))) v)
    fun k hk => by simp [hs k hk, cliffordCoordinatesL2, cliffordCoordinates]
  have hT : ∑ k ∈ s, polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d) =
      taylorPolynomial f 0 d :=
    (finsum_eq_sum_of_support_subset _ (fun k hk => by simpa [hsdef] using hk)).symm.trans hsum
  convert h using 1
  conv_lhs => rw [← hT]
  simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **`∑_d Π_{(k)} f_d` converges locally uniformly on `B(0, R)`** to `Π_{(k)} f`, in
coordinates. -/
theorem tendstoLocallyUniformlyOn_polyBlockComponent (k : Fin N → ℕ) :
    TendstoLocallyUniformlyOn (fun L v => ∑ d ∈ Finset.range L, cliffordCoordinatesL2
        (cliffordPolynomialRealize (polyDim m) (polyaxialProjection (polyBlock m) k
          (taylorPolynomial f 0 d))) v)
      (cliffordCoordinatesL2 (polyBlockComponent m f k)) atTop (ball 0 R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
    exists_norm_polyaxialProjection_polyBlock_taylorPolynomial_le hm hn hΩ hf hD hB hr
  have hu : Summable fun d : ℕ =>
      if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ polyDim m * q ^ d else 0 :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (polyDim m) hq0 hq1).mul_left C)
  refine ((tendstoUniformlyOn_tsum_nat hu fun d v hv => hbd k d v
    (mem_ball_zero_iff.1 hv).le).congr_right fun v _ => ?_).mono hKr
  exact (cliffordCoordinatesL2_polyBlockComponent f k v).symm

/-- **`Π_{(k)} f` is monogenic on `B(0, R)`** ([DSS92, II.2.3.3, Theorem, p. 237]): a locally
uniform limit of the monogenic polynomials `∑_{d<L} Π_{(k)} f_d` (Weierstrass). -/
theorem polyBlockComponent_monogenic (k : Fin N → ℕ) :
    CliffordContDiffOn 2 (polyBlockComponent m f k)
        ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) ∧
      Set.EqOn (smoothDirac (polyBlockComponent m f k)) 0
        ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
  obtain ⟨e, he⟩ : ∃ e, e = euclideanSpaceEquiv (polyDim m) := ⟨_, rfl⟩
  rw [← he]
  have hΩ' : IsOpen (e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R) :=
    isOpen_ball.preimage e.symm.continuous
  have hΩe : euclideanSpaceEquiv (polyDim m) ⁻¹'
      (e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R) = ball 0 R := by
    ext v; simp [he]
  rcases le_or_gt R 0 with hR | hR
  · have hempty : e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R = ∅ := by
      ext x; simp [ball_eq_empty.2 hR]
    rw [hempty]
    exact ⟨fun x hx => absurd hx (Set.notMem_empty x),
      fun x hx => absurd hx (Set.notMem_empty x)⟩
  have h0 : e 0 ∈ Ω := he ▸ hB (mem_ball_self hR)
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m),
      F = fun d => cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d)) := ⟨_, rfl⟩
  have hF : ∀ d, CliffordContDiffOn 2 (F d) (e.symm ⁻¹' ball 0 R) ∧
      Set.EqOn (smoothDirac (F d)) 0 (e.symm ⁻¹' ball 0 R) := fun d => by
    have hmon : PolynomialMonogenic
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d)) :=
      polynomialMonogenic_polyaxialProjection (polyBlock_disjoint m) (polyBlock_nonempty hm)
        polyBlock_cover k ((mem_homogeneousMonogenicSubmodule _).1
          (taylorPolynomial_spec hn hΩ hf hD (he ▸ h0) d).1).2
    obtain ⟨hs, hd⟩ := polynomialMonogenic_realize_smoothMonogenic hmon
    exact ⟨hFdef ▸ (hs.cliffordContDiff 2).contDiffOn, fun x _ => by
      change smoothDirac (F d) x = 0
      rw [hFdef, hd]; rfl⟩
  refine (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ' hF ?_).1
  rw [hΩe]
  refine (tendstoLocallyUniformlyOn_polyBlockComponent hm hn hΩ hf hD hB k).congr
    fun L v _ => ?_
  simp [hFdef, cliffordCoordinatesL2, cliffordCoordinates, map_sum]

/-- **The polyaxial expansion `f = ∑_{(k)} Π_{(k)} f` on `B(0, R)`** ([DSS92, II.2.3.3,
Theorem, pp. 237–238]), for `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, pointwise, in coordinates: the double
series `∑_{d, (k)} Π_{(k)} f_d` converges absolutely
(`exists_norm_polyaxialProjection_polyBlock_taylorPolynomial_le`), summing first over `(k)` gives
the Taylor series of `f`, and summing first over `d` gives the `Π_{(k)} f`. -/
theorem hasSum_polyBlockComponent {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : v ∈ ball 0 R) :
    HasSum (fun k => cliffordCoordinatesL2 (polyBlockComponent m f k) v)
      (cliffordCoordinatesL2 f v) := by
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self hR)
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_polyaxialProjection_polyBlock_taylorPolynomial_le
    hm hn hΩ hf hD hB (r := ‖v‖) (mem_ball_zero_iff.1 hv)
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ × (Fin N → ℕ) → EuclideanCliffordCoordinates (polyDim m),
      g = fun x => cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) x.2 (taylorPolynomial f 0 x.1))) v := ⟨_, rfl⟩
  have hg : Summable g := Summable.of_norm_bounded
    (summable_polyBlockMajorant (polyDim m) hC hq0 hq1) fun x => by
      rw [hgdef]; exact hbd x.2 x.1 v le_rfl
  -- summing over `(k)` first: the Taylor series
  have h1 := hg.hasSum.prod_fiberwise fun d => by
    rw [hgdef]; exact hasSum_polyaxialProjection_polyBlock_taylorPolynomial hm f d v
  have htaylor : HasSum (fun d =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (taylorPolynomial f 0 d)) v)
      (cliffordCoordinatesL2 f v) := by
    have h := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hf hD hB (y₀ := 0) hv
    simp only [sub_zero] at h
    exact h.congr_fun fun d => (taylorPolynomial_spec hn hΩ hf hD h0 d).2 v
  have htot : ∑' x, g x = cliffordCoordinatesL2 f v := h1.unique htaylor
  -- summing over `d` first: the components
  have hψ : Summable (g ∘ Prod.swap) :=
    (Equiv.prodComm (Fin N → ℕ) ℕ).summable_iff.2 hg
  have h2 := hψ.hasSum.prod_fiberwise fun k => by
    have := (hψ.prod_factor k).hasSum
    rwa [show (∑' d, (g ∘ Prod.swap) (k, d)) = cliffordCoordinatesL2 (polyBlockComponent m f k) v
      by rw [cliffordCoordinatesL2_polyBlockComponent, hgdef]; rfl] at this
  rwa [show ∑' x, (g ∘ Prod.swap) x = ∑' x, g x from
    (Equiv.prodComm (Fin N → ℕ) ℕ).tsum_eq g, htot] at h2

/-- **The polyaxial expansion converges locally uniformly on `B(0, R)`** ([DSS92, II.2.3.3,
Theorem, pp. 237–238]), for `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`: the partial sums
`∑_{(k) ∈ s} Π_{(k)} f` converge to `f` uniformly on every compact subset of the ball, along
finite sets `s` of indices. -/
theorem tendstoLocallyUniformlyOn_sum_polyBlockComponent :
    TendstoLocallyUniformlyOn
      (fun s : Finset (Fin N → ℕ) => fun v =>
        ∑ k ∈ s, cliffordCoordinatesL2 (polyBlockComponent m f k) v)
      (cliffordCoordinatesL2 f) atTop (ball 0 R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
    exists_norm_polyaxialProjection_polyBlock_taylorPolynomial_le hm hn hΩ hf hD hB hr
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℕ × (Fin N → ℕ) → ℝ, μ = fun x =>
      if ∑ j, x.2 j ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ polyDim m * q ^ x.1 else 0 := ⟨_, rfl⟩
  have hμ : Summable μ := hμdef ▸ summable_polyBlockMajorant (polyDim m) hC hq0 hq1
  have hμ' : Summable (μ ∘ Prod.swap) := (Equiv.prodComm (Fin N → ℕ) ℕ).summable_iff.2 hμ
  have hbound : ∀ k, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) r,
      ‖cliffordCoordinatesL2 (polyBlockComponent m f k) v‖ ≤ ∑' d, (μ ∘ Prod.swap) (k, d) := by
    intro k v hv
    have hle : ∀ d, ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d))) v‖ ≤
          (μ ∘ Prod.swap) (k, d) :=
      fun d => by rw [hμdef]; exact hbd k d v (mem_ball_zero_iff.1 hv).le
    rw [cliffordCoordinatesL2_polyBlockComponent]
    exact tsum_of_norm_bounded (hμ'.prod_factor k).hasSum hle
  refine ((tendstoUniformlyOn_tsum hμ'.prod hbound).congr_right fun v hv => ?_).mono hKr
  exact (hasSum_polyBlockComponent hm hn hΩ hf hD hB (ball_subset_ball hr.le hv)).tsum_eq

end Expansion

end CliffordAnalysis
