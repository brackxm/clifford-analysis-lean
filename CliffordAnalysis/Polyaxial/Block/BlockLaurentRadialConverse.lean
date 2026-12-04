/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadial

/-!
# The radial Laurent equations characterize monogenic radial sums

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, a basis `P_i` of `M⁺_{(k)}` and radial coefficients
`G_{σ,i}(s)`, `s = (r_1², …, r_N²)`, [DSS92, II.2.3.4, (2.9), p. 239] calls the `2ᴺ` first-order
equations satisfied by the building blocks of a polyaxially monogenic function its Laurent
equations of order `(k)`. This file proves that they characterize monogenicity of the radial sum
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` off the block axes, for any differentiable `G_{σ,i}`: the smooth
analogue of `polynomialMonogenic_polyaxialSum_iff` (`Spherical/Polyaxial/PolyaxialLaurentConverse.lean`).

* `polyRadialSum` — `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i`.
* `smoothBlockDirac_polyRadialSum_of_hasDerivAt`, `smoothDirac_polyRadialSum_of_hasDerivAt` —
  `∂_{x_j}` and `∂ₓ` of a radial sum at a point where the coefficients have derivatives `D` along
  the coordinate lines through `r²`, used within the closed orthant in
  `Polyaxial/Toroidal/ToroidalLaurentOrthant.lean`.
* `smoothBlockDirac_polyRadialSum`, `smoothDirac_polyRadialSum` — `∂_{x_j}` and `∂ₓ` of a radial
  sum at points where the `G_{σ,i}` are differentiable (`D = fderiv G`):
  `∂ₓ ∑_σ x^σ ∑_i G_{σ,i}(r²) P_i = ∑_τ ∑_i B_{τ,i}(r²) x^τ P_i`,
  `B_{τ,i} = ∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j, i})` (the source's `∑_σ ω^σ B_σ`).
* `smoothDirac_polyRadialSum_eq_zero` — **sufficiency**: the Laurent system on an open `V` makes
  the radial sum monogenic on `{x : r²(x) ∈ V}`.
* `polySphereReflect`, `polySpherePoint_polySphereReflect`,
  `eq_zero_of_sum_polySignFrame_eq_zero` — the `ω^τ P_i`, all `τ` and `i`, are independent on
  `S`: the reflections `ω_j ↦ −ω_j` separate the `τ`.
* `laurent_of_smoothDirac_polyRadialSum_eq_zero`, `smoothDirac_polyRadialSum_eq_zero_iff` —
  **necessity**, `m_j ≥ 1`, `V` in `s_j > 0`: monogenicity forces the Laurent system, so the two
  are equivalent.

## Deviations from the source

The unknowns are the coefficients `G_{σ,i}` of the source's `A^σ_{(k)} = r^{σ+k} ∑_i G_{σ,i}(r²)
P_i` in the variables `s = r²`, and the equations are in the form `polyaxialLaurentPoly = 0`
(see `Polyaxial/Block/BlockLaurentRadial.lean`, where the source's form (2.9) for the pieces of a
monogenic function is `sum_fderiv_polySignProfile_eq_zero`, and the algebra of one term
`radialTerm_blockDirac`). Only differentiability of the `G_{σ,i}` is assumed; monogenicity is
`∂ₓ = 0` pointwise.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **The radial sum** `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` of a family of radial coefficients. -/
def polyRadialSum (m : Fin N → ℕ) (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ) :
    EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m) :=
  fun y => ∑ σ, ∑ i, G σ i (polyBlockRadiusSq m y) •
    cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i) y

/-- **`∂_{x_j}` on a radial sum, for given derivatives**: if along every coordinate line of the
block `j` through `x` the coefficient `t ↦ G_{σ,i}(r²)` has derivative `2xₗ D_{σ,i}(r²(x))(e_j)`,
then `∂_{x_j} ∑_σ x^σ ∑_i G_{σ,i}(r²) P_i = ∑_σ (−1)^{σ_1 + ⋯ + σ_{j−1}} ∑_i
c_j(G_{σ,i}, D_{σ,i})(r²) x^{σ ± e_j} P_i` at `x`. -/
theorem smoothBlockDirac_polyRadialSum_of_hasDerivAt (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    (D : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ) (j : Fin N)
    {x : EuclideanPoint (polyDim m)}
    (hG : ∀ σ i, ∀ l ∈ polyBlock m j, HasDerivAt
      (fun t => G σ i (polyBlockRadiusSq m (Function.update x l t)))
      (2 * x l * D σ i (polyBlockRadiusSq m x) (Pi.single j 1)) (x l)) :
    smoothBlockDirac (polyBlock m j) (polyRadialSum m k G) x =
      ∑ σ, ((-1 : ℝ) ^ blockSignExponent σ j) • ∑ i, polyaxialLaurentCoeffOfDeriv m k j (σ j)
        (G σ i) (D σ i) (polyBlockRadiusSq m x) •
          cliffordPolynomialRealize (polyDim m) (polySignPoly m (blockFlip j σ) k i) x := by
  have hsum : polyRadialSum m k G = fun y => ∑ p : (Fin N → Bool) × Fin (polySignDim m k),
      G p.1 p.2 (polyBlockRadiusSq m y) •
        cliffordPolynomialRealize (polyDim m) (polySignPoly m p.1 k p.2) y := by
    funext y
    rw [polyRadialSum, Fintype.sum_prod_type]
  have hQd : ∀ p : (Fin N → Bool) × Fin (polySignDim m k), DifferentiableAt ℝ
      (cliffordCoordinates (cliffordPolynomialRealize (polyDim m) (polySignPoly m p.1 k p.2)))
        x := fun p =>
    ((cliffordPolynomialRealize_smooth _).differentiable (by simp)) x
  have key : smoothBlockDirac (polyBlock m j) (polyRadialSum m k G) x =
      ∑ p : (Fin N → Bool) × Fin (polySignDim m k),
        ((2 * D p.1 p.2 (polyBlockRadiusSq m x) (Pi.single j 1)) •
          cliffordPolynomialRealize (polyDim m)
            (blockPosition (polyBlock m j) (polySignPoly m p.1 k p.2)) x +
        G p.1 p.2 (polyBlockRadiusSq m x) • cliffordPolynomialRealize (polyDim m)
          (blockDirac (polyBlock m j) (polySignPoly m p.1 k p.2)) x) := by
    simp only [← smoothBlockPosition_cliffordPolynomialRealize,
      ← smoothBlockDirac_cliffordPolynomialRealize]
    simp only [smoothBlockDirac, smoothBlockPosition]
    rw [hsum, Finset.sum_congr rfl fun l hl => by
      rw [smoothPartial_sum_smul_mul_apply l x _ _ _
        (fun p => hG p.1 p.2 l hl) hQd]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_add, mul_smul_comm, mul_smul_comm, smul_smul]
    congr 2
    ring
  rw [key, Fintype.sum_prod_type]
  simp only [radialTerm_blockDirac_of_deriv, Finset.smul_sum]

/-- **`∂ₓ` on a radial sum, for given derivatives**: under the hypothesis of
`smoothBlockDirac_polyRadialSum_of_hasDerivAt` for every block, `∂ₓ ∑_σ x^σ ∑_i G_{σ,i}(r²) P_i =
∑_τ ∑_i B_{τ,i}(r²) x^τ P_i` at `x`, `B_{τ,i} = ∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}}
c_j(G_{τ ± e_j, i}, D_{τ ± e_j, i})`. -/
theorem smoothDirac_polyRadialSum_of_hasDerivAt (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    (D : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ)
    {x : EuclideanPoint (polyDim m)}
    (hG : ∀ σ i, ∀ j, ∀ l ∈ polyBlock m j, HasDerivAt
      (fun t => G σ i (polyBlockRadiusSq m (Function.update x l t)))
      (2 * x l * D σ i (polyBlockRadiusSq m x) (Pi.single j 1)) (x l)) :
    smoothDirac (polyRadialSum m k G) x =
      ∑ τ, ∑ i, (∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffOfDeriv m k j (!τ j) (G (blockFlip j τ) i) (D (blockFlip j τ) i)
          (polyBlockRadiusSq m x)) •
        cliffordPolynomialRealize (polyDim m) (polySignPoly m τ k i) x := by
  rw [smoothDirac_eq_sum_smoothBlockDirac]
  simp only [smoothBlockDirac_polyRadialSum_of_hasDerivAt k G D _ fun σ i => hG σ i _]
  have hre : ∀ j : Fin N, (∑ σ, ((-1 : ℝ) ^ blockSignExponent σ j) • ∑ i,
      polyaxialLaurentCoeffOfDeriv m k j (σ j) (G σ i) (D σ i) (polyBlockRadiusSq m x) •
        cliffordPolynomialRealize (polyDim m) (polySignPoly m (blockFlip j σ) k i) x) =
      ∑ τ, ((-1 : ℝ) ^ blockSignExponent τ j) • ∑ i,
        polyaxialLaurentCoeffOfDeriv m k j (!τ j) (G (blockFlip j τ) i) (D (blockFlip j τ) i)
          (polyBlockRadiusSq m x) •
          cliffordPolynomialRealize (polyDim m) (polySignPoly m τ k i) x := by
    intro j
    refine Fintype.sum_equiv (blockFlip j) _ _ fun σ => ?_
    simp only [blockFlip_apply, blockSignExponent_update_self, Function.update_self,
      Bool.not_not, Function.update_idem, Function.update_eq_self]
  rw [Finset.sum_congr rfl fun j _ => hre j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]

/-- **`∂_{x_j}` on a radial sum** ([DSS92, II.2.3.4, p. 239]): if every `G_{σ,i}` is
differentiable at `r²(x)`, then `∂_{x_j} ∑_σ x^σ ∑_i G_{σ,i}(r²) P_i =
∑_σ (−1)^{σ_1 + ⋯ + σ_{j−1}} ∑_i c_j(G_{σ,i})(r²) x^{σ ± e_j} P_i` at `x`. -/
theorem smoothBlockDirac_polyRadialSum (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ) (j : Fin N)
    {x : EuclideanPoint (polyDim m)}
    (hG : ∀ σ i, DifferentiableAt ℝ (G σ i) (polyBlockRadiusSq m x)) :
    smoothBlockDirac (polyBlock m j) (polyRadialSum m k G) x =
      ∑ σ, ((-1 : ℝ) ^ blockSignExponent σ j) • ∑ i, polyaxialLaurentCoeffSmooth m k j (σ j)
        (G σ i) (polyBlockRadiusSq m x) •
          cliffordPolynomialRealize (polyDim m) (polySignPoly m (blockFlip j σ) k i) x :=
  smoothBlockDirac_polyRadialSum_of_hasDerivAt k G (fun σ i => fderiv ℝ (G σ i)) j
    fun σ i _ hl => hasDerivAt_radial_update x hl (hG σ i)

/-- **`∂ₓ` on a radial sum** ([DSS92, II.2.3.4, p. 239, the display of
`∂ₓ Π_{(k)} f = ∑_σ ω^σ B_σ`]): if every `G_{σ,i}` is differentiable at `r²(x)`, then
`∂ₓ ∑_σ x^σ ∑_i G_{σ,i}(r²) P_i = ∑_τ ∑_i B_{τ,i}(r²) x^τ P_i` at `x`, with
`B_{τ,i} = ∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j, i})`. -/
theorem smoothDirac_polyRadialSum (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {x : EuclideanPoint (polyDim m)}
    (hG : ∀ σ i, DifferentiableAt ℝ (G σ i) (polyBlockRadiusSq m x)) :
    smoothDirac (polyRadialSum m k G) x =
      ∑ τ, ∑ i, (∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffSmooth m k j (!τ j) (G (blockFlip j τ) i)
          (polyBlockRadiusSq m x)) •
        cliffordPolynomialRealize (polyDim m) (polySignPoly m τ k i) x :=
  smoothDirac_polyRadialSum_of_hasDerivAt k G (fun σ i => fderiv ℝ (G σ i))
    fun σ i _ _ hl => hasDerivAt_radial_update x hl (hG σ i)

/-- **The radial Laurent equations are sufficient** ([DSS92, II.2.3.4, (2.9), p. 239]; the smooth
form of `polynomialMonogenic_polyaxialSum`): if the radial coefficients `G_{σ,i}` are
differentiable on an open set `V` of squared radii and satisfy the Laurent system
`∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j, i}) = 0` on `V` for every `τ` and `i`, then
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` is monogenic on `{x : r²(x) ∈ V}`. -/
theorem smoothDirac_polyRadialSum_eq_zero (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ) {V : Set (Fin N → ℝ)}
    (hG : ∀ σ i, DifferentiableOn ℝ (G σ i) V) (hV : IsOpen V)
    (hL : ∀ τ i, ∀ s ∈ V, ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
      polyaxialLaurentCoeffSmooth m k j (!τ j) (G (blockFlip j τ) i) s = 0) :
    Set.EqOn (smoothDirac (polyRadialSum m k G)) 0 (polyBlockRadiusSq m ⁻¹' V) := by
  intro x hx
  rw [smoothDirac_polyRadialSum k G fun σ i => (hG σ i _ hx).differentiableAt (hV.mem_nhds hx)]
  simp [hL _ _ _ hx]

/-! ## The converse: the Laurent equations are necessary -/

/-- The reflection `ω_j ↦ −ω_j` of the block `j` of a point of `S`. -/
def polySphereReflect (j : Fin N) (q : PolySphere m) : PolySphere m :=
  Function.update q j ⟨-(q j : EuclideanSpace ℝ (Fin (m j))), by simp⟩

/-- The reflection of the block `j` is `blockScale (M_j) (−1)` on the point of `S`. -/
theorem polySpherePoint_polySphereReflect (j : Fin N) (q : PolySphere m) :
    polySpherePoint m (polySphereReflect j q) =
      blockScale (polyBlock m j) (-1) (polySpherePoint m q) := by
  rw [polySpherePoint, polySpherePoint, blockScale_polyFlattenEquiv]
  congr 1
  funext l
  by_cases hl : l = j
  · subst hl; simp [polySphereReflect]
  · simp [polySphereReflect, Function.update_of_ne hl]

/-- **The frames of the sign spaces are jointly independent**, `m_j ≥ 1`: if
`∑_τ ∑_i b_{τ,i} ω^τ P_i(ω) = 0` on `S`, then every `b_{τ,i} = 0` (the reflections
`ω_j ↦ −ω_j` separate the `τ`, `eq_zero_of_sum_eq_zero_of_reflect`, and each frame is injective). -/
theorem eq_zero_of_sum_polySignFrame_eq_zero (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    {b : (Fin N → Bool) → Fin (polySignDim m k) → ℝ}
    (h : ∀ q : PolySphere m, ∑ τ, polySignFrame m τ k (b τ) q = 0) : b = 0 := by
  funext τ
  refine polySignFrame_injective hm τ k ((funext fun q => ?_).trans (map_zero _).symm)
  refine eq_zero_of_sum_eq_zero_of_reflect polySphereReflect k
    (fun τ q => polySignFrame m τ k (b τ) q) (fun t j q => ?_) h τ q
  simp only [polySignFrame_apply, polySpherePoint_polySphereReflect]
  rw [cliffordPolynomialRealize_blockScale_of_blockEuler _ (blockEuler_blockPositionMonomial _
    (polyBlock_disjoint m) k (fun j => ((polySignBasis m k).equivFun.symm (b t)).2 j |>.2) t j)]

/-- **The radial Laurent equations are necessary** ([DSS92, II.2.3.4, (2.9), p. 239]; the smooth
form of `polyaxialLaurentPoly_eq_zero_of_polynomialMonogenic`), `m_j ≥ 1`: if
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` is monogenic on `{x : r²(x) ∈ V}`, `V` open in `s_j > 0` and the
`G_{σ,i}` differentiable on `V`, then the Laurent system holds on `V`. -/
theorem laurent_of_smoothDirac_polyRadialSum_eq_zero (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ) {V : Set (Fin N → ℝ)}
    (hpos : ∀ s ∈ V, ∀ j, 0 < s j) (hG : ∀ σ i, DifferentiableOn ℝ (G σ i) V) (hV : IsOpen V)
    (hD : Set.EqOn (smoothDirac (polyRadialSum m k G)) 0 (polyBlockRadiusSq m ⁻¹' V)) :
    ∀ τ i, ∀ s ∈ V, ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
      polyaxialLaurentCoeffSmooth m k j (!τ j) (G (blockFlip j τ) i) s = 0 := by
  intro τ₀ i₀ s hs
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin N → ℝ, ρ = fun j => √(s j) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin N → Bool) → Fin (polySignDim m k) → ℝ, B = fun τ i => ∑ j,
      (-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffSmooth m k j (!τ j) (G (blockFlip j τ) i) s := ⟨_, rfl⟩
  have hprod : ∀ τ : Fin N → Bool, (∏ j, ρ j ^ (k j + (τ j).toNat)) ≠ 0 := fun τ =>
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by
      rw [hρ]; exact (Real.sqrt_pos.2 (hpos s hs j)).ne')
  have h0 := eq_zero_of_sum_polySignFrame_eq_zero hm k
    (b := fun τ i => B τ i * ∏ j, ρ j ^ (k j + (τ j).toNat)) fun q => by
      obtain ⟨x, hx⟩ : ∃ x, x = polySphereRadialPoint m ρ q := ⟨_, rfl⟩
      have hsx : polyBlockRadiusSq m x = s := funext fun j => by
        rw [hx, polyBlockRadiusSq_polySphereRadialPoint, hρ, Real.sq_sqrt (hpos s hs j).le]
      have hxV : x ∈ polyBlockRadiusSq m ⁻¹' V := by rw [Set.mem_preimage, hsx]; exact hs
      have h := hD hxV
      rw [smoothDirac_polyRadialSum k G fun σ i =>
        (hG σ i _ hxV).differentiableAt (hV.mem_nhds hxV), hsx, Pi.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [polySignFrame_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx, cliffordPolynomialRealize_polySphereRadialPoint (blockEuler_polySignPoly τ k i),
        smul_smul, hB]
  have := congrFun (congrFun h0 τ₀) i₀
  simp only [Pi.zero_apply, mul_eq_zero, hprod, or_false] at this
  rw [hB] at this
  exact this

/-- **Monogenicity of a radial sum is the Laurent system** ([DSS92, II.2.3.4, (2.9), p. 239]),
`m_j ≥ 1`, for differentiable radial coefficients on an open `V` in `s_j > 0`. -/
theorem smoothDirac_polyRadialSum_eq_zero_iff (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ) {V : Set (Fin N → ℝ)}
    (hpos : ∀ s ∈ V, ∀ j, 0 < s j) (hG : ∀ σ i, DifferentiableOn ℝ (G σ i) V) (hV : IsOpen V) :
    Set.EqOn (smoothDirac (polyRadialSum m k G)) 0 (polyBlockRadiusSq m ⁻¹' V) ↔
      ∀ τ i, ∀ s ∈ V, ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffSmooth m k j (!τ j) (G (blockFlip j τ) i) s = 0 :=
  ⟨laurent_of_smoothDirac_polyRadialSum_eq_zero hm k G hpos hG hV,
    smoothDirac_polyRadialSum_eq_zero k G hG hV⟩

end CliffordAnalysis
