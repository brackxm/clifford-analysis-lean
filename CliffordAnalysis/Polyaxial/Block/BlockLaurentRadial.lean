/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentProfile
public import CliffordAnalysis.Spherical.Kelvin

/-!
# The radial Laurent equations for the pieces of a monogenic function on a ball

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` monogenic on an open set
containing `B(0, R)`, [DSS92, II.2.3.4, (2.8)–(2.9), pp. 238–239] writes `∂ₓ Π_{(k)} f = 0` in
the radial variables: with `∂_{x_j} = ω_j(∂_{r_j} + Γ_{ω_j}/r_j)`, the eigenvalues (2.7) and the
sign rule (2.8), the radial profiles of the pieces `ω^σ A^σ_{(k)}` satisfy the `2ᴺ` first-order
*Laurent equations of order `(k)`* (2.9). Here the pieces are written, off the block axes, as
`x^σ A^σ_{(k)}(x) = ∑_i G_{σ,i}(r_1², …, r_N²) x^σ P_i(x)` with `P_i` a basis of `M⁺_{(k)}` and
`C^∞` radial coefficients `G_{σ,i}`, the reading `A^σ_{(k)} = r^{σ+k} G_σ(r²)` of the polynomial
case (`Polynomial/PolyaxialLaurent.lean`), and the equations are derived from the Cartesian ones
of `Polyaxial/Block/BlockLaurentEquations.lean`.

* `polyBlockRadiusSq`, `exists_eq_polySphereRadialPoint_sqrt` — the squared block radii
  `s_j(x) = r_j²`, and `x = (r_1ω_1, …, r_Nω_N)` with `r_j = √(s_j(x))`.
* `polyRadialDomain` — the open set `s_j > 0`, `√(∑_j s_j) < R` of squared radii.
* `polySignRadialCoeff`, `polySignComponent_eq_sum_radialCoeff` — **(2.6), radially**:
  `G_{σ,i}(s) = r^{−(σ+k)} A_{σ,i}(r)`, `r_j = √(s_j)`, and off the block axes in `B(0, R)`,
  `x^σ A^σ_{(k)}(x) = ∑_i G_{σ,i}(r²) x^σ P_i(x)`.
* `contDiffOn_polySignRadialCoeff` — the `G_{σ,i}` are `C^∞` on `polyRadialDomain`.
* `hasDerivAt_polyBlockRadiusSq_update`, `hasDerivAt_radial_update` — `∂ₗ G(r²) = 2xₗ ∂_jG(r²)`
  for `l` in the block `j`.
* `polyaxialLaurentCoeffSmooth` — `c_j(G) = −((2k_j + m_j) G + 2s_j ∂_j G)` (`σ_j = 1`),
  `2∂_j G` (`σ_j = 0`), the smooth form of `polyaxialLaurentCoeff`.
* `polyaxialLaurentCoeffOfDeriv` — the coefficient `c_j(G)` for a given derivative `D` of `G`:
  `polyaxialLaurentCoeffSmooth` for `D = fderiv G`, and the coefficient within the orthant of
  `Polyaxial/Toroidal/ToroidalLaurentOrthant.lean` for `D = fderivWithin G`.
* `radialTerm_blockDirac_of_deriv`, `radialTerm_blockDirac` — the pointwise algebra of one term:
  `2∂_jG x_j(x^σP_i) + G ∂_{x_j}(x^σP_i) = (−1)^{σ_1 + ⋯ + σ_{j−1}} c_j(G) x^{σ ± e_j}P_i`, for a
  given derivative `D` in place of `∂_j G`, and for `D = fderiv G`.
* `smoothBlockDirac_polySignComponent` — `∂_{x_j}(x^σ A^σ_{(k)}) =
  (−1)^{σ_1 + ⋯ + σ_{j−1}} ∑_i c_j(G_{σ,i})(r²) x^{σ ± e_j} P_i` off the block axes.
* `sum_polyaxialLaurentCoeffSmooth_eq_zero` — **the radial Laurent equations (2.9)**:
  `∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j, i}) = 0` on `polyRadialDomain`, for every `τ`
  and `i`.
* `prod_update_pow`, `natCast_mul_pow_pred_mul` — two computational helpers.
* `fderiv_polySignProfile_add` — **`∂_{r_j} + λ_j/r_j` on the profiles**: at radii `ρ_j > 0`,
  `∂_{r_j} A_{σ,i} + (λ_j/ρ_j) A_{σ,i} = (−1)^{σ_j} ρ^{(σ ± e_j)+k} c_j(G_{σ,i})(ρ²)`, `λ_j` the
  eigenvalue (2.7) of the piece and `A_{σ,i}` the profiles of `Polyaxial/Block/BlockLaurentProfile.lean`.
* `sum_fderiv_polySignProfile_eq_zero` — **(2.9) in the source's form**: at radii `ρ_j > 0`,
  `√(∑_j ρ_j²) < R`, `∑_j (−1)^{τ_1 + ⋯ + τ_j} (∂_{r_j} + (1/r_j)((−1)^{τ_j} k_j +
  (1 − τ_j)(m_j − 1))) A_{(τ_1, …, 1 − τ_j, …, τ_N), i} = 0`.

## Deviations from the source

The domain is a ball about the origin, with the block axes `r_j = 0` removed. The unknowns are
the coordinates of `A^σ_{(k)}` in a basis `P_i` of `M⁺_{(k)}`: the profiles `A_{σ,i}(r)` in the
source's form (2.9), and the coefficients `G_{σ,i}` of `A_{σ,i} = r^{σ+k} G_{σ,i}(r²)`, as functions
of `s = r²`, in the form `polyaxialLaurentPoly = 0` of the polynomial case, which is (2.9)
multiplied by `−r^{−(τ+k)}`: `∂_{r_j} + (1/r_j)((−1)^{τ_j} k_j + (1 − τ_j)(m_j − 1))` on
`r_j^{σ_j + k_j} G(r_j²)` appears as `r^{τ+k}` times `c_j`, up to sign. The source's sign
exponent `τ_1 + ⋯ + τ_j` is `blockSignExponent τ j + τ_j`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-! ## The squared block radii -/

/-- **The squared block radii** `s_j(x) = r_j² = ∑_{i ∈ M_j} xᵢ²`. -/
def polyBlockRadiusSq (m : Fin N → ℕ) (x : EuclideanPoint (polyDim m)) : Fin N → ℝ :=
  fun j => ∑ i ∈ polyBlock m j, x i ^ 2

/-- `r_j²` as the value of the polynomial `blockRadiusSq`. -/
theorem eval_blockRadiusSq_polyBlock (x : EuclideanPoint (polyDim m)) (j : Fin N) :
    MvPolynomial.eval x (blockRadiusSq (polyBlock m j)) = polyBlockRadiusSq m x j := by
  simp [blockRadiusSq, polyBlockRadiusSq]

theorem continuous_polyBlockRadiusSq : Continuous (polyBlockRadiusSq m) :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

/-- `r_j(ρ_1ω_1, …, ρ_Nω_N)² = ρ_j²`. -/
theorem polyBlockRadiusSq_polySphereRadialPoint (ρ : Fin N → ℝ) (q : PolySphere m) (j : Fin N) :
    polyBlockRadiusSq m (polySphereRadialPoint m ρ q) j = ρ j ^ 2 := by
  have h1 : ‖((q j : unitSphere (m j)) : EuclideanSpace ℝ (Fin (m j)))‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.norm_sq_eq] at h1
  simp only [polyBlockRadiusSq, polyBlock, Finset.sum_map, Function.Embedding.coeFn_mk,
    polySphereRadialPoint, polyFlattenEquiv_polyIndex, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h2 : ∑ i, euclideanSpaceEquiv (m j) (q j) i ^ 2 = 1 := h1
  rw [h2, mul_one]

/-- `|x|² = ∑_j r_j²`. -/
theorem norm_symm_eq_sqrt_sum_polyBlockRadiusSq (x : EuclideanPoint (polyDim m)) :
    ‖(euclideanSpaceEquiv (polyDim m)).symm x‖ = Real.sqrt (∑ j, polyBlockRadiusSq m x j) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [sum_eq_sum_blocks (polyBlock m) (polyBlock_disjoint m) polyBlock_cover]
  simp [polyBlockRadiusSq, euclideanSpaceEquiv]

/-- **Every point is `(r_1ω_1, …, r_Nω_N)` with its own block radii** `r_j = √(s_j)`,
`m_j ≥ 1`. -/
theorem exists_eq_polySphereRadialPoint_sqrt (hm : ∀ j, 0 < m j)
    (x : EuclideanPoint (polyDim m)) :
    ∃ q : PolySphere m, x = polySphereRadialPoint m (fun j => √(polyBlockRadiusSq m x j)) q := by
  obtain ⟨ρ, p, hx, -⟩ := exists_eq_polySphereRadialPoint hm ((euclideanSpaceEquiv _).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hx
  have hs : ∀ j, √(polyBlockRadiusSq m x j) = |ρ j| := fun j => by
    rw [hx, polyBlockRadiusSq_polySphereRadialPoint, Real.sqrt_sq_eq_abs]
  refine ⟨fun j => if 0 ≤ ρ j then p j else ⟨-(p j : EuclideanSpace ℝ (Fin (m j))), by
    simp⟩, ?_⟩
  simp only [hs]
  conv_lhs => rw [hx]
  simp only [polySphereRadialPoint]
  congr 1
  funext j
  by_cases h : 0 ≤ ρ j
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.1 h)]

/-! ## The radial coefficients -/

/-- The open set `{s : s_j > 0, √(∑_j s_j) < R}` of squared radii. -/
def polyRadialDomain (N : ℕ) (R : ℝ) : Set (Fin N → ℝ) :=
  {s | (∀ j, 0 < s j) ∧ Real.sqrt (∑ j, s j) < R}

theorem isOpen_polyRadialDomain (R : ℝ) : IsOpen (polyRadialDomain N R) := by
  have h : polyRadialDomain N R = (⋂ j, {s : Fin N → ℝ | 0 < s j}) ∩
      {s | Real.sqrt (∑ j, s j) < R} := by
    ext s; simp [polyRadialDomain]
  rw [h]
  exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-- **The radial coefficients** `G_{σ,i}(s) = r^{−(σ+k)} A_{σ,i}(r)`, `r_j = √(s_j)`: the source's
`A^σ_{(k)} = r^{σ+k} G_σ(r²)` read through the basis `P_i` of `M⁺_{(k)}`
([DSS92, II.2.3.4, p. 239]). -/
def polySignRadialCoeff (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (i : Fin (polySignDim m k)) (s : Fin N → ℝ) : ℝ :=
  (∏ j, √(s j) ^ (k j + (σ j).toNat))⁻¹ * polySignProfile m f σ k (fun j => √(s j)) i

/-- **The coefficient of `x^τ P_i` in `∂_{x_j}(G(r²) x^σ P_i)`**, as a function of `s = r²`:
`−((2k_j + m_j) G + 2 s_j ∂_j G)` for `σ_j = 1` and `2 ∂_j G` for `σ_j = 0`
(`polyaxialLaurentCoeff` for smooth `G`; [DSS92, II.2.3.4, p. 239]). -/
def polyaxialLaurentCoeffSmooth (m k : Fin N → ℕ) (j : Fin N) (b : Bool)
    (G : (Fin N → ℝ) → ℝ) (s : Fin N → ℝ) : ℝ :=
  if b then -((2 * k j + m j : ℝ) * G s + 2 * s j * fderiv ℝ G s (Pi.single j 1))
  else 2 * fderiv ℝ G s (Pi.single j 1)

/-- **The coefficient `c_j(G)` for a given derivative `D` of `G`**:
`−((2k_j + m_j) G + 2 s_j D(e_j))` for `σ_j = 1` and `2 D(e_j)` for `σ_j = 0`. -/
def polyaxialLaurentCoeffOfDeriv (m k : Fin N → ℕ) (j : Fin N) (b : Bool) (G : (Fin N → ℝ) → ℝ)
    (D : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ) (s : Fin N → ℝ) : ℝ :=
  if b then -((2 * k j + m j : ℝ) * G s + 2 * s j * D s (Pi.single j 1))
  else 2 * D s (Pi.single j 1)

/-- With `D = fderiv G`, `polyaxialLaurentCoeffOfDeriv` is `polyaxialLaurentCoeffSmooth`. -/
theorem polyaxialLaurentCoeffOfDeriv_fderiv (m k : Fin N → ℕ) (j : Fin N) (b : Bool)
    (G : (Fin N → ℝ) → ℝ) :
    polyaxialLaurentCoeffOfDeriv m k j b G (fderiv ℝ G) = polyaxialLaurentCoeffSmooth m k j b G :=
  rfl

/-! ## Derivatives of radial factors -/

/-- Along the line `t ↦ x + (t − xₗ) eₗ`, `l ∈ M_j`, the squared radii move by
`d/dt (s_1, …, s_N) = 2xₗ e_j`. -/
theorem hasDerivAt_polyBlockRadiusSq_update (x : EuclideanPoint (polyDim m)) {j : Fin N}
    {l : Fin (polyDim m)} (hl : l ∈ polyBlock m j) :
    HasDerivAt (fun t => polyBlockRadiusSq m (Function.update x l t))
      ((2 * x l) • (Pi.single j 1 : Fin N → ℝ)) (x l) := by
  rw [hasDerivAt_pi]
  intro j'
  have hi : ∀ i, HasDerivAt (fun t => Function.update x l t i ^ 2)
      (2 * x i * (Pi.single l (1 : ℝ) : Fin (polyDim m) → ℝ) i) (x l) := fun i => by
    have h := (hasDerivAt_pi.1 (hasDerivAt_update x l (x l)) i).pow 2
    convert h using 1
    rw [Function.update_eq_self]
    norm_num
  have hs := HasDerivAt.fun_sum (u := polyBlock m j') fun i _ => hi i
  convert hs using 1
  · rfl
  by_cases hj : j' = j
  · subst hj
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb])
      (fun h => absurd hl h)]
    simp
  · have hl' : l ∉ polyBlock m j' := fun h =>
      Finset.disjoint_left.1 (polyBlock_disjoint m j' j hj) h hl
    rw [Finset.sum_eq_zero fun b hb => by
      simp [show b ≠ l from fun h => hl' (h ▸ hb)]]
    simp [hj]

/-- **The chain rule for radial factors** on functions: for `l ∈ M_j`,
`∂ₗ (G(r²)) = 2 xₗ (∂_j G)(r²)` (the smooth form of `pderiv_blockRadial`). -/
theorem hasDerivAt_radial_update {G : (Fin N → ℝ) → ℝ} (x : EuclideanPoint (polyDim m))
    {j : Fin N} {l : Fin (polyDim m)} (hl : l ∈ polyBlock m j)
    (hG : DifferentiableAt ℝ G (polyBlockRadiusSq m x)) :
    HasDerivAt (fun t => G (polyBlockRadiusSq m (Function.update x l t)))
      (2 * x l * fderiv ℝ G (polyBlockRadiusSq m x) (Pi.single j 1)) (x l) := by
  have hG' : HasFDerivAt G (fderiv ℝ G (polyBlockRadiusSq m x))
      (polyBlockRadiusSq m (Function.update x l (x l))) := by
    rw [Function.update_eq_self]
    exact hG.hasFDerivAt
  have h := hG'.comp_hasDerivAt (x l) (hasDerivAt_polyBlockRadiusSq_update x hl)
  simpa only [Function.comp_def, map_smul, smul_eq_mul] using h

/-- **`∂_{x_j}` on one radial term, for a given derivative**: with the value `g'` of `∂_j G` at `r²(x)`
given by `D`. -/
theorem radialTerm_blockDirac_of_deriv (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    (i : Fin (polySignDim m k)) (G : (Fin N → ℝ) → ℝ) (D : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ)
    (x : EuclideanPoint (polyDim m)) :
    (2 * D (polyBlockRadiusSq m x) (Pi.single j 1)) • cliffordPolynomialRealize
        (polyDim m) (blockPosition (polyBlock m j) (polySignPoly m σ k i)) x +
      G (polyBlockRadiusSq m x) • cliffordPolynomialRealize (polyDim m)
        (blockDirac (polyBlock m j) (polySignPoly m σ k i)) x =
      ((-1 : ℝ) ^ blockSignExponent σ j) • (polyaxialLaurentCoeffOfDeriv m k j (σ j) G D
        (polyBlockRadiusSq m x) • cliffordPolynomialRealize (polyDim m)
          (polySignPoly m (blockFlip j σ) k i) x) := by
  have hPD : ∀ j, blockDirac (polyBlock m j) (polySignBasis m k i : CliffordPolynomial _) = 0 :=
    fun j => ((polySignBasis m k i).2 j).1
  have hPE : ∀ j, blockEuler (polyBlock m j) (polySignBasis m k i : CliffordPolynomial _) =
      (k j : ℝ) • (polySignBasis m k i : CliffordPolynomial _) :=
    fun j => ((polySignBasis m k i).2 j).2
  have hcard : ((polyBlock m j).card : ℝ) = m j := by simp [polyBlock]
  have hdir := blockDirac_blockPositionMonomial (polyBlock m) (polyBlock_disjoint m) k hPD hPE σ j
  simp only [polySignPoly, blockFlip_apply]
  cases hσ : σ j
  · rw [blockPosition_blockPositionMonomial_of_false (polyBlock m) (polyBlock_disjoint m) hσ]
    simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hdir
    simp only [hdir, map_smul, map_zero, Pi.zero_apply, smul_zero, add_zero, Pi.smul_apply,
      polyaxialLaurentCoeffOfDeriv, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    module
  · rw [blockPosition_blockPositionMonomial_of_true (polyBlock m) (polyBlock_disjoint m) hσ]
    simp only [hσ, ↓reduceIte] at hdir
    simp only [hdir, map_smul, Pi.smul_apply,
      cliffordPolynomialRealize_polynomialScalarMul, eval_blockRadiusSq_polyBlock,
      polyaxialLaurentCoeffOfDeriv, ↓reduceIte, Bool.not_true, hcard]
    module

/-- **`∂_{x_j}` on one radial term, at a point**: for `G` with value `g` and `∂_j G = g'` at
`s = r²(x)`, `2g' x_j(x^σ P_i) + g ∂_{x_j}(x^σ P_i) = (−1)^{σ_1 + ⋯ + σ_{j−1}} c_j(G)(s)
x^{σ ± e_j} P_i` at `x` (`blockDirac_blockPositionMonomial` and the sign rule (2.8)). -/
theorem radialTerm_blockDirac (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    (i : Fin (polySignDim m k)) (G : (Fin N → ℝ) → ℝ) (x : EuclideanPoint (polyDim m)) :
    (2 * fderiv ℝ G (polyBlockRadiusSq m x) (Pi.single j 1)) • cliffordPolynomialRealize
        (polyDim m) (blockPosition (polyBlock m j) (polySignPoly m σ k i)) x +
      G (polyBlockRadiusSq m x) • cliffordPolynomialRealize (polyDim m)
        (blockDirac (polyBlock m j) (polySignPoly m σ k i)) x =
      ((-1 : ℝ) ^ blockSignExponent σ j) • (polyaxialLaurentCoeffSmooth m k j (σ j) G
        (polyBlockRadiusSq m x) • cliffordPolynomialRealize (polyDim m)
          (polySignPoly m (blockFlip j σ) k i) x) :=
  radialTerm_blockDirac_of_deriv σ k j i G (fderiv ℝ G) x

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The radial form of the pieces** ([DSS92, II.2.3.4, (2.6), p. 238]): off the block axes in
`B(0, R)`, `x^σ A^σ_{(k)}(x) = ∑_i G_{σ,i}(r_1², …, r_N²) x^σ P_i(x)`. -/
theorem polySignComponent_eq_sum_radialCoeff (σ : Fin N → Bool) (k : Fin N → ℕ)
    {x : EuclideanPoint (polyDim m)} (hx : polyBlockRadiusSq m x ∈ polyRadialDomain N R) :
    polySignComponent m f σ k x = ∑ i, polySignRadialCoeff m f σ k i (polyBlockRadiusSq m x) •
      cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i) x := by
  obtain ⟨q, hq⟩ := exists_eq_polySphereRadialPoint_sqrt hm x
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin N → ℝ, ρ = fun j => √(polyBlockRadiusSq m x j) := ⟨_, rfl⟩
  have hρs : ∀ j, ρ j ^ 2 = polyBlockRadiusSq m x j := fun j => by
    rw [hρ, Real.sq_sqrt (hx.1 j).le]
  have hρR : Real.sqrt (∑ j, ρ j ^ 2) < R := by simpa only [hρs] using hx.2
  have hprod : (∏ j, ρ j ^ (k j + (σ j).toNat)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by
      rw [hρ]; exact (Real.sqrt_pos.2 (hx.1 j)).ne')
  have hQ : ∀ i, cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i) x =
      (∏ j, ρ j ^ (k j + (σ j).toNat)) • cliffordPolynomialRealize (polyDim m)
        (polySignPoly m σ k i) (polySpherePoint m q) := fun i => by
    rw [hq, ← hρ]
    exact cliffordPolynomialRealize_polySphereRadialPoint (blockEuler_polySignPoly σ k i) ρ q
  conv_lhs => rw [hq, ← hρ]
  rw [polySignComponent_polySphereRadialPoint_eq_frame hm hn hΩ hf hD hB σ k hρR,
    polySignFrame_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (∏ j, √(polyBlockRadiusSq m x j) ^ (k j + (σ j).toNat)) =
      ∏ j, ρ j ^ (k j + (σ j).toNat) := by rw [hρ]
  rw [hQ i, smul_smul, polySignRadialCoeff, ← hρ, hp]
  congr 1
  field_simp

/-- **The radial coefficients are `C^∞`** on `s_j > 0`, `√(∑_j s_j) < R`. -/
theorem contDiffOn_polySignRadialCoeff (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) :
    ContDiffOn ℝ ∞ (polySignRadialCoeff m f σ k i) (polyRadialDomain N R) := by
  intro s hs
  refine ContDiffAt.contDiffWithinAt ?_
  have hsq : ∀ j, ContDiffAt ℝ ∞ (fun s : Fin N → ℝ => √(s j)) s := fun j =>
    (contDiffAt_apply ℝ (fun _ => ℝ) j s).sqrt (hs.1 j).ne'
  have hopen : IsOpen {ρ : Fin N → ℝ | Real.sqrt (∑ j, ρ j ^ 2) < R} :=
    isOpen_lt (by fun_prop) continuous_const
  have hmem : (fun j => √(s j)) ∈ {ρ : Fin N → ℝ | Real.sqrt (∑ j, ρ j ^ 2) < R} := by
    have h2 : ∀ j, √(s j) ^ 2 = s j := fun j => Real.sq_sqrt (hs.1 j).le
    simp only [Set.mem_ofPred_eq, h2]
    exact hs.2
  have hA : ContDiffAt ℝ ∞ (fun ρ => polySignProfile m f σ k ρ i) (fun j => √(s j)) :=
    contDiffAt_pi.1 ((contDiffOn_polySignProfile hm hn hΩ hf hD hB σ k).contDiffAt
      (hopen.mem_nhds hmem)) i
  have hcomp : ContDiffAt ℝ ∞ (fun s : Fin N → ℝ =>
      polySignProfile m f σ k (fun j => √(s j)) i) s :=
    ContDiffAt.comp (g := fun ρ => polySignProfile m f σ k ρ i)
      (f := fun s : Fin N → ℝ => fun j => √(s j)) s hA (contDiffAt_pi.2 hsq)
  have hP : ContDiffAt ℝ ∞ (fun s : Fin N → ℝ => ∏ j, √(s j) ^ (k j + (σ j).toNat)) s :=
    contDiffAt_prod fun j _ => (hsq j).pow _
  exact (hP.inv (Finset.prod_ne_zero_iff.2 fun j _ =>
    pow_ne_zero _ (Real.sqrt_pos.2 (hs.1 j)).ne')).mul hcomp

/-- **`∂_{x_j}` on the radial form** ([DSS92, II.2.3.4, p. 239],
`∂_{x_j} = ω_j (∂_{r_j} + Γ_{ω_j}/r_j)`): off the block axes in `B(0, R)`,
`∂_{x_j}(x^σ A^σ_{(k)}) = (−1)^{σ_1 + ⋯ + σ_{j−1}} ∑_i c_j(G_{σ,i})(r²) x^{σ ± e_j} P_i`, with
`c_j(G) = −((2k_j + m_j) G + 2 s_j ∂_j G)` for `σ_j = 1` and `2 ∂_j G` for `σ_j = 0`
(`polyaxialLaurentCoeffSmooth`). -/
theorem smoothBlockDirac_polySignComponent (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    {x : EuclideanPoint (polyDim m)} (hx : polyBlockRadiusSq m x ∈ polyRadialDomain N R) :
    smoothBlockDirac (polyBlock m j) (polySignComponent m f σ k) x =
      ((-1 : ℝ) ^ blockSignExponent σ j) • ∑ i, polyaxialLaurentCoeffSmooth m k j (σ j)
        (polySignRadialCoeff m f σ k i) (polyBlockRadiusSq m x) •
          cliffordPolynomialRealize (polyDim m) (polySignPoly m (blockFlip j σ) k i) x := by
  have hev : polySignComponent m f σ k =ᶠ[𝓝 x] fun y => ∑ i,
      polySignRadialCoeff m f σ k i (polyBlockRadiusSq m y) •
        cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i) y := by
    filter_upwards [((isOpen_polyRadialDomain R).preimage continuous_polyBlockRadiusSq).mem_nhds
      hx] with y hy
    exact polySignComponent_eq_sum_radialCoeff hm hn hΩ hf hD hB σ k hy
  have hdiff : ∀ i, DifferentiableAt ℝ (polySignRadialCoeff m f σ k i)
      (polyBlockRadiusSq m x) := fun i =>
    ((contDiffOn_polySignRadialCoeff hm hn hΩ hf hD hB σ k i).contDiffAt
      ((isOpen_polyRadialDomain R).mem_nhds hx)).differentiableAt (by simp)
  have hQd : ∀ i, DifferentiableAt ℝ (cliffordCoordinates
      (cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i))) x := fun i =>
    ((cliffordPolynomialRealize_smooth _).differentiable (by simp)) x
  have key : smoothBlockDirac (polyBlock m j) (polySignComponent m f σ k) x =
      ∑ i, ((2 * fderiv ℝ (polySignRadialCoeff m f σ k i) (polyBlockRadiusSq m x)
          (Pi.single j 1)) • cliffordPolynomialRealize (polyDim m)
            (blockPosition (polyBlock m j) (polySignPoly m σ k i)) x +
        polySignRadialCoeff m f σ k i (polyBlockRadiusSq m x) •
          cliffordPolynomialRealize (polyDim m)
            (blockDirac (polyBlock m j) (polySignPoly m σ k i)) x) := by
    simp only [← smoothBlockPosition_cliffordPolynomialRealize,
      ← smoothBlockDirac_cliffordPolynomialRealize]
    simp only [smoothBlockDirac, smoothBlockPosition]
    rw [Finset.sum_congr rfl fun l hl => by
      rw [smoothPartial_congr_of_eventuallyEq l hev, smoothPartial_sum_smul_mul_apply l x _ _ _
        (fun i => hasDerivAt_radial_update x hl (hdiff i)) hQd]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_add, mul_smul_comm, mul_smul_comm, smul_smul]
    congr 2
    ring
  rw [key, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => radialTerm_blockDirac σ k j i _ x

/-- **The radial Laurent equations of order `(k)`** ([DSS92, II.2.3.4, (2.8)–(2.9),
pp. 238–239]), `m_j ≥ 1`, `m ≥ 2`, `f` monogenic near `B(0, R)`: for every `τ ∈ {0, 1}ᴺ` and every
basis element `P_i` of `M⁺_{(k)}`, the radial coefficients `G_{σ,i}` of the pieces satisfy

`∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j, i})(s) = 0`

on `s_j > 0`, `√(∑_j s_j) < R`, with `c_j(G) = −((2k_j + m_j) G + 2 s_j ∂_j G)` if `τ_j = 0` and
`2 ∂_j G` if `τ_j = 1`; this is `polyaxialLaurentPoly = 0` for the `C^∞` coefficients. The
Cartesian equations `∑_j ∂_{x_j}(x^{τ ± e_j} A^{τ ± e_j}_{(k)}) = 0`
(`sum_smoothBlockDirac_polySignComponent_blockFlip`) become
`∑_i (∑_j …)(r²) x^τ P_i = 0` (`smoothBlockDirac_polySignComponent`), and the `ω^τ P_i` are
independent on `S` (`polySignFrame_injective`). -/
theorem sum_polyaxialLaurentCoeffSmooth_eq_zero (τ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) {s : Fin N → ℝ} (hs : s ∈ polyRadialDomain N R) :
    ∑ j, (-1 : ℝ) ^ blockSignExponent τ j * polyaxialLaurentCoeffSmooth m k j (!τ j)
      (polySignRadialCoeff m f (blockFlip j τ) k i) s = 0 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin N → ℝ, ρ = fun j => √(s j) := ⟨_, rfl⟩
  have hρs : ∀ j, ρ j ^ 2 = s j := fun j => by rw [hρ, Real.sq_sqrt (hs.1 j).le]
  obtain ⟨β, hβ⟩ : ∃ β : Fin (polySignDim m k) → ℝ, β = fun i => ∑ j,
      (-1 : ℝ) ^ blockSignExponent τ j * polyaxialLaurentCoeffSmooth m k j (!τ j)
        (polySignRadialCoeff m f (blockFlip j τ) k i) s := ⟨_, rfl⟩
  have hprod : (∏ j, ρ j ^ (k j + (τ j).toNat)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by
      rw [hρ]; exact (Real.sqrt_pos.2 (hs.1 j)).ne')
  have hframe : polySignFrame m τ k (fun i => β i * ∏ j, ρ j ^ (k j + (τ j).toNat)) = 0 := by
    funext q
    obtain ⟨x, hx⟩ : ∃ x, x = polySphereRadialPoint m ρ q := ⟨_, rfl⟩
    have hsx : polyBlockRadiusSq m x = s := funext fun j => by
      rw [hx, polyBlockRadiusSq_polySphereRadialPoint, hρs]
    have hball : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R := by
      rw [mem_ball_zero_iff, norm_symm_eq_sqrt_sum_polyBlockRadiusSq, hsx]
      exact hs.2
    have h0 := sum_smoothBlockDirac_polySignComponent_blockFlip hm hn hΩ hf hD hB τ k hball
    have hff : ∀ j, blockFlip j (blockFlip j τ) = τ := fun j => by simp [blockFlip_apply]
    have hfe : ∀ j, blockSignExponent (blockFlip j τ) j = blockSignExponent τ j := fun j => by
      rw [blockFlip_apply, blockSignExponent_update_self]
    have hfj : ∀ j, blockFlip j τ j = !τ j := fun j => by simp [blockFlip_apply]
    simp only [smoothBlockDirac_polySignComponent hm hn hΩ hf hD hB _ k _ (hsx ▸ hs : _), hsx,
      hff, hfe, hfj] at h0
    have hR : ∀ i, cliffordPolynomialRealize (polyDim m) (polySignPoly m τ k i) x =
        (∏ j, ρ j ^ (k j + (τ j).toNat)) • cliffordPolynomialRealize (polyDim m)
          (polySignPoly m τ k i) (polySpherePoint m q) := fun i => by
      rw [hx]
      exact cliffordPolynomialRealize_polySphereRadialPoint (blockEuler_polySignPoly τ k i) ρ q
    rw [polySignFrame_apply_eq_sum, Pi.zero_apply, ← h0]
    simp only [hR, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hβ, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hβ0 := polySignFrame_injective hm τ k (hframe.trans (map_zero _).symm)
  simpa only [Pi.zero_apply, mul_eq_zero, hprod, or_false, hβ] using congrFun hβ0 i

/-! ## The equations in the source's variables -/

omit hm hn hΩ hf hD hB in
/-- `∏_l ρ_l^{d_l}` at `ρ` with the entry `j` replaced by `t` is `t^{d_j} ∏_{l ≠ j} ρ_l^{d_l}`. -/
theorem prod_update_pow (ρ : Fin N → ℝ) (d : Fin N → ℕ) (j : Fin N) (t : ℝ) :
    ∏ l, Function.update ρ j t l ^ d l = t ^ d j * ∏ l ∈ Finset.univ.erase j, ρ l ^ d l := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

omit hm hn hΩ hf hD hB in
/-- `d r^{d−1} r = d r^d`. -/
theorem natCast_mul_pow_pred_mul (d : ℕ) (r : ℝ) : (d : ℝ) * r ^ (d - 1) * r = d * r ^ d := by
  cases d with
  | zero => simp
  | succ d => simp [pow_succ, mul_assoc]

/-- **`∂_{r_j} + λ_j/r_j` on a profile** ([DSS92, II.2.3.4, p. 239]): at radii `ρ_j > 0`,
`√(∑_j ρ_j²) < R`, with `λ_j = (−1)^{σ_j+1} k_j + σ_j (m_j − 1)` the eigenvalue (2.7) of the
piece, `∂_{r_j} A_{σ,i} + (λ_j/ρ_j) A_{σ,i} = (−1)^{σ_j} ρ^{(σ ± e_j) + k} c_j(G_{σ,i})(ρ²)`. -/
theorem fderiv_polySignProfile_add (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    fderiv ℝ (fun ρ => polySignProfile m f σ k ρ i) ρ (Pi.single j 1) +
        ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) / ρ j *
          polySignProfile m f σ k ρ i =
      (-1 : ℝ) ^ (σ j).toNat * (∏ l, ρ l ^ (k l + (blockFlip j σ l).toNat)) *
        polyaxialLaurentCoeffSmooth m k j (σ j) (polySignRadialCoeff m f σ k i)
          (fun l => ρ l ^ 2) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Fin N → ℕ, d = fun l => k l + (σ l).toNat := ⟨_, rfl⟩
  obtain ⟨sq, hsq⟩ : ∃ sq : Fin N → ℝ, sq = fun l => ρ l ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = polySignRadialCoeff m f σ k i := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∏ l ∈ Finset.univ.erase j, ρ l ^ d l := ⟨_, rfl⟩
  have hsqD : sq ∈ polyRadialDomain N R := ⟨fun l => by rw [hsq]; exact pow_pos (hρ0 l) 2,
    by rw [hsq]; exact hρ⟩
  have hGd : DifferentiableAt ℝ G sq := hG ▸
    ((contDiffOn_polySignRadialCoeff hm hn hΩ hf hD hB σ k i).contDiffAt
      ((isOpen_polyRadialDomain R).mem_nhds hsqD)).differentiableAt (by simp)
  -- the profile is `∏ ρ^d · G(ρ²)` for positive radii
  have hAeq : ∀ ρ' : Fin N → ℝ, (∀ l, 0 < ρ' l) →
      polySignProfile m f σ k ρ' i = (∏ l, ρ' l ^ d l) * G (fun l => ρ' l ^ 2) := by
    intro ρ' h'
    have hs : ∀ l, √(ρ' l ^ 2) = ρ' l := fun l => Real.sqrt_sq (h' l).le
    have hne : (∏ l, ρ' l ^ d l) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (h' l).ne'
    rw [hG, polySignRadialCoeff]
    simp only [hs]
    rw [hd] at hne ⊢
    field_simp
  -- the line `t ↦ ρ + (t − ρ_j) e_j`
  have hAd : DifferentiableAt ℝ (fun ρ => polySignProfile m f σ k ρ i) ρ :=
    ((contDiffOn_pi.1 (contDiffOn_polySignProfile hm hn hΩ hf hD hB σ k) i).contDiffAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hρ)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t => polySignProfile m f σ k (Function.update ρ j t) i)
      (fderiv ℝ (fun ρ => polySignProfile m f σ k ρ i) ρ (Pi.single j 1)) (ρ j) := by
    have hA' : HasFDerivAt (fun ρ => polySignProfile m f σ k ρ i)
        (fderiv ℝ (fun ρ => polySignProfile m f σ k ρ i) ρ) (Function.update ρ j (ρ j)) := by
      rw [Function.update_eq_self]; exact hAd.hasFDerivAt
    exact hA'.comp_hasDerivAt (ρ j) (hasDerivAt_update ρ j (ρ j))
  have hsqline : ∀ t, (fun l => Function.update ρ j t l ^ 2) = Function.update sq j (t ^ 2) :=
    fun t => funext fun l => by by_cases hl : l = j <;> simp [hl, hsq]
  have hupd : Function.update sq j (ρ j ^ 2) = sq := by
    rw [show ρ j ^ 2 = sq j by rw [hsq], Function.update_eq_self]
  have hGline : HasDerivAt (fun t => G (Function.update sq j (t ^ 2)))
      (2 * ρ j * fderiv ℝ G sq (Pi.single j 1)) (ρ j) := by
    have hu : HasDerivAt (fun t => Function.update sq j (t ^ 2))
        ((2 * ρ j) • (Pi.single j 1 : Fin N → ℝ)) (ρ j) := by
      simpa [Function.comp_def] using
        (hasDerivAt_update sq j (ρ j ^ 2)).scomp (ρ j) (hasDerivAt_pow 2 (ρ j))
    have hG' : HasFDerivAt G (fderiv ℝ G sq) (Function.update sq j (ρ j ^ 2)) := by
      rw [hupd]; exact hGd.hasFDerivAt
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hG'.comp_hasDerivAt (ρ j) hu
  have h2 : HasDerivAt (fun t => polySignProfile m f σ k (Function.update ρ j t) i)
      ((d j : ℝ) * ρ j ^ (d j - 1) * C * G sq + ρ j ^ d j * C *
        (2 * ρ j * fderiv ℝ G sq (Pi.single j 1))) (ρ j) := by
    have h := (((hasDerivAt_pow (d j) (ρ j)).mul_const C).mul hGline)
    rw [hupd] at h
    refine h.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ t in 𝓝 (ρ j), 0 < t := lt_mem_nhds (hρ0 j)
    filter_upwards [hev] with t ht
    have h' : ∀ l, 0 < Function.update ρ j t l := fun l => by
      by_cases hl : l = j <;> simp [hl, ht, hρ0]
    rw [hAeq _ h', prod_update_pow, ← hC, hsqline, Pi.mul_apply]
  rw [h1.unique h2]
  have hAρ : polySignProfile m f σ k ρ i = ρ j ^ d j * C * G sq := by
    rw [hAeq ρ hρ0, ← Function.update_eq_self j ρ, prod_update_pow, ← hC, hsqline,
      Function.update_eq_self j ρ, hupd]
  have hprodf : (∏ l, ρ l ^ (k l + (blockFlip j σ l).toNat)) =
      ρ j ^ (k j + (!σ j).toNat) * C := by
    rw [← Function.update_eq_self j ρ, prod_update_pow, Function.update_eq_self j ρ, hC, hd]
    simp only [blockFlip_apply, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hAρ, hprodf, ← hsq, ← hG]
  have hρj : ρ j ≠ 0 := (hρ0 j).ne'
  have hnat := natCast_mul_pow_pred_mul (d j) (ρ j)
  simp only [hd] at hnat ⊢
  cases hσ : σ j <;>
    simp only [hσ, polyaxialLaurentCoeffSmooth, Bool.toNat_false, Bool.toNat_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsq] at hnat ⊢ <;>
    field_simp <;>
    push_cast at hnat ⊢ <;>
    linear_combination (C * G (fun l => ρ l ^ 2)) * hnat

/-- **The Laurent equations (2.9) in the source's form** ([DSS92, II.2.3.4, (2.9), p. 239]),
`m_j ≥ 1`, `m ≥ 2`, `f` monogenic near `B(0, R)`: at radii `ρ_j > 0`, `√(∑_j ρ_j²) < R`, for
every `τ ∈ {0, 1}ᴺ` and every basis element `P_i` of `M⁺_{(k)}`, the profiles
`A_{σ,i}` of `x^σ A^σ_{(k)}(ρω) = ∑_i A_{σ,i}(ρ) ω^σ P_i(ω)` satisfy

`∑_j (−1)^{τ_1 + ⋯ + τ_j} (∂_{r_j} + (1/r_j)((−1)^{τ_j} k_j + (1 − τ_j)(m_j − 1)))
  A_{(τ_1, …, 1 − τ_j, …, τ_N), i} = 0`.

By `fderiv_polySignProfile_add` the `j`-th term is `−ρ^{τ+k}(−1)^{τ_1 + ⋯ + τ_{j−1}} c_j`, and
`∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j = 0` is `sum_polyaxialLaurentCoeffSmooth_eq_zero`. -/
theorem sum_fderiv_polySignProfile_eq_zero (τ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    ∑ j, (-1 : ℝ) ^ (blockSignExponent τ j + (τ j).toNat) *
      (fderiv ℝ (fun ρ => polySignProfile m f (blockFlip j τ) k ρ i) ρ (Pi.single j 1) +
        ((-1 : ℝ) ^ (τ j).toNat * k j + (1 - (τ j).toNat : ℝ) * ((m j : ℝ) - 1)) / ρ j *
          polySignProfile m f (blockFlip j τ) k ρ i) = 0 := by
  have hfj : ∀ j, blockFlip j τ j = !τ j := fun j => by simp [blockFlip_apply]
  have hff : ∀ j, blockFlip j (blockFlip j τ) = τ := fun j => by simp [blockFlip_apply]
  have hev : ∀ j, ((-1 : ℝ) ^ (τ j).toNat * k j + (1 - (τ j).toNat : ℝ) * ((m j : ℝ) - 1)) =
      (-1 : ℝ) ^ ((blockFlip j τ j).toNat + 1) * k j +
        (blockFlip j τ j).toNat * ((m j : ℝ) - 1) := fun j => by
    rw [hfj]
    cases τ j <;> simp
  simp only [hev]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [fderiv_polySignProfile_add hm hn hΩ hf hD hB _ k j i hρ0 hρ]]
  simp only [hff, hfj]
  have hz := sum_polyaxialLaurentCoeffSmooth_eq_zero hm hn hΩ hf hD hB τ k i
    (s := fun l => ρ l ^ 2) ⟨fun l => pow_pos (hρ0 l) 2, hρ⟩
  have key : ∀ j, (-1 : ℝ) ^ (blockSignExponent τ j + (τ j).toNat) *
      ((-1 : ℝ) ^ (!τ j).toNat * (∏ l, ρ l ^ (k l + (τ l).toNat)) *
        polyaxialLaurentCoeffSmooth m k j (!τ j)
          (polySignRadialCoeff m f (blockFlip j τ) k i) fun l => ρ l ^ 2) =
      -(∏ l, ρ l ^ (k l + (τ l).toNat)) * ((-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffSmooth m k j (!τ j)
          (polySignRadialCoeff m f (blockFlip j τ) k i) fun l => ρ l ^ 2) := fun j => by
    cases τ j <;> simp [pow_add] <;> ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, hz, mul_zero]

end Expansion

end CliffordAnalysis
