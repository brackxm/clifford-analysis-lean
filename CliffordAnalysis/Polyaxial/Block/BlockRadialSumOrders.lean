/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadialConverse
public import CliffordAnalysis.Harmonic.DerivativeConvergence

/-!
# Radial sums over finitely many orders: monogenic iff the Laurent system of every order

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `smoothDirac_polyRadialSum_eq_zero_iff`
(`Polyaxial/Block/BlockLaurentRadialConverse.lean`) characterizes monogenicity of the radial sum
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` of one order `(k)` by its Laurent system
[DSS92, II.2.3.4, (2.9), p. 239]. This file allows finitely many orders at once: the pieces of
different orders do not interact, since `M^σ_{(k)} ⊥ M^τ_{(l)}` in `L₂(S)` unless `σ = τ` and
`(k) = (l)` ([DSS92, II.2.2, Remarks 2.2.2, pp. 234–235]).

* `polySignPiece`, `blockEuler_polySignPiece` — the polynomial `x^τ ∑_i c_i P_{k,i}`, of degree
  `k_j + τ_j` in the block `j`.
* `eq_zero_of_sum_sum_polySignFrame_eq_zero` — **the frames of all orders are jointly
  independent on `S`**: `∑_{(k) ∈ K} ∑_τ ∑_i b_{k,τ,i} ω^τ P_{k,i}(ω) = 0` on `S` forces every
  `b_{k,τ,i} = 0` (orthogonality `polySpherePieceL2_isOrtho`, and definiteness of the pairing on
  restrictions of block-homogeneous polynomials).
* `differentiableAt_cliffordCoordinates_polyRadialSum`, `smoothDirac_sum_polyRadialSum` — a
  radial sum is differentiable where its coefficients are, so `∂ₓ` of a sum over orders is the
  sum of the `∂ₓ`.
* `smoothDirac_sum_polyRadialSum_eq_zero_iff` — **monogenic iff every order satisfies its
  Laurent system**: for `G_{k,σ,i}` differentiable on an open `V` in `s_j > 0`,
  `∑_{(k) ∈ K} ∑_σ x^σ ∑_i G_{k,σ,i}(r²) P_{k,i}` is monogenic on `{x : r²(x) ∈ V}` iff for every
  `(k) ∈ K` the `G_{k,·,·}` satisfy the Laurent system of order `(k)` on `V`.

## Deviations from the source

The source states the Laurent equations order by order for the pieces `Π_{(k)} f` of a monogenic
`f` and does not state a converse; here the radial coefficients are arbitrary differentiable
functions of `s = r²` on `V`, finitely many orders at a time, read through bases `P_{k,i}` of the
`M⁺_{(k)}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- The piece `x^τ ∑_i c_i P_i` of order `(k)`, a polynomial. -/
def polySignPiece (m : Fin N → ℕ) (k : Fin N → ℕ) (τ : Fin N → Bool)
    (c : Fin (polySignDim m k) → ℝ) : CliffordPolynomial (polyDim m) :=
  blockPositionMonomial (polyBlock m) τ
    ((polySignBasis m k).equivFun.symm c : CliffordPolynomial (polyDim m))

/-- `x^τ ∑_i c_i P_i` has degree `k_j + τ_j` in the block `j`. -/
theorem blockEuler_polySignPiece (k : Fin N → ℕ) (τ : Fin N → Bool)
    (c : Fin (polySignDim m k) → ℝ) (j : Fin N) :
    blockEuler (polyBlock m j) (polySignPiece m k τ c) =
      ((k j + (τ j).toNat : ℕ) : ℝ) • polySignPiece m k τ c :=
  blockEuler_blockPositionMonomial _ (polyBlock_disjoint m) k
    (fun j => ((polySignBasis m k).equivFun.symm c).2 j |>.2) τ j

/-- **The frames of all orders are jointly independent on `S`** ([DSS92, II.2.2, Remarks 2.2.2,
pp. 234–235]), `m_j ≥ 1`: if `∑_{(k) ∈ K} ∑_τ ∑_i b_{k,τ,i} ω^τ P_{k,i}(ω) = 0` on `S`, then
`b_{k,τ,i} = 0` for every `(k) ∈ K`, `τ` and `i`. -/
theorem eq_zero_of_sum_sum_polySignFrame_eq_zero (hm : ∀ j, 0 < m j)
    (K : Finset (Fin N → ℕ)) {b : (k : Fin N → ℕ) → (Fin N → Bool) → Fin (polySignDim m k) → ℝ}
    (h : ∀ q : PolySphere m, ∑ k ∈ K, ∑ τ, polySignFrame m τ k (b k τ) q = 0) :
    ∀ k ∈ K, b k = 0 := by
  classical
  have hframe : ∀ (p : (Fin N → ℕ) × (Fin N → Bool)) q, polySignFrame m p.2 p.1 (b p.1 p.2) q =
      cliffordPolynomialRealize (polyDim m) (polySignPiece m p.1 p.2 (b p.1 p.2))
        (polySpherePoint m q) := fun p q => by
    rw [polySignFrame_apply, polySignPiece]
  have hmem : ∀ p : (Fin N → ℕ) × (Fin N → Bool),
      polySphereRestrictL2 m (polySignPiece m p.1 p.2 (b p.1 p.2)) ∈
        polySpherePieceL2 m p.2 p.1 := fun p =>
    mem_polySpherePieceL2.2 ⟨_, Submodule.coe_mem _, by rw [polySignPiece]⟩
  have hsum : ∑ p ∈ K ×ˢ Finset.univ,
      polySphereRestrictL2 m (polySignPiece m p.1 p.2 (b p.1 p.2)) = 0 := by
    rw [← map_sum, ← map_zero (polySphereRestrictL2 m)]
    refine polySphereRestrictL2_congr (funext fun q => ?_)
    simp only [polySphereRestrict, map_sum, map_zero, Pi.zero_apply, Finset.sum_apply]
    rw [Finset.sum_product]
    rw [← h q]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun τ _ => (hframe (k, τ) q).symm
  have hF0 : ∀ p ∈ K ×ˢ Finset.univ, polySignPiece m p.1 p.2 (b p.1 p.2) = 0 := by
    intro p hp
    have hself : inner ℝ (polySphereRestrictL2 m (polySignPiece m p.1 p.2 (b p.1 p.2)))
        (polySphereRestrictL2 m (polySignPiece m p.1 p.2 (b p.1 p.2))) = 0 := by
      have h0 := congrArg
        (inner ℝ (polySphereRestrictL2 m (polySignPiece m p.1 p.2 (b p.1 p.2)))) hsum
      rw [inner_sum, inner_zero_right] at h0
      rw [← h0, Finset.sum_eq_single p]
      · intro p' _ hne
        have hor : p.2 ≠ p'.2 ∨ p.1 ≠ p'.1 := by
          by_contra hc
          rw [not_or, not_not, not_not] at hc
          exact hne (Prod.ext hc.2 hc.1).symm
        exact Submodule.isOrtho_iff_inner_eq.1 (polySpherePieceL2_isOrtho hm hor) _ (hmem p) _
          (hmem p')
      · intro hn; exact absurd hp hn
    rw [inner_polySphereRestrictL2] at hself
    refine eq_zero_of_cliffordScalarCoord_hermiteInner_self ?_
    rw [hermiteInner_eq_smul_polySphereInner hm (blockEuler_polySignPiece _ _ _)
      (blockEuler_polySignPiece _ _ _), map_smul, hself, smul_zero]
  intro k hk
  funext τ
  refine polySignFrame_injective hm τ k ((funext fun q => ?_).trans (map_zero _).symm)
  rw [hframe (k, τ) q, hF0 (k, τ) (Finset.mem_product.2 ⟨hk, Finset.mem_univ _⟩)]
  simp

/-- **A radial sum is differentiable where its coefficients are**: if every `G_{σ,i}` is
differentiable at `r²(x)`, the coordinates of `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` are differentiable
at `x`. -/
theorem differentiableAt_cliffordCoordinates_polyRadialSum (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {x : EuclideanPoint (polyDim m)}
    (hG : ∀ σ i, DifferentiableAt ℝ (G σ i) (polyBlockRadiusSq m x)) :
    DifferentiableAt ℝ (cliffordCoordinates (polyRadialSum m k G)) x := by
  have hc : cliffordCoordinates (polyRadialSum m k G) = fun y => ∑ σ, ∑ i,
      G σ i (polyBlockRadiusSq m y) • cliffordCoordinates
        (cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i)) y := by
    funext y
    simp [cliffordCoordinates, polyRadialSum, map_sum, map_smul]
  have hr : DifferentiableAt ℝ (polyBlockRadiusSq m) x := by
    unfold polyBlockRadiusSq
    fun_prop
  rw [hc]
  exact DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun i _ =>
    ((hG σ i).comp x hr).smul
      (((cliffordPolynomialRealize_smooth _).differentiable (by simp)) x)

/-- **`∂ₓ` of a sum of radial sums over finitely many orders** is the sum of the `∂ₓ`, at points
where all coefficients are differentiable. -/
theorem smoothDirac_sum_polyRadialSum (K : Finset (Fin N → ℕ))
    (G : (k : Fin N → ℕ) → (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {x : EuclideanPoint (polyDim m)}
    (hG : ∀ k ∈ K, ∀ σ i, DifferentiableAt ℝ (G k σ i) (polyBlockRadiusSq m x)) :
    smoothDirac (fun y => ∑ k ∈ K, polyRadialSum m k (G k) y) x =
      ∑ k ∈ K, smoothDirac (polyRadialSum m k (G k)) x := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [smoothDirac, smoothPartial_const]
  | insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    have hdK : DifferentiableAt ℝ
        (cliffordCoordinates fun y => ∑ k ∈ K, polyRadialSum m k (G k) y) x := by
      rw [cliffordCoordinates_finset_sum]
      exact DifferentiableAt.sum fun k hk => differentiableAt_cliffordCoordinates_polyRadialSum
        k (G k) (hG k (Finset.mem_insert_of_mem hk))
    rw [smoothDirac_add_apply (differentiableAt_cliffordCoordinates_polyRadialSum a (G a)
      (hG a (Finset.mem_insert_self a K))) hdK,
      ih fun k hk => hG k (Finset.mem_insert_of_mem hk)]

/-- **A radial sum over finitely many orders is monogenic iff every order satisfies its Laurent
system** ([DSS92, II.2.3.4, (2.9), p. 239; II.2.2, Remarks 2.2.2, pp. 234–235]), `m_j ≥ 1`: for
radial coefficients `G_{k,σ,i}` differentiable on an open `V` in `s_j > 0`,
`∑_{(k) ∈ K} ∑_σ x^σ ∑_i G_{k,σ,i}(r²) P_{k,i}` is monogenic on `{x : r²(x) ∈ V}` iff for every
`(k) ∈ K`, `τ` and `i`, `∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{k, τ ± e_j, i}) = 0` on `V`. -/
theorem smoothDirac_sum_polyRadialSum_eq_zero_iff (hm : ∀ j, 0 < m j) (K : Finset (Fin N → ℕ))
    (G : (k : Fin N → ℕ) → (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {V : Set (Fin N → ℝ)} (hpos : ∀ s ∈ V, ∀ j, 0 < s j)
    (hG : ∀ k ∈ K, ∀ σ i, DifferentiableOn ℝ (G k σ i) V) (hV : IsOpen V) :
    Set.EqOn (smoothDirac fun y => ∑ k ∈ K, polyRadialSum m k (G k) y) 0
        (polyBlockRadiusSq m ⁻¹' V) ↔
      ∀ k ∈ K, ∀ τ i, ∀ s ∈ V, ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffSmooth m k j (!τ j) (G k (blockFlip j τ) i) s = 0 := by
  have hGx : ∀ x ∈ polyBlockRadiusSq m ⁻¹' V, ∀ k ∈ K, ∀ σ i,
      DifferentiableAt ℝ (G k σ i) (polyBlockRadiusSq m x) := fun x hx k hk σ i =>
    (hG k hk σ i _ hx).differentiableAt (hV.mem_nhds hx)
  have hD : ∀ x ∈ polyBlockRadiusSq m ⁻¹' V,
      smoothDirac (fun y => ∑ k ∈ K, polyRadialSum m k (G k) y) x =
        ∑ k ∈ K, ∑ τ, ∑ i, (∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
          polyaxialLaurentCoeffSmooth m k j (!τ j) (G k (blockFlip j τ) i)
            (polyBlockRadiusSq m x)) •
          cliffordPolynomialRealize (polyDim m) (polySignPoly m τ k i) x := fun x hx => by
    rw [smoothDirac_sum_polyRadialSum K G (hGx x hx)]
    exact Finset.sum_congr rfl fun k hk => smoothDirac_polyRadialSum k (G k) (hGx x hx k hk)
  refine ⟨fun h => ?_, fun h x hx => ?_⟩
  · intro k₀ hk₀ τ₀ i₀ s hs
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin N → ℝ, ρ = fun j => √(s j) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : (k : Fin N → ℕ) → (Fin N → Bool) → Fin (polySignDim m k) → ℝ,
        B = fun k τ i => ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
          polyaxialLaurentCoeffSmooth m k j (!τ j) (G k (blockFlip j τ) i) s := ⟨_, rfl⟩
    have hprod : ∀ (k : Fin N → ℕ) (τ : Fin N → Bool),
        (∏ j, ρ j ^ (k j + (τ j).toNat)) ≠ 0 := fun k τ =>
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by
        rw [hρ]; exact (Real.sqrt_pos.2 (hpos s hs j)).ne')
    have h0 := eq_zero_of_sum_sum_polySignFrame_eq_zero hm K
      (b := fun k τ i => B k τ i * ∏ j, ρ j ^ (k j + (τ j).toNat)) fun q => by
        obtain ⟨x, hx⟩ : ∃ x, x = polySphereRadialPoint m ρ q := ⟨_, rfl⟩
        have hsx : polyBlockRadiusSq m x = s := funext fun j => by
          rw [hx, polyBlockRadiusSq_polySphereRadialPoint, hρ, Real.sq_sqrt (hpos s hs j).le]
        have hxV : x ∈ polyBlockRadiusSq m ⁻¹' V := by rw [Set.mem_preimage, hsx]; exact hs
        have h1 := h hxV
        rw [hD x hxV, hsx, Pi.zero_apply] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [polySignFrame_apply_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hx, cliffordPolynomialRealize_polySphereRadialPoint (blockEuler_polySignPoly τ k i),
          smul_smul, hB]
    have := congrFun (congrFun (h0 k₀ hk₀) τ₀) i₀
    simp only [Pi.zero_apply, mul_eq_zero, hprod, or_false] at this
    rw [hB] at this
    exact this
  · rw [hD x hx]
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun τ _ =>
      Finset.sum_eq_zero fun i _ => ?_
    rw [h k hk τ i _ hx, zero_smul]

end CliffordAnalysis
