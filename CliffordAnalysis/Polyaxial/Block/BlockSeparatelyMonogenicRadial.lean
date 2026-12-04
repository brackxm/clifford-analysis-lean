/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSeparatelyMonogenicPieces
public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadial

/-!
# The radial system (3.4) for a separately monogenic function on a ball

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` separately monogenic on an open
set containing `B(0, R)`, the pieces `x^σ A^σ_{(k)}(ρω) = ∑_i A_{σ,i}(ρ) ω^σ P_i(ω)` of
`Π_{(k)} f` (`polySignProfile`, `P_i` a basis of `M⁺_{(k)}`) satisfy, off the block axes, the
system (3.4) of [DSS92, II.3.4.1, p. 249], in the corrected form: for every `j`, `σ` and `i`,

  `(∂_{r_j} + (1/r_j)((−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1))) A_{(σ_1, …, 1 − σ_j, …, σ_N), i} = 0`.

Each equation is one of the `2ᴺ · N` equations into which the Laurent system (2.9) splits when
every `∂_{x_j}` kills `Π_{(k)} f`: by `smoothBlockDirac_polySignComponent`,
`∂_{x_j}(x^σ A^σ_{(k)}) = ± ∑_i c_j(G_{σ,i})(r²) x^{σ ± e_j} P_i`, which vanishes
(`smoothBlockDirac_polySignComponent_eq_zero`), so every `c_j(G_{σ,i})` vanishes, the frame
`c ↦ ∑_i c_i ω^τ P_i` being injective; and `∂_{r_j} + λ_j/r_j` acts on the profiles through `c_j`
(`fderiv_polySignProfile_add`).

* `polyaxialLaurentCoeffSmooth_eq_zero_of_separatelyMonogenic` — `c_j(G_{σ,i}) = 0` on the
  radial domain, for every `j`, `σ`, `i`: the polynomial-form equations
  (`separatelyMonogenic_polyaxialSum_iff` for polynomials).
* `fderiv_polySignProfile_add_eq_zero_of_separatelyMonogenic` — **(3.4)**, as displayed above.

## Deviations from the source

The printed (3.4) reads `(−1)^{σ_j} k_j (1 − σ_j)(m_j − 1)` for the coefficient of `1/r_j`; the
display just above it on p. 249, from which (3.4) is read off, has
`(−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1)`, and this is what is proved: a `+` dropped in print. The
domain is a ball about the origin with the block axes `r_j = 0` removed; the unknowns are the
coordinates `A_{σ,i}` of `A^σ_{(k)}` in a basis of `M⁺_{(k)}`, as in
`Polyaxial/Block/BlockLaurentRadial.lean`. "Separately monogenic" is read as in
`Polyaxial/Block/BlockSeparatelyMonogenic.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
  (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hB

/-- **The polynomial-form equations of (3.4)** ([DSS92, II.3.4.1, p. 249]), `m_j ≥ 1`, `m ≥ 2`,
`f` separately monogenic near `B(0, R)`: every coefficient `c_j(G_{σ,i})` of
`∂_{x_j}(x^σ A^σ_{(k)}) = ± ∑_i c_j(G_{σ,i})(r²) x^{σ ± e_j} P_i` vanishes on the radial domain
`s_j > 0`, `√(∑_j s_j) < R`: `c_j(G) = 2∂_jG` for `σ_j = 0`, `−((2k_j + m_j)G + 2s_j∂_jG)` for
`σ_j = 1`. -/
theorem polyaxialLaurentCoeffSmooth_eq_zero_of_separatelyMonogenic (σ : Fin N → Bool)
    (k : Fin N → ℕ) (j : Fin N) (i : Fin (polySignDim m k)) {s : Fin N → ℝ}
    (hs : s ∈ polyRadialDomain N R) :
    polyaxialLaurentCoeffSmooth m k j (σ j) (polySignRadialCoeff m f σ k i) s = 0 := by
  have hD := hf.smoothDirac_eqOn_zero
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin N → ℝ, ρ = fun j => √(s j) := ⟨_, rfl⟩
  have hρs : ∀ j, ρ j ^ 2 = s j := fun j => by rw [hρ, Real.sq_sqrt (hs.1 j).le]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = blockFlip j σ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin (polySignDim m k) → ℝ, β = fun i =>
      polyaxialLaurentCoeffSmooth m k j (σ j) (polySignRadialCoeff m f σ k i) s := ⟨_, rfl⟩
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
    have h0 := smoothBlockDirac_polySignComponent_eq_zero hm hn hΩ hf hB σ k j hball
    rw [smoothBlockDirac_polySignComponent hm hn hΩ hf.1 hD hB σ k j (hsx ▸ hs : _), hsx,
      smul_eq_zero] at h0
    have h1 := h0.resolve_left (pow_ne_zero _ (by norm_num))
    have hR : ∀ i, cliffordPolynomialRealize (polyDim m) (polySignPoly m τ k i) x =
        (∏ j, ρ j ^ (k j + (τ j).toNat)) • cliffordPolynomialRealize (polyDim m)
          (polySignPoly m τ k i) (polySpherePoint m q) := fun i => by
      rw [hx]
      exact cliffordPolynomialRealize_polySphereRadialPoint (blockEuler_polySignPoly τ k i) ρ q
    rw [hτ] at hR ⊢
    rw [polySignFrame_apply_eq_sum, Pi.zero_apply, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hR, smul_smul, hβ]
  have hβ0 := polySignFrame_injective hm τ k (hframe.trans (map_zero _).symm)
  have := congrFun hβ0 i
  simp only [Pi.zero_apply, mul_eq_zero, hprod, or_false] at this
  rw [hβ] at this
  exact this

/-- **The system (3.4) of a separately monogenic function, radially** ([DSS92, II.3.4.1, (3.4),
p. 249], with the `+` the printed formula drops), `m_j ≥ 1`, `m ≥ 2`, `f` separately monogenic
near `B(0, R)`: at radii `ρ_l > 0`, `√(∑_l ρ_l²) < R`, for every `j`, `σ` and basis element
`P_i` of `M⁺_{(k)}`,

`(∂_{r_j} + (1/r_j)((−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1))) A_{(σ_1, …, 1 − σ_j, …, σ_N), i} = 0`,

`A_{σ,i}` the profiles of `x^σ A^σ_{(k)}(ρω) = ∑_i A_{σ,i}(ρ) ω^σ P_i(ω)`: by
`fderiv_polySignProfile_add` the left side is `±ρ^{σ+k} c_j(G_{σ ± e_j, i})(ρ²)`, which vanishes
(`polyaxialLaurentCoeffSmooth_eq_zero_of_separatelyMonogenic`). -/
theorem fderiv_polySignProfile_add_eq_zero_of_separatelyMonogenic (σ : Fin N → Bool)
    (k : Fin N → ℕ) (j : Fin N) (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ}
    (hρ0 : ∀ l, 0 < ρ l) (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    fderiv ℝ (fun ρ => polySignProfile m f (blockFlip j σ) k ρ i) ρ (Pi.single j 1) +
        ((-1 : ℝ) ^ (σ j).toNat * k j + (1 - (σ j).toNat : ℝ) * ((m j : ℝ) - 1)) / ρ j *
          polySignProfile m f (blockFlip j σ) k ρ i = 0 := by
  have hfj : blockFlip j σ j = !σ j := by simp [blockFlip_apply]
  have hev : ((-1 : ℝ) ^ (σ j).toNat * k j + (1 - (σ j).toNat : ℝ) * ((m j : ℝ) - 1)) =
      (-1 : ℝ) ^ ((blockFlip j σ j).toNat + 1) * k j +
        (blockFlip j σ j).toNat * ((m j : ℝ) - 1) := by
    rw [hfj]
    cases σ j <;> simp
  rw [hev, fderiv_polySignProfile_add hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB _ k j i hρ0 hρ,
    polyaxialLaurentCoeffSmooth_eq_zero_of_separatelyMonogenic hm hn hΩ hf hB _ k j i
      ⟨fun l => pow_pos (hρ0 l) 2, hρ⟩, mul_zero]

end CliffordAnalysis
