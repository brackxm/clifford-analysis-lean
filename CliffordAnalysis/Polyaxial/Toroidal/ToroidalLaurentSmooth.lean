/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadialConverse
public import CliffordAnalysis.Spherical.Polyaxial.ToroidalLaurent

/-!
# Toroidally monogenic radial sums: monogenic iff (2.14)

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, a basis `P_i` of `M⁺_{(k)}` and differentiable radial
coefficients `G_{σ,i}`, `smoothDirac_polyRadialSum_eq_zero_iff`
(`Polyaxial/Block/BlockLaurentRadialConverse.lean`) characterizes monogenicity of the radial sum
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` off the block axes by the Laurent system in the variables
`s = r²`. This file reads that system in the source's variables, the building blocks
`A_{σ,i}(r) = r^{σ + k} G_{σ,i}(r²)` and the operators `∂_{r_j} + λ/r_j` of
[DSS92, II.2.3.4, (2.9), p. 239], and, for blocks of size 2, in the toroidal index
`γ_j = (−1)^{σ_j} k_j − σ_j` of [DSS92, II.2.4.3, (2.14), p. 242]: the smooth analogue of
`polynomialMonogenic_toroidalSum_iff` (`Spherical/Polyaxial/ToroidalLaurent.lean`).

* `radialPartial_radialProfile_add` — **`∂_{r_j} + λ_j/r_j` on a building block**: for `G`
  differentiable at `r²` and `r_j ≠ 0`, with `λ_j = (−1)^{σ_j + 1} k_j + σ_j(m_j − 1)`,
  `(∂_{r_j} + λ_j/r_j)(r^{σ + k} G(r²)) = (−1)^{σ_j} r^{(σ ± e_j) + k} c_j(G)(r²)`.
* `polyaxialLaurentRadial_radialProfile` — **(2.9) is `−r^{τ + k}` times the system in `s`**:
  the left side of (2.9) at `τ` for `A^σ = r^{σ + k} G_σ(r²)` is
  `−r^{τ + k} ∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j})(r²)`.
* `smoothDirac_polyRadialSum_eq_zero_iff_laurentRadial` — **monogenic iff (2.9)**: `m_j ≥ 1`,
  `V` open in `s_j > 0`, the `G_{σ,i}` differentiable on `V`; the radial sum is monogenic on
  `{x : r²(x) ∈ V}` iff (2.9) holds for the `A_{σ,i}` at every `τ`, `i` and every `r` with
  `r_j > 0`, `r² ∈ V`.
* `smoothDirac_polyRadialSum_eq_zero_iff_toroidalLaurent` — **toroidally monogenic iff (2.14)**:
  for all `m_j = 2` and coefficients `H_{γ,i}`, `γ ∈ ℤᴺ`, the radial sum
  `∑_σ x^σ ∑_i H_{γ(σ, (k)),i}(r²) P_i` is monogenic on `{x : r²(x) ∈ V}` iff
  `A_{γ,i}(r) = r^{|γ|} H_{γ,i}(r²)` satisfy
  `∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N),i} = 0`
  at every `γ = γ(τ, (k))`, every `i` and every `r` with `r_j > 0`, `r² ∈ V`.

## Deviations from the source

The source states (2.14) for the building blocks of a toroidally monogenic function and does
not state a converse; here the building blocks are arbitrary radial profiles
`r^{|γ|} H_{γ,i}(r²)` with coefficients `H_{γ,i}` differentiable on an open set `V` of squared
radii in the open orthant, read through a basis `P_i` of `M⁺_{(k)}` at a fixed order `(k)`, and
monogenicity is `∂ₓ = 0` pointwise on `{x : r²(x) ∈ V}`. `sgn 0 = 1`, as in `toroidalSign`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {N : ℕ}

/-- **`∂_{r_j} + λ_j/r_j` on a radial building block** ([DSS92, II.2.3.4, p. 239]): for `G`
differentiable at `r² = (r_1², …, r_N²)` and `r_j ≠ 0`, with
`λ_j = (−1)^{σ_j + 1} k_j + σ_j (m_j − 1)`,
`∂_{r_j}(r^{σ + k} G(r²)) + (λ_j/r_j) r^{σ + k} G(r²) =
(−1)^{σ_j} r^{(σ ± e_j) + k} c_j(G)(r²)`. -/
theorem radialPartial_radialProfile_add (m k : Fin N → ℕ) (σ : Fin N → Bool) (j : Fin N)
    (G : (Fin N → ℝ) → ℝ) {ρ : Fin N → ℝ} (hρ : ρ j ≠ 0)
    (hG : DifferentiableAt ℝ G (fun l => ρ l ^ 2)) :
    radialPartial j (fun r => (∏ l, r l ^ ((σ l).toNat + k l)) * G (fun l => r l ^ 2)) ρ +
        ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) / ρ j *
          ((∏ l, ρ l ^ ((σ l).toNat + k l)) * G (fun l => ρ l ^ 2)) =
      (-1 : ℝ) ^ (σ j).toNat * (∏ l, ρ l ^ ((blockFlip j σ l).toNat + k l)) *
        polyaxialLaurentCoeffSmooth m k j (σ j) G (fun l => ρ l ^ 2) := by
  classical
  obtain ⟨sq, hsq⟩ : ∃ sq : Fin N → ℝ, sq = fun l => ρ l ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∏ l ∈ Finset.univ.erase j, ρ l ^ ((σ l).toNat + k l) :=
    ⟨_, rfl⟩
  have hsqline : ∀ t, (fun l => Function.update ρ j t l ^ 2) = Function.update sq j (t ^ 2) := by
    intro t
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [Function.update_of_ne hl, hsq]
  have hupd : Function.update sq j (ρ j ^ 2) = sq := by
    rw [show ρ j ^ 2 = sq j by rw [hsq], Function.update_eq_self]
  have hGline : HasDerivAt (fun t => G (Function.update sq j (t ^ 2)))
      (2 * ρ j * fderiv ℝ G sq (Pi.single j 1)) (ρ j) := by
    have hu : HasDerivAt (fun t => Function.update sq j (t ^ 2))
        ((2 * ρ j) • (Pi.single j 1 : Fin N → ℝ)) (ρ j) := by
      have h := (hasDerivAt_update sq j (ρ j ^ 2)).scomp (ρ j) (hasDerivAt_pow 2 (ρ j))
      simpa [Function.comp_def] using h
    have hG' : HasFDerivAt G (fderiv ℝ G sq) (Function.update sq j (ρ j ^ 2)) := by
      rw [hupd, hsq]; exact hG.hasFDerivAt
    have h := hG'.comp_hasDerivAt (ρ j) hu
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using h
  have hline : (fun t => (∏ l, Function.update ρ j t l ^ ((σ l).toNat + k l)) *
      G (fun l => Function.update ρ j t l ^ 2)) =
      fun t => t ^ ((σ j).toNat + k j) * C * G (Function.update sq j (t ^ 2)) := by
    funext t
    rw [prod_update_pow, ← hC, hsqline]
  have h2 : HasDerivAt
      (fun t => t ^ ((σ j).toNat + k j) * C * G (Function.update sq j (t ^ 2)))
      ((((σ j).toNat + k j) : ℝ) * ρ j ^ ((σ j).toNat + k j - 1) * C * G sq +
        ρ j ^ ((σ j).toNat + k j) * C * (2 * ρ j * fderiv ℝ G sq (Pi.single j 1))) (ρ j) := by
    have h := (((hasDerivAt_pow ((σ j).toNat + k j) (ρ j)).mul_const C).mul hGline)
    rw [hupd] at h
    convert h using 1
    push_cast
    ring
  have hrp : radialPartial j (fun r => (∏ l, r l ^ ((σ l).toNat + k l)) *
      G (fun l => r l ^ 2)) ρ =
      (((σ j).toNat + k j) : ℝ) * ρ j ^ ((σ j).toNat + k j - 1) * C * G sq +
        ρ j ^ ((σ j).toNat + k j) * C * (2 * ρ j * fderiv ℝ G sq (Pi.single j 1)) := by
    rw [radialPartial, hline]
    exact h2.deriv
  have hAρ : (∏ l, ρ l ^ ((σ l).toNat + k l)) * G (fun l => ρ l ^ 2) =
      ρ j ^ ((σ j).toNat + k j) * C * G sq := by
    rw [← hsq, ← Function.update_eq_self j ρ, prod_update_pow, ← hC,
      Function.update_eq_self j ρ]
  have hprodf : (∏ l, ρ l ^ ((blockFlip j σ l).toNat + k l)) =
      ρ j ^ ((!σ j).toNat + k j) * C := by
    rw [← Function.update_eq_self j ρ, prod_update_pow, Function.update_eq_self j ρ, hC]
    simp only [blockFlip_apply, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrp, hAρ, hprodf, ← hsq]
  have hsqj : sq j = ρ j ^ 2 := by rw [hsq]
  have hnat := natCast_mul_pow_pred_mul ((σ j).toNat + k j) (ρ j)
  cases hσ : σ j <;>
    simp only [hσ, polyaxialLaurentCoeffSmooth, Bool.toNat_false, Bool.toNat_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsqj] at hnat ⊢ <;>
    field_simp <;>
    push_cast at hnat ⊢ <;>
    linear_combination (C * G sq) * hnat

/-- **(2.9) for radial building blocks is `−r^{τ + k}` times the Laurent system in `s = r²`**
([DSS92, II.2.3.4, (2.9), p. 239]): for `A^σ(r) = r^{σ + k} G_σ(r²)` with every `G_σ`
differentiable at `r²` and all `r_j ≠ 0`, the left side of (2.9) at `τ` is
`−r^{τ + k} ∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j})(r²)`. -/
theorem polyaxialLaurentRadial_radialProfile (m k : Fin N → ℕ)
    (G : (Fin N → Bool) → (Fin N → ℝ) → ℝ) (τ : Fin N → Bool) {ρ : Fin N → ℝ}
    (hρ : ∀ l, ρ l ≠ 0) (hG : ∀ σ, DifferentiableAt ℝ (G σ) (fun l => ρ l ^ 2)) :
    polyaxialLaurentRadial m k
        (fun σ r => (∏ l, r l ^ ((σ l).toNat + k l)) * G σ (fun l => r l ^ 2)) τ ρ =
      -(∏ l, ρ l ^ ((τ l).toNat + k l)) * ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffSmooth m k j (!τ j) (G (blockFlip j τ)) (fun l => ρ l ^ 2) := by
  have hfj : ∀ j, blockFlip j τ j = !τ j := fun j => by simp [blockFlip_apply]
  have hff : ∀ j, blockFlip j (blockFlip j τ) = τ := fun j => by simp [blockFlip_apply]
  have hev : ∀ j, ((-1 : ℝ) ^ (τ j).toNat * k j + (1 - (τ j).toNat : ℝ) * ((m j : ℝ) - 1)) =
      (-1 : ℝ) ^ ((blockFlip j τ j).toNat + 1) * k j +
        (blockFlip j τ j).toNat * ((m j : ℝ) - 1) := fun j => by
    rw [hfj]
    cases τ j <;> simp
  rw [polyaxialLaurentRadial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hev, radialPartial_radialProfile_add m k _ j _ (hρ j) (hG _), hff, hfj]
  cases τ j <;> simp [pow_add] <;> ring

/-- **Monogenicity of a radial sum is (2.9) for its building blocks** ([DSS92, II.2.3.4, (2.9),
p. 239]), `m_j ≥ 1`: for radial coefficients `G_{σ,i}` differentiable on an open `V` in
`s_j > 0`, `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` is monogenic on `{x : r²(x) ∈ V}` iff the Laurent
equations (2.9), in the source's form, hold for `A_{σ,i}(r) = r^{σ + k} G_{σ,i}(r²)` at every
`τ`, every `i` and every `r` with `r_j > 0` and `r² ∈ V`. -/
theorem smoothDirac_polyRadialSum_eq_zero_iff_laurentRadial {m : Fin N → ℕ} (hm : ∀ j, 0 < m j)
    (k : Fin N → ℕ) (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {V : Set (Fin N → ℝ)} (hpos : ∀ s ∈ V, ∀ j, 0 < s j)
    (hG : ∀ σ i, DifferentiableOn ℝ (G σ i) V) (hV : IsOpen V) :
    Set.EqOn (smoothDirac (polyRadialSum m k G)) 0 (polyBlockRadiusSq m ⁻¹' V) ↔
      ∀ τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ V →
        polyaxialLaurentRadial m k
          (fun σ r => (∏ l, r l ^ ((σ l).toNat + k l)) * G σ i (fun l => r l ^ 2)) τ ρ = 0 := by
  rw [smoothDirac_polyRadialSum_eq_zero_iff hm k G hpos hG hV]
  have hdiff : ∀ i (ρ : Fin N → ℝ), (fun l => ρ l ^ 2) ∈ V →
      ∀ σ, DifferentiableAt ℝ (G σ i) (fun l => ρ l ^ 2) := fun i ρ hs σ =>
    (hG σ i _ hs).differentiableAt (hV.mem_nhds hs)
  refine ⟨fun h τ i ρ hρ hs => ?_, fun h τ i s hs => ?_⟩
  · rw [polyaxialLaurentRadial_radialProfile m k (fun σ => G σ i) τ (fun l => (hρ l).ne')
      (hdiff i ρ hs), h τ i _ hs, mul_zero]
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin N → ℝ, ρ = fun j => √(s j) := ⟨_, rfl⟩
    have hρ0 : ∀ l, 0 < ρ l := fun l => by rw [hρ]; exact Real.sqrt_pos.2 (hpos s hs l)
    have hsq : (fun l => ρ l ^ 2) = s := funext fun l => by
      rw [hρ, Real.sq_sqrt (hpos s hs l).le]
    have h0 := h τ i ρ hρ0 (hsq ▸ hs)
    rw [polyaxialLaurentRadial_radialProfile m k (fun σ => G σ i) τ (fun l => (hρ0 l).ne')
      (hdiff i ρ (hsq ▸ hs)), hsq] at h0
    have hprod : (∏ l, ρ l ^ ((τ l).toNat + k l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hρ0 l).ne'
    simpa [hprod] using h0

/-- **Toroidally monogenic iff (2.14)** ([DSS92, II.2.4, p. 240; II.2.4.3, (2.14), p. 242]), the
smooth form of `polynomialMonogenic_toroidalSum_iff`: for blocks of size `m_j = 2`, radial
coefficients `H_{γ,i}`, `γ ∈ ℤᴺ`, differentiable on an open `V` in `s_j > 0`, the radial sum
`∑_σ x^σ ∑_i H_{γ(σ, (k)),i}(r²) P_i` is monogenic on `{x : r²(x) ∈ V}` iff the toroidal
Laurent equations

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N),i} = 0`

hold for `A_{γ,i}(r) = r^{|γ|} H_{γ,i}(r²)` at every `γ = γ(τ, (k))`, every `i`, and every `r`
with `r_j > 0` and `r² ∈ V`. -/
theorem smoothDirac_polyRadialSum_eq_zero_iff_toroidalLaurent {m : Fin N → ℕ}
    (hm2 : ∀ j, m j = 2) (k : Fin N → ℕ)
    (H : (Fin N → ℤ) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {V : Set (Fin N → ℝ)} (hpos : ∀ s ∈ V, ∀ j, 0 < s j)
    (hH : ∀ γ i, DifferentiableOn ℝ (H γ i) V) (hV : IsOpen V) :
    Set.EqOn (smoothDirac (polyRadialSum m k fun σ => H (toroidalIndex σ k))) 0
        (polyBlockRadiusSq m ⁻¹' V) ↔
      ∀ τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ V →
        toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) * H γ i (fun l => r l ^ 2))
          (toroidalIndex τ k) ρ = 0 := by
  have hm : ∀ j, 0 < m j := fun j => by rw [hm2 j]; norm_num
  rw [smoothDirac_polyRadialSum_eq_zero_iff_laurentRadial hm k _ hpos
    (fun σ i => hH _ i) hV]
  have e : polyaxialLaurentRadial m k = polyaxialLaurentRadial (fun _ => 2) k := by
    rw [show m = fun _ => 2 from funext hm2]
  refine forall_congr' fun τ => forall_congr' fun i => forall_congr' fun ρ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [e, ← polyaxialLaurentRadial_two_eq_toroidalLaurent]
  simp only [natAbs_toroidalIndex]

end CliffordAnalysis
