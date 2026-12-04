/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadialConverse
public import CliffordAnalysis.Spherical.Polyaxial.ToroidalLaurent

/-!
# Toroidally monogenic functions: the Laurent equations (2.14) on a ball

For blocks of size `m_j = 2`, [DSS92, II.2.4.3, (2.14), p. 242] rewrites the Laurent equations
(2.9) of a toroidally monogenic function in the index `γ_j = (−1)^{σ_j} k_j − σ_j ∈ ℤ`. This file
states (2.9) and (2.14) of `Spherical/Polyaxial/ToroidalLaurent.lean` (`polyaxialLaurentRadial`,
`toroidalLaurent`) for the profiles `A_{σ,i}` (`Polyaxial/Block/BlockLaurentProfile.lean`) of a function
monogenic near `B(0, R)`, at positive radii, and adds two remarks on the reflections
`r_j ↦ −r_j`.

* `radialPartial_eq_fderiv`, `differentiableAt_polySignProfile` — `∂_{r_j}` along the coordinate
  line is the Fréchet derivative, and the profiles are differentiable on the ball.
* `polyaxialLaurentRadial_polySignProfile` — **(2.9) as `polyaxialLaurentRadial`**, for the
  profiles of `f` (`sum_fderiv_polySignProfile_eq_zero`).
* `toroidalLaurent_polySignProfile` — **(2.14)**: for `m_j = 2` and `A_γ` the profile of sign
  `σ_j = [γ_j < 0]`, `∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j)
  A_{(γ_1, …, −γ_j − 1, …, γ_N)} = 0` at every `γ = γ(τ, (k))`
  (`polyaxialLaurentRadial_two_eq_toroidalLaurent`).
* `polySphereRadialPoint_update_neg`, `polySignFrame_polySphereReflect`,
  `polySignProfile_update_neg` — **parity**: `A_σ(…, −ρ_j, …) = (−1)^{k_j + σ_j} A_σ(ρ)`.
* `axialLaurent_systems_iff` — **(2.12) and (2.13) are the same system** ([DSS92, II.2.4.2,
  p. 241]): for any `F, G`, (2.12) for `(A^{10}, A^{01}) = (F, G)` iff (2.13) for
  `(A^{00}, A^{11}) = (F, G)`.

## Deviations from the source

The domain is a ball about the origin, at radii `r_j > 0`, and the building blocks are read
through a basis `P_i` of `M⁺_{(k)}` at a fixed order `(k)`; `A_γ` is defined for all `γ ∈ ℤᴺ` by
the sign of `γ`, and (2.14) is stated at the `γ` of order `(k)`. `sgn 0 = 1`, as in
`toroidalSign`. The source's "obviously" for (2.12) and (2.13) is read as the substitution
`A^σ ↦ A^{σ ± e_1}`, an identity of the two systems; `polySignProfile_update_neg` records how the
reflection `r_1 ↦ −r_1` acts on the profiles themselves (a sign `(−1)^{k_1 + σ_1}`, keeping `σ`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## `∂_{r_j}` as a Fréchet derivative -/

/-- `∂_{r_j} F(r)` along the coordinate line is `DF(r) e_j` for `F` differentiable at `r`. -/
theorem radialPartial_eq_fderiv {N : ℕ} {F : (Fin N → ℝ) → ℝ} {r : Fin N → ℝ} (j : Fin N)
    (hF : DifferentiableAt ℝ F r) :
    radialPartial j F r = fderiv ℝ F r (Pi.single j 1) := by
  have hF' : HasFDerivAt F (fderiv ℝ F r) (Function.update r j (r j)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (r j) (hasDerivAt_update r j (r j))).deriv

variable {N : ℕ} {m : Fin N → ℕ} (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- The profiles are differentiable on `√(∑_j ρ_j²) < R`. -/
theorem differentiableAt_polySignProfile (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    DifferentiableAt ℝ (fun ρ => polySignProfile m f σ k ρ i) ρ :=
  ((contDiffOn_pi.1 (contDiffOn_polySignProfile hm hn hΩ hf hD hB σ k) i).contDiffAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hρ)).differentiableAt (by simp)

/-- **(2.9) for the profiles, as `polyaxialLaurentRadial`** ([DSS92, II.2.3.4, (2.9), p. 239]):
at radii `ρ_j > 0`, `√(∑_j ρ_j²) < R`, the left side of (2.9) of
`Spherical/Polyaxial/ToroidalLaurent.lean`, for the profiles `σ ↦ A_{σ,i}` of `f`, vanishes. -/
theorem polyaxialLaurentRadial_polySignProfile (τ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    polyaxialLaurentRadial m k (fun σ ρ => polySignProfile m f σ k ρ i) τ ρ = 0 := by
  rw [← sum_fderiv_polySignProfile_eq_zero hm hn hΩ hf hD hB τ k i hρ0 hρ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [radialPartial_eq_fderiv j (differentiableAt_polySignProfile hm hn hΩ hf hD hB _ k i hρ)]

/-- **The toroidal Laurent equations (2.14) for a monogenic function** ([DSS92, II.2.4.3, (2.14),
p. 242]): for blocks of size `m_j = 2`, `f` monogenic near `B(0, R)`, order `(k)` and a basis
element `P_i` of `M⁺_{(k)}`, with `A_γ` the profile `A_{σ,i}` of the piece of sign
`σ_j = [γ_j < 0]` (so `A_{γ(σ, (k))} = A_{σ,i}`, `γ_j = (−1)^{σ_j} k_j − σ_j`), at radii
`ρ_j > 0`, `√(∑_j ρ_j²) < R`, and every `γ = γ(τ, (k))`:

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N)} = 0`. -/
theorem toroidalLaurent_polySignProfile (hm2 : ∀ j, m j = 2) (τ : Fin N → Bool)
    (k : Fin N → ℕ) (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    toroidalLaurent (fun γ ρ => polySignProfile m f (fun j => decide (γ j < 0)) k ρ i)
      (toroidalIndex τ k) ρ = 0 := by
  rw [← polyaxialLaurentRadial_two_eq_toroidalLaurent]
  have hs : ∀ s : Fin N → Bool, (fun j => decide (toroidalIndex s k j < 0)) = s := fun s =>
    funext fun j => by simp [toroidalIndex_neg_iff]
  simp only [hs]
  have e : polyaxialLaurentRadial m k = polyaxialLaurentRadial (fun _ => 2) k := by
    rw [show m = fun _ => 2 from funext hm2]
  rw [← e]
  exact polyaxialLaurentRadial_polySignProfile hm hn hΩ hf hD hB τ k i hρ0 hρ

omit hm hn hΩ hf hD hB in
/-- Negating the radius `ρ_j` is reflecting the block `j` of the point of `S`. -/
theorem polySphereRadialPoint_update_neg (ρ : Fin N → ℝ) (j : Fin N) (q : PolySphere m) :
    polySphereRadialPoint m (Function.update ρ j (-ρ j)) q =
      polySphereRadialPoint m ρ (polySphereReflect j q) := by
  simp only [polySphereRadialPoint]
  congr 1
  funext l
  by_cases hl : l = j
  · subst hl; simp [polySphereReflect]
  · simp [polySphereReflect, Function.update_of_ne hl]

omit hm hn hΩ hf hD hB in
/-- The frame under the reflection of the block `j`: `ω^σ P(ω)` is multiplied by
`(−1)^{k_j + σ_j}`. -/
theorem polySignFrame_polySphereReflect (σ : Fin N → Bool) (k : Fin N → ℕ)
    (c : Fin (polySignDim m k) → ℝ) (j : Fin N) (q : PolySphere m) :
    polySignFrame m σ k c (polySphereReflect j q) =
      ((-1 : ℝ) ^ (k j + (σ j).toNat)) • polySignFrame m σ k c q := by
  simp only [polySignFrame_apply, polySpherePoint_polySphereReflect]
  rw [cliffordPolynomialRealize_blockScale_of_blockEuler _ (blockEuler_blockPositionMonomial _
    (polyBlock_disjoint m) k (fun j => ((polySignBasis m k).equivFun.symm c).2 j |>.2) σ j)]

/-- **Parity of the profiles in each radius**: `A_σ(ρ_1, …, −ρ_j, …, ρ_N) =
(−1)^{k_j + σ_j} A_σ(ρ)` on `√(∑_j ρ_j²) < R`: the points `(…, −ρ_jω_j, …)` and
`(…, ρ_j(−ω_j), …)` coincide, and `ω^σ P_i` has degree `k_j + σ_j` in `ω_j`. -/
theorem polySignProfile_update_neg (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    {ρ : Fin N → ℝ} (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    polySignProfile m f σ k (Function.update ρ j (-ρ j)) =
      ((-1 : ℝ) ^ (k j + (σ j).toNat)) • polySignProfile m f σ k ρ := by
  have hsq : ∑ l, Function.update ρ j (-ρ j) l ^ 2 = ∑ l, ρ l ^ 2 :=
    Finset.sum_congr rfl fun l _ => by
      by_cases hl : l = j
      · subst hl; simp
      · rw [Function.update_of_ne hl]
  refine polySignProfile_eq_of_frame hm hn hΩ hf hD hB σ k (hsq ▸ hρ) fun q => ?_
  rw [polySphereRadialPoint_update_neg,
    polySignComponent_polySphereRadialPoint_eq_frame hm hn hΩ hf hD hB σ k hρ,
    polySignFrame_polySphereReflect, map_smul, Pi.smul_apply]

omit hm hn hΩ hf hD hB in
/-- **(2.12) and (2.13) are the same system** ([DSS92, II.2.4.2, p. 241]): for any two
functions `F, G` of `(r_1, r_2)`, the system (2.12) for `A^{10} = F`, `A^{01} = G` holds at `ρ`
iff the system (2.13) holds for `A^{00} = F`, `A^{11} = G`, the two equations exchanged and
negated: the substitution `A^σ ↦ A^{σ ± e_1}` maps one system onto the other. -/
theorem axialLaurent_systems_iff (l m₂ : ℝ) (F G : (Fin 2 → ℝ) → ℝ) (ρ : Fin 2 → ℝ) :
    (fderiv ℝ F ρ (Pi.single 0 1) + (fderiv ℝ G ρ (Pi.single 1 1) +
        (l + m₂ - 1) / ρ 1 * G ρ) = 0 ∧
      -fderiv ℝ G ρ (Pi.single 0 1) + (fderiv ℝ F ρ (Pi.single 1 1) - l / ρ 1 * F ρ) = 0) ↔
    (fderiv ℝ G ρ (Pi.single 0 1) - (fderiv ℝ F ρ (Pi.single 1 1) - l / ρ 1 * F ρ) = 0 ∧
      -fderiv ℝ F ρ (Pi.single 0 1) - (fderiv ℝ G ρ (Pi.single 1 1) +
        (l + m₂ - 1) / ρ 1 * G ρ) = 0) :=
  ⟨fun ⟨h1, h2⟩ => ⟨by linear_combination -h2, by linear_combination -h1⟩,
    fun ⟨h1, h2⟩ => ⟨by linear_combination -h2, by linear_combination -h1⟩⟩

end CliffordAnalysis
