/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterBasis
public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicTaylorDerivatives

/-!
# Uniqueness of the coefficients of the separately monogenic Taylor series

[DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, and Theorem 3.3.2, p. 246], for two blocks `ℝ^{a+1} ×
ℝ^{b+1}`: the products `V_s(x₁) V_t(x₂)` of the blocks' Fueter polynomials are linearly independent
over the pairs of combinations, so the decomposition of a bihomogeneous separately monogenic
polynomial in them is unique, and the coefficients of the Taylor series of a separately monogenic
function in them are determined by `f`: they are the mixed derivatives at the origin. The existence
of these expansions is `Polyaxial/SeparatelyMonogenicTaylorCoefficients.lean` and
`Polyaxial/SeparatelyMonogenicTaylorDerivatives.lean`; one block is
`Harmonic/Polyaxial/BlockFueterBasis.lean`.

* `sepTaylorCoeff_sum_blockFueterPolynomial_mul` — for `c` symmetric in each word,
  `(∂^t_{x₂} ∂^s_{x₁} [∑_{s',t'} V_{s'}(x₁) V_{t'}(x₂) c_{s',t'}])(0) = k! l! c_{s,t}`.
* `eq_zero_of_sum_blockFueterPolynomial_mul_eq_zero` — **linear independence**: a symmetric family
  with `∑_{s,t} V_s(x₁) V_t(x₂) c_{s,t} = 0` vanishes.
* `sum_blockFueterPolynomial_mul_smul` — the combinations are bihomogeneous of degree `(k, l)`.
* `eq_sepTaylorCoeff_of_hasSum_blockFueterPolynomial` — **uniqueness in Theorem 3.3.2**: if
  `f = ∑_{(k,l)} (1/(k! l!)) ∑_{s,t} V_s(x₁) V_t(x₂) c_{k,l}(s, t)` on `B(0, R₁) × B(0, R₂)` with
  symmetric `c_{k,l}`, then `c_{k,l}(s, t) = (∂^t_{x₂} ∂^s_{x₁} f)(0)`: the terms are the unique
  bihomogeneous terms `P_{(k,l)} f` (`eq_of_hasSum_bihomogeneous_euclideanBall`), whose coefficients
  are those of `f` (`sepTaylorCoeff_sepTaylorTerm`).

## Deviations from the source

Two blocks, each of dimension at least `2` for the Taylor series, not `n` (the algebraic
statements for `N` blocks are `Polyaxial/Block/NBlockFueterExpansion.lean`); combinations are read as
words with coefficient families symmetric in each word, as in `Harmonic/Polyaxial/BlockFueterBasis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b k l : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The coefficients of a combination of products of Fueter polynomials**: for `c` symmetric
in each word,
`(∂^t_{x₂} ∂^s_{x₁} [∑_{s',t'} V_{s'}(x₁) V_{t'}(x₂) c_{s',t'}])(0) = k! l! c_{s,t}`. -/
theorem sepTaylorCoeff_sum_blockFueterPolynomial_mul
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {c : (Fin k → Fin a) → (Fin l → Fin b) → W}
    (hc₁ : ∀ s t (σ : Equiv.Perm (Fin k)), c (s ∘ σ) t = c s t)
    (hc₂ : ∀ s t (τ : Equiv.Perm (Fin l)), c s (t ∘ τ) = c s t)
    (s : Fin k → Fin a) (t : Fin l → Fin b) :
    sepTaylorCoeff s t (fun x => ∑ s', ∑ t', ρ₁ (blockFueterPolynomial s' x.1)
      (ρ₂ (blockFueterPolynomial t' x.2) (c s' t'))) =
      ((k.factorial * l.factorial : ℕ) : ℝ) • c s t := by
  have h1 : ∀ x₂ : EuclideanPoint (b + 1), blockTaylorCoeff s (fun x₁ => ∑ s', ∑ t',
      ρ₁ (blockFueterPolynomial s' x₁) (ρ₂ (blockFueterPolynomial t' x₂) (c s' t'))) =
      ∑ t', ρ₂ (blockFueterPolynomial t' x₂) ((k.factorial : ℝ) • c s t') := fun x₂ => by
    simp_rw [← map_sum]
    rw [blockTaylorCoeff_sum_blockFueterPolynomial ρ₁ (c := fun s' => ∑ t',
      ρ₂ (blockFueterPolynomial t' x₂) (c s' t')) (fun s' σ => by simp only [hc₁]) s]
    simp only [Finset.smul_sum, map_smul]
  rw [sepTaylorCoeff]
  simp only [h1]
  rw [blockTaylorCoeff_sum_blockFueterPolynomial ρ₂ (c := fun t' => (k.factorial : ℝ) • c s t')
    (fun t' τ => by simp only [hc₂]) t, smul_smul]
  push_cast
  ring_nf

/-- **Linear independence of the products of Fueter polynomials** [DSS92, II.3.3,
Theorem 3.3.1 (ii), "unique decomposition", p. 245], two blocks: if
`∑_{s,t} V_s(x₁) V_t(x₂) c_{s,t} = 0` for all `x`, `c` symmetric in each word, then `c = 0`. -/
theorem eq_zero_of_sum_blockFueterPolynomial_mul_eq_zero
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {c : (Fin k → Fin a) → (Fin l → Fin b) → W}
    (hc₁ : ∀ s t (σ : Equiv.Perm (Fin k)), c (s ∘ σ) t = c s t)
    (hc₂ : ∀ s t (τ : Equiv.Perm (Fin l)), c s (t ∘ τ) = c s t)
    (h0 : ∀ x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1), ∑ s', ∑ t',
      ρ₁ (blockFueterPolynomial s' x.1) (ρ₂ (blockFueterPolynomial t' x.2) (c s' t')) = 0) :
    c = 0 := by
  funext s t
  have h := sepTaylorCoeff_sum_blockFueterPolynomial_mul ρ₁ ρ₂ hc₁ hc₂ s t
  rw [show (fun x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) => ∑ s', ∑ t',
      ρ₁ (blockFueterPolynomial s' x.1) (ρ₂ (blockFueterPolynomial t' x.2) (c s' t'))) =
      fun _ => 0 from funext h0] at h
  simp only [sepTaylorCoeff, blockTaylorCoeff, iteratedFDeriv_fun_zero] at h
  have h' : ((k.factorial * l.factorial : ℕ) : ℝ) • c s t = 0 := by
    rw [← h]
    simp
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (by positivity)

/-- The terms of the expansion are bihomogeneous:
`V_s(t₁x₁) V_t(t₂x₂) = t₁ᵏ t₂ˡ V_s(x₁) V_t(x₂)`. -/
theorem sum_blockFueterPolynomial_mul_smul
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    (c : (Fin k → Fin a) → (Fin l → Fin b) → W) (t₁ t₂ : ℝ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) :
    ∑ s', ∑ t', ρ₁ (blockFueterPolynomial s' (t₁ • x.1))
      (ρ₂ (blockFueterPolynomial t' (t₂ • x.2)) (c s' t')) =
      (t₁ ^ k * t₂ ^ l) • ∑ s', ∑ t', ρ₁ (blockFueterPolynomial s' x.1)
        (ρ₂ (blockFueterPolynomial t' x.2) (c s' t')) := by
  simp only [blockFueterPolynomial_smul, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, mul_comm (t₂ ^ l)]

variable [FiniteDimensional ℝ W]

/-- **The Taylor series of Theorem 3.3.2 is unique, coefficients included** [DSS92, II.3.3,
Theorem 3.3.2, p. 246]: if `f`, separately monogenic and continuous on `B(0, R₁) × B(0, R₂)`, is
`f(x) = ∑_{(k,l)} (1/(k! l!)) ∑_{s,t} V_s(x₁) V_t(x₂) c_{k,l}(s, t)` on the product, with each
`c_{k,l}` symmetric in each word, then `c_{k,l}(s, t) = (∂^t_{x₂} ∂^s_{x₁} f)(0)`. -/
theorem eq_sepTaylorCoeff_of_hasSum_blockFueterPolynomial (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    (hc : ContinuousOn f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    {c : ∀ k l : ℕ, (Fin k → Fin a) → (Fin l → Fin b) → W}
    (hc₁ : ∀ k l s t (σ : Equiv.Perm (Fin k)), c k l (s ∘ σ) t = c k l s t)
    (hc₂ : ∀ k l s t (τ : Equiv.Perm (Fin l)), c k l s (t ∘ τ) = c k l s t)
    (hsum : ∀ x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂,
      HasSum (fun p : ℕ × ℕ => ((p.1.factorial * p.2.factorial : ℕ) : ℝ)⁻¹ •
        ∑ s : Fin p.1 → Fin a, ∑ t : Fin p.2 → Fin b,
          ρ₁ (blockFueterPolynomial s x.1) (ρ₂ (blockFueterPolynomial t x.2) (c p.1 p.2 s t)))
        (f x))
    (k l : ℕ) (s : Fin k → Fin a) (t : Fin l → Fin b) :
    c k l s t = sepTaylorCoeff s t f := by
  -- the candidate terms, with the factorials inside the coefficients
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ → EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W,
      Q = fun k l x => ∑ s : Fin k → Fin a, ∑ t : Fin l → Fin b,
        ρ₁ (blockFueterPolynomial s x.1) (ρ₂ (blockFueterPolynomial t x.2)
          (((k.factorial * l.factorial : ℕ) : ℝ)⁻¹ • c k l s t)) := ⟨_, rfl⟩
  have hQs : ∀ x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂,
      HasSum (fun p : ℕ × ℕ => Q p.1 p.2 x) (f x) := fun x hx => by
    refine (hsum x hx).congr_fun fun p => ?_
    rw [hQ]
    simp only [map_smul, Finset.smul_sum]
  have hQh : ∀ k l (t₁ t₂ : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      Q k l (t₁ • x.1, t₂ • x.2) = (t₁ ^ k * t₂ ^ l) • Q k l x := fun k l t₁ t₂ x => by
    rw [hQ]
    exact sum_blockFueterPolynomial_mul_smul ρ₁ ρ₂ _ t₁ t₂ x
  have heq := eq_of_hasSum_bihomogeneous_euclideanBall hR₁ hR₂ hQh
    (sepTaylorTerm_smul ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f) hQs
    (hasSum_sepTaylorTerm_euclideanBall ha hb ρ₁ ρ₂ hR₁ hR₂ hf hc).2.1 k l
  have h1 := sepTaylorCoeff_sum_blockFueterPolynomial_mul ρ₁ ρ₂
    (c := fun s t => ((k.factorial * l.factorial : ℕ) : ℝ)⁻¹ • c k l s t)
    (fun s t σ => by simp only [hc₁]) (fun s t τ => by simp only [hc₂]) s t
  rw [← sepTaylorCoeff_sepTaylorTerm ha hb ρ₁ ρ₂ hR₁ hR₂ hf hc, ← heq, hQ]
  rw [h1, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

end CliffordAnalysis
