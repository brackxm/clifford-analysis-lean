/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterExpansion
public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicTaylor

/-!
# The coefficients of the Taylor series of a separately monogenic function

**Theorem 3.3.2**, "Moreover", of [DSS92, II.3.3, p. 246]: the inner separately spherical
monogenic terms of the Taylor series of a function `f` separately monogenic in a product of balls
are `P_{(k)} f(x) = ∑_{(l)} V_{(l)}(x) a_{(l)}`, with `V_{(l)}(x) = ∏ⱼ V_j^{(l)_j}(x_j)` the
products of the blocks' Fueter polynomials (Theorem 3.3.1) and `a_{(l)}` the mixed derivatives at
the origin. This file proves it for two blocks `ℝ^{a+1} × ℝ^{b+1}`, with values in a
finite-dimensional real normed space `W` on which the blocks act through `ρ₁`, `ρ₂`, the
coefficients being the mixed derivatives of the term `P_{(k,l)} f` itself; that these are the mixed
derivatives of `f` is `Polyaxial/SeparatelyMonogenicTaylorDerivatives.lean`.

* `actDirac_sum_smul` — the block Dirac operator of a finite linear combination.
* `sepTaylorCoeff s t F = (∂^t_{x₂} ∂^s_{x₁} F)(0, 0)`, along words `s ∈ {1,…,a}^k`,
  `t ∈ {1,…,b}^l`: `blockTaylorCoeff` in `x₁` at `x₁ = 0`, then in `x₂` at `x₂ = 0`.
* `blockTaylorCoeff_fst_eq_sum`, `isDiagPoly_blockTaylorCoeff_fst`,
  `actDirac_blockTaylorCoeff_fst` — by polarization in `x₁`
  (`IsDiagPoly.iteratedFDeriv_eq_sum_powerset`), `x₂ ↦ (∂^s_{x₁} F)(0, x₂)` is a finite linear
  combination of the slices `x₂ ↦ F(v, x₂)`, hence homogeneous of degree `l` and monogenic in
  `x₂` when `F` is.
* `eq_sum_blockFueterPolynomial_mul` — **Theorem 3.3.1 (ii) for two blocks**: if `F` is
  homogeneous of degree `k` and monogenic in `x₁` and homogeneous of degree `l` and monogenic in
  `x₂`, then `F(x) = (1/(k! l!)) ∑_{s,t} V_s(x₁) V_t(x₂) a_{s,t}(F)`, from the one-block expansion
  `IsDiagPoly.eq_sum_blockFueterPolynomial` in `x₁` and then in `x₂` for each coefficient.
* `sepTaylorTerm_eq_sum_blockFueterPolynomial` — the same for the terms `P_{(k,l)} f`
  (`sepTaylorTerm`) of `Polyaxial/SeparatelyMonogenicTaylor.lean`.
* `hasSum_sum_blockFueterPolynomial_euclideanBall` — **Theorem 3.3.2 with the coefficients**: for
  `f` separately monogenic and continuous on `B(0, R₁) × B(0, R₂)`,
  `f(x) = ∑_{(k,l)} (1/(k! l!)) ∑_{s,t} V_s(x₁) V_t(x₂) a_{s,t}(P_{(k,l)} f)` on the product.

In the source's setting `W = Cl_{0,m}`, `m = (a + 1) + (b + 1)`, with `ρ₁`, `ρ₂` left multiplication
through the block embeddings (`blockLeftAction`, `blockRightAction` of
`Harmonic/Polyaxial/SeparatelyMonogenicCauchy.lean`), `ρ₁(V_s(x₁)) ρ₂(V_t(x₂)) a` is the product
`V_s(x₁) V_t(x₂) a` of the source.

## Deviations from the source

Two blocks, each of dimension at least `2`, as in `Polyaxial/SeparatelyMonogenicTaylor.lean`. The
sums run over words with weights `1/k!`, `1/l!` rather than over combinations, as in
`Harmonic/Polyaxial/BlockFueterExpansion.lean`. The coefficients are the mixed derivatives at the origin of
`P_{(k,l)} f` here; their identification with those of `f`, by termwise differentiation of the
double series, is `sepTaylorCoeff_sepTaylorTerm` in
`Polyaxial/SeparatelyMonogenicTaylorDerivatives.lean`. The uniqueness of the coefficients (Theorem
3.3.1 (ii), "unique decomposition") is not formalized; the uniqueness of the terms `P_{(k,l)} f` is
`eq_of_hasSum_bihomogeneous_euclideanBall`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The block Dirac operator of a finite linear combination of differentiable functions. -/
theorem actDirac_sum_smul (ρ : EuclideanCliffordAlgebra m →ₐ[ℝ] Module.End ℝ W) {ι : Type*}
    (u : Finset ι) (c : ι → ℝ) {G : ι → EuclideanPoint m → W}
    (hG : ∀ i ∈ u, Differentiable ℝ (G i)) (y : EuclideanPoint m) :
    actDirac ρ (fun z => ∑ i ∈ u, c i • G i z) y = ∑ i ∈ u, c i • actDirac ρ (G i) y := by
  have hd : ∀ i ∈ u, DifferentiableAt ℝ (fun z => c i • G i z) y := fun i hi =>
    ((hG i hi) y).const_smul (c i)
  rw [actDirac_eq_sum_fderiv ρ (DifferentiableAt.fun_sum hd), fderiv_fun_sum hd]
  symm
  rw [Finset.sum_congr rfl fun i hi => by rw [actDirac_eq_sum_fderiv ρ ((hG i hi) y)]]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  rw [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fderiv_fun_const_smul ((hG i hi) y), smul_apply, map_smul]

section TwoBlocks

variable {a b : ℕ} [FiniteDimensional ℝ W]

/-- **The coefficients of the two-block Taylor series** [DSS92, II.3.3, Theorem 3.3.1 (ii) and
Theorem 3.3.2, pp. 245–246]: along words `s ∈ {1,…,a}^k` and `t ∈ {1,…,b}^l`,
`a_{s,t}(F) = ∂_{x₂^{(t₁)}} ⋯ ∂_{x₂^{(t_l)}} [∂_{x₁^{(s₁)}} ⋯ ∂_{x₁^{(s_k)}} F](0, 0)`, the
derivatives in the first block taken at `x₁ = 0` for each `x₂`, then those in the second block at
`x₂ = 0`. -/
def sepTaylorCoeff {k l : ℕ} (s : Fin k → Fin a) (t : Fin l → Fin b)
    (F : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) : W :=
  blockTaylorCoeff t fun x₂ => blockTaylorCoeff s fun x₁ => F (x₁, x₂)

omit [FiniteDimensional ℝ W] in
/-- The coefficient function `x₂ ↦ ∂_{x₁^{(s₁)}} ⋯ ∂_{x₁^{(s_k)}} F(0, x₂)` is, by polarization in
`x₁`, the finite combination `∑_S (−1)^{k−|S|} F(∑_{i∈S} e_{sᵢ}, x₂)`; so it inherits from `F`
homogeneity of degree `l` and monogenicity in `x₂`. -/
theorem blockTaylorCoeff_fst_eq_sum {k : ℕ} (s : Fin k → Fin a)
    {F : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (h1 : ∀ x₂, IsDiagPoly k fun x₁ => F (x₁, x₂)) (x₂ : EuclideanPoint (b + 1)) :
    blockTaylorCoeff s (fun x₁ => F (x₁, x₂)) = ∑ S : Finset (Fin k),
      ((-1 : ℝ) ^ (k - S.card)) • F (∑ i ∈ S, standardBasisVector (s i).succ, x₂) :=
  (h1 x₂).iteratedFDeriv_eq_sum_powerset 0 _

omit [FiniteDimensional ℝ W] in
theorem isDiagPoly_blockTaylorCoeff_fst {k l : ℕ} (s : Fin k → Fin a)
    {F : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (h1 : ∀ x₂, IsDiagPoly k fun x₁ => F (x₁, x₂)) (h2 : ∀ x₁, IsDiagPoly l fun x₂ => F (x₁, x₂)) :
    IsDiagPoly l fun x₂ => blockTaylorCoeff s (fun x₁ => F (x₁, x₂)) := by
  simp_rw [blockTaylorCoeff_fst_eq_sum s h1]
  exact IsDiagPoly.sum _ fun S _ => (h2 _).smul _

omit [FiniteDimensional ℝ W] in
theorem actDirac_blockTaylorCoeff_fst {k l : ℕ} (s : Fin k → Fin a)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {F : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (h1 : ∀ x₂, IsDiagPoly k fun x₁ => F (x₁, x₂)) (h2 : ∀ x₁, IsDiagPoly l fun x₂ => F (x₁, x₂))
    (h2' : ∀ x₁ y, actDirac ρ₂ (fun x₂ => F (x₁, x₂)) y = 0) (y : EuclideanPoint (b + 1)) :
    actDirac ρ₂ (fun x₂ => blockTaylorCoeff s (fun x₁ => F (x₁, x₂))) y = 0 := by
  simp_rw [blockTaylorCoeff_fst_eq_sum s h1]
  rw [actDirac_sum_smul ρ₂ _ _ fun S _ =>
    ((h2 _).contDiff (n := ⊤)).differentiable (by simp)]
  simp [h2']

/-- **The bihomogeneous separately monogenic polynomials in the products of the Fueter bases**
[DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245], for two blocks: if `F` is, in `x₁`, homogeneous of
degree `k` and monogenic, and, in `x₂`, homogeneous of degree `l` and monogenic, then
`F(x₁, x₂) = (1/(k! l!)) ∑_{s ∈ {1,…,a}^k} ∑_{t ∈ {1,…,b}^l} V_s(x₁) V_t(x₂) a_{s,t}(F)`, with
`a_{s,t}(F) = (∂^{t}_{x₂} ∂^{s}_{x₁} F)(0, 0)` (`sepTaylorCoeff`). -/
theorem eq_sum_blockFueterPolynomial_mul
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {k l : ℕ}
    {F : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (h1 : ∀ x₂, IsDiagPoly k fun x₁ => F (x₁, x₂))
    (h1' : ∀ x₂ y, actDirac ρ₁ (fun x₁ => F (x₁, x₂)) y = 0)
    (h2 : ∀ x₁, IsDiagPoly l fun x₂ => F (x₁, x₂))
    (h2' : ∀ x₁ y, actDirac ρ₂ (fun x₂ => F (x₁, x₂)) y = 0)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) :
    F x = ((k.factorial * l.factorial : ℕ) : ℝ)⁻¹ • ∑ s : Fin k → Fin a, ∑ t : Fin l → Fin b,
      ρ₁ (blockFueterPolynomial s x.1)
        (ρ₂ (blockFueterPolynomial t x.2) (sepTaylorCoeff s t F)) := by
  obtain ⟨x₁, x₂⟩ := x
  rw [(h1 x₂).eq_sum_blockFueterPolynomial ρ₁ (h1' x₂) x₁]
  rw [Finset.sum_congr rfl fun s _ => by
    rw [(isDiagPoly_blockTaylorCoeff_fst s h1 h2).eq_sum_blockFueterPolynomial ρ₂
      (actDirac_blockTaylorCoeff_fst s ρ₂ h1 h2 h2') x₂]]
  simp only [map_smul, map_sum, Finset.smul_sum, smul_smul, sepTaylorCoeff]
  push_cast
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [mul_inv]

/-- **The coefficients of `P_{(k,l)} f` in the products of the Fueter bases** [DSS92, II.3.3,
Theorem 3.3.2, "Moreover", p. 246]: the term `P_{(k,l)} f` of the Taylor series of `f` on the
product of the balls of radii `R₁`, `R₂` (`sepTaylorTerm`) is
`P_{(k,l)} f(x) = (1/(k! l!)) ∑_{s,t} V_s(x₁) V_t(x₂) a_{s,t}`, `a_{s,t}` the mixed derivatives
`(∂^t_{x₂} ∂^s_{x₁} P_{(k,l)} f)(0, 0)`. -/
theorem sepTaylorTerm_eq_sum_blockFueterPolynomial (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω)
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) (k l : ℕ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) :
    sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l x =
      ((k.factorial * l.factorial : ℕ) : ℝ)⁻¹ • ∑ s : Fin k → Fin a, ∑ t : Fin l → Fin b,
        ρ₁ (blockFueterPolynomial s x.1) (ρ₂ (blockFueterPolynomial t x.2)
          (sepTaylorCoeff s t (sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l))) := by
  have hc' : ContinuousOn (f ∘ Prod.swap) (euclideanClosedBall 0 R₂ ×ˢ euclideanClosedBall 0 R₁) :=
    hc.comp continuous_swap.continuousOn fun y hy => ⟨hy.2, hy.1⟩
  have hsm := isSeparatelyMonogenicPairOn_sepTaylorTerm ha hb ρ₁ ρ₂ hR₁ hR₂ hΩ hsub hf hc k l
  refine eq_sum_blockFueterPolynomial_mul ρ₁ ρ₂ (fun x₂ => ?_) (fun x₂ y => ?_) (fun x₁ => ?_)
    (fun x₁ y => ?_) x
  · obtain ⟨N, hN, -⟩ := exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₁ ρ₂ hR₁ hR₂ hc k l x₂
    exact ⟨N, hN⟩
  · exact hsm.2.2.1 (y, x₂) (mem_univ _)
  · obtain ⟨N, hN, -⟩ := exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₂ ρ₁ hR₂ hR₁ hc' l k x₁
    exact ⟨N, fun x₂ => by
      show sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂) = _
      rw [sepTaylorTerm_eq_swap ha hb ρ₁ ρ₂ hR₁ hR₂ hΩ hsub hf hc]
      exact hN x₂⟩
  · exact hsm.2.2.2 (x₁, y) (mem_univ _)

/-- **The Taylor series of a separately monogenic function in the products of the Fueter bases**
[DSS92, II.3.3, Theorem 3.3.2, p. 246], for `ℝ^{a+1} × ℝ^{b+1}`, `a + 1, b + 1 ≥ 2`, and `f`
separately monogenic and continuous on `B(0, R₁) × B(0, R₂)`: on the product,
`f(x) = ∑_{(k,l)} (1/(k! l!)) ∑_{s ∈ {1,…,a}^k} ∑_{t ∈ {1,…,b}^l} V_s(x₁) V_t(x₂) a_{s,t}`, with
`a_{s,t} = (∂^t_{x₂} ∂^s_{x₁} P_{(k,l)} f)(0, 0)` and `P_{(k,l)} f` the unique bihomogeneous
terms of `hasSum_sepTaylorTerm_euclideanBall`. -/
theorem hasSum_sum_blockFueterPolynomial_euclideanBall (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    (hc : ContinuousOn f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    {x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)}
    (hx : x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂) :
    HasSum (fun p : ℕ × ℕ => ((p.1.factorial * p.2.factorial : ℕ) : ℝ)⁻¹ •
      ∑ s : Fin p.1 → Fin a, ∑ t : Fin p.2 → Fin b,
        ρ₁ (blockFueterPolynomial s x.1) (ρ₂ (blockFueterPolynomial t x.2)
          (sepTaylorCoeff s t (sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f p.1 p.2)))) (f x) := by
  have hΩ : IsOpen (euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂) :=
    (isOpen_euclideanBall 0 R₁).prod (isOpen_euclideanBall 0 R₂)
  have hs := euclideanClosedBall_prod_subset (a := a) (b := b) (half_lt_self hR₁)
    (half_lt_self hR₂)
  have h := (hasSum_sepTaylorTerm_euclideanBall ha hb ρ₁ ρ₂ hR₁ hR₂ hf hc).2.1 x hx
  refine h.congr_fun fun p => ?_
  exact (sepTaylorTerm_eq_sum_blockFueterPolynomial ha hb ρ₁ ρ₂ (half_pos hR₁) (half_pos hR₂) hΩ hs
    hf (hc.mono hs) p.1 p.2 x).symm

end TwoBlocks

end CliffordAnalysis
