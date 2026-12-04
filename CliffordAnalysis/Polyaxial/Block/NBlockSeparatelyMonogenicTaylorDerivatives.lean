/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.NBlockSeparatelyMonogenicTaylorCoefficients

/-!
# The coefficients of the separately monogenic Taylor series of `N` blocks are derivatives of `f`

**Theorem 3.3.2**, "Moreover", of [DSS92, II.3.3, p. 246] for
`ℝ^m = ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}`: the coefficients of the terms
`P_{(k)} f(x) = (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} V_{(s)}(x) a_{(s)}` of the Taylor series of a separately
monogenic `f` in the products of the Fueter bases are the mixed derivatives
`a_{(s)} = (∏ⱼ ∂^{(s)_j}_{x_j}) f(0)` of `f` at the origin. Two blocks are
`Polyaxial/SeparatelyMonogenicTaylorDerivatives.lean`, whose termwise differentiation
(`hasSum_iteratedFDeriv_of_hasSum_isDiagPoly`) this file iterates over the blocks.

* `hasSum_polyBlockTaylorCoeff_of_hasSum` — **termwise differentiation, `N` blocks**: if
  `F = ∑_{((k), i)} T_{(k),i}` on `∏ⱼ {‖xⱼ‖ ≤ ε}` with `T_{(k),i}` inner separately spherical
  monogenic of degree `(k)` and `|T_{(k),i}| ≤ C (∏ⱼ rⱼ^{kⱼ}) bᵢ` there, `rⱼ < 1`, `∑ bᵢ < ∞`, then
  the mixed derivatives `a_{(s)}(F)` exist in the sense of `polyBlockTaylorCoeff` and
  `a_{(s)}(F) = ∑ᵢ a_{(s)}(T_{(k),i})`; by induction on `N`, termwise in `x₀` for each `x'`, then
  the induction hypothesis for the coefficient functions `x' ↦ ∂^{s₀}_{x₀} T(0, x')`, bounded by
  the polarization bound (`IsDiagPoly.norm_iteratedFDeriv_le`).
* `polyBlockTaylorCoeff_polySepTaylorTerm` — `a_{(s)}(P_{(k)} f) = a_{(s)}(f)`.
* `polySepTaylorTerm_eq_sum_polyBlockFueterProduct_polyBlockTaylorCoeff` — **"Moreover"**:
  `P_{(k)} f(x) = (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) a_{(s)}(f)`.
* `hasSum_sum_polyBlockFueterProduct_polyBlockTaylorCoeff` — **Theorem 3.3.2 with its
  coefficients**: `f(x) = ∑_{(k)} (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} V_{(s)}(x) a_{(s)}(f)` on the open product;
  `eq_polyBlockTaylorCoeff_of_hasSum_fun` — the coefficients of any such expansion of `f`,
  symmetric in each word, are the `a_{(s)}(f)`.

## Deviations from the source

Blocks of dimension at least `2`, `f` continuous on the closed product and `C¹` in each block, as in
`Polyaxial/Block/NBlockSeparatelyMonogenicTaylor.lean`. The source's `∏ⱼ ∂^{(s)_j}/∂x_j^{(s)_j} f(0)` is
read iterated (`polyBlockTaylorCoeff`): the derivatives in `x₀` at `x₀ = 0` for each `x'`, then in
`x₁`, and so on; `f` being only `C¹` in each block, their existence is part of the conclusion, not a
hypothesis, as for two blocks.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Termwise differentiation of a normally convergent series of inner separately spherical
monogenics**, `N` blocks: if `F = ∑_{((k),i)} T_{(k),i}` on `∏ⱼ {‖xⱼ‖ ≤ ε}` (sup norms), each
`T_{(k),i}` homogeneous of degree `kⱼ` and monogenic in each block, with
`|T_{(k),i}(x)| ≤ C (∏ⱼ rⱼ^{kⱼ}) bᵢ` there, `rⱼ ∈ [0, 1)`, `∑ bᵢ < ∞`, then
`a_{(s)}(F) = ∑ᵢ a_{(s)}(T_{(k),i})` for every word `(s)` of degree `(k)`. -/
theorem hasSum_polyBlockTaylorCoeff_of_hasSum {ι : Type*} : ∀ {N : ℕ} {a : Fin N → ℕ}
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    {F : (∀ j, EuclideanPoint (a j + 1)) → W}
    {T : (Fin N → ℕ) → ι → (∀ j, EuclideanPoint (a j + 1)) → W} {ε C : ℝ} {r : Fin N → ℝ}
    {b : ι → ℝ}, (∀ k i, IsSepDiagPoly ρ k (T k i)) → 0 < ε → 0 ≤ C → (∀ j, 0 ≤ r j) →
    (∀ j, r j < 1) → (∀ i, 0 ≤ b i) → Summable b →
    (∀ k i (x : ∀ j, EuclideanPoint (a j + 1)), (∀ j, ‖x j‖ ≤ ε) →
      ‖T k i x‖ ≤ C * (∏ j, r j ^ k j) * b i) →
    (∀ x : ∀ j, EuclideanPoint (a j + 1), (∀ j, ‖x j‖ ≤ ε) →
      HasSum (fun p : (Fin N → ℕ) × ι => T p.1 p.2 x) (F x)) →
    ∀ (k : Fin N → ℕ) (s : ∀ j, Fin (k j) → Fin (a j)),
      HasSum (fun i => polyBlockTaylorCoeff s (T k i)) (polyBlockTaylorCoeff s F)
  | 0, a, ρ, F, T, ε, C, r, b, _, _, _, _, _, _, _, _, hsum, k, s => by
    obtain ⟨x, -⟩ : ∃ x : ∀ j : Fin 0, EuclideanPoint (a j + 1), True :=
      ⟨fun j => Fin.elim0 j, trivial⟩
    have h := (Equiv.uniqueProd ι (Fin 0 → ℕ)).symm.hasSum_iff.2
      (hsum x fun j => Fin.elim0 j)
    have h2 : HasSum (fun i => T k i x) (F x) := by
      convert h using 1
      funext i
      exact congrArg (fun k => T k i x) (Subsingleton.elim _ _)
    simp only [polyBlockTaylorCoeff]
    have hx : (fun j => Fin.elim0 j : ∀ j : Fin 0, EuclideanPoint (a j + 1)) = x :=
      Subsingleton.elim _ _
    rw [hx]
    exact h2
  | N + 1, a, ρ, F, T, ε, C, r, b, hT, hε, hC, hr0, hr1, hb0, hb, hbd, hsum, k, s => by
    obtain ⟨k₀, k', rfl⟩ : ∃ k₀ k', k = (Fin.cons k₀ k' : Fin (N + 1) → ℕ) :=
      ⟨k 0, Fin.tail k, (Fin.cons_self_tail k).symm⟩
    have hP : ∀ k' : Fin N → ℕ, 0 ≤ ∏ j, r j.succ ^ k' j := fun k' =>
      Finset.prod_nonneg fun j _ => pow_nonneg (hr0 _) _
    have hcons : ∀ (x₀ : EuclideanPoint (a 0 + 1))
        (x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1)),
        ‖x₀‖ ≤ ε → (∀ j, ‖x' j‖ ≤ ε) →
        ∀ j, ‖(Fin.cons x₀ x' : ∀ j, EuclideanPoint (a j + 1)) j‖ ≤ ε := fun x₀ x' h₀ h' j =>
      Fin.cases h₀ (fun i => h' i) j
    -- termwise in `x₀` at every small `x'`
    have step1 : ∀ x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1), (∀ j, ‖x' j‖ ≤ ε) →
        HasSum (fun p : (Fin N → ℕ) × ι => blockTaylorCoeff (s 0) fun x₀ =>
          T (Fin.cons k₀ p.1) p.2 (Fin.cons x₀ x'))
          (blockTaylorCoeff (s 0) fun x₀ => F (Fin.cons x₀ x')) := by
      intro x' hx'
      have hQ : ∀ j (p : (Fin N → ℕ) × ι),
          IsDiagPoly j fun x₀ => T (Fin.cons j p.1) p.2 (Fin.cons x₀ x') := fun j p => by
        have := (hT (Fin.cons j p.1) p.2 0 (Fin.cons 0 x')).1
        simpa only [Fin.update_cons_zero, Fin.cons_zero] using this
      obtain ⟨e, he⟩ : ∃ e : ℕ × ((Fin N → ℕ) × ι) ≃ (Fin (N + 1) → ℕ) × ι,
          e = (Equiv.prodAssoc ℕ (Fin N → ℕ) ι).symm.trans
            (Equiv.prodCongr (Fin.consEquiv fun _ : Fin (N + 1) => ℕ) (Equiv.refl ι)) :=
        ⟨_, rfl⟩
      have h := hasSum_iteratedFDeriv_of_hasSum_isDiagPoly (g := fun x₀ => F (Fin.cons x₀ x'))
        (Q := fun j (p : (Fin N → ℕ) × ι) x₀ => T (Fin.cons j p.1) p.2 (Fin.cons x₀ x'))
        hQ hε (hr0 0) hC (b := fun p => (∏ j, r j.succ ^ p.1 j) * b p.2)
        (fun p => mul_nonneg (hP p.1) (hb0 p.2))
        ((summable_prod_pow (fun j => hr0 _) fun j => hr1 _).mul_of_nonneg hb hP hb0)
        (fun j p x₀ hx₀ => by
          refine (hbd _ _ _ (hcons x₀ x' hx₀ hx')).trans_eq ?_
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring)
        (fun x₀ hx₀ => by
          have := e.hasSum_iff.2 (hsum _ (hcons x₀ x' hx₀.le hx'))
          rw [he] at this
          exact this) k₀
      exact h.mapL (ContinuousMultilinearMap.apply ℝ _ W _)
    -- then the remaining blocks
    have hT' : ∀ k'' i, IsSepDiagPoly (fun j => ρ j.succ) k''
        (fun x' => blockTaylorCoeff (s 0) fun x₀ => T (Fin.cons k₀ k'') i (Fin.cons x₀ x')) :=
      fun k'' i => (hT (Fin.cons k₀ k'') i).blockTaylorCoeff_cons (s 0)
    have hbd' : ∀ k'' i (x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1)), (∀ j, ‖x' j‖ ≤ ε) →
        ‖blockTaylorCoeff (s 0) fun x₀ => T (Fin.cons k₀ k'') i (Fin.cons x₀ x')‖ ≤
          (2 ^ k₀ * (((k₀ : ℝ) + 1) / ε) ^ k₀ * (C * r 0 ^ k₀)) *
            (∏ j, r j.succ ^ k'' j) * b i := by
      intro k'' i x' hx'
      have hd : IsDiagPoly k₀ fun x₀ => T (Fin.cons k₀ k'') i (Fin.cons x₀ x') := by
        have := (hT (Fin.cons k₀ k'') i 0 (Fin.cons 0 x')).1
        simpa only [Fin.update_cons_zero, Fin.cons_zero] using this
      have hD := hd.norm_iteratedFDeriv_le hε
        (M := C * r 0 ^ k₀ * ((∏ j, r j.succ ^ k'' j) * b i))
        (mul_nonneg (mul_nonneg hC (pow_nonneg (hr0 0) _)) (mul_nonneg (hP k'') (hb0 i)))
        (fun x₀ hx₀ => by
          refine (hbd _ _ _ (hcons x₀ x' hx₀ hx')).trans_eq ?_
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring)
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [norm_standardBasisVector, Finset.prod_const_one, mul_one]
      exact hD.trans_eq (by ring)
    exact hasSum_polyBlockTaylorCoeff_of_hasSum (ρ := fun j => ρ j.succ)
      (F := fun x' => blockTaylorCoeff (s 0) fun x₀ => F (Fin.cons x₀ x'))
      (T := fun k'' i x' =>
        blockTaylorCoeff (s 0) fun x₀ => T (Fin.cons k₀ k'') i (Fin.cons x₀ x'))
      hT' hε (mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (div_nonneg (by positivity) hε.le) _)) (mul_nonneg hC (pow_nonneg (hr0 0) _)))
      (fun j => hr0 _) (fun j => hr1 _) hb0 hb hbd' step1 k'
      (fun j => s j.succ)

omit [FiniteDimensional ℝ W] in
/-- For `Rⱼ > 0` there is `ε > 0` with `|y| ≤ Rⱼ/2` whenever `‖y‖ ≤ ε` in block `j`. -/
theorem exists_pos_norm_le_euclideanNorm_le {N : ℕ} {a : Fin N → ℕ} {R : Fin N → ℝ}
    (hR : ∀ j, 0 < R j) :
    ∃ ε > 0, ∀ j (y : EuclideanPoint (a j + 1)), ‖y‖ ≤ ε → euclideanNorm y ≤ R j / 2 := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j, (((a j + 1 : ℕ) : ℝ) + 1) / (R j / 2) := ⟨_, rfl⟩
  have hS0 : ∀ j, (((a j + 1 : ℕ) : ℝ) + 1) / (R j / 2) ≤ S := fun j => by
    rw [hS]
    exact Finset.single_le_sum (f := fun j => (((a j + 1 : ℕ) : ℝ) + 1) / (R j / 2))
      (fun j _ => div_nonneg (by positivity) (half_pos (hR j)).le) (Finset.mem_univ j)
  have hSnn : 0 ≤ S := by
    rw [hS]; exact Finset.sum_nonneg fun j _ => div_nonneg (by positivity) (half_pos (hR j)).le
  refine ⟨1 / (1 + S), by positivity, fun j y hy => (euclideanNorm_le_mul_norm y).trans ?_⟩
  have h1 := hS0 j
  have hRj := half_pos (hR j)
  rw [div_le_iff₀ hRj] at h1
  calc (((a j + 1 : ℕ) : ℝ) + 1) * ‖y‖ ≤ (((a j + 1 : ℕ) : ℝ) + 1) * (1 / (1 + S)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ R j / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith

/-- **The coefficients of the terms are the mixed derivatives of `f`** [DSS92, II.3.3,
Theorem 3.3.2, "Moreover", p. 246], `N` blocks of dimension at least `2`: for `f` separately
monogenic near `∏ⱼ B̄(0, Rⱼ)` and continuous there, the mixed derivatives `a_{(s)}(f)` at the
origin exist in the sense of `polyBlockTaylorCoeff` and equal those of `P_{(k)} f`. -/
theorem polyBlockTaylorCoeff_polySepTaylorTerm {N : ℕ} {a : Fin N → ℕ}
    (ha : ∀ j, 2 ≤ a j + 1) (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : Fin N → ℝ} (hR : ∀ i, 0 < R i) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i)))
    (k : Fin N → ℕ) (s : ∀ j, Fin (k j) → Fin (a j)) :
    polyBlockTaylorCoeff s (polySepTaylorTerm ρ R f k) = polyBlockTaylorCoeff s f := by
  obtain ⟨ε, hε, hE⟩ := exists_pos_norm_le_euclideanNorm_le (a := a) hR
  obtain ⟨K, r, hK, hr0, hr1, hb⟩ := exists_norm_polySepTaylorTerm_le ha ρ
    (s := fun j => R j / 2) (fun j => (half_pos (hR j)).le) fun j => half_lt_self (hR j)
  have hFc : Continuous fun u => f (sphereProdPoint 0 R u) :=
    hc.comp_continuous (continuous_sphereProdPoint 0 R)
      (sphereProdPoint_mem 0 fun i => (hR i).le)
  obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
  have h := hasSum_polyBlockTaylorCoeff_of_hasSum (ι := Unit) (ρ := ρ) (F := f)
    (T := fun k _ => polySepTaylorTerm ρ R f k) (C := K * max S 0) (b := fun _ => 1)
    (fun k _ => isSepDiagPoly_polySepTaylorTerm ha ρ hR hΩ hsub hf hc k) hε
    (mul_nonneg hK (le_max_right _ _)) hr0 hr1 (fun _ => zero_le_one)
    (hasSum_fintype _).summable
    (fun k _ x hx => by
      refine (hb k x f _ (le_max_right _ _) (fun j => hE j _ (hx j))
        fun u => (hS u trivial).trans (le_max_left _ _)).trans_eq ?_
      ring)
    (fun x hx => by
      have hmem : ∀ i, x i ∈ euclideanBall 0 (R i) := fun i => by
        show euclideanNorm (x i - 0) < R i
        rw [sub_zero]
        exact (hE i _ (hx i)).trans_lt (half_lt_self (hR i))
      exact (Equiv.prodPUnit (Fin N → ℕ)).hasSum_iff.2
        (hasSum_polySepTaylorTerm ha ρ hmem hΩ hsub hf hc)) k s
  rw [h.unique (hasSum_fintype _), Fintype.sum_unique]

/-- **Theorem 3.3.2, "Moreover"** [DSS92, II.3.3, p. 246], `N` blocks of dimension at least `2`:
`P_{(k)} f(x) = (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) a_{(s)}(f)`,
`a_{(s)}(f) = (∏ⱼ ∂^{(s)_j}_{x_j}) f(0)`. -/
theorem polySepTaylorTerm_eq_sum_polyBlockFueterProduct_polyBlockTaylorCoeff {N : ℕ}
    {a : Fin N → ℕ} (ha : ∀ j, 2 ≤ a j + 1)
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : Fin N → ℝ} (hR : ∀ i, 0 < R i) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i)))
    (k : Fin N → ℕ) (x : ∀ j, EuclideanPoint (a j + 1)) :
    polySepTaylorTerm ρ R f k x = (∏ j, ((k j).factorial : ℝ))⁻¹ •
      ∑ s : ∀ j, Fin (k j) → Fin (a j),
        polyBlockFueterProduct ρ s x (polyBlockTaylorCoeff s f) := by
  rw [polySepTaylorTerm_eq_sum_polyBlockFueterProduct ha ρ hR hΩ hsub hf hc]
  simp only [polyBlockTaylorCoeff_polySepTaylorTerm ha ρ hR hΩ hsub hf hc]

/-- **Theorem 3.3.2 with its coefficients** [DSS92, II.3.3, p. 246], `N` blocks of dimension at
least `2`: for `f` separately monogenic near `∏ⱼ B̄(0, Rⱼ)` and continuous there,
`f(x) = ∑_{(k)} (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1}))
(∏ⱼ ∂^{(s)_j}_{x_j}) f(0)` on the open product. -/
theorem hasSum_sum_polyBlockFueterProduct_polyBlockTaylorCoeff {N : ℕ} {a : Fin N → ℕ}
    (ha : ∀ j, 2 ≤ a j + 1) (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : Fin N → ℝ} {x : ∀ j, EuclideanPoint (a j + 1)} (hx : ∀ i, x i ∈ euclideanBall 0 (R i))
    {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))}
    (hΩ : IsOpen Ω) (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i))) :
    HasSum (fun k => (∏ j, ((k j).factorial : ℝ))⁻¹ • ∑ s : ∀ j, Fin (k j) → Fin (a j),
      polyBlockFueterProduct (k := k) ρ s x (polyBlockTaylorCoeff (k := k) s f)) (f x) := by
  have hR : ∀ i, 0 < R i := fun i =>
    (euclideanNorm_nonneg _).trans_lt (by simpa [euclideanBall] using hx i)
  have e : (fun k => (∏ j, ((k j).factorial : ℝ))⁻¹ • ∑ s : ∀ j, Fin (k j) → Fin (a j),
      polyBlockFueterProduct (k := k) ρ s x (polyBlockTaylorCoeff (k := k) s f)) =
      fun k => polySepTaylorTerm ρ R f k x := funext fun k =>
    (polySepTaylorTerm_eq_sum_polyBlockFueterProduct_polyBlockTaylorCoeff ha ρ hR hΩ hsub hf hc
      k x).symm
  rw [e]
  exact hasSum_polySepTaylorTerm ha ρ hx hΩ hsub hf hc

/-- **The coefficients are unique** [DSS92, II.3.3, Theorem 3.3.2, p. 246], `N` blocks of
dimension at least `2`: if `f(x) = ∑_{(k)} (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} V_{(s)}(x) c^{(k)}_{(s)}` on the open
product, each `c^{(k)}` symmetric in each word, then `c^{(k)}_{(s)} = (∏ⱼ ∂^{(s)_j}_{x_j}) f(0)`. -/
theorem eq_polyBlockTaylorCoeff_of_hasSum_fun {N : ℕ} {a : Fin N → ℕ}
    (ha : ∀ j, 2 ≤ a j + 1) (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : Fin N → ℝ} (hR : ∀ i, 0 < R i) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i)))
    {c : ∀ k : Fin N → ℕ, (∀ j, Fin (k j) → Fin (a j)) → W}
    (hcs : ∀ k s j (σ : Equiv.Perm (Fin (k j))), c k (Function.update s j (s j ∘ σ)) = c k s)
    (hsum : ∀ x : ∀ j, EuclideanPoint (a j + 1), (∀ i, x i ∈ euclideanBall 0 (R i)) →
      HasSum (fun k => (∏ j, ((k j).factorial : ℝ))⁻¹ •
        ∑ s : ∀ j, Fin (k j) → Fin (a j), polyBlockFueterProduct (k := k) ρ s x (c k s)) (f x))
    (k : Fin N → ℕ) (s : ∀ j, Fin (k j) → Fin (a j)) :
    c k s = polyBlockTaylorCoeff s f := by
  rw [eq_polyBlockTaylorCoeff_of_hasSum ha ρ hR hΩ hsub hf hc hcs hsum k s,
    polyBlockTaylorCoeff_polySepTaylorTerm ha ρ hR hΩ hsub hf hc]

end CliffordAnalysis
