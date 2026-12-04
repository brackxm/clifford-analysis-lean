/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.NBlockSeparatelyMonogenicTaylor
public import CliffordAnalysis.Polyaxial.Block.NBlockFueterExpansion
public import CliffordAnalysis.Polyaxial.MonogenicFueterTaylor

/-!
# The terms of the separately monogenic Taylor series of `N` blocks in the Fueter bases

**Theorem 3.3.2** of [DSS92, II.3.3, p. 246], the terms and their coefficients, for
`ℝ^m = ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}`: the terms `P_{(k)} f` of the Taylor series of a separately
monogenic `f` on `∏ⱼ B(0, Rⱼ)` (`Polyaxial/Block/NBlockSeparatelyMonogenicTaylor.lean`) are inner
separately spherical monogenic polynomials of degree `(k)`, so `P_{(k)} f(x) = (∏ⱼ kⱼ!)⁻¹ ∑_{(s)}
ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) a_{(s)}`, and the sequence `(P_{(k)} f)` and the
coefficients `a_{(s)}` are unique.

* `eq_zero_of_hasSum_prod_pow_smul`, `eq_zero_of_hasSum_multihomogeneous` — **uniqueness of
  multihomogeneous expansions**: if `Q_{(k)}(t x) = (∏ⱼ tⱼ^{kⱼ}) Q_{(k)}(x)` and
  `∑_{(k)} Q_{(k)}(t x) = 0` for all small `tⱼ > 0`, then every `Q_{(k)}` vanishes; by induction on
  `N`, the coefficients of a power series in `t₀` vanishing (`eq_of_hasSum_pow_smul`).
* `polySepTaylorTermAt j ρ R f k x` — the terms with block `j` outermost:
  `∫_{|y_j|=R_j} κ_{k_j}(x_j, y_j) dσ_j P_{(k')} f(…, y_j, …)(x')`, the remaining blocks in their
  order; `hasSum_polySepTaylorTermAt`: they also sum to `f`, as in `hasSum_polySepTaylorTerm`.
* `polySepTaylorTerm_eq_polySepTaylorTermAt` — the two families coincide (both are
  multihomogeneous expansions of `f`), so in block `j`, `P_{(k)} f` is the flux of the kernel
  `κ_{k_j}(x_j, ·)`, homogeneous of degree `k_j` and monogenic in `x_j`:
  `isSepDiagPoly_polySepTaylorTerm` — **`P_{(k)} f` is an inner separately spherical monogenic
  polynomial of degree `(k)`**, no relation between the actions `ρⱼ` being needed.
* `polySepTaylorTerm_eq_sum_polyBlockFueterProduct` — **the coefficients**:
  `P_{(k)} f(x) = (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) a_{(s)}`,
  `a_{(s)} = (∏ⱼ ∂^{s_j}_{x_j}) P_{(k)} f(0)` (`polyBlockTaylorCoeff`), by
  `IsSepDiagPoly.eq_sum_polyBlockFueterProduct`; with the theorem,
  `hasSum_sum_polyBlockFueterProduct` — `f = ∑_{(k)} (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} V_{(s)}(x) a_{(s)}` on the
  open product.
* `eq_polySepTaylorTerm_of_hasSum`, `eq_polyBlockTaylorCoeff_of_hasSum` — **uniqueness**: a
  multihomogeneous expansion `f = ∑_{(k)} Q_{(k)}` on the open product has `Q_{(k)} = P_{(k)} f`;
  in particular, if `f(x) = ∑_{(k)} (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} V_{(s)}(x) c^{(k)}_{(s)}` with `c^{(k)}`
  symmetric in each word, then `c^{(k)}_{(s)} = a_{(s)}(P_{(k)} f)`
  (`eq_polyBlockTaylorCoeff_of_eq_sum`).

## Deviations from the source

Blocks of dimension at least `2`, `f` continuous on the closed product and `C¹` in each block, as in
`Polyaxial/Block/NBlockSeparatelyMonogenicTaylor.lean`. The coefficients `a_{(s)}` are the mixed
derivatives at the origin of the term `P_{(k)} f`, read iterated block by block
(`polyBlockTaylorCoeff`); the source writes them as the mixed derivatives `(∏ⱼ ∂^{(s)_j}_{x_j})
f(0)` of `f` itself, which needs the termwise differentiation of the series,
`Polyaxial/Block/NBlockSeparatelyMonogenicTaylorDerivatives.lean`. Combinations are read as words with
weights `1/kⱼ!` and coefficient families symmetric in each word, as in
`Polyaxial/Block/NBlockFueterExpansion.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

section Uniqueness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A bounded family `c` on `ℕ^N` with `∑_{(k)} (∏ⱼ sⱼ^{kⱼ}) c_{(k)} = 0` for all `sⱼ ∈ (0, 1)`
vanishes: the coefficients of a power series in `s₀` vanish, then induction on `N`. -/
theorem eq_zero_of_hasSum_prod_pow_smul : ∀ {N : ℕ} {c : (Fin N → ℕ) → V} {B : ℝ},
    (∀ k, ‖c k‖ ≤ B) → (∀ s : Fin N → ℝ, (∀ j, 0 < s j) → (∀ j, s j < 1) →
      HasSum (fun k => (∏ j, s j ^ k j) • c k) 0) → c = 0
  | 0, c, B, _, h => by
    funext k
    have : Unique (Fin 0 → ℕ) := Pi.uniqueOfIsEmpty _
    have h0 := h (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    have h1 := h0.unique (hasSum_fintype _)
    rw [Fintype.sum_unique, Fintype.prod_empty, one_smul] at h1
    rw [Subsingleton.elim k default, Pi.zero_apply, h1]
    exact congrArg c (Subsingleton.elim _ _)
  | N + 1, c, B, hB, h => by
    have hd : ∀ s' : Fin N → ℝ, (∀ j, 0 < s' j) → (∀ j, s' j < 1) → ∀ k₀,
        HasSum (fun k' => (∏ j, s' j ^ k' j) • c (Fin.cons k₀ k')) 0 := fun s' hs'0 hs'1 => by
      have hP : ∀ k' : Fin N → ℕ, 0 ≤ ∏ j, s' j ^ k' j := fun k' =>
        Finset.prod_nonneg fun j _ => pow_nonneg (hs'0 j).le _
      have hS := summable_prod_pow (fun j => (hs'0 j).le) hs'1
      have hle : ∀ k₀ k', ‖(∏ j, s' j ^ k' j) • c (Fin.cons k₀ k')‖ ≤ B * ∏ j, s' j ^ k' j :=
        fun k₀ k' => by
          rw [norm_smul, Real.norm_of_nonneg (hP k'), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB _) (hP k')
      have hnorm : ∀ k₀, Summable fun k' : Fin N → ℕ => ‖(∏ j, s' j ^ k' j) • c (Fin.cons k₀ k')‖ :=
        fun k₀ => .of_nonneg_of_le (fun _ => norm_nonneg _) (hle k₀) (hS.mul_left B)
      have hsum : ∀ k₀, Summable fun k' : Fin N → ℕ => (∏ j, s' j ^ k' j) • c (Fin.cons k₀ k') :=
        fun k₀ => (hnorm k₀).of_norm
      have hfib : ∀ s₀ : ℝ, 0 < s₀ → s₀ < 1 →
          HasSum (fun k₀ => s₀ ^ k₀ • ∑' k', (∏ j, s' j ^ k' j) • c (Fin.cons k₀ k')) 0 := by
        intro s₀ hs₀ hs₀1
        have hfull := h (Fin.cons s₀ s') (fun j => Fin.cases hs₀ (fun i => hs'0 i) j)
          (fun j => Fin.cases hs₀1 (fun i => hs'1 i) j)
        rw [← (Fin.consEquiv fun _ : Fin (N + 1) => ℕ).hasSum_iff] at hfull
        refine hfull.prod_fiberwise fun k₀ => ?_
        have e : ∀ k' : Fin N → ℕ,
            ((fun k : Fin (N + 1) → ℕ => (∏ j, (Fin.cons s₀ s' : Fin (N + 1) → ℝ) j ^ k j) • c k) ∘
              (Fin.consEquiv fun _ : Fin (N + 1) => ℕ)) (k₀, k') =
            s₀ ^ k₀ • ((∏ j, s' j ^ k' j) • c (Fin.cons k₀ k')) := fun k' => by
          simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
            Fin.cons_zero, Fin.cons_succ, smul_smul]
        simp only [e]
        exact ((hsum k₀).hasSum.const_smul _)
      have hbd : ∀ k₀, ‖∑' k', (∏ j, s' j ^ k' j) • c (Fin.cons k₀ k')‖ ≤
          (B * ∑' k' : Fin N → ℕ, ∏ j, s' j ^ k' j) * 1 ^ k₀ := fun k₀ => by
        rw [one_pow, mul_one, ← tsum_mul_left]
        exact (norm_tsum_le_tsum_norm (hnorm k₀)).trans
          (Summable.tsum_le_tsum (hle k₀) (hnorm k₀) (hS.mul_left B))
      have hz := eq_of_hasSum_pow_smul (k := 0) (b := (0 : V)) one_pos zero_le_one hbd
        fun R hR hR1 => by simpa using hfib R hR hR1
      intro k₀
      have h0 := hz k₀
      simp only [ite_self] at h0
      rw [← h0]
      exact (hsum k₀).hasSum
    funext k
    obtain ⟨k₀, k', rfl⟩ : ∃ k₀ k', k = (Fin.cons k₀ k' : Fin (N + 1) → ℕ) :=
      ⟨k 0, Fin.tail k, (Fin.cons_self_tail k).symm⟩
    exact congrFun (eq_zero_of_hasSum_prod_pow_smul (c := fun k' => c (Fin.cons k₀ k'))
      (fun k' => hB _) fun s' hs'0 hs'1 => hd s' hs'0 hs'1 k₀) k'

/-- **Uniqueness of multihomogeneous expansions**: if `Q_{(k)}` is homogeneous of degree `(k)`,
`Q_{(k)}(t₀ x₀, …) = (∏ⱼ tⱼ^{kⱼ}) Q_{(k)}(x)`, and at every `x`, `∑_{(k)} Q_{(k)}(t x) = 0` for
all small `tⱼ > 0`, then every `Q_{(k)}` vanishes. -/
theorem eq_zero_of_hasSum_multihomogeneous {N : ℕ} {a : Fin N → ℕ}
    {Q : (Fin N → ℕ) → (∀ j, EuclideanPoint (a j + 1)) → V}
    (hQ : ∀ k (t : Fin N → ℝ) (x : ∀ j, EuclideanPoint (a j + 1)),
      Q k (fun j => t j • x j) = (∏ j, t j ^ k j) • Q k x)
    (h : ∀ x : ∀ j, EuclideanPoint (a j + 1), ∃ ε > 0, ∀ t : Fin N → ℝ, (∀ j, 0 < t j) →
      (∀ j, t j ≤ ε) →
      HasSum (fun k => Q k (fun j => t j • x j)) 0)
    (k : Fin N → ℕ) (x : ∀ j, EuclideanPoint (a j + 1)) : Q k x = 0 := by
  obtain ⟨ε, hε, hx⟩ := h x
  obtain ⟨c, hc⟩ : ∃ c : (Fin N → ℕ) → V, c = fun k => Q k (fun j => ε • x j) := ⟨_, rfl⟩
  have hcs : ∀ s : Fin N → ℝ, (∀ j, 0 < s j) → (∀ j, s j ≤ 1) →
      HasSum (fun k => (∏ j, s j ^ k j) • c k) 0 := fun s hs0 hs1 => by
    have hs := hx (fun j => s j * ε) (fun j => mul_pos (hs0 j) hε)
      (fun j => mul_le_of_le_one_left hε.le (hs1 j))
    have e : ∀ k, (∏ j, s j ^ k j) • c k = Q k (fun j => (s j * ε) • x j) := fun k => by
      have e' := hQ k s (fun j => ε • x j)
      simp only [smul_smul] at e'
      rw [hc, e']
    simpa only [e] using hs
  obtain ⟨B, hB⟩ : ∃ B, ∀ k, ‖c k‖ ≤ B := by
    have h1 := (hcs (fun _ => 1) (fun _ => one_pos) fun _ => le_rfl).summable
    simp only [one_pow, Finset.prod_const_one, one_smul] at h1
    obtain ⟨B, hB⟩ := (h1.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
    exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
  have h0 := eq_zero_of_hasSum_prod_pow_smul hB fun s hs0 hs1 => hcs s hs0 fun j => (hs1 j).le
  have hk : Q k (fun j => ε • x j) = 0 := by subst hc; exact congrFun h0 k
  have h' : Q k (fun j => ε • x j) = (∏ j, ε ^ k j) • Q k x := hQ k (fun _ => ε) x
  rw [hk] at h'
  exact (smul_eq_zero.1 h'.symm).resolve_left
    (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ hε.ne')

end Uniqueness

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section InsertNth

variable {N : ℕ} {a : Fin (N + 1) → ℕ}
  {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
  {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))}

/-- The slices `x' ↦ f(…, y_j, …)` of a separately monogenic function, `y_j` inserted in block
`j`, are separately monogenic in the remaining blocks. -/
theorem IsPolySeparatelyMonogenicOn.insertNth (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (j : Fin (N + 1)) (y : EuclideanPoint (a j + 1)) :
    IsPolySeparatelyMonogenicOn (fun i => ρ (j.succAbove i))
      (fun x' => f (Fin.insertNth j y x')) {x' | Fin.insertNth j y x' ∈ Ω} := fun i => by
  refine ⟨fun x' => ?_, fun x' hx' => ?_⟩
  · simpa only [Fin.insertNth_update, Set.mem_ofPred_eq] using
      (hf (j.succAbove i)).1 (Fin.insertNth j y x')
  · simpa only [Fin.insertNth_update, Fin.insertNth_apply_succAbove] using
      (hf (j.succAbove i)).2 (Fin.insertNth j y x') hx'

/-- In block `j`, `y ↦ f(…, y, …)` is `C¹` on the slice of `Ω`. -/
theorem IsPolySeparatelyMonogenicOn.contDiffOn_insertNth (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (j : Fin (N + 1)) (x' : ∀ i : Fin N, EuclideanPoint (a (j.succAbove i) + 1)) :
    ContDiffOn ℝ 1 (fun y => f (Fin.insertNth j y x')) {y | Fin.insertNth j y x' ∈ Ω} := by
  simpa only [Fin.update_insertNth] using (hf j).1 (Fin.insertNth j 0 x')

/-- In block `j`, `∂_{x_j} f(…, ·, …) = 0` on the slice of `Ω`. -/
theorem IsPolySeparatelyMonogenicOn.actDirac_insertNth (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (j : Fin (N + 1)) (x' : ∀ i : Fin N, EuclideanPoint (a (j.succAbove i) + 1))
    (y : EuclideanPoint (a j + 1)) (hy : Fin.insertNth j y x' ∈ Ω) :
    actDirac (ρ j) (fun z => f (Fin.insertNth j z x')) y = 0 := by
  simpa only [Fin.update_insertNth, Fin.insertNth_apply_same] using
    (hf j).2 (Fin.insertNth j y x') hy

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem sphereProdPoint_insertNth (R : Fin (N + 1) → ℝ) (j : Fin (N + 1))
    (u : unitSphere (a j + 1)) (u' : ∀ i : Fin N, unitSphere (a (j.succAbove i) + 1)) :
    sphereProdPoint 0 R (Fin.insertNth j u u' : ∀ i, unitSphere (a i + 1)) =
      Fin.insertNth j (0 + R j • euclideanSpaceEquiv (a j + 1) u)
        (sphereProdPoint 0 (fun i => R (j.succAbove i)) u') := funext fun i => by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩ <;> simp [sphereProdPoint]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem insertNth_mem_pi_euclideanClosedBall {R : Fin (N + 1) → ℝ} (j : Fin (N + 1))
    {y : EuclideanPoint (a j + 1)} (hy : y ∈ euclideanClosedBall 0 (R j))
    {x' : ∀ i : Fin N, EuclideanPoint (a (j.succAbove i) + 1)}
    (hx' : x' ∈ Set.pi univ fun i => euclideanClosedBall 0 (R (j.succAbove i))) :
    (Fin.insertNth j y x' : ∀ i, EuclideanPoint (a i + 1)) ∈
      Set.pi univ fun i => euclideanClosedBall 0 (R i) := fun i _ => by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
  · simpa only [Fin.insertNth_apply_same] using hy
  · simpa only [Fin.insertNth_apply_succAbove] using hx' i trivial

end InsertNth

/-- **The terms with block `j` outermost**: the flux in block `j` of the kernel `κ_{k_j}(x_j, ·)`
against the terms `P_{(k')}` of the remaining blocks, in their order. -/
def polySepTaylorTermAt {N : ℕ} {a : Fin (N + 1) → ℕ} (j : Fin (N + 1))
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) (R : Fin (N + 1) → ℝ)
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) (k : Fin (N + 1) → ℕ)
    (x : ∀ j, EuclideanPoint (a j + 1)) : W :=
  actFlux (ρ j) 0 (R j) (fun y => taylorKernel (a j + 1) (k j) (x j) y) fun y =>
    polySepTaylorTerm (fun i => ρ (j.succAbove i)) (fun i => R (j.succAbove i))
      (fun x' => f (Fin.insertNth j y x')) (fun i => k (j.succAbove i))
      (fun i => x (j.succAbove i))

/-- `polySepTaylorTermAt j` is homogeneous of degree `(k)`. -/
theorem polySepTaylorTermAt_smul {N : ℕ} {a : Fin (N + 1) → ℕ} (j : Fin (N + 1))
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) (R : Fin (N + 1) → ℝ)
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) (k : Fin (N + 1) → ℕ) (t : Fin (N + 1) → ℝ)
    (x : ∀ j, EuclideanPoint (a j + 1)) :
    polySepTaylorTermAt j ρ R f k (fun i => t i • x i) =
      (∏ i, t i ^ k i) • polySepTaylorTermAt j ρ R f k x := by
  simp only [polySepTaylorTermAt]
  simp only [polySepTaylorTerm_smul (fun i => ρ (j.succAbove i)) (fun i => R (j.succAbove i)) _
      (fun i => k (j.succAbove i)) (fun i => t (j.succAbove i)) (fun i => x (j.succAbove i)),
    taylorKernel_smul, actFlux_smul_kernel, actFlux_smul_fun, smul_smul,
    Fin.prod_univ_succAbove _ j]
  rw [mul_comm]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- For `x` and `Rⱼ > 0` there is `ε > 0` with `tⱼ xⱼ ∈ B(0, Rⱼ)` for all `tⱼ ∈ (0, ε]`. -/
theorem exists_pos_smul_mem_euclideanBall {N : ℕ} {a : Fin N → ℕ} {R : Fin N → ℝ}
    (hR : ∀ i, 0 < R i) (x : ∀ i, EuclideanPoint (a i + 1)) :
    ∃ ε > 0, ∀ t : Fin N → ℝ, (∀ i, 0 < t i) → (∀ i, t i ≤ ε) →
      ∀ i, t i • x i ∈ euclideanBall 0 (R i) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, euclideanNorm (x i) / R i := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]; exact Finset.sum_nonneg fun i _ => div_nonneg (euclideanNorm_nonneg _) (hR i).le
  have hle : ∀ i, euclideanNorm (x i) / R i ≤ S := fun i => by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => euclideanNorm (x i) / R i)
      (fun i _ => div_nonneg (euclideanNorm_nonneg _) (hR i).le) (Finset.mem_univ i)
  refine ⟨1 / (1 + S), by positivity, fun t ht0 htε i => ?_⟩
  show euclideanNorm (t i • x i - 0) < R i
  rw [sub_zero, euclideanNorm_smul, abs_of_pos (ht0 i)]
  have h1 := hle i
  rw [div_le_iff₀ (hR i)] at h1
  have h2 : t i * euclideanNorm (x i) ≤ 1 / (1 + S) * euclideanNorm (x i) :=
    mul_le_mul_of_nonneg_right (htε i) (euclideanNorm_nonneg _)
  refine h2.trans_lt ?_
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  nlinarith [hR i]

variable [FiniteDimensional ℝ W]

/-- **The terms with block `j` outermost also sum to `f`**: for `f` separately monogenic on an
open `Ω ⊇ ∏ᵢ B̄(0, Rᵢ)` and continuous on the closed product, blocks of dimension at least `2`,
`f(x) = ∑_{(k)} P^{(j)}_{(k)} f(x)` on the open product; the one-block Cauchy formula in `x_j`,
then `hasSum_polySepTaylorTerm` for the remaining blocks under the integral. -/
theorem hasSum_polySepTaylorTermAt {N : ℕ} {a : Fin (N + 1) → ℕ} (ha : ∀ j, 2 ≤ a j + 1)
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) (j : Fin (N + 1))
    {R : Fin (N + 1) → ℝ} {x : ∀ j, EuclideanPoint (a j + 1)}
    (hx : ∀ i, x i ∈ euclideanBall 0 (R i)) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i))) :
    HasSum (fun k => polySepTaylorTermAt j ρ R f k x) (f x) := by
  have hx' : ∀ i, euclideanNorm (x i) < R i := fun i => by simpa [euclideanBall] using hx i
  have hR : ∀ i, 0 < R i := fun i => (euclideanNorm_nonneg _).trans_lt (hx' i)
  have hxt : (fun i : Fin N => x (j.succAbove i)) ∈
      Set.pi univ (fun i : Fin N => euclideanClosedBall 0 (R (j.succAbove i))) := fun i _ =>
    euclideanBall_subset_euclideanClosedBall _ _ (hx _)
  obtain ⟨pt, hpt⟩ : ∃ pt : unitSphere (a j + 1) → EuclideanPoint (a j + 1),
      pt = fun u : unitSphere (a j + 1) => 0 + R j • euclideanSpaceEquiv (a j + 1) u :=
    ⟨_, rfl⟩
  have hptm : ∀ u, pt u ∈ euclideanClosedBall 0 (R j) := fun u => by
    rw [hpt]; exact sphere_point_mem_euclideanClosedBall 0 (hR j).le u
  have hFc : Continuous fun u => f (sphereProdPoint 0 R u) :=
    hc.comp_continuous (continuous_sphereProdPoint 0 R)
      (sphereProdPoint_mem 0 fun i => (hR i).le)
  obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
  -- the inner terms and their bound
  obtain ⟨K', r', hK', hr'0, hr'1, hb'⟩ := exists_norm_polySepTaylorTerm_le
    (fun i => ha (j.succAbove i)) (fun i => ρ (j.succAbove i)) (R := fun i => R (j.succAbove i))
    (s := fun i => euclideanNorm (x (j.succAbove i))) (fun i => euclideanNorm_nonneg _)
    fun i => hx' _
  obtain ⟨g, hgdef⟩ : ∃ g : (Fin N → ℕ) → EuclideanPoint (a j + 1) → W, g = fun k' y =>
      polySepTaylorTerm (fun i => ρ (j.succAbove i)) (fun i => R (j.succAbove i))
        (fun x' => f (Fin.insertNth j y x')) k' (fun i => x (j.succAbove i)) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : EuclideanPoint (a j + 1) → W,
      G = fun y => f (Fin.insertNth j y fun i => x (j.succAbove i)) := ⟨_, rfl⟩
  have hg : ∀ k' u, ‖g k' (pt u)‖ ≤ K' * (∏ i, r' i ^ k' i) * max S 0 := fun k' u => by
    rw [hgdef]
    refine hb' _ _ _ _ (le_max_right _ _) (fun i => le_rfl) fun u' => ?_
    rw [hpt, ← sphereProdPoint_insertNth]
    exact (hS _ trivial).trans (le_max_left _ _)
  have hgc : ∀ k', Continuous fun u => g k' (pt u) := fun k' => by
    rw [hgdef]
    refine continuous_polySepTaylorTerm_param (X := unitSphere (a j + 1))
      (F := fun u x' => f (Fin.insertNth j (pt u) x')) (fun i => ρ (j.succAbove i))
      (fun i => hR _) k' (fun i => x (j.succAbove i))
      ((hFc.comp (Continuous.finInsertNth j continuous_fst continuous_snd)).congr fun q => by
        simp only [Function.comp_apply, sphereProdPoint_insertNth, hpt])
  -- the inner series at every point of the sphere in block `j`
  have hinner : ∀ u, HasSum (fun k' => g k' (pt u)) (G (pt u)) := fun u => by
    rw [hgdef, hGdef]
    have hpre : IsOpen {x' : ∀ i : Fin N, EuclideanPoint (a (j.succAbove i) + 1) |
        (Fin.insertNth j (pt u) x' : ∀ i, EuclideanPoint (a i + 1)) ∈ Ω} :=
      hΩ.preimage (by fun_prop)
    exact hasSum_polySepTaylorTerm (fun i => ha _) (fun i => ρ (j.succAbove i))
      (fun i => hx _) hpre
      (fun x' hx' => hsub (insertNth_mem_pi_euclideanClosedBall j (hptm u) hx'))
      (hf.insertNth j (pt u))
      (hc.comp (by fun_prop : Continuous fun x' : ∀ i : Fin N,
          EuclideanPoint (a (j.succAbove i) + 1) =>
          (Fin.insertNth j (pt u) x' : ∀ i, EuclideanPoint (a i + 1))).continuousOn
        fun x' hx' => insertNth_mem_pi_euclideanClosedBall j (hptm u) hx')
  -- the outer Cauchy kernel
  have hxjne : euclideanNorm (x j - 0) ≠ R j := by rw [sub_zero]; exact (hx' j).ne
  have hK := continuous_cauchyFlux_kernel (ρ j) (hR j).le hxjne
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hKw : ∀ (u : unitSphere (a j + 1)) (w : W),
      R j ^ a j • ρ j (fundamentalSolution (a j + 1) (0 + R j • euclideanSpaceEquiv (a j + 1) u -
        x j) * CliffordAlgebra.ι (euclideanQuadraticForm (a j + 1))
          (euclideanSpaceEquiv (a j + 1) u)) w =
      (R j ^ a j • actCoordCLM (ρ j) (euclideanCliffordCoordinateEquiv (a j + 1)
        (fundamentalSolution (a j + 1) (0 + R j • euclideanSpaceEquiv (a j + 1) u - x j) *
          CliffordAlgebra.ι (euclideanQuadraticForm (a j + 1))
            (euclideanSpaceEquiv (a j + 1) u)))) w :=
    fun u w => by rw [smul_apply, actCoordCLM_apply]
  have hgc' : ∀ k', Continuous fun u : unitSphere (a j + 1) =>
      g k' (0 + R j • euclideanSpaceEquiv (a j + 1) u) := fun k' => by
    simpa only [hpt] using hgc k'
  -- the inner series under the outer integral
  have hstep1 : HasSum (fun k' => actFlux (ρ j) 0 (R j)
      (fun y => fundamentalSolution (a j + 1) (y - x j)) (g k'))
      (actFlux (ρ j) 0 (R j) (fun y => fundamentalSolution (a j + 1) (y - x j)) G) := by
    unfold actFlux
    simp only [hKw]
    refine hasSum_integral_of_dominated_convergence
      (fun k' _ => max B 0 * (K' * (∏ i, r' i ^ k' i) * max S 0))
      (fun k' => (hK.clm_apply (hgc' k')).aestronglyMeasurable)
      (fun k' => Eventually.of_forall fun u => ?_)
      (Eventually.of_forall fun _ =>
        (((summable_prod_pow hr'0 hr'1).mul_left K').mul_right (max S 0)).mul_left _)
      (integrable_const _) (Eventually.of_forall fun u => ?_)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        ((hB u trivial).trans (le_max_left _ _)) (by simpa only [hpt] using hg k' u)
        (norm_nonneg _) (le_max_right _ _))
    · have := hinner u
      simp only [hpt] at this
      exact this.mapL _
  -- the outer kernel expanded
  have e : ∀ kj k', polySepTaylorTermAt j ρ R f (Fin.insertNth j kj k') x =
      actFlux (ρ j) 0 (R j) (fun y => taylorKernel (a j + 1) kj (x j) y) (g k') :=
    fun kj k' => by
      rw [hgdef]
      simp only [polySepTaylorTermAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hstep2 : ∀ k', HasSum (fun kj => polySepTaylorTermAt j ρ R f (Fin.insertNth j kj k') x)
      (actFlux (ρ j) 0 (R j) (fun y => fundamentalSolution (a j + 1) (y - x j)) (g k')) :=
    fun k' => by
      simp only [e]
      exact hasSum_actFlux_taylorKernel (ha j) (ρ j) (hR j) (hx' j) (hgc' k')
  -- the one-block Cauchy formula in block `j`
  have hU : IsOpen {y | (Fin.insertNth j y (fun i => x (j.succAbove i)) :
      ∀ i, EuclideanPoint (a i + 1)) ∈ Ω} := hΩ.preimage (by fun_prop)
  have hCauchy := actFlux_fundamentalSolution_sub (ρ j) (hx j) hU
    (fun y hy => hsub (insertNth_mem_pi_euclideanClosedBall j hy hxt))
    (hf.contDiffOn_insertNth j _) (fun y hy => hf.actDirac_insertNth j _ y hy)
  have hxeq : (Fin.insertNth j (x j) (fun i => x (j.succAbove i)) :
      ∀ i, EuclideanPoint (a i + 1)) = x := Fin.insertNth_self_removeNth j x
  rw [hxeq] at hCauchy
  rw [← hCauchy, show (fun y => f (Fin.insertNth j y fun i => x (j.succAbove i))) = G from
    hGdef.symm]
  -- the double series
  obtain ⟨hθ0, hθ1, hq0, hq1⟩ := taylorRatio_lt_one (euclideanNorm_nonneg (x j)) (hx' j)
  obtain ⟨K₀, hK₀, hb₀⟩ := exists_norm_actFlux_taylorKernel_le (ha j) (ρ j) (hR j) hθ0 hθ1
  obtain ⟨q, hqdef⟩ : ∃ q, q = euclideanNorm (x j) / ((1 + euclideanNorm (x j) / R j) / 2 * R j) :=
    ⟨_, rfl⟩
  rw [← hqdef] at hq0 hq1
  have hprod := hasSum_prod_of_hasSum_of_norm_le
    (T := fun kj k' => polySepTaylorTermAt j ρ R f (Fin.insertNth j kj k') x)
    (u := fun kj => K₀ * q ^ kj * (K' * max S 0)) (v := fun k' => ∏ i : Fin N, r' i ^ k' i)
    (((summable_geometric_of_lt_one hq0 hq1).mul_left K₀).mul_right _)
    (summable_prod_pow hr'0 hr'1)
    (fun kj => mul_nonneg (mul_nonneg hK₀ (pow_nonneg hq0 _))
      (mul_nonneg hK' (le_max_right _ _)))
    (fun k' => Finset.prod_nonneg fun i _ => pow_nonneg (hr'0 i) _)
    (fun kj k' => ?_) hstep2 hstep1
  · rw [← (Fin.insertNthEquiv (fun _ : Fin (N + 1) => ℕ) j).hasSum_iff]
    exact hprod
  · rw [e, hqdef]
    have hgu : ∀ u : unitSphere (a j + 1), ‖g k' (0 + R j • euclideanSpaceEquiv (a j + 1) u)‖ ≤
        K' * (∏ i, r' i ^ k' i) * max S 0 := fun u => by simpa only [hpt] using hg k' u
    refine (hb₀ kj (x j) _ _ hgu).trans_eq ?_
    ring

/-- **The terms do not depend on the order of the blocks**: `P_{(k)} f = P^{(j)}_{(k)} f`, the
block `j` outermost, everywhere; both families are multihomogeneous expansions of `f` on the open
product (`eq_zero_of_hasSum_multihomogeneous`). -/
theorem polySepTaylorTerm_eq_polySepTaylorTermAt {N : ℕ} {a : Fin (N + 1) → ℕ}
    (ha : ∀ j, 2 ≤ a j + 1) (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : Fin (N + 1) → ℝ} (hR : ∀ i, 0 < R i) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i)))
    (j : Fin (N + 1)) (k : Fin (N + 1) → ℕ) (x : ∀ j, EuclideanPoint (a j + 1)) :
    polySepTaylorTerm ρ R f k x = polySepTaylorTermAt j ρ R f k x := by
  refine sub_eq_zero.1 (eq_zero_of_hasSum_multihomogeneous
    (Q := fun k x => polySepTaylorTerm ρ R f k x - polySepTaylorTermAt j ρ R f k x)
    (fun k t x => ?_) (fun x => ?_) k x)
  · simp only [polySepTaylorTerm_smul, polySepTaylorTermAt_smul, smul_sub]
  · obtain ⟨ε, hε, hmem⟩ := exists_pos_smul_mem_euclideanBall hR x
    refine ⟨ε, hε, fun t ht0 htε => ?_⟩
    simpa only [sub_self] using (hasSum_polySepTaylorTerm ha ρ (hmem t ht0 htε) hΩ hsub hf hc).sub
      (hasSum_polySepTaylorTermAt ha ρ j (hmem t ht0 htε) hΩ hsub hf hc)

/-- **The terms are inner separately spherical monogenic polynomials** [DSS92, II.3.3,
Theorem 3.3.2, p. 246]: `P_{(k)} f` is, in each block `j`, homogeneous of degree `k_j` and
monogenic, for `f` separately monogenic near `∏ⱼ B̄(0, Rⱼ)` and continuous there, blocks of
dimension at least `2`; in block `j` it is the flux of the kernel `κ_{k_j}(x_j, ·)`
(`polySepTaylorTerm_eq_polySepTaylorTermAt`, `isDiagPoly_actFlux_taylorKernel`). -/
theorem isSepDiagPoly_polySepTaylorTerm : ∀ {N : ℕ} {a : Fin N → ℕ}, (∀ j, 2 ≤ a j + 1) →
    ∀ (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) {R : Fin N → ℝ},
      (∀ i, 0 < R i) →
      ∀ {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))},
      IsOpen Ω → Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω →
      IsPolySeparatelyMonogenicOn ρ f Ω →
      ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i)) →
      ∀ k, IsSepDiagPoly ρ k (polySepTaylorTerm ρ R f k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => fun j => Fin.elim0 j
  | N + 1, a, ha, ρ, R, hR, f, Ω, hΩ, hsub, hf, hc, k => by
    intro j x
    have e : (fun y => polySepTaylorTerm ρ R f k (Function.update x j y)) = fun y =>
        actFlux (ρ j) 0 (R j) (fun z => taylorKernel (a j + 1) (k j) y z) fun z =>
          polySepTaylorTerm (fun i => ρ (j.succAbove i)) (fun i => R (j.succAbove i))
            (fun x' => f (Fin.insertNth j z x')) (fun i => k (j.succAbove i))
            (fun i => x (j.succAbove i)) := funext fun y => by
      rw [polySepTaylorTerm_eq_polySepTaylorTermAt ha ρ hR hΩ hsub hf hc j]
      simp only [polySepTaylorTermAt, Function.update_self, ne_eq, Fin.succAbove_ne,
        not_false_eq_true, Function.update_of_ne]
    rw [e]
    refine isDiagPoly_actFlux_taylorKernel (ha j) (ρ j) (k j) (hR j) ?_
    have hFc : Continuous fun u => f (sphereProdPoint 0 R u) :=
      hc.comp_continuous (continuous_sphereProdPoint 0 R)
        (sphereProdPoint_mem 0 fun i => (hR i).le)
    refine continuous_polySepTaylorTerm_param (X := unitSphere (a j + 1))
      (F := fun u x' => f (Fin.insertNth j (0 + R j • euclideanSpaceEquiv (a j + 1) u) x'))
      (fun i => ρ (j.succAbove i)) (fun i => hR _) _ (fun i => x (j.succAbove i))
      ((hFc.comp (Continuous.finInsertNth j continuous_fst continuous_snd)).congr fun q => by
        simp only [Function.comp_apply, sphereProdPoint_insertNth])

/-- **The terms in the products of the Fueter bases** [DSS92, II.3.3, Theorem 3.3.2, "Moreover",
p. 246], `N` blocks of dimension at least `2`:
`P_{(k)} f(x) = (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) a_{(s)}`, with
`a_{(s)}` the mixed derivatives of `P_{(k)} f` at the origin, for every `x`. -/
theorem polySepTaylorTerm_eq_sum_polyBlockFueterProduct {N : ℕ} {a : Fin N → ℕ}
    (ha : ∀ j, 2 ≤ a j + 1) (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : Fin N → ℝ} (hR : ∀ i, 0 < R i) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i)))
    (k : Fin N → ℕ) (x : ∀ j, EuclideanPoint (a j + 1)) :
    polySepTaylorTerm ρ R f k x = (∏ j, ((k j).factorial : ℝ))⁻¹ •
      ∑ s : ∀ j, Fin (k j) → Fin (a j),
        polyBlockFueterProduct ρ s x (polyBlockTaylorCoeff s (polySepTaylorTerm ρ R f k)) :=
  (isSepDiagPoly_polySepTaylorTerm ha ρ hR hΩ hsub hf hc k).eq_sum_polyBlockFueterProduct x

/-- **Theorem 3.3.2 with the coefficients** [DSS92, II.3.3, p. 246], `N` blocks of dimension at
least `2`: `f(x) = ∑_{(k)} (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1}))
a_{(s)}(P_{(k)} f)` on the open product. -/
theorem hasSum_sum_polyBlockFueterProduct {N : ℕ} {a : Fin N → ℕ}
    (ha : ∀ j, 2 ≤ a j + 1) (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : Fin N → ℝ} {x : ∀ j, EuclideanPoint (a j + 1)} (hx : ∀ i, x i ∈ euclideanBall 0 (R i))
    {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))}
    (hΩ : IsOpen Ω) (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i))) :
    HasSum (fun k => (∏ j, ((k j).factorial : ℝ))⁻¹ • ∑ s : ∀ j, Fin (k j) → Fin (a j),
      polyBlockFueterProduct (k := k) ρ s x
        (polyBlockTaylorCoeff (k := k) s (polySepTaylorTerm ρ R f k))) (f x) := by
  have hR : ∀ i, 0 < R i := fun i =>
    (euclideanNorm_nonneg _).trans_lt (by simpa [euclideanBall] using hx i)
  have e : (fun k => (∏ j, ((k j).factorial : ℝ))⁻¹ • ∑ s : ∀ j, Fin (k j) → Fin (a j),
      polyBlockFueterProduct (k := k) ρ s x
        (polyBlockTaylorCoeff (k := k) s (polySepTaylorTerm ρ R f k))) =
      fun k => polySepTaylorTerm ρ R f k x := funext fun k =>
    (polySepTaylorTerm_eq_sum_polyBlockFueterProduct ha ρ hR hΩ hsub hf hc k x).symm
  rw [e]
  exact hasSum_polySepTaylorTerm ha ρ hx hΩ hsub hf hc

/-- **Uniqueness of the terms** [DSS92, II.3.3, Theorem 3.3.2, "unique sequence", p. 246]: if
`f = ∑_{(k)} Q_{(k)}` on the open product with `Q_{(k)}` homogeneous of degree `(k)`, then
`Q_{(k)} = P_{(k)} f`. -/
theorem eq_polySepTaylorTerm_of_hasSum {N : ℕ} {a : Fin N → ℕ}
    (ha : ∀ j, 2 ≤ a j + 1) (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : Fin N → ℝ} (hR : ∀ i, 0 < R i) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun i => euclideanClosedBall 0 (R i)))
    {Q : (Fin N → ℕ) → (∀ j, EuclideanPoint (a j + 1)) → W}
    (hQ : ∀ k (t : Fin N → ℝ) (x : ∀ j, EuclideanPoint (a j + 1)),
      Q k (fun j => t j • x j) = (∏ j, t j ^ k j) • Q k x)
    (hsum : ∀ x : ∀ j, EuclideanPoint (a j + 1), (∀ i, x i ∈ euclideanBall 0 (R i)) →
      HasSum (fun k => Q k x) (f x))
    (k : Fin N → ℕ) (x : ∀ j, EuclideanPoint (a j + 1)) :
    Q k x = polySepTaylorTerm ρ R f k x := by
  refine sub_eq_zero.1 (eq_zero_of_hasSum_multihomogeneous
    (Q := fun k x => Q k x - polySepTaylorTerm ρ R f k x) (fun k t x => ?_) (fun x => ?_) k x)
  · simp only [hQ, polySepTaylorTerm_smul, smul_sub]
  · obtain ⟨ε, hε, hmem⟩ := exists_pos_smul_mem_euclideanBall hR x
    refine ⟨ε, hε, fun t ht0 htε => ?_⟩
    simpa only [sub_self] using (hsum _ (hmem t ht0 htε)).sub
      (hasSum_polySepTaylorTerm ha ρ (hmem t ht0 htε) hΩ hsub hf hc)

omit [FiniteDimensional ℝ W] in
/-- The products of Fueter polynomials are homogeneous of degree `(k)`:
`V_{(s)}(t₀ x₀, …) = (∏ⱼ tⱼ^{kⱼ}) V_{(s)}(x)`. -/
theorem polyBlockFueterProduct_smul : ∀ {N : ℕ} {a k : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (s : ∀ j, Fin (k j) → Fin (a j)) (t : Fin N → ℝ) (x : ∀ j, EuclideanPoint (a j + 1)),
    polyBlockFueterProduct ρ s (fun j => t j • x j) =
      (∏ j, t j ^ k j) • polyBlockFueterProduct ρ s x
  | 0, _, _, ρ, s, t, x => by simp [polyBlockFueterProduct]
  | N + 1, a, k, ρ, s, t, x => by
    rw [polyBlockFueterProduct_succ, polyBlockFueterProduct_succ,
      polyBlockFueterProduct_smul (fun j => ρ j.succ) (fun j => s j.succ) (fun j => t j.succ)
        (fun j => x j.succ), blockFueterPolynomial_smul, map_smul, Fin.prod_univ_succ,
      smul_mul_smul_comm]

/-- **Uniqueness of the coefficients** [DSS92, II.3.3, Theorem 3.3.2, p. 246]: if
`f(x) = ∑_{(k)} (∏ⱼ kⱼ!)⁻¹ ∑_{(s)} V_{(s)}(x) c^{(k)}_{(s)}` on the open product, each `c^{(k)}`
symmetric in each word, then `c^{(k)}_{(s)} = a_{(s)}(P_{(k)} f)`. -/
theorem eq_polyBlockTaylorCoeff_of_hasSum {N : ℕ} {a : Fin N → ℕ}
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
    c k s = polyBlockTaylorCoeff (k := k) s (polySepTaylorTerm ρ R f k) := by
  refine eq_polyBlockTaylorCoeff_of_eq_sum ρ (hcs k) (fun x => ?_) s
  refine (eq_polySepTaylorTerm_of_hasSum ha ρ hR hΩ hsub hf hc
    (Q := fun k x => (∏ j, ((k j).factorial : ℝ))⁻¹ •
      ∑ s : ∀ j, Fin (k j) → Fin (a j), polyBlockFueterProduct (k := k) ρ s x (c k s))
    (fun k t x => ?_) hsum k x).symm
  simp only [polyBlockFueterProduct_smul, LinearMap.smul_apply, ← Finset.smul_sum]
  rw [smul_comm]

end CliffordAnalysis
