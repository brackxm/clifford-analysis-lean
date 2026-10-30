/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSeparatelyMonogenicProfile
public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadialConverse
public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentRadial
public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereMonogenicKernel

/-!
# The polyaxial pieces of a separately monogenic function on a ball are polynomials

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` separately monogenic on an open
set containing `B(0, R)`, the profiles `A_{σ,i}` of the pieces
`x^σ A^σ_{(k)}(ρω) = ∑_i A_{σ,i}(ρ) ω^σ P_i(ω)` of `Π_{(k)} f` solve the system (3.4) of
[DSS92, II.3.4.1, p. 249], which integrates to `r_j^{λ_j} A_{σ',i}` independent of `r_j`,
`λ_j = (−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1)`, `σ' = (σ_1, …, 1 − σ_j, …, σ_N)`
(`rpow_mul_polySignProfile_update_eq`). On a ball this system has only the inner solutions:

* `polySignFrame_polySphereReflect`, `polySignProfile_update_neg`
  (`Polyaxial/Toroidal/ToroidalLaurentRadial.lean`) — **parity of the profiles**:
  reflecting the `j`-th sphere (`polySphereReflect`) multiplies `ω^σ P_i(ω)` by
  `(−1)^{k_j + σ_j}`, so `A_{σ,i}(ρ_1, …, −ρ_j, …, ρ_N) = (−1)^{k_j + σ_j} A_{σ,i}(ρ)`; in
  particular `A_{σ,i} = 0` on `ρ_j = 0` when `k_j + σ_j` is odd
  (`polySignProfile_update_zero_eq_zero`).
* `polySignProfile_eq_zero_of_separatelyMonogenic` — **the outer profiles vanish**: if `σ_j = 1`
  then `A_{σ,i}(ρ) = C ρ_j^{−(k_j + m_j − 1)}` for `ρ_j > 0`, and the profile is continuous at
  `ρ_j = 0`; so `C = 0` (for `k_j + m_j − 1 = 0`, i.e. `k_j = 0`, `m_j = 1`, by the parity).
* `exists_polySignProfile_eq_of_separatelyMonogenic` — **the inner profiles are monomials**:
  `A_{0,i}(ρ) = c_i ∏_j ρ_j^{k_j}` for `ρ_j > 0` in the ball, since `ρ_j^{−k_j} A_{0,i}` does not
  depend on `ρ_j`, for every `j`.
* `polySignComponent_eq_zero_of_separatelyMonogenic`,
  `polySignComponent_false_eq_of_separatelyMonogenic` — hence on all of `B(0, R)`:
  `x^σ A^σ_{(k)} = 0` for `σ ≠ 0`, and `A^0_{(k)} = P_{(k)}` with `P_{(k)} = ∑_i c_i P_i`.
* `exists_polyBlockComponent_eq_of_separatelyMonogenic` — **`Π_{(k)} f = P_{(k)}` on `B(0, R)`
  for a single `P_{(k)} ∈ M⁺_{(k)}`**: a separately spherical monogenic polynomial.
* `exists_hasSum_of_separatelyMonogenic` — **the Taylor series in separately spherical
  monogenics**: `f = ∑_{(k)} P_{(k)}` pointwise on `B(0, R)`, `P_{(k)} ∈ M⁺_{(k)}` (compare
  [DSS92, II.3.3, Theorem 3.3.2, pp. 245–246] for two blocks).

## Deviations from the source

The source derives (3.4) for a separately monogenic `f` in a `Spin(m_1) × ⋯ × Spin(m_N)`-invariant
domain and remarks that its solutions solve (2.9) ([DSS92, II.3.4.1, p. 249]); it solves the
system explicitly only for `m_j = 2` ([DSS92, II.3.4.2, (3.6)–(3.9), pp. 249–251]), finding
`Π_{(k)} f = (∏_j z_j^{k_j}) C`. Here the system is solved for all `m_j ≥ 1` on a ball about the
origin, where the regularity of the profiles across the block axes (they are `C^∞` for all real
radii in the ball, `contDiffOn_polySignProfile`) excludes the outer solutions `r_j^{−(k_j+m_j−1)}`;
on an annular domain these would survive. The parity of the profiles, used when
`k_j + m_j − 1 = 0`, is implicit in the source's `A^σ_{(k)} = r^{σ+k} G_σ(r²)`. The conclusion is
stated in coordinates, as `hasSum_polyBlockComponent_of_separatelyMonogenic` is.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

namespace CliffordAnalysis

/-! ## Real-variable lemmas on the radial domain -/

section Radial

variable {N : ℕ}

/-- Shrinking the radii keeps them in the ball: `0 ≤ μ ≤ ρ` and `√(∑ ρ_l²) < R` give
`√(∑ μ_l²) < R`. -/
theorem sqrt_sum_sq_lt_of_le {R : ℝ} {ρ μ : Fin N → ℝ} (hμ0 : ∀ l, 0 ≤ μ l)
    (hle : ∀ l, μ l ≤ ρ l) (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    Real.sqrt (∑ l, μ l ^ 2) < R :=
  lt_of_le_of_lt (Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ =>
    pow_le_pow_left₀ (hμ0 l) (hle l) 2)) hρ

/-- **Invariance under coordinate moves down gives invariance under shrinking**: if `g` does not
change when one radius of a point of `{ρ_l > 0, √(∑ ρ_l²) < R}` is decreased (staying positive),
then `g μ = g ρ` for `0 < μ ≤ ρ`. -/
theorem eq_of_forall_update_le {R : ℝ} (g : (Fin N → ℝ) → ℝ)
    (hg : ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
      ∀ j t, 0 < t → t ≤ ρ j → g (Function.update ρ j t) = g ρ)
    {ρ μ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l) (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R)
    (hμ0 : ∀ l, 0 < μ l) (hμ : ∀ l, μ l ≤ ρ l) : g μ = g ρ := by
  classical
  have key : ∀ T : Finset (Fin N), g (fun l => if l ∈ T then μ l else ρ l) = g ρ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have hp0 : ∀ l, 0 < (if l ∈ T then μ l else ρ l) := fun l => by
        split_ifs
        exacts [hμ0 l, hρ0 l]
      have hple : ∀ l, (if l ∈ T then μ l else ρ l) ≤ ρ l := fun l => by
        split_ifs
        exacts [hμ l, le_rfl]
      have hpR := sqrt_sum_sq_lt_of_le (fun l => (hp0 l).le) hple hρ
      have heq : (fun l => if l ∈ insert a T then μ l else ρ l) =
          Function.update (fun l => if l ∈ T then μ l else ρ l) a (μ a) := by
        funext l
        by_cases hl : l = a
        · subst hl; simp
        · simp [hl]
      rw [heq, hg _ hp0 hpR a (μ a) (hμ0 a) (by simp only [ha, ↓reduceIte]; exact hμ a), ih]
  simpa using key Finset.univ

/-- **Extension to the boundary of the orthant**: a function continuous on `√(∑ ρ_l²) < R` that
agrees with a continuous `g` where all `ρ_l > 0` agrees with it where all `ρ_l ≥ 0`, along
`ε ↦ ρ + ε(1, …, 1)`, `ε → 0⁺`. -/
theorem eq_of_eq_of_pos {R : ℝ} {A g : (Fin N → ℝ) → ℝ}
    (hA : ContinuousOn A {ρ | Real.sqrt (∑ l, ρ l ^ 2) < R}) (hg : Continuous g)
    (h : ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R → A ρ = g ρ)
    {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 ≤ ρ l) (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) : A ρ = g ρ := by
  have hU : IsOpen {ρ : Fin N → ℝ | Real.sqrt (∑ l, ρ l ^ 2) < R} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Fin N → ℝ, p = fun ε l => ρ l + ε := ⟨_, rfl⟩
  have hpc : Continuous p := hp ▸ continuous_pi fun l => continuous_const.add continuous_id
  have hp0 : p 0 = ρ := by rw [hp]; simp
  have hpt : Tendsto p (𝓝[>] 0) (𝓝 ρ) :=
    hp0 ▸ (hpc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A (p ε) = g (p ε) := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε ∈ {ρ : Fin N → ℝ | Real.sqrt (∑ l, ρ l ^ 2) < R} :=
      hpt (hU.mem_nhds hρ)
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε hε0
    refine h _ (fun l => ?_) hε
    rw [hp]
    exact add_pos_of_nonneg_of_pos (hρ0 l) hε0
  have hAt : Tendsto (fun ε => A (p ε)) (𝓝[>] 0) (𝓝 (A ρ)) :=
    ((hA.continuousAt (hU.mem_nhds hρ)).tendsto).comp hpt
  have hgt : Tendsto (fun ε => g (p ε)) (𝓝[>] 0) (𝓝 (g ρ)) := (hg.tendsto ρ).comp hpt
  exact tendsto_nhds_unique (hAt.congr' hev) hgt

end Radial

/-! ## Parity of the profiles -/

section Parity

variable {N : ℕ} {m : Fin N → ℕ}

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The profiles vanish on the axis `ρ_j = 0` when `k_j + σ_j` is odd**: there
`A_{σ,i} = −A_{σ,i}` (`polySignProfile_update_neg`). -/
theorem polySignProfile_update_zero_eq_zero (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    (hodd : Odd (k j + (σ j).toNat)) {ρ : Fin N → ℝ} (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R)
    (hρj : ρ j = 0) : polySignProfile m f σ k ρ = 0 := by
  have h := polySignProfile_update_neg hm hn hΩ hf hD hB σ k j hρ
  rw [hρj, neg_zero, ← hρj, Function.update_eq_self, hodd.neg_one_pow, neg_one_smul] at h
  exact self_eq_neg.1 h

end Parity

/-! ## Solving (3.4) on a ball -/

section Solve

variable {N : ℕ} {m : Fin N → ℕ}

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
  (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hB

omit hm hn hΩ hf hB in
/-- `blockFlip j` is an involution. -/
theorem blockFlip_blockFlip (j : Fin N) (σ : Fin N → Bool) : blockFlip j (blockFlip j σ) = σ := by
  simp [blockFlip_apply]

/-- The profiles are continuous on `√(∑ ρ_l²) < R`. -/
theorem continuousOn_polySignProfile (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) :
    ContinuousOn (fun ρ => polySignProfile m f σ k ρ i) {ρ | Real.sqrt (∑ l, ρ l ^ 2) < R} :=
  (contDiffOn_pi.1 (contDiffOn_polySignProfile hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB σ k)
    i).continuousOn

/-- **The outer profiles vanish** ([DSS92, II.3.4.1, (3.4), p. 249], solved on a ball), `m_j ≥ 1`,
`m ≥ 2`, `f` separately monogenic near `B(0, R)`: if `σ_j = 1`, then `A_{σ,i}(ρ) = 0` at radii
`ρ_l > 0` in the ball. By (3.4) integrated, `t^λ A_{σ,i}(…, t, …) = ρ_j^λ A_{σ,i}(ρ)` for
`0 < t ≤ ρ_j`, `λ = k_j + m_j − 1 ≥ 0`; as `t → 0⁺` the left side tends to `0` — by the
continuity of the profile at `(…, 0, …)` if `λ > 0`, and by its vanishing there
(`polySignProfile_update_zero_eq_zero`, `k_j + σ_j = 1`) if `λ = 0`. -/
theorem polySignProfile_eq_zero_of_separatelyMonogenic (σ : Fin N → Bool) (k : Fin N → ℕ)
    (j : Fin N) (hσ : σ j = true) (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ}
    (hρ0 : ∀ l, 0 < ρ l) (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    polySignProfile m f σ k ρ i = 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = blockFlip j σ := ⟨_, rfl⟩
  have hτσ : blockFlip j τ = σ := by rw [hτ, blockFlip_blockFlip]
  have hτj : τ j = false := by rw [hτ]; simp [blockFlip_apply, hσ]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (k j : ℝ) + ((m j : ℝ) - 1) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    have : (1 : ℝ) ≤ m j := by exact_mod_cast hm j
    rw [hL]; positivity
  obtain ⟨A, hA⟩ : ∃ A : (Fin N → ℝ) → ℝ, A = fun ρ => polySignProfile m f σ k ρ i := ⟨_, rfl⟩
  have hAe : ∀ p, polySignProfile m f σ k p i = A p := fun p => by rw [hA]
  rw [hAe]
  have hmem : ∀ t, 0 ≤ t → t ≤ ρ j → Real.sqrt (∑ l, Function.update ρ j t l ^ 2) < R :=
    fun t ht0 htj => sqrt_sum_sq_lt_of_le (fun l => by
        by_cases hl : l = j
        · subst hl; simpa using ht0
        · rw [Function.update_of_ne hl]; exact (hρ0 l).le)
      (fun l => by
        by_cases hl : l = j
        · subst hl; simpa using htj
        · rw [Function.update_of_ne hl]) hρ
  have hconst : ∀ t, 0 < t → t ≤ ρ j → t ^ L * A (Function.update ρ j t) = ρ j ^ L * A ρ := by
    intro t ht htj
    have h := rpow_mul_polySignProfile_update_eq hm hn hΩ hf hB τ k j i hρ0 hρ ht
      (hmem t ht.le htj)
    simpa only [hτj, hτσ, hAe, Bool.toNat_false, pow_zero, one_mul, Nat.cast_zero, sub_zero,
      ← hL] using h
  -- the profile along the `j`-th radius is continuous at `0`
  have hcu : Continuous fun t : ℝ => Function.update ρ j t :=
    continuous_const.update j continuous_id
  have hU : IsOpen {ρ : Fin N → ℝ | Real.sqrt (∑ l, ρ l ^ 2) < R} :=
    isOpen_lt (by fun_prop) continuous_const
  have hcont : Tendsto (fun t => A (Function.update ρ j t)) (𝓝[>] 0)
      (𝓝 (A (Function.update ρ j 0))) := by
    have hc := (hA ▸ continuousOn_polySignProfile hm hn hΩ hf hB σ k i).continuousAt
      (hU.mem_nhds (hmem 0 le_rfl (hρ0 j).le))
    exact (hc.tendsto.comp (hcu.tendsto 0)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ L * A (Function.update ρ j t) = ρ j ^ L * A ρ := by
    filter_upwards [Ioo_mem_nhdsGT (hρ0 j)] with t ht
    exact hconst t ht.1 ht.2.le
  have hlim : ρ j ^ L * A ρ = 0 := by
    rcases hL0.eq_or_lt with h0 | hpos
    · -- `λ = 0`: `k_j = 0`, `m_j = 1`, and the profile vanishes on the axis
      have hk : k j = 0 := by
        have : (1 : ℝ) ≤ m j := by exact_mod_cast hm j
        have : (k j : ℝ) = 0 := by rw [hL] at h0; linarith [(Nat.cast_nonneg (k j) : (0 : ℝ) ≤ _)]
        exact_mod_cast this
      have hax : A (Function.update ρ j 0) = 0 := by
        rw [hA]
        have h := polySignProfile_update_zero_eq_zero hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB
          σ k j (by rw [hk, hσ]; decide) (hmem 0 le_rfl (hρ0 j).le) (by simp)
        simp [h]
      rw [← h0] at hev ⊢
      simp only [Real.rpow_zero, one_mul] at hev ⊢
      rw [← hax]
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm))
        hcont
    · have hp : Tendsto (fun t : ℝ => t ^ L) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 L (Or.inr hpos.le)).tendsto
        rw [Real.zero_rpow hpos.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hprod := hp.mul hcont
      rw [zero_mul] at hprod
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)) hprod
  rcases mul_eq_zero.1 hlim with h | h
  · exact absurd h (Real.rpow_pos_of_pos (hρ0 j) L).ne'
  · exact h

/-- **The inner profiles are monomials** ([DSS92, II.3.4.1, (3.4), p. 249], solved on a ball),
`m_j ≥ 1`, `m ≥ 2`, `f` separately monogenic near `B(0, R)`: there are reals `c_i` with
`A_{0,i}(ρ) = c_i ∏_j ρ_j^{k_j}` at radii `ρ_l > 0` in the ball. By (3.4) integrated with
`λ_j = −k_j`, `A_{0,i} / ∏_j ρ_j^{k_j}` does not change when one radius decreases
(`eq_of_forall_update_le`), hence takes the same value at `ρ`, at `ρ'` and at `min(ρ, ρ')`. -/
theorem exists_polySignProfile_eq_of_separatelyMonogenic (k : Fin N → ℕ) :
    ∃ c : Fin (polySignDim m k) → ℝ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) →
      Real.sqrt (∑ l, ρ l ^ 2) < R → ∀ i,
        polySignProfile m f (fun _ => false) k ρ i = c i * ∏ l, ρ l ^ k l := by
  classical
  by_cases hD : ∃ ρ₀ : Fin N → ℝ, (∀ l, 0 < ρ₀ l) ∧ Real.sqrt (∑ l, ρ₀ l ^ 2) < R
  swap
  · exact ⟨0, fun ρ hρ0 hρ => absurd ⟨ρ, hρ0, hρ⟩ hD⟩
  obtain ⟨ρ₀, hρ₀0, hρ₀⟩ := hD
  obtain ⟨g, hg⟩ : ∃ g : Fin (polySignDim m k) → (Fin N → ℝ) → ℝ, g = fun i ρ =>
      polySignProfile m f (fun _ => false) k ρ i / ∏ l, ρ l ^ k l := ⟨_, rfl⟩
  have hprod : ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → ∏ l, ρ l ^ k l ≠ 0 := fun ρ hρ0 =>
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hρ0 l).ne'
  have hupd : ∀ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
      ∀ j t, 0 < t → t ≤ ρ j → g i (Function.update ρ j t) = g i ρ := by
    intro i ρ hρ0 hρ j t ht htj
    have hmem : Real.sqrt (∑ l, Function.update ρ j t l ^ 2) < R :=
      sqrt_sum_sq_lt_of_le (fun l => by
          by_cases hl : l = j
          · subst hl; simpa using ht.le
          · rw [Function.update_of_ne hl]; exact (hρ0 l).le)
        (fun l => by
          by_cases hl : l = j
          · subst hl; simpa using htj
          · rw [Function.update_of_ne hl]) hρ
    have h := rpow_mul_polySignProfile_update_eq hm hn hΩ hf hB (blockFlip j fun _ => false) k
      j i hρ0 hρ ht hmem
    have hfj : (blockFlip j fun _ => false) j = true := by simp [blockFlip_apply]
    rw [blockFlip_blockFlip, hfj] at h
    simp only [Bool.toNat_true, pow_one, Nat.cast_one, sub_self, zero_mul, add_zero,
      neg_one_mul] at h
    rw [Real.rpow_neg ht.le, Real.rpow_neg (hρ0 j).le, Real.rpow_natCast,
      Real.rpow_natCast] at h
    have hC : ∏ l ∈ Finset.univ.erase j, ρ l ^ k l ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hρ0 l).ne'
    rw [hg]
    simp only
    rw [prod_update_pow, ← Finset.mul_prod_erase Finset.univ (fun l => ρ l ^ k l)
      (Finset.mem_univ j), mul_comm (t ^ k j), mul_comm (ρ j ^ k j), ← div_div, ← div_div,
      div_eq_inv_mul _ (t ^ k j), div_eq_inv_mul _ (ρ j ^ k j), ← mul_div_assoc,
      ← mul_div_assoc, h]
  refine ⟨fun i => g i ρ₀, fun ρ hρ0 hρ i => ?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin N → ℝ, μ = fun l => min (ρ l) (ρ₀ l) := ⟨_, rfl⟩
  have hμ0 : ∀ l, 0 < μ l := fun l => by rw [hμ]; exact lt_min (hρ0 l) (hρ₀0 l)
  have h1 := eq_of_forall_update_le (g i) (hupd i) hρ0 hρ hμ0 (fun l => by
    rw [hμ]; exact min_le_left _ _)
  have h2 := eq_of_forall_update_le (g i) (hupd i) hρ₀0 hρ₀ hμ0 (fun l => by
    rw [hμ]; exact min_le_right _ _)
  have h3 : g i ρ = polySignProfile m f (fun _ => false) k ρ i / ∏ l, ρ l ^ k l := by rw [hg]
  change _ = g i ρ₀ * _
  rw [← h2, h1, h3, div_mul_cancel₀ _ (hprod ρ hρ0)]

omit hn hΩ hf hB in
/-- Every point of `B(0, R)` is `(ρ_1ω_1, …, ρ_Nω_N)` with radii `ρ_l ≥ 0` in the ball. -/
theorem exists_eq_polySphereRadialPoint_nonneg {x : EuclideanPoint (polyDim m)}
    (hx : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R) :
    ∃ (ρ : Fin N → ℝ) (q : PolySphere m), (∀ l, 0 ≤ ρ l) ∧ Real.sqrt (∑ l, ρ l ^ 2) < R ∧
      x = polySphereRadialPoint m ρ q := by
  obtain ⟨q, hq⟩ := exists_eq_polySphereRadialPoint_sqrt hm x
  refine ⟨_, q, fun l => Real.sqrt_nonneg _, ?_, hq⟩
  have h2 : ∀ l, √(polyBlockRadiusSq m x l) ^ 2 = polyBlockRadiusSq m x l := fun l =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  simp only [h2]
  rw [← norm_symm_eq_sqrt_sum_polyBlockRadiusSq]
  exact mem_ball_zero_iff.1 hx

/-- **The outer pieces vanish on the ball** ([DSS92, II.3.4.1, p. 249], solved on a ball):
`x^σ A^σ_{(k)} = 0` on `B(0, R)` for `σ ≠ 0`, `f` separately monogenic near `B(0, R)` — the
profiles vanish for `ρ_l > 0` (`polySignProfile_eq_zero_of_separatelyMonogenic`), hence by
continuity for `ρ_l ≥ 0`. -/
theorem polySignComponent_eq_zero_of_separatelyMonogenic (σ : Fin N → Bool)
    (hσ : σ ≠ fun _ => false) (k : Fin N → ℕ) {x : EuclideanPoint (polyDim m)}
    (hx : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R) :
    polySignComponent m f σ k x = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, σ j = true := by
    by_contra h
    exact hσ (funext fun j => by simpa using fun h' => h ⟨j, h'⟩)
  obtain ⟨ρ, q, hρ0, hρ, rfl⟩ := exists_eq_polySphereRadialPoint_nonneg hm hx
  have hA : polySignProfile m f σ k ρ = 0 := funext fun i =>
    eq_of_eq_of_pos (g := fun _ => 0) (continuousOn_polySignProfile hm hn hΩ hf hB σ k i)
      continuous_const (fun ρ hρ0 hρ =>
        polySignProfile_eq_zero_of_separatelyMonogenic hm hn hΩ hf hB σ k j hj i hρ0 hρ)
      hρ0 hρ
  rw [polySignComponent_polySphereRadialPoint_eq_frame hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB
    σ k hρ, hA, map_zero, Pi.zero_apply]

/-- **The inner piece is a polynomial in `M⁺_{(k)}`** ([DSS92, II.3.4.1, p. 249], solved on a
ball): with `c_i` as in `exists_polySignProfile_eq_of_separatelyMonogenic`,
`A^0_{(k)} = ∑_i c_i P_i` on `B(0, R)`. -/
theorem polySignComponent_false_eq_of_separatelyMonogenic (k : Fin N → ℕ)
    {c : Fin (polySignDim m k) → ℝ}
    (hc : ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R → ∀ i,
      polySignProfile m f (fun _ => false) k ρ i = c i * ∏ l, ρ l ^ k l)
    {x : EuclideanPoint (polyDim m)} (hx : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R) :
    polySignComponent m f (fun _ => false) k x = cliffordPolynomialRealize (polyDim m)
      (∑ i, c i • (polySignBasis m k i : CliffordPolynomial (polyDim m))) x := by
  obtain ⟨ρ, q, hρ0, hρ, rfl⟩ := exists_eq_polySphereRadialPoint_nonneg hm hx
  have hA : ∀ i, polySignProfile m f (fun _ => false) k ρ i = c i * ∏ l, ρ l ^ k l := fun i =>
    eq_of_eq_of_pos (g := fun ρ => c i * ∏ l, ρ l ^ k l)
      (continuousOn_polySignProfile hm hn hΩ hf hB _ k i) (by fun_prop)
      (fun ρ hρ0 hρ => hc ρ hρ0 hρ i) hρ0 hρ
  rw [polySignComponent_polySphereRadialPoint_eq_frame hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB
    _ k hρ, polySignFrame_apply_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hR := cliffordPolynomialRealize_polySphereRadialPoint
    (blockEuler_polySignPoly (fun _ => false) k i) ρ q
  simp only [Bool.toNat_false, add_zero] at hR
  rw [polySignPoly, blockPositionMonomial_false] at hR
  rw [map_smul, Pi.smul_apply, polySignPoly, blockPositionMonomial_false, hR, hA, smul_smul]

/-- **`Π_{(k)} f` is a separately spherical monogenic polynomial** ([DSS92, II.3.4.1, p. 249],
(3.4) solved on a ball; compare (3.9), p. 251, for `m_j = 2`), `m_j ≥ 1`, `m ≥ 2`, `f`
separately monogenic on an open set containing `B(0, R)`: there is `P_{(k)} ∈ M⁺_{(k)}` with
`Π_{(k)} f = P_{(k)}` on `B(0, R)` — only the inner piece `σ = 0` of
`Π_{(k)} f = ∑_σ x^σ A^σ_{(k)}` survives, and it is a polynomial. -/
theorem exists_polyBlockComponent_eq_of_separatelyMonogenic (k : Fin N → ℕ) :
    ∃ P ∈ blockMonogenicSubmodule (polyBlock m) k,
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R,
        cliffordCoordinatesL2 (polyBlockComponent m f k) v =
          cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) P) v := by
  obtain ⟨c, hc⟩ := exists_polySignProfile_eq_of_separatelyMonogenic hm hn hΩ hf hB k
  refine ⟨∑ i, c i • (polySignBasis m k i : CliffordPolynomial (polyDim m)),
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (polySignBasis m k i).2,
    fun v hv => ?_⟩
  have hx : (euclideanSpaceEquiv (polyDim m)).symm (euclideanSpaceEquiv (polyDim m) v) ∈
      ball 0 R := by simpa using hv
  rw [← sum_cliffordCoordinatesL2_polySignComponent hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB k
    hv, Finset.sum_eq_single (fun _ => false)]
  · simp only [cliffordCoordinatesL2, cliffordCoordinates]
    rw [polySignComponent_false_eq_of_separatelyMonogenic hm hn hΩ hf hB k hc hx]
  · intro σ _ hσ
    simp only [cliffordCoordinatesL2, cliffordCoordinates]
    rw [polySignComponent_eq_zero_of_separatelyMonogenic hm hn hΩ hf hB σ hσ k hx, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The Taylor series of a separately monogenic function in separately spherical monogenics**
([DSS92, II.3.4.1, p. 249], (3.4) solved on a ball; compare Theorem 3.3.2, p. 245), `m_j ≥ 1`,
`m ≥ 2`, `f` separately monogenic on an open set containing `B(0, R)`: there are
`P_{(k)} ∈ M⁺_{(k)}` with `f = ∑_{(k)} P_{(k)}` pointwise on `B(0, R)`, in coordinates. -/
theorem exists_hasSum_of_separatelyMonogenic :
    ∃ P : (Fin N → ℕ) → CliffordPolynomial (polyDim m),
      (∀ k, P k ∈ blockMonogenicSubmodule (polyBlock m) k) ∧
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R,
        HasSum (fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (P k)) v)
          (cliffordCoordinatesL2 f v) := by
  choose P hP hPeq using exists_polyBlockComponent_eq_of_separatelyMonogenic hm hn hΩ hf hB
  refine ⟨P, hP, fun v hv => ?_⟩
  have h := (hasSum_polyBlockComponent_of_separatelyMonogenic hm hn hΩ hf hB).2 v hv
  exact h.congr_fun fun k => (hPeq k v hv).symm

end Solve

end CliffordAnalysis

