/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionalsDual
public import CliffordAnalysis.FunctionTheory.CK.CKRunge

/-!
# The representatives of the zero functional vanish off a compact subset of `Ω`

[DB80, Proposition 3.3, pp. 170–172], in the CK model, the paper's `k` written `k + 1`: an
indicatrix `u ∈ M̃^{(k)}(∁K; A)` represents the zero functional on `M_k(Ω; A)` iff it vanishes
outside a compact subset of `Ω` containing `K`.

## Main results

* `ckPolyFundamentalSolution_sub_mem_ckPolymonogenicSet` — `x ↦ E_k(x − a)` is in
  `M_k(∁{a}; A)`.
* `coords_eq_ckFantappiePairing_ckPolyFundamentalSolution_sub` — **the value of an indicatrix
  outside the cutoff** [DB80, pp. 171–172]: for `a ∉ [φ]`,
  `u(a) = ∫ u(t) Dᵏ(φ(t) E_k(t − a)) dt`; the representation of `u` outside a compact set
  [DB79, Theorem 4.2] against the pairing written as an integral against `f`.
* `exists_isCompact_eq_zero_off_of_mem_ckFantappieZeroSet` — **the direction "only if" of
  Proposition 3.3**: for `u ∈ L(K)`, `u = 0` off a compact `K'` with `K ⊆ K' ⊆ Ω`.
* `mem_ckFantappieZeroSet_iff_exists_eq_zero_off` — **Proposition 3.3**.

## The argument

As in the source: take `φ ∈ Φ(K)` with `∫ u Dᵏ(f φ) = 0` for every `f ∈ M_k(Ω; A)`, and a compact
`K' ⊇ [φ]` in `Ω` whose bounded holes meet `∁Ω`. For `a ∉ K'`, `E_k(· − a)` is, uniformly on `K'`,
a limit of functions of `M_k(Ω; A)` by Runge's theorem with poles off `Ω`
(`exists_ckPolyFundamentalSolution_sub_norm_sub_lt`), the source's [Runge, Lemma 3.3]; `T_u` is
bounded by a supremum over a compact inside `[φ]` (Proposition 3.2), so `u(a) = T_u E_k(· − a)`
vanishes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-- `Dⁱ` commutes with translations. -/
theorem ckPointDirac_iterate_comp_sub (i : ℕ)
    (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (a : EuclideanPoint (n + 1)) :
    ckPointDirac^[i] (fun z => G (z - a)) = fun y => (ckPointDirac^[i] G) (y - a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext y
    simp only [ckPointDirac, ckPartial_comp_sub (G := ckPointDirac^[i] G)]

/-- `x ↦ E_k(x − a)` is left `(k+1)`-monogenic off `a`. -/
theorem ckPolyFundamentalSolution_sub_mem_ckPolymonogenicSet (k : ℕ) (a : EuclideanPoint (n + 1)) :
    (fun x => ckPolyFundamentalSolution n k (x - a)) ∈ ckPolymonogenicSet k {a}ᶜ := by
  refine ⟨?_, fun y hy => ?_⟩
  · exact ((contDiffOn_ckPolyFundamentalSolution k).comp (contDiffOn_id.sub contDiffOn_const)
      fun x hx => sub_ne_zero.2 hx).of_le (by exact_mod_cast le_top)
  · rw [ckPointDirac_iterate_comp_sub]
    exact ckPointDirac_iterate_ckPolyFundamentalSolution_self k (sub_ne_zero.2 hy)

section Value

variable {k : ℕ} {K Ω : Set (EuclideanPoint (n + 1))}
  {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {φ : EuclideanPoint (n + 1) → ℝ}

/-- **The value of an indicatrix outside the cutoff** [DB80, pp. 171–172]: for
`u ∈ M̃^{(k)}(∁K; A)`, `φ ∈ Φ(K)` and `a ∉ [φ]`, `u(a) = ∫ u(t) Dᵏ(φ(t) E_k(t − a)) dt`. -/
theorem coords_eq_ckFantappiePairing_ckPolyFundamentalSolution_sub (hK : IsCompact K)
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hφ : φ ∈ fantappieCutoffs K Ω)
    {a : EuclideanPoint (n + 1)} (ha : a ∉ tsupport φ) :
    𝔈 n (u a) =
      ckFantappiePairing k u φ (fun x => ckPolyFundamentalSolution n k (x - a)) := by
  have hu' := hu
  rw [mem_ckRightRegularAtInfinitySet_iff] at hu'
  obtain ⟨hφs, hφc, -, V, hV, hKV, hφV⟩ := hφ
  have hφa : φ ∈ fantappieCutoffs K {a}ᶜ :=
    ⟨hφs, hφc, fun x hx hxa => ha (by rw [mem_singleton_iff.1 hxa] at hx; exact hx), V, hV, hKV,
      hφV⟩
  obtain ⟨χ, hχ, hχc, hχV, W, hW, hKW, hχW⟩ := exists_fantappie_cutoff hK hV hKV
  have hVφ : V ⊆ tsupport φ := fun x hx => subset_tsupport φ (by simp [hφV x hx])
  have haχ : a ∉ tsupport χ := fun h => ha (hVφ (hχV h))
  -- the representation of `rev u` outside a compact set
  have hrep := ckCoords_eq_integral_of_mem_ckRegularAtInfinitySet_compl hK hu
    (ψ := fun y => 1 - χ y) (contDiff_const.sub hχ) hW hKW (fun y hy => by simp [hχW y hy])
    hχc (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) haχ
  have e1 : 𝔈 n (u a) = ∫ t, 𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t *
      ckPolyFundamentalSolution n k (a - t)) := by
    have h := congrArg (reverseCoordEquiv n) hrep
    rw [← coords_reverse, CliffordAlgebra.reverse_reverse,
      ← (reverseCoordEquiv n).integral_comp_comm] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [← coords_reverse, CliffordAlgebra.reverse.map_mul, reverse_ckPolyFundamentalSolution,

      ckPointRightDirac_iterate_eq_reverse]
    simp only [map_smul]
  rw [ckFantappiePairing_eq_integral_cutoff hK isOpen_compl_singleton hu'.1 hu'.2.1
    (ckPolyFundamentalSolution_sub_mem_ckPolymonogenicSet k a) hφa hV hφV hχ hχV hW hKW hχW, e1]
  have e2 : ∀ t, 𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t *
      ckPolyFundamentalSolution n k (t - a)) = (-1 : ℝ) ^ (k + 1) •
      𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t *
        ckPolyFundamentalSolution n k (a - t)) := fun t => by
    rw [show t - a = -(a - t) by abel, ckPolyFundamentalSolution_neg, mul_smul_comm, map_smul]
  simp only [e2]
  rw [integral_smul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- **[DB80, Proposition 3.3], p. 170**, direction "only if": an indicatrix `u ∈ L(K)` vanishes
outside a compact `K'` with `K ⊆ K' ⊆ Ω` (the source's `co K_{i₀}`, `i₀ > j`). -/
theorem exists_isCompact_eq_zero_off_of_mem_ckFantappieZeroSet (hn : 1 ≤ n) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hu : u ∈ ckFantappieZeroSet k K Ω) :
    ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Ω ∧ ∀ y ∉ K', u y = 0 := by
  obtain ⟨hu1, φ, hφ, -⟩ := id hu
  have h0 := ((mem_ckFantappieZeroSet_iff_forall hK hΩ hKΩ).1 hu).2 φ hφ
  have hu' := hu1
  rw [mem_ckRightRegularAtInfinitySet_iff] at hu'
  obtain ⟨hφs, hφc, hφΩ, V, hV, hKV, hφV⟩ := id hφ
  have hVφ : V ⊆ tsupport φ := fun x hx => subset_tsupport φ (by simp [hφV x hx])
  obtain ⟨K', hK', hφK', hK'Ω, hholes⟩ :=
    exists_isCompact_superset_forall_isBounded_euclideanPoint hφc.isCompact hΩ hφΩ
  refine ⟨K', hK', (hKV.trans hVφ).trans hφK', hK'Ω, fun a ha => ?_⟩
  have haφ : a ∉ tsupport φ := fun h => ha (hφK' h)
  set Ω₀ := Ω ∩ {a}ᶜ with hΩ₀
  have hΩ₀o : IsOpen Ω₀ := hΩ.inter isOpen_compl_singleton
  have hφ₀ : φ ∈ fantappieCutoffs K Ω₀ :=
    ⟨hφs, hφc, subset_inter hφΩ fun x hx hxa => haφ (by rw [mem_singleton_iff.1 hxa] at hx; exact hx),
      V, hV, hKV, hφV⟩
  obtain ⟨Q, -, -, hQV, C, hC0, hC⟩ :=
    exists_norm_ckFantappiePairing_le hK hΩ₀o hu'.1 hu'.2.1 hφ₀ hV hKV hφV
  set g := fun x => ckPolyFundamentalSolution n k (x - a) with hgdef
  have hg : g ∈ ckPolymonogenicSet k Ω₀ := by
    obtain ⟨h1, h2⟩ := ckPolyFundamentalSolution_sub_mem_ckPolymonogenicSet (n := n) k a
    exact ⟨h1.mono inter_subset_right, h2.mono inter_subset_right⟩
  have hval := coords_eq_ckFantappiePairing_ckPolyFundamentalSolution_sub hK hu1 hφ haφ
  refine (map_eq_zero_iff (𝔈 n) (𝔈 n).injective).1 (norm_le_zero_iff.1
    (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨h, hh1, hh2, hhK⟩ := exists_ckPolyFundamentalSolution_sub_norm_sub_lt hn k hK' hholes ha
    (ε := ε / (C + 1)) (by positivity)
  have hhΩ : h ∈ ckPolymonogenicSet k Ω := ⟨hh1, hh2⟩
  have hh₀ : h ∈ ckPolymonogenicSet k Ω₀ := ⟨hh1.mono inter_subset_left, hh2.mono inter_subset_left⟩
  have hd : (fun x => g x - h x) ∈ ckPolymonogenicSet k Ω₀ := by
    have := add_mem_ckPolymonogenicSet hΩ₀o hg (mul_const_mem_ckPolymonogenicSet hΩ₀o hh₀ (-1))
    simpa [sub_eq_add_neg] using this
  have hsplit := ckFantappiePairing_add_right hK hΩ₀o hu'.1.continuousOn hd hh₀ hφ₀
  simp only [sub_add_cancel] at hsplit
  rw [hval, hsplit, h0 h hhΩ, add_zero, zero_add]
  refine (hC _ hd (ε / (C + 1)) fun x hx => ?_).trans ?_
  · rw [map_sub]
    exact (hhK x (hφK' (hVφ (hQV hx)))).le
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- **[DB80, Proposition 3.3], p. 170**: `u ∈ L(K)` iff `u ∈ M̃^{(k)}(∁K; A)` vanishes outside a
compact subset `K'` of `Ω` containing `K`. -/
theorem mem_ckFantappieZeroSet_iff_exists_eq_zero_off (hn : 1 ≤ n) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    u ∈ ckFantappieZeroSet k K Ω ↔ u ∈ ckRightRegularAtInfinitySet k Kᶜ ∧
      ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Ω ∧ ∀ y ∉ K', u y = 0 := by
  refine ⟨fun hu => ⟨hu.1, exists_isCompact_eq_zero_off_of_mem_ckFantappieZeroSet hn hK hΩ hKΩ hu⟩,
    fun ⟨hu, K', hK', hKK', hK'Ω, h0⟩ => ?_⟩
  obtain ⟨φ, ⟨h1, h2, h3, V, hV, hK'V, hφV⟩, hφ0⟩ :=
    ckFantappiePairing_eq_zero_of_eq_zero_off (k := k) hK' hΩ hK'Ω h0
  exact ⟨hu, φ, ⟨h1, h2, h3, V, hV, hKK'.trans hK'V, hφV⟩, hφ0⟩

end Value

end CliffordAnalysis
