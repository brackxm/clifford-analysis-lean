/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PolydiscTaylor
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Analytic functionals on a compact set of `ℂⁿ`

[BDS84, §8, p. 68]: for `S ⊆ ℂⁿ`, `𝒪(S) = lim ind_{ε > 0} 𝒪(S_ε)`, `S_ε` the open
`ε`-neighbourhood of `S`, and `𝒪'(S)` its dual, the continuous linear functionals on the germs of
holomorphic functions near `S`. At the level of functions (`IsAnalyticFunctional`): `T` is additive
and `ℂ`-homogeneous on the functions holomorphic on each `S_ε`, and continuous for the inductive
limit topology, `|T g| ≤ C sup_K |g|` for a compact `K ⊆ S_ε` — the same form as the library's
analytic functionals on the sphere (`AnalyticFunctional/SphereAnalyticFunctionals.lean`).

* `IsAnalyticFunctional.hasSum` — `T` commutes with series that converge uniformly near `S`;
* `isAnalyticFunctional_ofMoments` — a functional with prescribed moments `T(ζ^α) = c_α`,
  `T g = ∑_α c_α(g) c_α` in the Taylor coefficients of `h₁` (`Calculus/PolydiscTaylor.lean`), when
  `∑_α |c_α|/ρ(α)^α < ∞` for polydiscs `D̄(0, ρ(α))` inside a fixed compact subset of each `S_ε`;
* `isAnalyticFunctional_eval` — the point evaluations at the points of `S`;
* `multinomial_mul_prod_pow_le` — one term of the multinomial expansion is at most the whole;
* `factorial_mul_exp_le`, `multinomial_inv_mul_prod_le` — the multinomial asymptotics of the
  converse of [BDS84, Theorem 5]: with `wⱼ = (αⱼ + 1)/(|α| + n)`,
  `(α!/|α|!) ∏ⱼ wⱼ^{−αⱼ} ≤ eⁿ ∏ⱼ (αⱼ + 1)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Set Metric Filter Topology
open scoped Nat

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **An analytic functional on `S ⊆ ℂⁿ`** [BDS84, §8, p. 68], at the level of functions: additive
and `ℂ`-homogeneous on the functions holomorphic on the `ε`-neighbourhood `S_ε` of `S`, and bounded
there by a supremum over a compact subset of `S_ε` — the continuity on the inductive limit
`𝒪(S) = lim ind_{ε > 0} 𝒪(S_ε)`. -/
structure IsAnalyticFunctional (S : Set (Fin n → ℂ)) (T : ((Fin n → ℂ) → ℂ) → F) : Prop where
  map_add : ∀ ε, 0 < ε → ∀ h₁ h₂ : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h₁ (thickening ε S) →
    DifferentiableOn ℂ h₂ (thickening ε S) → T (fun ζ => h₁ ζ + h₂ ζ) = T h₁ + T h₂
  map_smul : ∀ ε, 0 < ε → ∀ h₁ : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h₁ (thickening ε S) →
    ∀ c : ℂ, T (fun ζ => c * h₁ ζ) = c • T h₁
  bound : ∀ ε, 0 < ε → ∃ K, IsCompact K ∧ K ⊆ thickening ε S ∧ ∃ C, 0 ≤ C ∧
    ∀ h₁, DifferentiableOn ℂ h₁ (thickening ε S) → ∀ M, (∀ ζ ∈ K, ‖h₁ ζ‖ ≤ M) → ‖T h₁‖ ≤ C * M

namespace IsAnalyticFunctional

variable {S : Set (Fin n → ℂ)} {T : ((Fin n → ℂ) → ℂ) → F}

theorem map_sub (hT : IsAnalyticFunctional S T) {ε : ℝ} (hε : 0 < ε) {h₁ h₂ : (Fin n → ℂ) → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ (thickening ε S)) (hh₂ : DifferentiableOn ℂ h₂ (thickening ε S)) :
    T (fun ζ => h₁ ζ - h₂ ζ) = T h₁ - T h₂ := by
  have h := hT.map_add ε hε h₁ (fun ζ => -1 * h₂ ζ) hh₁ ((hh₂.const_mul (-1)))
  rw [hT.map_smul ε hε h₂ hh₂ (-1), neg_one_smul] at h
  simpa [sub_eq_add_neg] using h

theorem map_sum (hT : IsAnalyticFunctional S T) {ε : ℝ} (hε : 0 < ε) {ι : Type*} (s : Finset ι)
    {g : ι → (Fin n → ℂ) → ℂ} (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) (thickening ε S)) :
    T (fun ζ => ∑ i ∈ s, g i ζ) = ∑ i ∈ s, T (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hT.map_smul ε hε (fun _ => 0) (differentiableOn_const _) 0
    simpa using h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hT.map_add ε hε _ _ (hg a (Finset.mem_insert_self a s))
      (DifferentiableOn.fun_sum fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem map_const_mul (hT : IsAnalyticFunctional S T) {ε : ℝ} (hε : 0 < ε)
    {h₁ : (Fin n → ℂ) → ℂ} (hh₁ : DifferentiableOn ℂ h₁ (thickening ε S)) (c : ℂ) :
    T (fun ζ => c * h₁ ζ) = c • T h₁ := hT.map_smul ε hε h₁ hh₁ c

/-- **`T` commutes with uniformly convergent series of holomorphic functions** near `S`:
if `∑ₖ gₖ = g` on `S_ε` with `|gₖ| ≤ bₖ` there and `∑ bₖ < ∞`, then `∑ₖ T gₖ = T g`. -/
theorem hasSum [CompleteSpace F] (hT : IsAnalyticFunctional S T) {ε : ℝ} (hε : 0 < ε)
    {g : ℕ → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hg : ∀ k, DifferentiableOn ℂ (g k) (thickening ε S))
    (hf : DifferentiableOn ℂ f (thickening ε S)) {b : ℕ → ℝ} (hbs : Summable b)
    (hb : ∀ k, ∀ ζ ∈ thickening ε S, ‖g k ζ‖ ≤ b k)
    (hsum : ∀ ζ ∈ thickening ε S, HasSum (fun k => g k ζ) (f ζ)) :
    HasSum (fun k => T (g k)) (T f) := by
  obtain ⟨K, -, hKS, C, hC, hTb⟩ := hT.bound ε hε
  have hTg : ∀ k, ‖T (g k)‖ ≤ C * b k := fun k =>
    hTb (g k) (hg k) (b k) fun ζ hζ => hb k ζ (hKS hζ)
  have hs : Summable fun k => T (g k) := Summable.of_norm_bounded (hbs.mul_left C) hTg
  have hdiff : ∀ N, DifferentiableOn ℂ (fun ζ => ∑ k ∈ Finset.range N, g k ζ)
      (thickening ε S) := fun N => DifferentiableOn.fun_sum fun k _ => hg k
  have htail : ∀ N, ‖T f - ∑ k ∈ Finset.range N, T (g k)‖ ≤ C * ∑' k, b (k + N) := fun N => by
    rw [← hT.map_sum hε _ fun k _ => hg k, ← hT.map_sub hε hf (hdiff N)]
    refine hTb _ (hf.sub (hdiff N)) _ fun ζ hζ => ?_
    have hζ' := hKS hζ
    have hsζ := (hsum ζ hζ').summable
    have h1 := hsζ.sum_add_tsum_nat_add N
    rw [(hsum ζ hζ').tsum_eq] at h1
    rw [Pi.sub_apply, ← h1, add_sub_cancel_left]
    exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 hbs).hasSum fun k => hb _ ζ hζ'
  have hlim : Tendsto (fun N => ∑ k ∈ Finset.range N, T (g k)) atTop (𝓝 (T f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (g := fun N => C * ∑' k, b (k + N))
      (fun N => ?_) ?_
    · rw [norm_sub_rev]; exact htail N
    · simpa using (tendsto_sum_nat_add b).const_mul C
  rw [← tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hlim]
  exact hs.hasSum

end IsAnalyticFunctional

/-! ### Point evaluations -/

/-- **The evaluation at a point of `S`**, `h₁ ↦ h₁(ζ₀) v`, is an analytic functional on `S`. -/
theorem isAnalyticFunctional_eval {S : Set (Fin n → ℂ)} {ζ₀ : Fin n → ℂ} (hζ₀ : ζ₀ ∈ S) (v : F) :
    IsAnalyticFunctional S (fun h₁ => h₁ ζ₀ • v) where
  map_add _ _ _ _ _ _ := add_smul _ _ _
  map_smul _ _ _ _ _ := mul_smul _ _ _
  bound ε hε := ⟨{ζ₀}, isCompact_singleton,
    singleton_subset_iff.2 (self_subset_thickening hε S hζ₀), ‖v‖, norm_nonneg _,
    fun h₁ _ M hM => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hM ζ₀ rfl) (norm_nonneg _)⟩

/-! ### Functionals with prescribed moments -/

/-- **The functional with the moments `c_α`**: `h₁ ↦ ∑_α c_α(h₁) c_α`, in the Taylor coefficients
`c_α(h₁)` of `h₁` at the origin. -/
def analyticFunctionalOfMoments (c : (Fin n →₀ ℕ) → F) (h₁ : (Fin n → ℂ) → ℂ) : F :=
  ∑' α, germCoeff h₁ α • c α

theorem norm_germCoeff_smul_le {K U : Set (Fin n → ℂ)} {h₁ : (Fin n → ℂ) → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ U) (hKU : K ⊆ U) {ρ : (Fin n →₀ ℕ) → Fin n → ℝ}
    (hρ : ∀ α j, 0 < ρ α j) (hρK : ∀ α, closedPolydisc 0 (ρ α) ⊆ K) {M : ℝ}
    (hM : ∀ ζ ∈ K, ‖h₁ ζ‖ ≤ M) (c : F) (α : Fin n →₀ ℕ) :
    ‖germCoeff h₁ α • c‖ ≤ M * (‖c‖ / ∏ j, ρ α j ^ α j) := by
  have h := norm_germCoeff_le (hρ α) (hh₁.mono ((hρK α).trans hKU))
    (fun ζ hζ => hM ζ (hρK α hζ)) α
  rw [norm_smul]
  calc ‖germCoeff h₁ α‖ * ‖c‖ ≤ M / (∏ j, ρ α j ^ α j) * ‖c‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = M * (‖c‖ / ∏ j, ρ α j ^ α j) := by ring

/-- **An analytic functional with prescribed moments**: if for every `ε > 0` the polydiscs
`D̄(0, ρ(α))` lie in a compact subset `K` of `S_ε` with `∑_α |c_α|/ρ(α)^α < ∞`, then
`h₁ ↦ ∑_α c_α(h₁) c_α` is an analytic functional on `S`. -/
theorem isAnalyticFunctional_ofMoments [CompleteSpace F] {S : Set (Fin n → ℂ)}
    {c : (Fin n →₀ ℕ) → F}
    (h : ∀ ε, 0 < ε → ∃ K, IsCompact K ∧ K ⊆ thickening ε S ∧
      ∃ ρ : (Fin n →₀ ℕ) → Fin n → ℝ, (∀ α j, 0 < ρ α j) ∧
        (∀ α, closedPolydisc 0 (ρ α) ⊆ K) ∧ Summable fun α => ‖c α‖ / ∏ j, ρ α j ^ α j) :
    IsAnalyticFunctional S (analyticFunctionalOfMoments c) := by
  have key : ∀ ε, 0 < ε → ∀ h₁ : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h₁ (thickening ε S) →
      Summable fun α => germCoeff h₁ α • c α := fun ε hε h₁ hh₁ => by
    obtain ⟨K, hK, hKS, ρ, hρ, hρK, hs⟩ := h ε hε
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hh₁.continuousOn.mono hKS)
    exact ((hs.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun α => norm_germCoeff_smul_le hh₁ hKS hρ hρK hM (c α) α).of_norm
  have hpoly : ∀ ε, 0 < ε → ∃ r : Fin n → ℝ, (∀ j, 0 < r j) ∧
      closedPolydisc (0 : Fin n → ℂ) r ⊆ thickening ε S := fun ε hε => by
    obtain ⟨K, -, hKS, ρ, hρ, hρK, -⟩ := h ε hε
    exact ⟨ρ 0, hρ 0, (hρK 0).trans hKS⟩
  refine ⟨fun ε hε h₁ h₂ hh₁ hh₂ => ?_, fun ε hε h₁ hh₁ a => ?_, fun ε hε => ?_⟩
  · obtain ⟨r, hr, hrS⟩ := hpoly ε hε
    have hadd : ∀ α, germCoeff (fun ζ => h₁ ζ + h₂ ζ) α = germCoeff h₁ α + germCoeff h₂ α :=
      fun α => germCoeff_add hr (hh₁.mono hrS) (hh₂.mono hrS) α
    simp only [analyticFunctionalOfMoments, hadd, add_smul]
    exact (key ε hε h₁ hh₁).tsum_add (key ε hε h₂ hh₂)
  · obtain ⟨r, hr, hrS⟩ := hpoly ε hε
    have hsmul : ∀ α, germCoeff (fun ζ => a * h₁ ζ) α = a • germCoeff h₁ α :=
      fun α => germCoeff_smul hr (hh₁.mono hrS) a α
    simp only [analyticFunctionalOfMoments, hsmul, smul_assoc]
    exact (key ε hε h₁ hh₁).tsum_const_smul a
  · obtain ⟨K, hK, hKS, ρ, hρ, hρK, hs⟩ := h ε hε
    refine ⟨K, hK, hKS, ∑' α, ‖c α‖ / ∏ j, ρ α j ^ α j,
      tsum_nonneg fun α => div_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ =>
        pow_nonneg (hρ α j).le _), fun h₁ hh₁ M hM => ?_⟩
    rw [mul_comm, ← tsum_mul_left]
    exact tsum_of_norm_bounded (hs.mul_left M).hasSum
      fun α => norm_germCoeff_smul_le hh₁ hKS hρ hρK hM (c α) α

/-- **The moments of `h₁ ↦ ∑_α c_α(h₁) c_α`** are the `c_α`. -/
theorem analyticFunctionalOfMoments_cMonomial (c : (Fin n →₀ ℕ) → F)
    (β : Fin n →₀ ℕ) : analyticFunctionalOfMoments c (cMonomial β) = c β := by
  have h : ∀ α, germCoeff (cMonomial β) α = if α = β then 1 else 0 := fun α => by
    have := germCoeff_monomial_smul β (1 : ℂ) α
    simpa only [smul_eq_mul, mul_one] using this
  simp only [analyticFunctionalOfMoments, h, ite_smul, one_smul, zero_smul]
  exact tsum_ite_eq β c

/-! ### Multinomial estimates -/

/-- **One term of the multinomial expansion**: `(|κ|!/κ!) ∏ⱼ wⱼ^{κⱼ} ≤ (∑ⱼ wⱼ)^{|κ|}` for
`wⱼ ≥ 0`. -/
theorem multinomial_mul_prod_pow_le {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j)
    (κ : Fin m → ℕ) :
    (Nat.multinomial Finset.univ κ : ℝ) * ∏ j, w j ^ κ j ≤ (∑ j, w j) ^ (∑ j, κ j) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.single_le_sum (f := fun k => (Nat.multinomial Finset.univ k : ℝ) *
    ∏ j, w j ^ k j) (fun k _ => mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun j _ => pow_nonneg (hw j) _)) ?_
  simp [Finset.mem_piAntidiag]

/-- `m! eᵐ ≤ (m + 1)^{m + 1}`. -/
theorem factorial_mul_exp_le (m : ℕ) : (m ! : ℝ) * Real.exp m ≤ ((m : ℝ) + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hq : ((m : ℝ) + 1) / (m + 2) ≤ Real.exp (-1 / (m + 2)) := by
      have := Real.add_one_le_exp (-1 / ((m : ℝ) + 2))
      have h : -1 / ((m : ℝ) + 2) + 1 = (m + 1) / (m + 2) := by field_simp; ring
      linarith
    have hpow : (((m : ℝ) + 1) / (m + 2)) ^ (m + 2) ≤ Real.exp (-1) := by
      calc (((m : ℝ) + 1) / (m + 2)) ^ (m + 2) ≤ Real.exp (-1 / (m + 2)) ^ (m + 2) :=
            pow_le_pow_left₀ (by positivity) hq _
        _ = Real.exp (-1) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    have hkey : Real.exp 1 * ((m : ℝ) + 1) ^ (m + 2) ≤ ((m : ℝ) + 2) ^ (m + 2) := by
      have h := mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos 1))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_pow] at h
      rwa [mul_div_assoc', div_le_one (by positivity)] at h
    push_cast
    calc ((m + 1 : ℕ)! : ℝ) * Real.exp ((m : ℝ) + 1)
        = ((m : ℝ) + 1) * ((m ! : ℝ) * Real.exp m) * Real.exp 1 := by
          rw [Nat.factorial_succ, Real.exp_add]; push_cast; ring
      _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ (m + 1)) * Real.exp 1 := by
          gcongr
      _ = Real.exp 1 * ((m : ℝ) + 1) ^ (m + 2) := by ring
      _ ≤ ((m : ℝ) + 1 + 1) ^ (m + 1 + 1) := by
          rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]; exact hkey

/-- The weights `wⱼ(α) = (αⱼ + 1)/(|α| + n)` of the multinomial estimates. -/
def multiWeight (α : Fin n →₀ ℕ) (j : Fin n) : ℝ :=
  ((α j : ℝ) + 1) / ((∑ i, α i : ℕ) + n)

theorem multiWeight_pos (α : Fin n →₀ ℕ) (j : Fin n) : 0 < multiWeight α j := by
  have : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  unfold multiWeight; positivity

theorem sum_multiWeight_le (α : Fin n →₀ ℕ) : ∑ j, multiWeight α j ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpos : (0 : ℝ) < (∑ i, α i : ℕ) + n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  simp only [multiWeight, ← Finset.sum_div]
  rw [div_le_one hpos, Finset.sum_add_distrib]
  push_cast
  simp

/-- **The multinomial asymptotics** of the converse of [BDS84, Theorem 5]:
`(α!/|α|!) ∏ⱼ wⱼ^{−αⱼ} ≤ eⁿ ∏ⱼ (αⱼ + 1)`, `wⱼ = (αⱼ + 1)/(|α| + n)`. -/
theorem multinomial_inv_mul_prod_le (α : Fin n →₀ ℕ) :
    (∏ j, ((α j)! : ℝ)) / ((∑ j, α j)! : ℝ) * ∏ j, (multiWeight α j)⁻¹ ^ α j ≤
      Real.exp n * ∏ j, ((α j : ℝ) + 1) := by
  set k := ∑ j, α j
  have hk : (k : ℝ) = ∑ j, (α j : ℝ) := by simp [k]
  have hA : 0 ≤ (k : ℝ) + n := by positivity
  have hw : ∏ j, (multiWeight α j)⁻¹ ^ α j =
      ((k : ℝ) + n) ^ k / ∏ j, ((α j : ℝ) + 1) ^ α j := by
    simp only [multiWeight, inv_div, div_pow, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum]
    rfl
  have h1 : ((k : ℝ) + n) ^ k / (k ! : ℝ) ≤ Real.exp (k + n) :=
    Real.pow_div_factorial_le_exp _ hA k
  have h2 : ∀ j, ((α j)! : ℝ) / ((α j : ℝ) + 1) ^ α j ≤
      ((α j : ℝ) + 1) * Real.exp (-(α j : ℝ)) := fun j => by
    have h := factorial_mul_exp_le (α j)
    have he := Real.exp_pos (α j : ℝ)
    rw [div_le_iff₀ (by positivity), Real.exp_neg]
    calc ((α j)! : ℝ) = ((α j)! : ℝ) * Real.exp (α j) * (Real.exp (α j))⁻¹ := by
          field_simp
      _ ≤ ((α j : ℝ) + 1) ^ (α j + 1) * (Real.exp (α j))⁻¹ :=
          mul_le_mul_of_nonneg_right h (inv_nonneg.2 he.le)
      _ = ((α j : ℝ) + 1) * (Real.exp (α j))⁻¹ * ((α j : ℝ) + 1) ^ α j := by ring
  calc (∏ j, ((α j)! : ℝ)) / (k ! : ℝ) * ∏ j, (multiWeight α j)⁻¹ ^ α j
      = (((k : ℝ) + n) ^ k / (k ! : ℝ)) * ∏ j, (((α j)! : ℝ) / ((α j : ℝ) + 1) ^ α j) := by
        rw [hw, Finset.prod_div_distrib]; ring
    _ ≤ Real.exp (k + n) * ∏ j, (((α j : ℝ) + 1) * Real.exp (-(α j : ℝ))) := by
        refine mul_le_mul h1 (Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => h2 j)
          (Finset.prod_nonneg fun j _ => by positivity) (Real.exp_pos _).le
    _ = Real.exp n * ∏ j, ((α j : ℝ) + 1) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← hk, Real.exp_add,
          Real.exp_neg]
        field_simp

/-- **The weighted multi-index series converges**: `∑_α ∏ⱼ (αⱼ + 1) λ^{|α|} < ∞`, `0 ≤ λ < 1`. -/
theorem summable_prod_add_one_mul_pow {l : ℝ} (hl : 0 ≤ l) (hl1 : l < 1) :
    Summable fun α : Fin n →₀ ℕ => (∏ j, ((α j : ℝ) + 1)) * l ^ (∑ j, α j) := by
  have hs : Summable fun k : ℕ => ((k : ℝ) + 1) * l ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := l)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hl])
    have h2 := summable_geometric_of_lt_one hl hl1
    simpa [add_mul] using h1.add h2
  have hf : ∀ _ : Fin n, HasSum (fun k : ℕ => ((k : ℝ) + 1) * l ^ k)
      (∑' k : ℕ, ((k : ℝ) + 1) * l ^ k) := fun _ => hs.hasSum
  have hn : ∀ _ : Fin n, Summable fun k : ℕ => ‖((k : ℝ) + 1) * l ^ k‖ := fun _ =>
    hs.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (hasSum_finsupp_prod hf hn).2.summable.congr fun α => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- **Moments with multinomial bounds are summable**: if
`g_α ≤ B (α!/|α|!) ∏ⱼ wⱼ^{−αⱼ} λ^{|α|}`, `0 ≤ λ < 1`, then `∑_α g_α < ∞`. -/
theorem summable_of_le_multinomial {g : (Fin n →₀ ℕ) → ℝ} (hg : ∀ α, 0 ≤ g α) {B l : ℝ}
    (hl : 0 ≤ l) (hl1 : l < 1)
    (h : ∀ α, g α ≤ B * ((∏ j, ((α j)! : ℝ)) / ((∑ j, α j)! : ℝ) *
      ∏ j, (multiWeight α j)⁻¹ ^ α j) * l ^ (∑ j, α j)) : Summable g := by
  refine ((summable_prod_add_one_mul_pow hl hl1).mul_left (|B| * Real.exp n)).of_nonneg_of_le hg
    fun α => (h α).trans ?_
  have hQ := multinomial_inv_mul_prod_le α
  have hQ0 : 0 ≤ (∏ j, ((α j)! : ℝ)) / ((∑ j, α j)! : ℝ) * ∏ j, (multiWeight α j)⁻¹ ^ α j :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ =>
      pow_nonneg (inv_nonneg.2 (multiWeight_pos α j).le) _)
  calc B * ((∏ j, ((α j)! : ℝ)) / ((∑ j, α j)! : ℝ) * ∏ j, (multiWeight α j)⁻¹ ^ α j) *
        l ^ (∑ j, α j)
      ≤ |B| * (Real.exp n * ∏ j, ((α j : ℝ) + 1)) * l ^ (∑ j, α j) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_right (le_abs_self B) hQ0).trans
          (mul_le_mul_of_nonneg_left hQ (abs_nonneg B))
    _ = |B| * Real.exp n * ((∏ j, ((α j : ℝ) + 1)) * l ^ (∑ j, α j)) := by ring

end ClassicalAnalysis
