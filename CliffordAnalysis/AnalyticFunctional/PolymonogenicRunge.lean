/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicRungeAnnihilator

/-!
# Runge's theorem for the solutions of `Dᵏ`

[DB80b, §3], in the CK model, the paper's `k` written `k + 1`: `A = Cl_{0,n}`,
`D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}`, `M_k(Ω; A)` is `ckPolymonogenicSet k Ω` and `M_k(K; A)` is
`ckPolymonogenicNhdSet k K`; approximation is uniform on compact sets, in the sup norm of the
coordinates.

## Main results

* `exists_ckAlmansi` — **the decomposition `f = ∑_{s ≤ k} (x₀ˢ/s!) f_s`** of a function
  `(k+1)`-monogenic on an open set, the `f_s` monogenic: `f_k = Dᵏf` and induction.
* `exists_norm_sub_lt_of_isPreconnected_compl` — **[DB80b, Lemma 3.2]**: for `K` compact with
  connected complement, `M_k(ℝ^{m+1}; A)` is uniformly dense in `M_k(K; A)`.
* `forall_ckMeasureIntegralRightCoords_eq_zero_of_ckRunge` — the annihilator form of
  **[DB80b, Lemma 3.3]**: a measure on `K` annihilating `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` annihilates
  `M_k(K; A)`.
* `exists_norm_sub_lt_ckRunge` — **[DB80b, Lemma 3.3]**: `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` is uniformly
  dense in `M_k(K; A)`.
* `exists_norm_sub_lt_ckRunge_of_isOpen` — **[DB80b, Theorem 3.1] (Runge)**, and
  `exists_norm_sub_lt_of_isOpen_isPreconnected_compl` its particular case.
* `exists_norm_sub_lt_ckRunge_of_volume_eq_zero` — **[DB80b, Theorem 3.2]
  (Hartogs–Rosenthal)**.

## The argument

Lemma 3.2 here is not the paper's duality argument with balls and the Fréchet property of
`M_k(B_i; A)`: each `f_s` of the decomposition is a uniform limit on `K` of entire monogenic
functions by Runge's theorem in the CK model (`exists_ck_norm_sub_lt_of_mem_connectedComponentIn`,
no poles being needed), and `(x₀ˢ/s!) h_s` is `(k+1)`-monogenic. Lemma 3.3 is the paper's: a
measure annihilating `𝓡(aᵢ)` has `μ ∗ E_k = 0` on the bounded component `Ωᵢ ∋ aᵢ` of `∁K`
(`eqOn_zero_of_forall_ckRungePoles`), and, annihilating the entire functions, also on the
unbounded one, `E_k(b − ·)`, `|b|` large, being a uniform limit on `K` of entire functions by
Lemma 3.2 applied to a ball; Lemma 3.1 concludes, and the Hahn–Banach and Riesz theorems
(`exists_norm_sub_lt_of_forall_ckMeasure`) give the density.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## The decomposition `f = ∑ (x₀ˢ/s!) f_s` -/

/-- `Dʲ((x₀ᵐ/m!) h) = (x₀^{m−j}/(m−j)!) h` on an open set where `h` is smooth and monogenic,
`j ≤ m`. -/
private theorem ckPointDirac_iterate_ckAxisMonomial_smul_eqOn {W : Set (EuclideanPoint (n + 1))}
    (hW : IsOpen W) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiffOn ℝ ∞ (fun y => 𝔈 n (h y)) W) (hD : EqOn (ckPointDirac h) 0 W) (m : ℕ) :
    ∀ j ≤ m, EqOn (ckPointDirac^[j] fun z => ckAxisMonomial m z • h z)
      (fun z => ckAxisMonomial (m - j) z • h z) W
  | 0, _ => fun _ _ => rfl
  | j + 1, hj => fun y hy => by
    have ih := ckPointDirac_iterate_ckAxisMonomial_smul_eqOn hW hh hD m j (by omega)
    have hev : (ckPointDirac^[j] fun z => ckAxisMonomial m z • h z) =ᶠ[𝓝 y]
        fun z => ckAxisMonomial (m - j - 1 + 1) (z - 0) • h z :=
      Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz => by
        rw [ih hz]
        simp only [sub_zero, show m - j - 1 + 1 = m - j by omega]
    have h2 := (ckPointDirac_iterate_eventuallyEq 1 hev).eq_of_nhds
    simp only [Function.iterate_one] at h2
    rw [Function.iterate_succ_apply', h2]
    have hd := ckPointDirac_ckAxisMonomial_smul (m - j - 1) 0
      ((hh.differentiableOn (by simp) y hy).differentiableAt (hW.mem_nhds hy))
    simp only at hd ⊢
    rw [hd, hD hy, Pi.zero_apply, smul_zero, add_zero, sub_zero, show m - j - 1 = m - (j + 1) by omega]

/-- **The decomposition of a `(k+1)`-monogenic function** in the CK model: on an open `W`, `n ≥ 1`,
`f = ∑_{s ≤ k} (x₀ˢ/s!) f_s` with each `f_s` smooth and monogenic on `W`; `f_k = Dᵏf` and
`f − (x₀ᵏ/k!) f_k` is `k`-monogenic. -/
theorem exists_ckAlmansi (hn : 1 ≤ n) {W : Set (EuclideanPoint (n + 1))} (hW : IsOpen W) (k : ℕ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k W) :
    ∃ F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ s, ContDiffOn ℝ ∞ (fun y => 𝔈 n (F s y)) W ∧ EqOn (ckPointDirac (F s)) 0 W) ∧
        EqOn f (fun x => ∑ s ∈ Finset.range (k + 1), ckAxisMonomial s x • F s x) W := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun _ => f, fun _ => ⟨contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hW hf.1 hf.2,
      hf.2⟩, fun x _ => ?_⟩
    simp
  | succ k ih =>
    have hs := contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hW hf.1 hf.2
    set h := ckPointDirac^[k + 1] f with hhdef
    have hhs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (h y)) W :=
      contDiffOn_infty.2 fun m => contDiffOn_ckPointDirac_iterate (k + 1) hW
        (hs.of_le (by exact_mod_cast le_top))
    have hhD : EqOn (ckPointDirac h) 0 W := fun y hy => by
      rw [hhdef, ← Function.iterate_succ_apply' ckPointDirac (k + 1) f]
      exact hf.2 hy
    have hnh : ContDiffOn ℝ ∞ (fun y => 𝔈 n (-h y)) W := by
      simp only [map_neg]
      exact hhs.neg
    have hnD : EqOn (ckPointDirac fun y => -h y) 0 W := fun y hy => by
      rw [show (fun y => -h y) = fun y => (-1 : ℝ) • h y from funext fun y => by rw [neg_one_smul],
        ckPointDirac_smul ((hhs.differentiableOn (by simp) y hy).differentiableAt
          (hW.mem_nhds hy)) (-1), hhD hy, Pi.zero_apply, smul_zero]
    have hA : ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckAxisMonomial (k + 1) y • -h y)) W := by
      simp only [map_smul]
      exact (contDiff_ckAxisMonomial (k + 1)).contDiffOn.smul hnh
    have hf' : (fun y => f y + ckAxisMonomial (k + 1) y • -h y) ∈ ckPolymonogenicSet k W := by
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [map_add]
        exact (hs.add hA).of_le (by exact_mod_cast le_top)
      · rw [ckPointDirac_iterate_add_eqOn_of_le hW (m := k + 1)
          (hs.of_le (by exact_mod_cast le_top)) (hA.of_le (by exact_mod_cast le_top)) (k + 1) le_rfl hy]
        dsimp only
        rw [ckPointDirac_iterate_ckAxisMonomial_smul_eqOn hW hnh hnD (k + 1) (k + 1) le_rfl hy]
        dsimp only
        rw [Nat.sub_self, ckAxisMonomial_zero, one_smul, ← hhdef, add_neg_cancel, Pi.zero_apply]
    obtain ⟨F, hF, hfF⟩ := ih hf'
    refine ⟨fun s => if s = k + 1 then h else F s, fun s => ?_, fun x hx => ?_⟩
    · by_cases hs' : s = k + 1
      · simp only [hs', ↓reduceIte]
        exact ⟨hhs, hhD⟩
      · simp only [hs', ↓reduceIte]
        exact hF s
    · dsimp only
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl fun s hs' => by
        simp only [show s ≠ k + 1 by rw [Finset.mem_range] at hs'; omega, ↓reduceIte]
        exact rfl]
      have := hfF hx
      simp only at this
      rw [← this, smul_neg]
      abel

/-! ## [DB80b, Lemma 3.2] -/

/-- A compact set with connected complement leaves no bounded hole. -/
theorem not_isBounded_connectedComponentIn_compl {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) {a : EuclideanPoint (n + 1)} (ha : a ∉ K) :
    ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) := by
  rw [hKc.connectedComponentIn ha]
  intro hb
  exact NormedSpace.unbounded_univ ℝ (EuclideanPoint (n + 1))
    (by simpa using hK.isBounded.union hb)

/-- `(x₀ˢ/s!) h ∈ M_k(ℝ^{m+1}; A)` for `h` entire monogenic, `s ≤ k`. -/
theorem ckAxisMonomial_smul_mem_ckPolymonogenicSet_univ (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (h y)) univ) (hD : EqOn (ckPointDirac h) 0 univ) :
    (fun x => ckAxisMonomial s x • h x) ∈ ckPolymonogenicSet k univ := by
  have hsm : ContDiffOn ℝ ∞ (fun y => 𝔈 n (h y)) univ :=
    contDiffOn_of_ckPointDirac_eqOn hn isOpen_univ hh (g := 0)
      (by simpa only [Pi.zero_apply, map_zero] using contDiffOn_const) hD
  refine ⟨?_, fun y _ => ?_⟩
  · simp only [map_smul]
    exact ((contDiff_ckAxisMonomial s).contDiffOn.smul hsm).of_le (by exact_mod_cast le_top)
  · have h0 := ckPointDirac_iterate_ckAxisMonomial_sub_smul_eqOn isOpen_univ hh hD 0 s
    simp only [sub_zero] at h0
    have hz : (ckPointDirac^[s + 1] fun x => ckAxisMonomial s x • h x) = fun _ => 0 :=
      funext fun x => h0 (mem_univ x)
    rw [show k + 1 = (k - s) + (s + 1) by omega, Function.iterate_add_apply, hz,
      ckPointDirac_iterate_zero_fun]
    rfl

/-- **[DB80b, Lemma 3.2]** for `K` compact with no bounded hole: some `g ∈ M_k(ℝ^{m+1}; A)` has
`sup_K |f − g| < ε`. -/
theorem exists_norm_sub_lt_of_not_isBounded (hn : 1 ≤ n) (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hKb : ∀ a ∉ K, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckPolymonogenicSet k univ, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  obtain ⟨W, hW, hKW, hfW⟩ := hf
  obtain ⟨F, hF, hfF⟩ := exists_ckAlmansi hn hW k hfW
  choose M hM using fun s : ℕ => hK.exists_bound_of_continuousOn
    (contDiff_ckAxisMonomial (n := n) s).continuous.continuousOn
  set B := ∑ s ∈ Finset.range (k + 1), (|M s| + 1)
  have hB : 0 < B := Finset.sum_pos (fun s _ => by positivity) Finset.nonempty_range_add_one
  have hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ p ∈ (∅ : Set (EuclideanPoint (n + 1))), p ∈ connectedComponentIn Kᶜ a := fun a ha hb =>
    absurd hb (hKb a ha)
  have happ : ∀ s, ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ 1 (fun y => 𝔈 n (h y)) univ ∧ EqOn (ckPointDirac h) 0 univ ∧
        ∀ x ∈ K, ‖𝔈 n (F s x) - 𝔈 n (h x)‖ < ε / B := fun s => by
    obtain ⟨T, hT, h, h1, hD, happ⟩ := exists_ck_norm_sub_lt_of_mem_connectedComponentIn hn hK hS
      hW hKW ((hF s).1.of_le (by exact_mod_cast le_top)) (hF s).2 (div_pos hε hB)
    have hT0 : (T : Set (EuclideanPoint (n + 1)))ᶜ = univ := by
      rw [Set.subset_empty_iff.1 hT, compl_empty]
    rw [hT0] at h1 hD
    exact ⟨h, h1, hD, happ⟩
  choose h hh hhD hhK using happ
  refine ⟨fun x => ∑ s ∈ Finset.range (k + 1), ckAxisMonomial s x • h s x, ?_, fun x hx => ?_⟩
  · have hmem := Finset.sum_induction (fun s x => ckAxisMonomial s x • h s x)
      (· ∈ ckPolymonogenicSet k univ) (fun f g hf hg => add_mem_ckPolymonogenicSet isOpen_univ hf hg)
      (zero_mem_ckPolymonogenicSet k univ) fun s hs =>
        ckAxisMonomial_smul_mem_ckPolymonogenicSet_univ hn
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)) (hh s) (hhD s)
    convert hmem using 1
    funext x
    rw [Finset.sum_apply]
  · rw [hfF (hKW hx), map_sum, map_sum, ← Finset.sum_sub_distrib]
    simp only [map_smul, ← smul_sub]
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ s ∈ Finset.range (k + 1), ‖ckAxisMonomial s x • (𝔈 n (F s x) - 𝔈 n (h s x))‖
        < ∑ s ∈ Finset.range (k + 1), (|M s| + 1) * (ε / B) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one fun s _ => ?_
          rw [norm_smul]
          have h1 : ‖ckAxisMonomial s x‖ ≤ |M s| + 1 := (hM s x hx).trans (by
            linarith [le_abs_self (M s)])
          calc ‖ckAxisMonomial s x‖ * ‖𝔈 n (F s x) - 𝔈 n (h s x)‖
              ≤ (|M s| + 1) * ‖𝔈 n (F s x) - 𝔈 n (h s x)‖ := by gcongr
            _ < (|M s| + 1) * (ε / B) := by gcongr; exact hhK s x hx
      _ = ε := by rw [← Finset.sum_mul, mul_div_cancel₀ _ hB.ne']

/-- **[DB80b, Lemma 3.2], p. 203**: let `K ⊆ ℝ^{m+1}` be compact with connected complement,
`f ∈ M_k(K; A)` and `ε > 0`; then some `g ∈ M_k(ℝ^{m+1}; A)` has `sup_K |f − g| < ε`:
`M_k(ℝ^{m+1}; A)` is uniformly dense in `M_k(K; A)`. -/
theorem exists_norm_sub_lt_of_isPreconnected_compl (hn : 1 ≤ n) (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckPolymonogenicSet k univ, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε :=
  exists_norm_sub_lt_of_not_isBounded hn k hK
    (fun _ ha => not_isBounded_connectedComponentIn_compl hK hKc ha) hf hε

/-- The complement of a closed ball about `0` has no bounded component: through `b` it contains the
ray `t ↦ t b`, `t ≥ 1`. -/
theorem not_isBounded_connectedComponentIn_compl_closedBall {R : ℝ} (hR : 0 ≤ R)
    {b : EuclideanPoint (n + 1)} (hb : b ∉ closedBall 0 R) :
    ¬ Bornology.IsBounded (connectedComponentIn (closedBall 0 R)ᶜ b) := by
  have hbR : R < ‖b‖ := by simpa using hb
  have hb0 : 0 < ‖b‖ := hR.trans_lt hbR
  set L := (fun t : ℝ => t • b) '' Ici 1
  have hL : L ⊆ connectedComponentIn (closedBall 0 R)ᶜ b := by
    refine (isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn)
      |>.subset_connectedComponentIn ⟨1, mem_Ici.2 le_rfl, one_smul ℝ b⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (1 : ℝ) ≤ t := ht
    show t • b ∈ (closedBall 0 R)ᶜ
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, norm_smul, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le ht')]
    nlinarith
  intro hbd
  obtain ⟨M, hM⟩ := (hbd.subset hL).subset_closedBall 0
  have h1 := hM ⟨(|M| + 1) / ‖b‖ + 1, by
    simp only [mem_Ici]
    have : 0 ≤ (|M| + 1) / ‖b‖ := by positivity
    linarith, rfl⟩
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h1
  have : (|M| + 1) / ‖b‖ * ‖b‖ = |M| + 1 := div_mul_cancel₀ _ hb0.ne'
  nlinarith [le_abs_self M]

/-! ## `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` -/

/-- **`𝓡*(P) = sp_A 𝓡(P)`** [DB80b, pp. 206–207]: the finite right `A`-linear combinations of
elements of the `𝓡(p)`, `p ∈ P`. -/
def ckRungePoleSpan (k : ℕ) (P : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {g | ∃ (N : ℕ) (h : Fin N → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (c : Fin N → EuclideanCliffordAlgebra n), (∀ i, ∃ p ∈ P, h i ∈ ckRungePoles k p) ∧
      g = fun x => ∑ i, h i x * c i}

/-- **`M_k(ℝ^{m+1}; A) ⊕ 𝓡*(P)`** [DB80b, p. 206]. -/
def ckRungeApproximants (k : ℕ) (P : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {g | ∃ e ∈ ckPolymonogenicSet k univ, ∃ r ∈ ckRungePoleSpan k P, g = fun x => e x + r x}

theorem zero_mem_ckRungePoleSpan (k : ℕ) (P : Set (EuclideanPoint (n + 1))) :
    (fun _ => 0) ∈ ckRungePoleSpan k P :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem add_mem_ckRungePoleSpan {k : ℕ} {P : Set (EuclideanPoint (n + 1))}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRungePoleSpan k P)
    (hg : g ∈ ckRungePoleSpan k P) : (fun x => f x + g x) ∈ ckRungePoleSpan k P := by
  obtain ⟨N₁, h₁, c₁, hh₁, rfl⟩ := hf
  obtain ⟨N₂, h₂, c₂, hh₂, rfl⟩ := hg
  refine ⟨N₁ + N₂, Fin.append h₁ h₂, Fin.append c₁ c₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hh₁ i
    · simpa using hh₂ i
  · funext x
    rw [Fin.sum_univ_add]
    simp

theorem mul_const_mem_ckRungePoleSpan {k : ℕ} {P : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRungePoleSpan k P)
    (a : EuclideanCliffordAlgebra n) : (fun x => f x * a) ∈ ckRungePoleSpan k P := by
  obtain ⟨N, h, c, hh, rfl⟩ := hf
  exact ⟨N, h, fun i => c i * a, hh, funext fun x => by simp [Finset.sum_mul, mul_assoc]⟩

theorem mem_ckRungePoleSpan_of_mem {k : ℕ} {P : Set (EuclideanPoint (n + 1))}
    {p : EuclideanPoint (n + 1)} (hp : p ∈ P) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : h ∈ ckRungePoles k p) : h ∈ ckRungePoleSpan k P :=
  ⟨1, fun _ => h, fun _ => 1, fun _ => ⟨p, hp, hh⟩, by simp⟩

/-- **The elements of `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(P)` have their singularities (`(k)`-poles) in `P`**
[DB80b, p. 206]: they are `(k)`-monogenic and smooth off `P`, `P` closed. -/
theorem mem_ckPolymonogenicSet_of_mem_ckRungeApproximants (hn : 1 ≤ n) {k : ℕ}
    {P : Set (EuclideanPoint (n + 1))} (hP : IsClosed P)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hg : g ∈ ckRungeApproximants k P) :
    g ∈ ckPolymonogenicSet k Pᶜ ∧ ContDiffOn ℝ ∞ (fun x => 𝔈 n (g x)) Pᶜ := by
  obtain ⟨e, he, r, ⟨N, h, c, hh, rfl⟩, rfl⟩ := hg
  have hU : IsOpen Pᶜ := hP.isOpen_compl
  have hsub : ∀ i, Pᶜ ⊆ ({(hh i).choose}ᶜ : Set (EuclideanPoint (n + 1))) := fun i x hx hxp =>
    hx ((mem_singleton_iff.1 hxp) ▸ (hh i).choose_spec.1)
  have hi : ∀ i, (fun x => h i x * c i) ∈ ckPolymonogenicSet k Pᶜ := fun i =>
    let hm := (mem_ckPolymonogenicSet_of_mem_ckRungePoles hn (hh i).choose_spec.2).1
    mul_const_mem_ckPolymonogenicSet hU ⟨hm.1.mono (hsub i), hm.2.mono (hsub i)⟩ (c i)
  have hsum : (fun x => ∑ i, h i x * c i) ∈ ckPolymonogenicSet k Pᶜ := by
    have := Finset.sum_induction (fun i x => h i x * c i) (· ∈ ckPolymonogenicSet k Pᶜ)
      (fun f g hf hg => add_mem_ckPolymonogenicSet hU hf hg) (zero_mem_ckPolymonogenicSet k _)
      (s := Finset.univ) fun i _ => hi i
    convert this using 1
    funext x
    rw [Finset.sum_apply]
  have he' : e ∈ ckPolymonogenicSet k Pᶜ := ⟨he.1.mono (subset_univ _), he.2.mono (subset_univ _)⟩
  have hg := add_mem_ckPolymonogenicSet hU he' hsum
  refine ⟨hg, contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hU hg.1 hg.2⟩

/-- The elements of `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(P)`, `P` off `K`, have coordinates continuous on `K`. -/
theorem continuousOn_of_mem_ckRungeApproximants (hn : 1 ≤ n) {k : ℕ}
    {P K : Set (EuclideanPoint (n + 1))} (hPK : P ⊆ Kᶜ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hg : g ∈ ckRungeApproximants k P) :
    ContinuousOn (fun x => 𝔈 n (g x)) K := by
  obtain ⟨e, he, r, ⟨N, h, c, hh, rfl⟩, rfl⟩ := hg
  simp only [map_add, map_sum]
  refine (he.1.continuousOn.mono (subset_univ _)).add (continuousOn_finsetSum _ fun i _ => ?_)
  obtain ⟨p, hp, hhp⟩ := hh i
  have hc := (mem_ckPolymonogenicSet_of_mem_ckRungePoles hn hhp).2.continuousOn.mono
    (fun x hx hxp => hPK hp ((mem_singleton_iff.1 hxp) ▸ hx))
  simp only [← cliffordCoordMulRight_apply]
  exact (cliffordCoordMulRight _).continuous.comp_continuousOn hc

/-! ## [DB80b, Lemma 3.3] -/

section Lemma33

variable {μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1))}
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}

/-- A measure annihilating functions arbitrarily close to `f` on `K` annihilates `f`. -/
private theorem ckMeasureIntegralRightCoords_eq_zero_of_approx (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K)
    (happ : ∀ ε > 0, ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContinuousOn (fun x => 𝔈 n (g x)) K ∧ ckMeasureIntegralRightCoords μp μm g = 0 ∧
        ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε) :
    ckMeasureIntegralRightCoords μp μm f = 0 := by
  obtain ⟨C₀, hC₀, hC⟩ := norm_ckMeasureIntegralRightCoords_le μp μm hKs
  by_contra h0
  have hpos : 0 < ‖ckMeasureIntegralRightCoords μp μm f‖ := norm_pos_iff.2 h0
  set ε := ‖ckMeasureIntegralRightCoords μp μm f‖ / (2 * (C₀ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨g, hg, hg0, hfg⟩ := happ ε hε
  have hsplit : ckMeasureIntegralRightCoords μp μm f =
      ckMeasureIntegralRightCoords μp μm (fun x => f x - g x) +
        ckMeasureIntegralRightCoords μp μm g := by
    have hd : ContinuousOn (fun x => 𝔈 n (f x - g x)) K := by
      simp only [map_sub]
      exact hf.sub hg
    rw [← ckMeasureIntegralRightCoords_add μp μm
      (fun s => integrable_monomial_mul_of_continuousOn hK (hKs s).1 hd s)
      (fun s => integrable_monomial_mul_of_continuousOn hK (hKs s).2 hd s)
      (fun s => integrable_monomial_mul_of_continuousOn hK (hKs s).1 hg s)
      (fun s => integrable_monomial_mul_of_continuousOn hK (hKs s).2 hg s)]
    simp only [sub_add_cancel]
  have hI : ckMeasureIntegralRightCoords μp μm f =
      ckMeasureIntegralRightCoords μp μm (fun x => f x - g x) := by
    rw [hsplit, hg0, add_zero]
  have hle := hC (fun x => f x - g x) ε hε.le fun y hy => by
    rw [map_sub]
    exact (hfg y hy).le
  rw [← hI] at hle
  have hlt : C₀ * ε < ‖ckMeasureIntegralRightCoords μp μm f‖ := by
    rw [show ε = ‖ckMeasureIntegralRightCoords μp μm f‖ / (2 * (C₀ + 1)) from rfl,
      mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- A measure on `K ⊆ B̄(0, R)` annihilating `M_k(ℝ^{m+1}; A)` annihilates `M_k(B̄(0, R); A)`
(Lemma 3.2 on the ball). -/
private theorem ckMeasureIntegralRightCoords_eq_zero_closedBall (hn : 1 ≤ n) (k : ℕ)
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {R : ℝ} (hR : 0 ≤ R)
    (hKR : K ⊆ closedBall 0 R)
    (hent : ∀ g ∈ ckPolymonogenicSet k univ, ckMeasureIntegralRightCoords μp μm g = 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicNhdSet k (closedBall 0 R)) :
    ckMeasureIntegralRightCoords μp μm f = 0 := by
  obtain ⟨W, hW, hBW, hfW⟩ := hf
  refine ckMeasureIntegralRightCoords_eq_zero_of_approx hK hKs
    (hfW.1.continuousOn.mono (hKR.trans hBW)) fun ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := exists_norm_sub_lt_of_not_isBounded hn k (isCompact_closedBall 0 R)
    (fun b hb => not_isBounded_connectedComponentIn_compl_closedBall hR hb) ⟨W, hW, hBW, hfW⟩ hε
  exact ⟨g, hg.1.continuousOn.mono (subset_univ _), hent g hg, fun x hx => hfg x (hKR hx)⟩

/-- **[DB80b, Lemma 3.3], p. 206**, the annihilator form proved there: if `μ`, carried by the
compact `K`, annihilates `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(P)`, `P` meeting each bounded component of `∁K`,
then `μ` annihilates `M_k(K; A)`: `μ ∗ E_k = 0` on each bounded component `Ωᵢ` by analytic
continuation from `aᵢ ∈ P ∩ Ωᵢ`, and on the unbounded one from a point outside a ball
`B̄(0, R) ⊇ K`, near which the elements of `𝓡(b)` lie in `M_k(B̄(0, R); A)`; then Lemma 3.1. -/
theorem forall_ckMeasureIntegralRightCoords_eq_zero_of_ckRungeApproximants (hn : 1 ≤ n) (k : ℕ)
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {P : Set (EuclideanPoint (n + 1))}
    (hP : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ P, p ∈ connectedComponentIn Kᶜ b)
    (hann : ∀ g ∈ ckRungeApproximants k P, ckMeasureIntegralRightCoords μp μm g = 0) :
    ∀ f ∈ ckPolymonogenicNhdSet k K, ckMeasureIntegralRightCoords μp μm f = 0 := by
  have hent : ∀ g ∈ ckPolymonogenicSet k univ, ckMeasureIntegralRightCoords μp μm g = 0 :=
    fun g hg => hann _ ⟨g, hg, _, zero_mem_ckRungePoleSpan k P, by simp⟩
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hKR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  intro f hf
  refine ckMeasureIntegralRightCoords_eq_zero_of_eqOn μp μm k hK hKs (fun b hb => ?_) hf
  have hC := isPreconnected_connectedComponentIn (F := Kᶜ) (x := b)
  have hCK : connectedComponentIn Kᶜ b ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hbC := mem_connectedComponentIn (show b ∈ Kᶜ from hb)
  by_cases hbd : Bornology.IsBounded (connectedComponentIn Kᶜ b)
  · obtain ⟨p, hpP, hpC⟩ := hP b hb hbd
    exact eqOn_zero_of_forall_ckRungePoles hn k hK hKs hC hCK hpC
      (fun h hh => hann h ⟨0, zero_mem_ckPolymonogenicSet k univ, h,
        mem_ckRungePoleSpan_of_mem hpP hh, by simp⟩) hbC
  · obtain ⟨c, hcC, hcR⟩ : ∃ c ∈ connectedComponentIn Kᶜ b, c ∉ closedBall 0 R := by
      by_contra hall
      push Not at hall
      exact hbd ((isBounded_closedBall (x := (0 : EuclideanPoint (n + 1))) (r := R)).subset hall)
    refine eqOn_zero_of_forall_ckRungePoles hn k hK hKs hC hCK hcC (fun h hh => ?_) hbC
    have hm := (mem_ckPolymonogenicSet_of_mem_ckRungePoles hn hh).1
    exact ckMeasureIntegralRightCoords_eq_zero_closedBall hn k hK hKs hR hKR hent
      ⟨{c}ᶜ, isOpen_compl_singleton, fun x hx hxc => hcR ((mem_singleton_iff.1 hxc) ▸ hx), hm⟩

end Lemma33

/-- **[DB80b, Lemma 3.3], p. 206**: if `K ⊆ ℝ^{m+1}` is compact and `a ⊆ ∁K` has a point in each
bounded component of `∁K`, then `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` is uniformly dense in `M_k(K; A)`. -/
theorem exists_norm_sub_lt_ckRunge (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  obtain ⟨W, hW, hKW, hfW⟩ := hf
  refine exists_norm_sub_lt_of_forall_ckMeasure hK (S := ckRungeApproximants k a)
    ⟨_, zero_mem_ckPolymonogenicSet k univ, _, zero_mem_ckRungePoleSpan k a, by simp⟩
    (fun f ⟨e₁, he₁, r₁, hr₁, hf₁⟩ g ⟨e₂, he₂, r₂, hr₂, hg₂⟩ =>
      ⟨_, add_mem_ckPolymonogenicSet isOpen_univ he₁ he₂, _, add_mem_ckRungePoleSpan hr₁ hr₂, by
        subst hf₁ hg₂; funext x; simp only; abel⟩)
    (fun f ⟨e, he, r, hr, hf⟩ c => ⟨_, mul_const_mem_ckPolymonogenicSet isOpen_univ he c, _,
      mul_const_mem_ckRungePoleSpan hr c, by subst hf; funext x; simp only; rw [add_mul]⟩)
    (fun g hg => continuousOn_of_mem_ckRungeApproximants hn haK hg)
    (hfW.1.continuousOn.mono hKW) (fun μp μm hp hm hKs hann => ?_) hε
  exact forall_ckMeasureIntegralRightCoords_eq_zero_of_ckRungeApproximants hn k hK hKs ha hann f
    ⟨W, hW, hKW, hfW⟩

/-! ## [DB80b, Theorem 3.1] -/

/-- **[DB80b, Theorem 3.1] (Runge), p. 207**: let `Ω ⊆ ℝ^{m+1}` be open and `α ⊆ ∁Ω` have a point
in each component of `∁Ω`. Then `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(α)` is dense in `M_k(Ω; A)` for the topology
of uniform compact convergence: on each compact `L ⊆ Ω`, `f ∈ M_k(Ω; A)` is within `ε` of an
element of `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(α)`. -/
theorem exists_norm_sub_lt_ckRunge_of_isOpen (hn : 1 ≤ n) (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {α : Set (EuclideanPoint (n + 1))}
    (hαΩ : α ⊆ Ωᶜ) (hα : ∀ p ∉ Ω, ∃ a ∈ α, a ∈ connectedComponentIn Ωᶜ p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  obtain ⟨K', hK', hLK', hK'Ω, hholes⟩ :=
    exists_isCompact_superset_forall_isBounded_euclideanPoint hL hΩ hLΩ
  have hαK' : α ⊆ K'ᶜ := fun x hx hxK => hαΩ hx (hK'Ω hxK)
  obtain ⟨g, hg, hfg⟩ := exists_norm_sub_lt_ckRunge hn k hK' hαK' (fun b hb hbd => by
    obtain ⟨p, hpΩ, hpC⟩ := hholes b hb hbd
    obtain ⟨a, haα, haC⟩ := hα p hpΩ
    refine ⟨a, haα, ?_⟩
    rw [connectedComponentIn_eq hpC]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 hK'Ω) haC) ⟨Ω, hΩ, hK'Ω, hf⟩ hε
  exact ⟨g, hg, fun x hx => hfg x (hLK' hx)⟩

/-- **[DB80b, Theorem 3.1], "in particular", p. 207**: if `∁Ω` is connected and unbounded,
`M_k(ℝ^{m+1}; A)` is dense in `M_k(Ω; A)`. -/
theorem exists_norm_sub_lt_of_isOpen_isPreconnected_compl (hn : 1 ≤ n) (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ωᶜ)
    (hΩu : ¬ Bornology.IsBounded Ωᶜ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckPolymonogenicSet k univ, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  obtain ⟨K', hK', hLK', hK'Ω, hholes⟩ :=
    exists_isCompact_superset_forall_isBounded_euclideanPoint hL hΩ hLΩ
  obtain ⟨g, hg, hfg⟩ := exists_norm_sub_lt_of_not_isBounded hn k hK' (fun b hb hbd => by
    obtain ⟨p, hpΩ, hpC⟩ := hholes b hb hbd
    refine hΩu (hbd.subset ?_)
    have h1 : connectedComponentIn Ωᶜ p ⊆ connectedComponentIn K'ᶜ p :=
      connectedComponentIn_mono _ (compl_subset_compl.2 hK'Ω)
    rwa [hΩc.connectedComponentIn hpΩ, ← connectedComponentIn_eq hpC] at h1) ⟨Ω, hΩ, hK'Ω, hf⟩ hε
  exact ⟨g, hg, fun x hx => hfg x (hLK' hx)⟩

/-! ## [DB80b, Theorem 3.2] -/

/-- **[DB80b, Theorem 3.2] (Hartogs–Rosenthal), p. 207**: let `K ⊆ ℝ^{m+1}` be compact of Lebesgue
measure zero and `a ⊆ ∁K` have a point in each bounded component of `∁K`. Then
`M_k(ℝ^{m+1}; A) ⊕ 𝓡*(a)` is uniformly dense in `C₀(K; A)`: a measure annihilating it annihilates
`M_k(K; A)` (Lemma 3.3), so `μ ∗ E_k = 0` off `K` (Lemma 3.1), almost everywhere, and `μ = 0`
[DB79, Theorem 4.3]. -/
theorem exists_norm_sub_lt_ckRunge_of_volume_eq_zero (hn : 1 ≤ n) (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hK0 : volume K = 0)
    {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckRungeApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  refine exists_norm_sub_lt_of_forall_ckMeasure hK (S := ckRungeApproximants k a)
    ⟨_, zero_mem_ckPolymonogenicSet k univ, _, zero_mem_ckRungePoleSpan k a, by simp⟩
    (fun f ⟨e₁, he₁, r₁, hr₁, hf₁⟩ g ⟨e₂, he₂, r₂, hr₂, hg₂⟩ =>
      ⟨_, add_mem_ckPolymonogenicSet isOpen_univ he₁ he₂, _, add_mem_ckRungePoleSpan hr₁ hr₂, by
        subst hf₁ hg₂; funext x; simp only; abel⟩)
    (fun f ⟨e, he, r, hr, hf⟩ c => ⟨_, mul_const_mem_ckPolymonogenicSet isOpen_univ he c, _,
      mul_const_mem_ckRungePoleSpan hr c, by subst hf; funext x; simp only; rw [add_mul]⟩)
    (fun g hg => continuousOn_of_mem_ckRungeApproximants hn haK hg) hf
    (fun μp μm hp hm hKs hann => ?_) hε
  have h31 := (forall_ckMeasureIntegralRightCoords_eq_zero_iff μp μm k hK hKs).1
    (forall_ckMeasureIntegralRightCoords_eq_zero_of_ckRungeApproximants hn k hK hKs ha hann)
  have hae : ∀ᵐ x, ckCauchyTransformRightCoords k μp μm x = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hK0] with x hx using h31 x hx
  have hμ := (eq_iff_ae_ckCauchyTransformRight_eq_zero k μp μm ⟨K, hK, hKs⟩).2 hae
  simp [ckMeasureIntegralRightCoords, hμ]

end CliffordAnalysis
