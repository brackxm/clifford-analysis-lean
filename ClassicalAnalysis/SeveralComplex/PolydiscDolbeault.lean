/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.DbarForms
public import ClassicalAnalysis.Calculus.PolydiscCauchy

/-!
# The Dolbeault–Grothendieck lemma on polydiscs

The third step of the `∂̄`-problem, its second part: **the Dolbeault–Grothendieck lemma**
(Hörmander, *An Introduction to Complex Analysis in Several Variables*, Theorem 2.3.3) on a smaller
polydisc. For an open polydisc `D = ∏ⱼ B(cⱼ, Rⱼ)` of `ℂⁿ` and radii `0 < R'ⱼ < Rⱼ`, a smooth
`∂̄`-closed form `f` on `D` without a component of degree `0` is `∂̄u` on `D' = ∏ⱼ B(cⱼ, R'ⱼ)` for a
form `u` smooth on `ℂⁿ`.

The proof is Hörmander's induction on the largest `k` such that `dz̄ₖ` occurs in `f`. Write
`f = dz̄ₖ ∧ g + h` with `g`, `h` free of `dz̄ₖ, …, dz̄_{n−1}`; `∂̄f = 0` makes the coefficients of
`f` holomorphic in `zⱼ`, `j > k` (`partialDbar_eq_zero_of_dbarForm_eq_zero`). With a product cutoff
`χ = ∏ⱼ φⱼ(zⱼ)`, `1` on a middle polydisc `Dₘ` and supported in `D`, the one-variable Cauchy transform
in `zₖ`, `u₁_I = (−1)^{#I} Tₖ(χ f_{I ∪ k})`, has `∂̄ₖu₁_I = (−1)^{#I} f_{I ∪ k}` and `∂̄ⱼu₁_I = 0`
for `j > k` on `Dₘ`, so `f − ∂̄u₁` is free of `dz̄ₖ, …` on `Dₘ`; truncated to the coefficients free of
them it is a global smooth form, `∂̄`-closed on `Dₘ`, and the induction applies to it on `Dₘ ⊇ D'`.

* `polydiscCutoff` — the product cutoff, smooth, compactly supported, `1` on the inner closed
  polydisc, `∂̄ⱼχ = 0` where `zⱼ` is in the inner disc (`partialDbar_polydiscCutoff`);
* `exists_dbarForm_eq_of_le_eq_zero` — the induction;
* `exists_dbarForm_eq_on_polydisc` — **the lemma for forms smooth on `ℂⁿ`** and `∂̄`-closed on `D`;
* `exists_dbarForm_eq_on_smaller_polydisc` — **the lemma for forms smooth on `D`**, through a
  cutoff.

The passage to `D` itself (exhaustion of `D` by smaller polydiscs, corrected by `∂̄` of a solution in
lower degree for `q ≥ 2`, by Runge approximation on polydiscs for `q = 1`) is `PolydiscExhaustion`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set
open scoped ContDiff

namespace ClassicalAnalysis.SeveralComplex

variable {n : ℕ}

theorem mem_openPolydisc {c z : Fin n → ℂ} {R : Fin n → ℝ} :
    z ∈ openPolydisc c R ↔ ∀ j, z j ∈ ball (c j) (R j) := by
  simp [openPolydisc]

theorem isOpen_openPolydisc (c : Fin n → ℂ) (R : Fin n → ℝ) : IsOpen (openPolydisc c R) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_ball

theorem openPolydisc_mono {c : Fin n → ℂ} {R R' : Fin n → ℝ} (h : ∀ j, R' j ≤ R j) :
    openPolydisc c R' ⊆ openPolydisc c R := fun _ hz =>
  mem_openPolydisc.2 fun j => ball_subset_ball (h j) (mem_openPolydisc.1 hz j)

/-! ## The product cutoff -/

/-- **The product cutoff** `χ(z) = ∏ⱼ φⱼ(zⱼ)` of bump functions `φⱼ` about `cⱼ`. -/
def polydiscCutoff (c : Fin n → ℂ) (φ : ∀ j, ContDiffBump (c j)) (z : Fin n → ℂ) : ℂ :=
  ∏ j, ((φ j) (z j) : ℂ)

theorem contDiff_polydiscCutoff (c : Fin n → ℂ) (φ : ∀ j, ContDiffBump (c j)) :
    ContDiff ℝ ∞ (polydiscCutoff c φ) :=
  contDiff_prod fun j _ => Complex.ofRealCLM.contDiff.comp ((φ j).contDiff.comp (contDiff_apply ℝ (fun _ : Fin n => ℂ) j))

theorem polydiscCutoff_eq_zero (c : Fin n → ℂ) (φ : ∀ j, ContDiffBump (c j)) {z : Fin n → ℂ}
    {j : Fin n} (hz : (φ j).rOut ≤ dist (z j) (c j)) : polydiscCutoff c φ z = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (by simp [(φ j).zero_of_le_dist hz])

theorem polydiscCutoff_eq_one (c : Fin n → ℂ) (φ : ∀ j, ContDiffBump (c j)) {z : Fin n → ℂ}
    (hz : ∀ j, z j ∈ closedBall (c j) (φ j).rIn) : polydiscCutoff c φ z = 1 :=
  Finset.prod_eq_one fun j _ => by simp [(φ j).one_of_mem_closedBall (hz j)]

theorem mem_openPolydisc_of_polydiscCutoff_ne_zero (c : Fin n → ℂ) (φ : ∀ j, ContDiffBump (c j))
    {z : Fin n → ℂ} (hz : polydiscCutoff c φ z ≠ 0) : z ∈ openPolydisc c fun j => (φ j).rOut :=
  mem_openPolydisc.2 fun j => by
    by_contra h
    exact hz (polydiscCutoff_eq_zero c φ (not_lt.1 h))

theorem hasCompactSupport_polydiscCutoff (c : Fin n → ℂ) (φ : ∀ j, ContDiffBump (c j)) :
    HasCompactSupport (polydiscCutoff c φ) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun j => isCompact_closedBall (c j) (φ j).rOut)
    fun z hz => ?_
  simp only [mem_univ_pi, not_forall, mem_closedBall, not_le] at hz
  obtain ⟨j, hj⟩ := hz
  exact polydiscCutoff_eq_zero c φ hj.le

/-- `∂̄ⱼχ = 0` where `zⱼ` is in the inner disc of `φⱼ`. -/
theorem partialDbar_polydiscCutoff (c : Fin n → ℂ) (φ : ∀ j, ContDiffBump (c j)) {z : Fin n → ℂ}
    {j : Fin n} (hz : z j ∈ ball (c j) (φ j).rIn) : partialDbar (polydiscCutoff c φ) j z = 0 := by
  have hd : DifferentiableAt ℝ (polydiscCutoff c φ) (z + (0 : ℂ) • Pi.single j (1 : ℂ)) :=
    (contDiff_polydiscCutoff c φ).differentiable (by simp) _
  have h := wirtingerDbar_comp_line j z 0 hd
  simp only [zero_smul, add_zero] at h
  rw [← h, wirtingerDbar]
  have hev : (fun x : ℂ => polydiscCutoff c φ (z + x • Pi.single j (1 : ℂ))) =ᶠ[𝓝 0]
      fun _ => polydiscCutoff c φ z := by
    have hU : {x : ℂ | z j + x ∈ ball (c j) (φ j).rIn} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_ball.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hz)
    filter_upwards [hU] with x hx
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [(φ i).one_of_mem_closedBall (ball_subset_closedBall hx),
        (φ i).one_of_mem_closedBall (ball_subset_closedBall hz)]
    · simp [hij]
  rw [hev.fderiv_eq]
  simp

/-! ## The induction -/

/-- The coefficients of a `∂̄`-closed form free of `dz̄ⱼ`, `j ≥ k`, are holomorphic in `zⱼ`,
`j ≥ k`. -/
theorem partialDbar_eq_zero_of_dbarForm_eq_zero {f : DbarForm n} {k : ℕ}
    (hk : ∀ K, ∀ i ∈ K, k ≤ i.val → f K = 0) {U : Set (Fin n → ℂ)}
    (hcl : ∀ K, EqOn (dbarForm f K) 0 U) {j : Fin n} (hj : k ≤ j.val) (L : Finset (Fin n))
    {y : Fin n → ℂ} (hy : y ∈ U) : partialDbar (f L) j y = 0 := by
  by_cases hjL : j ∈ L
  · rw [hk L j hjL hj]
    simp [partialDbar]
  · have h := hcl (insert j L) hy
    simp only [dbarForm, Pi.zero_apply] at h
    rw [Finset.sum_insert hjL, Finset.erase_insert hjL] at h
    rw [Finset.sum_eq_zero (fun i hi => ?_), add_zero] at h
    · exact (mul_eq_zero.1 h).resolve_left (koszulSign_ne_zero _ _)
    · have hij : j ≠ i := fun h => hjL (h ▸ hi)
      rw [hk ((insert j L).erase i) j (Finset.mem_erase.2 ⟨hij, Finset.mem_insert_self _ _⟩) hj]
      simp [partialDbar]

theorem dbarForm_zero (K : Finset (Fin n)) (z : Fin n → ℂ) :
    dbarForm (fun _ _ => (0 : ℂ)) K z = 0 := by
  simp [dbarForm, partialDbar]

/-- A Cauchy transform in `zₖ` vanishes where its integrand vanishes on the whole line. -/
theorem coordCauchyTransform_eq_zero_of_line {g : (Fin n → ℂ) → ℂ} {k : Fin n} {z : Fin n → ℂ}
    (h : ∀ w : ℂ, g (z - w • Pi.single k (1 : ℂ)) = 0) : coordCauchyTransform k g z = 0 := by
  simp [coordCauchyTransform, h]

/-- **The induction of the Dolbeault–Grothendieck lemma**: on the largest `k` with `dz̄ₖ` in `f`.
The solution is free of `dz̄ⱼ`, `j ≥ k`, and its coefficients are holomorphic in `zⱼ`, `j ≥ k`, on
the smaller polydisc. -/
theorem exists_dbarForm_eq_of_le_eq_zero (c : Fin n → ℂ) (k : ℕ) :
    ∀ (R R' : Fin n → ℝ) (f : DbarForm n), (∀ i, 0 < R' i) → (∀ i, R' i < R i) →
      (∀ K, ContDiff ℝ ∞ (f K)) → f ∅ = 0 → (∀ K, ∀ i ∈ K, k ≤ i.val → f K = 0) →
      (∀ K, EqOn (dbarForm f K) 0 (openPolydisc c R)) →
      ∃ u : DbarForm n, (∀ K, ContDiff ℝ ∞ (u K)) ∧
        (∀ K, EqOn (dbarForm u K) (f K) (openPolydisc c R')) ∧
        (∀ K, ∀ i ∈ K, k ≤ i.val → u K = 0) ∧
        ∀ K (j : Fin n), k ≤ j.val → ∀ z ∈ openPolydisc c R', partialDbar (u K) j z = 0 := by
  classical
  induction k with
  | zero =>
    intro R R' f _ _ _ hf0 hk _
    refine ⟨fun _ _ => 0, fun _ => contDiff_const, fun K z _ => ?_, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => by simp [partialDbar]⟩
    rw [dbarForm_zero]
    rcases K.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [hf0]; rfl
    · rw [hk K i hi (Nat.zero_le _)]; rfl
  | succ k ih =>
    intro R R' f hR' hRR hf hf0 hk hcl
    by_cases hkn : n ≤ k
    · obtain ⟨u, hu, hdu, hfree, hhol⟩ :=
        ih R R' f hR' hRR hf hf0 (fun K i _ hi => absurd i.2 (by omega)) hcl
      exact ⟨u, hu, hdu, fun K i hi hki => hfree K i hi (by omega),
        fun K j hj => hhol K j (by omega)⟩
    push Not at hkn
    set kk : Fin n := ⟨k, hkn⟩
    set Rm : Fin n → ℝ := fun i => (R i + R' i) / 2
    have hRm' : ∀ i, R' i < Rm i := fun i => by simp only [Rm]; linarith [hRR i]
    have hRmR : ∀ i, Rm i < R i := fun i => by simp only [Rm]; linarith [hRR i]
    have hRm0 : ∀ i, 0 < Rm i := fun i => (hR' i).trans (hRm' i)
    set φ : ∀ j, ContDiffBump (c j) := fun j => ⟨Rm j, R j, hRm0 j, hRmR j⟩
    set χ := polydiscCutoff c φ
    have hχ : ContDiff ℝ ∞ χ := contDiff_polydiscCutoff c φ
    have hχ1 : ∀ z ∈ openPolydisc c Rm, χ z = 1 := fun z hz =>
      polydiscCutoff_eq_one c φ fun j => ball_subset_closedBall (mem_openPolydisc.1 hz j)
    have hmD : openPolydisc c Rm ⊆ openPolydisc c R := openPolydisc_mono fun j => (hRmR j).le
    have hg : ∀ L, ContDiff ℝ ∞ (fun y => χ y * f L y) := fun L => hχ.mul (hf L)
    have hg1 : ∀ L, ContDiff ℝ 1 (fun y => χ y * f L y) := fun L => (hg L).of_le (by simp)
    have hgc : ∀ L, HasCompactSupport (fun y => χ y * f L y) := fun L =>
      (hasCompactSupport_polydiscCutoff c φ).mul_right
    -- the first correction `u₁`
    set u₁ : DbarForm n := fun I z => if ∀ i ∈ I, i.val < k then
      (-1 : ℂ) ^ I.card * coordCauchyTransform kk (fun y => χ y * f (insert kk I) y) z else 0
    have hT : ∀ L, ContDiff ℝ ∞ (coordCauchyTransform kk (fun y => χ y * f L y)) := fun L =>
      contDiff_coordCauchyTransform kk (hg L) (hgc L)
    have hu₁ : ∀ I, ContDiff ℝ ∞ (u₁ I) := fun I => by
      by_cases hI : ∀ i ∈ I, i.val < k
      · simp only [u₁, iff_true_intro hI, ite_true]
        exact contDiff_const.mul (hT _)
      · simp only [u₁, iff_false_intro hI, ite_false]
        exact contDiff_const
    have hE1 : ∀ I, (∃ i ∈ I, k ≤ i.val) → u₁ I = fun _ => 0 := fun I ⟨i, hi, hki⟩ => by
      have : ¬ ∀ i ∈ I, i.val < k := fun h => by have := h i hi; omega
      simp only [u₁, this, ite_false]
    have hE2 : ∀ I, (∀ i ∈ I, i.val < k) → ∀ z ∈ openPolydisc c Rm,
        partialDbar (u₁ I) kk z = (-1 : ℂ) ^ I.card * f (insert kk I) z := fun I hI z hz => by
      simp only [u₁, iff_true_intro hI, ite_true]
      rw [partialDbar_const_mul ((hT _).differentiable (by simp) z),
        partialDbar_coordCauchyTransform_self kk (hg1 _) (hgc _), hχ1 z hz, one_mul]
    have hE3 : ∀ I, (∀ i ∈ I, i.val < k) → ∀ j : Fin n, k < j.val →
        ∀ z ∈ openPolydisc c Rm, partialDbar (u₁ I) j z = 0 := fun I hI j hj z hz => by
      simp only [u₁, iff_true_intro hI, ite_true]
      rw [partialDbar_const_mul ((hT _).differentiable (by simp) z),
        partialDbar_coordCauchyTransform kk j (hg1 _) (hgc _), mul_eq_zero]
      refine Or.inr (coordCauchyTransform_eq_zero_of_line fun w => ?_)
      set y := z - w • Pi.single kk (1 : ℂ)
      have hjk : j ≠ kk := fun h => by rw [h] at hj; simp [kk] at hj
      have hyj : y j = z j := by simp [y, hjk]
      rw [partialDbar_mul (hχ.differentiable (by simp) y) ((hf _).differentiable (by simp) y),
        partialDbar_polydiscCutoff c φ (by rw [hyj]; exact mem_openPolydisc.1 hz j), mul_zero,
        add_zero]
      by_cases hχy : χ y = 0
      · rw [hχy, zero_mul]
      · rw [partialDbar_eq_zero_of_dbarForm_eq_zero hk hcl (by omega) _
          (mem_openPolydisc_of_polydiscCutoff_ne_zero c φ hχy), mul_zero]
    -- the corrected form `f'` and its truncation `f''`
    set f' : DbarForm n := fun K y => f K y - dbarForm u₁ K y
    have hf' : ∀ K, ContDiff ℝ ∞ (f' K) := fun K => (hf K).sub (contDiff_dbarForm hu₁ K)
    have hE : ∀ z ∈ openPolydisc c Rm, ∀ K, (∃ i ∈ K, k ≤ i.val) → f' K z = 0 := by
      intro z hz K ⟨i, hiK, hki⟩
      by_cases hj : ∃ j ∈ K, k < j.val
      · obtain ⟨j, hjK, hkj⟩ := hj
        have hfK : f K z = 0 := by rw [hk K j hjK (by omega)]; rfl
        have hd : dbarForm u₁ K z = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          by_cases hb : ∀ i ∈ K.erase l, i.val < k
          · have hlj : l = j := by
              by_contra h
              have := hb j (Finset.mem_erase.2 ⟨Ne.symm h, hjK⟩)
              omega
            subst hlj
            rw [hE3 _ hb l hkj z hz, mul_zero]
          · push Not at hb
            rw [hE1 _ hb]
            simp [partialDbar]
        simp only [f', hfK, hd, sub_zero]
      · push Not at hj
        have hik : i = kk := Fin.ext (by have := hj i hiK; simp only [kk]; omega)
        subst hik
        set I := K.erase kk
        have hI : ∀ i ∈ I, i.val < k := fun i hi => by
          have h1 := hj i (Finset.mem_of_mem_erase hi)
          have h2 : i ≠ kk := Finset.ne_of_mem_erase hi
          have : i.val ≠ k := fun h => h2 (Fin.ext h)
          omega
        have hKI : insert kk I = K := Finset.insert_erase hiK
        have hsign : koszulSign kk K = (-1 : ℂ) ^ I.card := by
          rw [koszulSign]
          congr 2
          ext i
          simp only [Finset.mem_filter, Finset.mem_erase, I]
          constructor
          · rintro ⟨hiK', hlt⟩
            exact ⟨ne_of_lt hlt, hiK'⟩
          · rintro ⟨hne, hiK'⟩
            refine ⟨hiK', lt_of_le_of_ne ?_ hne⟩
            exact Fin.le_iff_val_le_val.2 (hj i hiK')
        have hd : dbarForm u₁ K z = f K z := by
          simp only [dbarForm]
          rw [← Finset.add_sum_erase K _ hiK, Finset.sum_eq_zero (fun l hl => ?_), add_zero]
          · rw [hE2 I hI z hz, hKI, hsign, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
            norm_num
          · have hlk : l ≠ kk := Finset.ne_of_mem_erase hl
            rw [hE1 _ ⟨kk, Finset.mem_erase.2 ⟨hlk.symm, hiK⟩, le_refl k⟩]
            simp [partialDbar]
        simp only [f', hd, sub_self]
    set f'' : DbarForm n := fun K y => if ∀ i ∈ K, i.val < k then f' K y else 0
    have hE'' : ∀ z ∈ openPolydisc c Rm, ∀ K, f'' K z = f' K z := fun z hz K => by
      by_cases hK : ∀ i ∈ K, i.val < k
      · simp only [f'', iff_true_intro hK, ite_true]
      · have hK' := hK
        push Not at hK'
        obtain ⟨i, hi, hki⟩ := hK'
        simp only [f'', iff_false_intro hK, ite_false]
        exact (hE z hz K ⟨i, hi, hki⟩).symm
    have hf'' : ∀ K, ContDiff ℝ ∞ (f'' K) := fun K => by
      by_cases hK : ∀ i ∈ K, i.val < k
      · simp only [f'', iff_true_intro hK, ite_true]; exact hf' K
      · simp only [f'', iff_false_intro hK, ite_false]; exact contDiff_const
    have hf''0 : f'' ∅ = 0 := by
      funext y
      simp [f'', f', hf0, dbarForm]
    have hk'' : ∀ K, ∀ i ∈ K, k ≤ i.val → f'' K = 0 := fun K i hi hki => by
      have : ¬ ∀ i ∈ K, i.val < k := fun h => by have := h i hi; omega
      funext y
      simp only [f'', this, ite_false, Pi.zero_apply]
    have hcl'' : ∀ K, EqOn (dbarForm f'' K) 0 (openPolydisc c Rm) := fun K z hz => by
      have hloc : ∀ L, f'' L =ᶠ[𝓝 z] f' L := fun L =>
        eventually_of_mem ((isOpen_openPolydisc c Rm).mem_nhds hz) fun y hy => hE'' y hy L
      rw [dbarForm_congr hloc, Pi.zero_apply]
      rw [show f' = fun L y => f L y - dbarForm u₁ L y from rfl,
        dbarForm_sub (fun L => (hf L).differentiable (by simp) z)
          (fun L => (contDiff_dbarForm hu₁ L).differentiable (by simp) z),
        hcl K (hmD hz), dbarForm_dbarForm (fun L => (hu₁ L).of_le (by simp)), Pi.zero_apply,
        sub_zero]
    obtain ⟨u₂, hu₂, hdu₂, hfree₂, hhol₂⟩ := ih Rm R' f'' hR' hRm' hf'' hf''0 hk'' hcl''
    refine ⟨fun K y => u₁ K y + u₂ K y, fun K => (hu₁ K).add (hu₂ K), fun K z hz => ?_,
      fun K i hi hki => ?_, fun K j hj z hz => ?_⟩
    rotate_left
    · funext y
      simp only [hE1 K ⟨i, hi, by omega⟩, hfree₂ K i hi (by omega), add_zero, Pi.zero_apply]
    · have hzm : z ∈ openPolydisc c Rm := openPolydisc_mono (fun j => (hRm' j).le) hz
      rw [partialDbar_add ((hu₁ K).differentiable (by simp) z) ((hu₂ K).differentiable (by simp) z),
        hhol₂ K j (by omega) z hz, add_zero]
      by_cases hI : ∀ i ∈ K, i.val < k
      · exact hE3 K hI j (by omega) z hzm
      · push Not at hI
        rw [hE1 K hI]
        simp [partialDbar]
    have hzm : z ∈ openPolydisc c Rm := openPolydisc_mono (fun j => (hRm' j).le) hz
    rw [dbarForm_add (fun L => (hu₁ L).differentiable (by simp) z)
      (fun L => (hu₂ L).differentiable (by simp) z), hdu₂ K hz, hE'' z hzm K]
    simp only [f']
    ring

/-- **The Dolbeault–Grothendieck lemma, for forms smooth on `ℂⁿ`**: a smooth form `f` on `ℂⁿ` with
`f_∅ = 0`, `∂̄`-closed on the polydisc `D = ∏ⱼ B(cⱼ, Rⱼ)`, is `∂̄u` on `D' = ∏ⱼ B(cⱼ, R'ⱼ)`,
`0 < R'ⱼ < Rⱼ`, for a form `u` smooth on `ℂⁿ`. -/
theorem exists_dbarForm_eq_on_polydisc {c : Fin n → ℂ} {R R' : Fin n → ℝ} (hR' : ∀ i, 0 < R' i)
    (hRR : ∀ i, R' i < R i) {f : DbarForm n} (hf : ∀ K, ContDiff ℝ ∞ (f K)) (hf0 : f ∅ = 0)
    (hcl : ∀ K, EqOn (dbarForm f K) 0 (openPolydisc c R)) :
    ∃ u : DbarForm n, (∀ K, ContDiff ℝ ∞ (u K)) ∧
      ∀ K, EqOn (dbarForm u K) (f K) (openPolydisc c R') :=
  let ⟨u, hu, hdu, _⟩ := exists_dbarForm_eq_of_le_eq_zero c n R R' f hR' hRR hf hf0
    (fun _ i _ hi => absurd i.2 (by omega)) hcl
  ⟨u, hu, hdu⟩

/-- **The Dolbeault–Grothendieck lemma on a smaller polydisc, with parameters** (Hörmander, proof
of Theorem 2.3.3): a form `f` smooth on the polydisc `D = ∏ⱼ B(cⱼ, Rⱼ)`, `∂̄`-closed there, with
`f_∅ = 0` and free of `dz̄ⱼ`, `j ≥ k` (so that its coefficients are holomorphic in `zⱼ`, `j ≥ k`), is
`∂̄u` on `D' = ∏ⱼ B(cⱼ, R'ⱼ)`, `0 < R'ⱼ < Rⱼ`, for a form `u` smooth on `ℂⁿ`, free of `dz̄ⱼ`,
`j ≥ k`, with coefficients holomorphic in `zⱼ`, `j ≥ k`, on `D'`. -/
theorem exists_dbarForm_eq_on_smaller_polydisc_of_le {c : Fin n → ℂ} {R R' : Fin n → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {k : ℕ} {f : DbarForm n}
    (hf : ∀ K, ContDiffOn ℝ ∞ (f K) (openPolydisc c R)) (hf0 : EqOn (f ∅) 0 (openPolydisc c R))
    (hk : ∀ K, ∀ i ∈ K, k ≤ i.val → EqOn (f K) 0 (openPolydisc c R))
    (hcl : ∀ K, EqOn (dbarForm f K) 0 (openPolydisc c R)) :
    ∃ u : DbarForm n, (∀ K, ContDiff ℝ ∞ (u K)) ∧
      (∀ K, EqOn (dbarForm u K) (f K) (openPolydisc c R')) ∧
      (∀ K, ∀ i ∈ K, k ≤ i.val → u K = 0) ∧
      ∀ K (j : Fin n), k ≤ j.val → ∀ z ∈ openPolydisc c R', partialDbar (u K) j z = 0 := by
  classical
  set Rm : Fin n → ℝ := fun i => (R i + R' i) / 2
  set Ro : Fin n → ℝ := fun i => (R i + Rm i) / 2
  have hRm' : ∀ i, R' i < Rm i := fun i => by simp only [Rm]; linarith [hRR i]
  have hRmo : ∀ i, Rm i < Ro i := fun i => by simp only [Ro, Rm]; linarith [hRR i]
  have hRoR : ∀ i, Ro i < R i := fun i => by simp only [Ro, Rm]; linarith [hRR i]
  have hRm0 : ∀ i, 0 < Rm i := fun i => (hR' i).trans (hRm' i)
  set φ : ∀ j, ContDiffBump (c j) := fun j => ⟨Rm j, Ro j, hRm0 j, hRmo j⟩
  set χ := polydiscCutoff c φ
  have hχ : ContDiff ℝ ∞ χ := contDiff_polydiscCutoff c φ
  have hχ1 : ∀ z ∈ openPolydisc c Rm, χ z = 1 := fun z hz =>
    polydiscCutoff_eq_one c φ fun j => ball_subset_closedBall (mem_openPolydisc.1 hz j)
  have hD := isOpen_openPolydisc c R
  set C : Set (Fin n → ℂ) := univ.pi fun j => closedBall (c j) (Ro j)
  have hC : IsClosed C := isClosed_set_pi fun j _ => isClosed_closedBall
  have hχC : ∀ y ∉ C, χ y = 0 := fun y hy => by
    simp only [C, mem_univ_pi, not_forall, mem_closedBall, not_le] at hy
    obtain ⟨j, hj⟩ := hy
    exact polydiscCutoff_eq_zero c φ hj.le
  have hCD : C ⊆ openPolydisc c R := fun y hy => mem_openPolydisc.2 fun j =>
    closedBall_subset_ball (hRoR j) (hy j (mem_univ j))
  set g : DbarForm n := fun K y => χ y * f K y
  have hg : ∀ K, ContDiff ℝ ∞ (g K) := fun K => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ openPolydisc c R
    · exact hχ.contDiffAt.mul ((hf K).contDiffAt (hD.mem_nhds hy))
    · have hyC : y ∈ Cᶜ := fun h => hy (hCD h)
      exact contDiffAt_const.congr_of_eventuallyEq (show g K =ᶠ[𝓝 y] fun _ => (0 : ℂ) from
        eventually_of_mem (hC.isOpen_compl.mem_nhds hyC) fun x hx => by simp [g, hχC x hx])
  have hg0 : g ∅ = 0 := by
    funext y
    by_cases hy : y ∈ openPolydisc c R
    · simp [g, hf0 hy]
    · simp [g, hχC y fun h => hy (hCD h)]
  have hcl' : ∀ K, EqOn (dbarForm g K) 0 (openPolydisc c Rm) := fun K z hz => by
    have hloc : ∀ L, g L =ᶠ[𝓝 z] f L := fun L =>
      eventually_of_mem ((isOpen_openPolydisc c Rm).mem_nhds hz) fun y hy => by
        simp [g, hχ1 y hy]
    rw [dbarForm_congr hloc]
    exact hcl K (openPolydisc_mono (fun j => (hRmo j).le.trans (hRoR j).le) hz)
  have hgk : ∀ K, ∀ i ∈ K, k ≤ i.val → g K = 0 := fun K i hi hki => by
    funext y
    by_cases hy : y ∈ openPolydisc c R
    · simp [g, hk K i hi hki hy]
    · simp [g, hχC y fun h => hy (hCD h)]
  obtain ⟨u, hu, hdu, hfree, hhol⟩ :=
    exists_dbarForm_eq_of_le_eq_zero c k Rm R' g hR' hRm' hg hg0 hgk hcl'
  refine ⟨u, hu, fun K z hz => ?_, hfree, hhol⟩
  rw [hdu K hz]
  simp [g, hχ1 z (openPolydisc_mono (fun j => (hRm' j).le) hz)]

/-- **The Dolbeault–Grothendieck lemma on a smaller polydisc** (Hörmander, Theorem 2.3.3): a form `f`
smooth on the polydisc `D = ∏ⱼ B(cⱼ, Rⱼ)`, `∂̄`-closed there, with `f_∅ = 0`, is `∂̄u` on
`D' = ∏ⱼ B(cⱼ, R'ⱼ)`, `0 < R'ⱼ < Rⱼ`, for a form `u` smooth on `ℂⁿ`. -/
theorem exists_dbarForm_eq_on_smaller_polydisc {c : Fin n → ℂ} {R R' : Fin n → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {f : DbarForm n}
    (hf : ∀ K, ContDiffOn ℝ ∞ (f K) (openPolydisc c R)) (hf0 : EqOn (f ∅) 0 (openPolydisc c R))
    (hcl : ∀ K, EqOn (dbarForm f K) 0 (openPolydisc c R)) :
    ∃ u : DbarForm n, (∀ K, ContDiff ℝ ∞ (u K)) ∧
      ∀ K, EqOn (dbarForm u K) (f K) (openPolydisc c R') :=
  let ⟨u, hu, hdu, _⟩ := exists_dbarForm_eq_on_smaller_polydisc_of_le hR' hRR (k := n) hf hf0
    (fun _ i _ hi => absurd i.2 (by omega)) hcl
  ⟨u, hu, hdu⟩

end ClassicalAnalysis.SeveralComplex
