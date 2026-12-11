/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.PolydiscDolbeault
public import ClassicalAnalysis.SeveralComplex.PolydiscRunge

/-!
# The `∂̄`-problem on a polydisc and on `ℂⁿ`

Stage S2b of the `∂̄`-problem (plan item 82), its third part: Hörmander's exhaustion argument
(*An Introduction to Complex Analysis in Several Variables*, proof of Theorem 2.3.3), in every
degree `q ≥ 1`. For an increasing sequence of polydiscs `D_m = ∏ⱼ B(cⱼ, ρ_m,ⱼ)`,
`ρ_m < ρ_{m+1}`, with union `Ω`, a smooth `∂̄`-closed form on `Ω` with no component of degree `0`
is `∂̄u` on `Ω` with `u` smooth on `Ω`.

The solutions `u_m` on `D_{m+1}` from the lemma on a smaller polydisc are corrected step by step.
`w = v − u_m` is `∂̄`-closed on `D_{m+1}`; its component of degree `0` is holomorphic there, and the
rest is `∂̄a` on a polydisc between `D_m` and `D_{m+1}`. With a cutoff `χ` equal to `1` on `D_m` and
a polynomial `p` within `2^{−m}` of `w_∅` on `D̄_m` (Runge on polydiscs,
`exists_sum_cMonomial_approx`), `u_{m+1} = v − ∂̄(χa) − p` agrees with `u_m` on `D_m` in degrees
`≥ 1`, and in degree `0` differs from it by a holomorphic function smaller than `2^{−m}`. The
coefficients of degree `≥ 1` are stationary on each `D_m`; those of degree `0` converge, and on
`D_m` the limit is `u_m` plus a uniformly convergent series of holomorphic functions, holomorphic
hence smooth (`differentiableOn_tsum`, `contDiffOn_real_of_differentiableOn`) and annihilated by
`∂̄`. For forms of degree `q ≥ 2` only, the polynomial is not needed.

* `dbarForm_update_empty` — removing the component of degree `0` of a solution keeps it a solution
  where `f` has no component of degree `1`;
* `exists_dbarForm_eq_of_exhaustion` — the exhaustion;
* `exists_dbarForm_eq_on_openPolydisc` — **on the polydisc `∏ⱼ B(cⱼ, Rⱼ)`**, `q ≥ 1`;
* `exists_dbarForm_eq_univ` — **on `ℂⁿ`**, `q ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set
open scoped ContDiff

namespace ClassicalAnalysis.SeveralComplex

variable {n : ℕ}

/-- Removing the component of degree `0` of a solution of `∂̄u = f` keeps it a solution where `f`
has no component of degree `1`. -/
theorem dbarForm_update_empty {u f : DbarForm n} {U : Set (Fin n → ℂ)}
    (hu : ∀ K, EqOn (dbarForm u K) (f K) U) (hf1 : ∀ K, K.card = 1 → EqOn (f K) 0 U) (K) :
    EqOn (dbarForm (Function.update u ∅ fun _ => 0) K) (f K) U := fun z hz => by
  by_cases hK : K.card = 1
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hK
    rw [hf1 _ hK hz]
    simp [dbarForm, partialDbar]
  · rw [← hu K hz]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : K.erase k ≠ ∅ := fun h => by
      have := Finset.card_erase_add_one hk
      rw [h, Finset.card_empty] at this
      exact hK this.symm
    rw [Function.update_of_ne this]

/-- **The exhaustion**: on the union `Ω` of increasing polydiscs `D_m`, a smooth `∂̄`-closed form
with no component of degree `0` is `∂̄u` with `u` smooth on `Ω`. -/
theorem exists_dbarForm_eq_of_exhaustion {c : Fin n → ℂ} {ρ : ℕ → Fin n → ℝ}
    (hρ0 : ∀ m i, 0 < ρ m i) (hρ : ∀ m i, ρ m i < ρ (m + 1) i) {f : DbarForm n}
    (hf : ∀ K, ContDiffOn ℝ ∞ (f K) (⋃ m, openPolydisc c (ρ m)))
    (hf0 : EqOn (f ∅) 0 (⋃ m, openPolydisc c (ρ m)))
    (hcl : ∀ K, EqOn (dbarForm f K) 0 (⋃ m, openPolydisc c (ρ m))) :
    ∃ u : DbarForm n, (∀ K, ContDiffOn ℝ ∞ (u K) (⋃ m, openPolydisc c (ρ m))) ∧
      ∀ K, EqOn (dbarForm u K) (f K) (⋃ m, openPolydisc c (ρ m)) := by
  classical
  set D : ℕ → Set (Fin n → ℂ) := fun m => openPolydisc c (ρ m)
  set Ω := ⋃ m, D m
  have hDo : ∀ m, IsOpen (D m) := fun m => isOpen_openPolydisc c (ρ m)
  have hmono1 : ∀ m, D m ⊆ D (m + 1) := fun m => openPolydisc_mono fun i => (hρ m i).le
  have hmono : Monotone D := monotone_nat_of_le_succ hmono1
  have hDΩ : ∀ m, D m ⊆ Ω := fun m => subset_iUnion D m
  -- a solution on `D (m + 2)`
  have hstart : ∀ m, ∃ v : DbarForm n, (∀ K, ContDiff ℝ ∞ (v K)) ∧
      ∀ K, EqOn (dbarForm v K) (f K) (D (m + 2)) := fun m =>
    exists_dbarForm_eq_on_smaller_polydisc (hρ0 (m + 2)) (hρ (m + 2))
      (fun K => (hf K).mono (hDΩ _)) (fun z hz => hf0 (hDΩ _ hz))
      (fun K z hz => hcl K (hDΩ _ hz))
  set P : ℕ → DbarForm n → Prop := fun m u => (∀ K, ContDiff ℝ ∞ (u K)) ∧
    ∀ K, EqOn (dbarForm u K) (f K) (D (m + 1))
  -- the correction step: `∂̄` of a cutoff solution in degree `≥ 1`, a polynomial in degree `0`
  have hS : ∀ m u, P m u → ∃ u', P (m + 1) u' ∧ (∀ K, K ≠ ∅ → EqOn (u' K) (u K) (D m)) ∧
      DifferentiableOn ℂ (fun y => u' ∅ y - u ∅ y) (D m) ∧
      ∀ y ∈ D m, ‖u' ∅ y - u ∅ y‖ ≤ (1 / 2) ^ m := by
    rintro m u ⟨hu, hdu⟩
    obtain ⟨v, hv, hdv⟩ := hstart m
    set w : DbarForm n := fun K y => v K y - u K y with hwdef
    have hw : ∀ K, ContDiff ℝ ∞ (w K) := fun K => (hv K).sub (hu K)
    have hwcl : ∀ K, EqOn (dbarForm w K) 0 (D (m + 1)) := fun K z hz => by
      rw [hwdef, dbarForm_sub (fun L => (hv L).differentiable (by simp) z)
          (fun L => (hu L).differentiable (by simp) z), hdv K (hmono1 _ hz), hdu K hz]
      simp
    have hh : DifferentiableOn ℂ (w ∅) (D (m + 1)) := fun z hz =>
      (differentiableAt_of_partialDbar_eq_zero ((hw ∅).differentiable (by simp) z) fun j => by
        have := hwcl {j} hz
        simpa [dbarForm, koszulSign] using this).differentiableWithinAt
    set w' : DbarForm n := Function.update w ∅ fun _ => 0 with hw'def
    have hw' : ∀ K, ContDiff ℝ ∞ (w' K) := fun K => by
      by_cases hK : K = ∅
      · subst hK; simpa [w'] using contDiff_const
      · rw [hw'def, Function.update_of_ne hK]; exact hw K
    have hw'0 : w' ∅ = 0 := by funext y; simp [w']
    have hw'cl : ∀ K, EqOn (dbarForm w' K) 0 (D (m + 1)) :=
      dbarForm_update_empty (f := 0) hwcl fun _ _ _ _ => rfl
    set Rm : Fin n → ℝ := fun i => (ρ m i + ρ (m + 1) i) / 2
    have h1 : ∀ i, ρ m i < Rm i := fun i => by simp only [Rm]; linarith [hρ m i]
    have h2 : ∀ i, Rm i < ρ (m + 1) i := fun i => by simp only [Rm]; linarith [hρ m i]
    obtain ⟨a, ha, hda⟩ := exists_dbarForm_eq_on_polydisc (fun i => (hρ0 m i).trans (h1 i)) h2
      hw' hw'0 hw'cl
    set φ : ∀ j, ContDiffBump (c j) := fun j => ⟨ρ m j, Rm j, hρ0 m j, h1 j⟩
    set χ := polydiscCutoff c φ
    have hχ1 : ∀ z ∈ D m, χ z = 1 := fun z hz =>
      polydiscCutoff_eq_one c φ fun j => ball_subset_closedBall (mem_openPolydisc.1 hz j)
    set b : DbarForm n := fun K y => χ y * a K y
    have hb : ∀ K, ContDiff ℝ ∞ (b K) := fun K => (contDiff_polydiscCutoff c φ).mul (ha K)
    have hdb : ∀ K, EqOn (dbarForm b K) (w' K) (D m) := fun K z hz => by
      have hloc : ∀ L, b L =ᶠ[𝓝 z] a L := fun L =>
        eventually_of_mem ((hDo m).mem_nhds hz) fun y hy => by simp [b, hχ1 y hy]
      rw [dbarForm_congr hloc]
      exact hda K (openPolydisc_mono (fun i => (h1 i).le) hz)
    -- Runge: a polynomial `p` within `2^{-m}` of the holomorphic `w_∅` on `D̄_m`
    obtain ⟨S, cf, hSp⟩ := exists_sum_cMonomial_approx (c := c) (ρ := ρ m) (R := ρ (m + 1))
      (fun i => (hρ0 m i).le) (hρ m) hh (by positivity : (0 : ℝ) < (1 / 2) ^ m)
    set p : (Fin n → ℂ) → ℂ := fun z => ∑ α ∈ S, cMonomial α (z - c) • cf α
    have hpd : Differentiable ℂ p := fun z =>
      DifferentiableAt.fun_sum fun α _ => (((differentiable_cMonomial α).comp
        (differentiable_id.sub_const c)) z).smul_const (cf α)
    have hpc : ContDiff ℝ ∞ p := contDiffOn_univ.1
      (contDiffOn_real_of_differentiableOn isOpen_univ hpd.differentiableOn)
    set Pf : DbarForm n := fun K y => if K = ∅ then p y else 0
    have hP : ∀ K, ContDiff ℝ ∞ (Pf K) := fun K => by
      by_cases hK : K = ∅ <;> simp [Pf, hK, hpc, contDiff_const]
    have hdP : ∀ K z, dbarForm Pf K z = 0 := fun K z => Finset.sum_eq_zero fun k _ => by
      by_cases hK : K.erase k = ∅
      · simp [Pf, hK, partialDbar_eq_zero_of_differentiableAt (hpd z)]
      · simp [Pf, hK, partialDbar]
    have he : ∀ y, (v ∅ y - dbarForm b ∅ y - Pf ∅ y) - u ∅ y = w ∅ y - p y := fun y => by
      simp [dbarForm, Pf, w]; ring
    have hsub : ∀ y ∈ D m, y ∈ closedPolydisc c (ρ m) := fun y hy j _ =>
      ball_subset_closedBall (mem_openPolydisc.1 hy j)
    refine ⟨fun K y => v K y - dbarForm b K y - Pf K y,
      ⟨fun K => ((hv K).sub (contDiff_dbarForm hb K)).sub (hP K), fun K z hz => ?_⟩,
      fun K hK z hz => ?_, ?_, fun y hy => ?_⟩
    · rw [dbarForm_sub (f := fun L y => v L y - dbarForm b L y)
          (fun L => ((hv L).sub (contDiff_dbarForm hb L)).differentiable (by simp) z)
          (fun L => (hP L).differentiable (by simp) z),
        dbarForm_sub (fun L => (hv L).differentiable (by simp) z)
          (fun L => (contDiff_dbarForm hb L).differentiable (by simp) z), hdv K hz,
        dbarForm_dbarForm (fun L => (hb L).of_le (by simp)), hdP]
      simp
    · simp only [Pf, hK, ite_false, sub_zero]
      rw [hdb K hz, hw'def, Function.update_of_ne hK]
      simp [w]
    · exact ((hh.mono (hmono1 m)).sub hpd.differentiableOn).congr fun y _ => he y
    · rw [he]
      exact (hSp y (hsub y hy)).le
  choose! next hnext hagree hhol hsmall using hS
  obtain ⟨u0, hu0, hdu0⟩ := hstart 0
  have hP0 : P 0 u0 := ⟨hu0, fun K => (hdu0 K).mono (hmono (by omega))⟩
  set seq : ℕ → DbarForm n := fun m => Nat.rec u0 (fun m u => next m u) m
  have hseq : ∀ m, P m (seq m) := fun m => by
    induction m with
    | zero => exact hP0
    | succ m ih => exact hnext m _ ih
  have hstat : ∀ m k K, K ≠ ∅ → EqOn (seq (m + k) K) (seq m K) (D m) := fun m k => by
    induction k with
    | zero => exact fun K _ => eqOn_refl _ _
    | succ k ih =>
      intro K hK z hz
      rw [← add_assoc]
      exact (hagree (m + k) _ (hseq (m + k)) K hK (hmono (by omega) hz)).trans (ih K hK hz)
  -- the degree-`0` coefficients converge, by the Weierstrass test
  set d : ℕ → (Fin n → ℂ) → ℂ := fun i y => seq (i + 1) ∅ y - seq i ∅ y with hd
  have hdhol : ∀ i, DifferentiableOn ℂ (d i) (D i) := fun i => hhol i _ (hseq i)
  have hdsmall : ∀ i, ∀ y ∈ D i, ‖d i y‖ ≤ (1 / 2) ^ i := fun i => hsmall i _ (hseq i)
  set H : ℕ → (Fin n → ℂ) → ℂ := fun m y => ∑' i, d (i + m) y with hH
  have hgeo : ∀ m, Summable fun i : ℕ => ((1 : ℝ) / 2) ^ (i + m) := fun m =>
    (summable_nat_add_iff m).2 summable_geometric_two
  have hHhol : ∀ m, DifferentiableOn ℂ (H m) (D m) := fun m =>
    differentiableOn_tsum (hDo m) (fun i => (hdhol (i + m)).mono (hmono (by omega))) (hgeo m)
      fun i y hy => hdsmall (i + m) y (hmono (by omega) hy)
  have hHs : ∀ m, ContDiffOn ℝ ∞ (H m) (D m) := fun m =>
    contDiffOn_real_of_differentiableOn (hDo m) (hHhol m)
  have hsplit : ∀ m, ∀ y ∈ D m, seq 0 ∅ y + ∑' i, d i y = seq m ∅ y + H m y := fun m y hy => by
    have hs : Summable fun i => d (i + m) y :=
      Summable.of_norm_bounded (hgeo m) fun i => hdsmall (i + m) y (hmono (by omega) hy)
    have htel := Finset.sum_range_sub (fun i => seq i ∅ y) m
    rw [← ((summable_nat_add_iff m).1 hs).sum_add_tsum_nat_add m, hH]
    simp only [hd] at htel ⊢
    rw [htel]
    ring
  have hex : ∀ y ∈ Ω, ∃ m, y ∈ D m := fun y hy => mem_iUnion.1 hy
  set u : DbarForm n := fun K y => if K = ∅ then seq 0 ∅ y + ∑' i, d i y else
    if h : ∃ m, y ∈ D m then seq (Nat.find h) K y else 0
  have hu : ∀ m, ∀ y ∈ D m, ∀ K, K ≠ ∅ → u K y = seq m K y := fun m y hy K hK => by
    have h : ∃ m, y ∈ D m := ⟨m, hy⟩
    simp only [u, hK, h, dite_true, ite_false]
    have hle : Nat.find h ≤ m := Nat.find_min' h hy
    have := hstat (Nat.find h) (m - Nat.find h) K hK (Nat.find_spec h)
    rw [Nat.add_sub_cancel' hle] at this
    exact this.symm
  have hite : ∀ m (K : Finset (Fin n)), ContDiffOn ℝ ∞ (fun y => if K = ∅ then H m y else 0) (D m) := by
    intro m K; by_cases hK : K = ∅ <;> simp [hK, hHs m, contDiffOn_const]
  have hloc : ∀ m, ∀ y ∈ D m, ∀ K,
      u K =ᶠ[𝓝 y] fun x => seq m K x + if K = ∅ then H m x else 0 := fun m y hy K =>
    eventually_of_mem ((hDo m).mem_nhds hy) fun x hx => by
      by_cases hK : K = ∅
      · subst hK; simp only [u, ite_true]; exact hsplit m x hx
      · simp only [hK, ite_false, add_zero]; exact hu m x hx K hK
  refine ⟨u, fun K y hy => ?_, fun K y hy => ?_⟩
  · obtain ⟨m, hm⟩ := hex y hy
    exact ((((hseq m).1 K).contDiffAt.add ((hite m K).contDiffAt ((hDo m).mem_nhds hm))
      ).congr_of_eventuallyEq (hloc m y hm K)).contDiffWithinAt
  · obtain ⟨m, hm⟩ := hex y hy
    rw [dbarForm_congr fun L => hloc m y hm L, dbarForm_add
      (fun L => ((hseq m).1 L).differentiable (by simp) y)
      (fun L => ((hite m L).contDiffAt ((hDo m).mem_nhds hm)).differentiableAt (by simp)) K,
      (hseq m).2 K (hmono1 m hm), add_eq_left]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hK : K.erase k = ∅
    · simp only [hK, ite_true]
      rw [partialDbar_eq_zero_of_differentiableAt
        ((hHhol m).differentiableAt ((hDo m).mem_nhds hm)), mul_zero]
    · simp [hK, partialDbar]

/-- **The `∂̄`-problem on a polydisc** (Hörmander, Theorem 2.3.3): a smooth `∂̄`-closed form on
`D = ∏ⱼ B(cⱼ, Rⱼ)` with no component of degree `0` is `∂̄u` on `D` with `u` smooth on `D`. -/
theorem exists_dbarForm_eq_on_openPolydisc {c : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {f : DbarForm n} (hf : ∀ K, ContDiffOn ℝ ∞ (f K) (openPolydisc c R))
    (hf0 : EqOn (f ∅) 0 (openPolydisc c R))
    (hcl : ∀ K, EqOn (dbarForm f K) 0 (openPolydisc c R)) :
    ∃ u : DbarForm n, (∀ K, ContDiffOn ℝ ∞ (u K) (openPolydisc c R)) ∧
      ∀ K, EqOn (dbarForm u K) (f K) (openPolydisc c R) := by
  set ρ : ℕ → Fin n → ℝ := fun m i => R i * (1 - 1 / ((m : ℝ) + 2))
  have hρ0 : ∀ m i, 0 < ρ m i := fun m i => by
    have : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]
    exact mul_pos (hR i) (by linarith)
  have hρ : ∀ m i, ρ m i < ρ (m + 1) i := fun m i => by
    simp only [ρ, Nat.cast_add, Nat.cast_one]
    have : 1 / ((m : ℝ) + 1 + 2) < 1 / ((m : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    nlinarith [hR i]
  have hU : (⋃ m, openPolydisc c (ρ m)) = openPolydisc c R := by
    ext z
    simp only [mem_iUnion, mem_openPolydisc, mem_ball]
    constructor
    · rintro ⟨m, hm⟩ j
      refine (hm j).trans_le ?_
      have : 0 ≤ 1 / ((m : ℝ) + 2) := by positivity
      simp only [ρ]
      nlinarith [hR j]
    · intro hz
      have hpos : ∀ j, 0 < 1 - dist (z j) (c j) / R j := fun j => by
        rw [sub_pos, div_lt_one (hR j)]; exact hz j
      obtain ⟨ε, hε, hεj⟩ : ∃ ε > 0, ∀ j, ε ≤ 1 - dist (z j) (c j) / R j := by
        rcases isEmpty_or_nonempty (Fin n) with h | h
        · exact ⟨1, one_pos, fun j => h.elim j⟩
        · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ
            (fun j => 1 - dist (z j) (c j) / R j) Finset.univ_nonempty
          exact ⟨_, hpos j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      refine ⟨m, fun j => ?_⟩
      have hm' : 1 / ((m : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hm
        nlinarith
      have := hεj j
      have h3 : dist (z j) (c j) / R j < 1 - 1 / ((m : ℝ) + 2) := by linarith
      rw [div_lt_iff₀ (hR j)] at h3
      simp only [ρ]
      linarith
  rw [← hU] at hf hf0 hcl ⊢
  exact exists_dbarForm_eq_of_exhaustion hρ0 hρ hf hf0 hcl

/-- **The `∂̄`-problem on `ℂⁿ`** (Hörmander, Theorem 2.3.3 with all radii infinite): a smooth
`∂̄`-closed form on `ℂⁿ` with no component of degree `0` is `∂̄u` with `u` smooth. -/
theorem exists_dbarForm_eq_univ {f : DbarForm n} (hf : ∀ K, ContDiff ℝ ∞ (f K))
    (hf0 : f ∅ = 0) (hcl : ∀ K, dbarForm f K = 0) :
    ∃ u : DbarForm n, (∀ K, ContDiff ℝ ∞ (u K)) ∧ ∀ K, dbarForm u K = f K := by
  set ρ : ℕ → Fin n → ℝ := fun m _ => (m : ℝ) + 1
  have hU : (⋃ m, openPolydisc (0 : Fin n → ℂ) (ρ m)) = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    refine ⟨m, mem_openPolydisc.2 fun j => ?_⟩
    rw [mem_ball, Pi.zero_apply, dist_zero_right]
    exact (norm_le_pi_norm z j).trans_lt (by simp only [ρ]; linarith)
  obtain ⟨u, hu, hdu⟩ := exists_dbarForm_eq_of_exhaustion (c := 0) (ρ := ρ)
    (fun m _ => by positivity) (fun m _ => by simp [ρ]) (fun K => (hf K).contDiffOn)
    (fun z _ => by rw [hf0]) (fun K z _ => by rw [hcl K])
  rw [hU] at hu hdu
  exact ⟨u, fun K => contDiffOn_univ.1 (hu K), fun K => funext fun z => hdu K (mem_univ z)⟩

end ClassicalAnalysis.SeveralComplex
