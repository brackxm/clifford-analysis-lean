/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.CauchyTransform

/-!
# Functions monogenic outside a compact set

`n + 1 ≥ 2`: a function monogenic off a compact `K` is uniquely an entire monogenic function plus one monogenic off `K`
vanishing at infinity (`exists_smoothMonogenic_add_of_isCompact`, `eq_of_add_eq_of_isCompact`), the analogue of the
principal part of a Laurent series: with a cutoff `ψ`, `0` near `K` and `1` off a compact `H`, the entire part is
`ψ f − T(D(ψ f))`, `T` the Teodorescu transform. Bounded at infinity it has a limit there
(`exists_tendsto_cocompact_of_isCompact`), the removable singularity at infinity for any compact set; of polynomial
growth, its entire part is a monogenic polynomial (`exists_polynomialMonogenic_add_of_isCompact`); and so on the right
(`exists_smoothRightMonogenic_add_of_isCompact`).

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **A function monogenic outside a compact set is an entire monogenic function plus one vanishing at infinity**,
`n + 1 ≥ 2`: for `K` compact and `f` monogenic off `K`, `f = u + v` off `K` with `u` entire monogenic and `v`
monogenic off `K` with `v → 0` at infinity — the analogue of the principal part of a Laurent series. With a cutoff
`ψ`, `0` near `K` and `1` off a compact `H`, `u = ψ f − T(D(ψ f))`, `T` the Teodorescu transform
(`smoothDirac_teodorescu`), and `v = f − u` is `T(D(ψ f))` off `H`. -/
theorem exists_smoothMonogenic_add_of_isCompact (hn : 2 ≤ n + 1) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Kᶜ) :
    ∃ u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothMonogenic u ∧
      SmoothMonogenicOnNhd v Kᶜ ∧ Tendsto (cliffordCoordinates v) (cocompact _) (𝓝 0) ∧
      ∀ x ∉ K, f x = u x + v x := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨hfs, hfD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hKo).1 hf
  have hfs' : ContDiffOn ℝ ∞ (cliffordCoordinates f) Kᶜ := hfs
  -- the cutoff `ψ = 1 − φ`
  obtain ⟨φ, hφc, -, hφs, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := 2) (E := K)) (isClosed_cthickening (δ := 1) (E := K))
    (cthickening_subset_thickening' (by norm_num) (by norm_num) K)
  obtain ⟨H, hHdef⟩ : ∃ H : Set (EuclideanPoint (n + 1)), H = cthickening 2 K := ⟨_, rfl⟩
  have hH : IsCompact H := hHdef ▸
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hKH : K ⊆ H := hHdef ▸ self_subset_cthickening K
  have hφ0 : ∀ y ∉ H, φ y = 0 := fun y hy => Function.notMem_support.1 fun h => by
    rw [hφs] at h; exact hy (hHdef ▸ thickening_subset_cthickening _ _ h)
  have hφK : ∀ y ∈ thickening 1 K, φ y = 1 := fun y hy => (hφ1 y).1 (thickening_subset_cthickening _ _ hy)
  have hKW : K ⊆ thickening 1 K := self_subset_thickening (by norm_num) K
  -- `h = (1 − φ) f`, smooth everywhere
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun x => (1 - φ x) • f x := ⟨_, rfl⟩
  have hhc : cliffordCoordinates h = fun x => (1 - φ x) • cliffordCoordinates f x := by
    funext x; rw [hhdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hhs : CliffordSmoothOn h univ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
    by_cases hx : x ∈ thickening 1 K
    · refine ⟨thickening 1 K, isOpen_thickening, hx,
        (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun y hy => ?_⟩
      rw [hhc]; simp [hφK y hy.2]
    · refine ⟨Kᶜ, hKo, fun h' => hx (hKW h'), ?_⟩
      rw [hhc]
      exact ((contDiffOn_const.sub hφc.contDiffOn).smul hfs').mono inter_subset_right
  -- `g = D h`, smooth with compact support
  obtain ⟨g, hgdef⟩ : ∃ g, g = CliffordAnalysis.smoothDirac h := ⟨_, rfl⟩
  have hgs : CliffordSmoothOn g univ := hgdef ▸ hhs.smoothDirac isOpen_univ
  have hg0 : ∀ y ∉ H, g y = 0 := fun y hy => by
    have hev : h =ᶠ[𝓝 y] f := Filter.eventually_of_mem (hH.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by
      rw [hhdef]; simp only; rw [hφ0 z hz, sub_zero, one_smul]
    rw [hgdef, smoothDirac_congr_of_eventuallyEq hev]
    exact hfD (fun h' => hy (hKH h'))
  have hgc : HasCompactSupport g := HasCompactSupport.intro hH hg0
  -- its Teodorescu transform
  obtain ⟨hTc, hTD⟩ := smoothDirac_teodorescu (hgs.cliffordContDiffOn 1) hgc
  obtain ⟨T, hTdef⟩ : ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), T = fun x => (𝔈).symm
      (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t) := ⟨_, rfl⟩
  rw [← hTdef] at hTc hTD
  have hTs : CliffordSmoothOn T univ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_infty.2 fun m => ?_
    rw [hTdef]; exact cliffordContDiffOn_teodorescu (hgs.cliffordContDiffOn m) hgc
  -- `u = h − T`, entire monogenic
  obtain ⟨u, hudef⟩ : ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), u = fun x => h x + -T x :=
    ⟨_, rfl⟩
  have hus : CliffordSmoothOn u univ := hudef ▸ hhs.add hTs.neg
  have huD : ∀ x, CliffordAnalysis.smoothDirac u x = 0 := fun x => by
    rw [hudef, smoothDirac_add_apply (hhs.differentiableAt isOpen_univ (mem_univ x))
      (hTs.neg.differentiableAt isOpen_univ (mem_univ x)),
      smoothDirac_neg_apply (hTs.differentiableAt isOpen_univ (mem_univ x)), hTD x, ← hgdef,
      add_neg_cancel]
  -- `v = f − u`
  obtain ⟨v, hvdef⟩ : ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), v = fun x => f x + -u x :=
    ⟨_, rfl⟩
  have hvs : CliffordSmoothOn v Kᶜ := hvdef ▸ hfs.add (hus.neg.mono (subset_univ _))
  refine ⟨u, v, smoothMonogenicOnNhd_univ.1 ((smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ).2
    ⟨hus, fun x _ => huD x⟩), (smoothMonogenicOnNhd_iff_of_isOpen hKo).2 ⟨hvs, fun x hx => ?_⟩, ?_,
    fun x _ => by rw [hvdef]; simp only; abel⟩
  · rw [hvdef, smoothDirac_add_apply (hfs.differentiableAt hKo hx)
      (hus.neg.differentiableAt isOpen_univ (mem_univ x)),
      smoothDirac_neg_apply (hus.differentiableAt isOpen_univ (mem_univ x)), huD x, hfD hx]
    simp
  -- `v = T` off `H`, and `T → 0`
  have hvT : cliffordCoordinates v =ᶠ[cocompact _] cliffordCoordinates T :=
    Filter.eventually_of_mem hH.compl_mem_cocompact fun x hx => by
      rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hvdef, hudef, hhdef]
      simp only
      rw [hφ0 x hx, sub_zero, one_smul, neg_add, add_neg_cancel_left, neg_neg]
  refine Tendsto.congr' hvT.symm ?_
  have hTy : cliffordCoordinates T = fun x =>
      ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * g y) y := by
    funext x
    rw [hTdef, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply,
      ← MeasureTheory.integral_sub_left_eq_self
        (fun y => cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * g y) y) _ x]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [cliffordCoordinates_apply, sub_sub_cancel]
  rw [hTy]
  exact tendsto_integral_fundamentalSolution_mul_cocompact hn
    ((show ContDiffOn ℝ 0 _ _ from hgs.cliffordContDiffOn 0).continuousOn |> continuousOn_univ.1 |>
      fun hc => hc.integrable_of_hasCompactSupport (hgc.mono fun y hy => by
        simp only [Function.mem_support, cliffordCoordinates_apply] at hy ⊢
        exact fun h' => hy (by rw [h', map_zero])))
    (hH.isBounded.subset fun y hy => by_contra fun h' => hy (hg0 y h'))

/-- **The decomposition outside a compact set is unique**, `n + 1 ≥ 2`: if `u + v = u' + v'` off a compact `K`, with
`u`, `u'` entire monogenic and `v`, `v'` vanishing at infinity, then `u = u'` and `v = v'` off `K`: `u − u'` is entire
monogenic and equals `v' − v` off `K`, so tends to `0`, and is `0` by Liouville's theorem
(`eq_const_of_smoothDirac_eq_zero_of_tendsto`). -/
theorem eq_of_add_eq_of_isCompact (hn : 2 ≤ n + 1) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {u v u' v' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hu : SmoothMonogenic u)
    (hu' : SmoothMonogenic u') (hv : Tendsto (cliffordCoordinates v) (cocompact _) (𝓝 0))
    (hv' : Tendsto (cliffordCoordinates v') (cocompact _) (𝓝 0)) (h : ∀ x ∉ K, u x + v x = u' x + v' x) :
    u = u' ∧ ∀ x ∉ K, v x = v' x := by
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), w = fun x => u x + -u' x :=
    ⟨_, rfl⟩
  have hus : CliffordSmoothOn u univ := cliffordSmoothOn_univ.2 hu.1
  have hu's : CliffordSmoothOn u' univ := cliffordSmoothOn_univ.2 hu'.1
  have hnu's : CliffordSmoothOn (fun x => -u' x) univ := hu's.neg
  have hws : CliffordSmoothOn w univ := hwdef ▸ hus.add hnu's
  have hd : ∀ {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}, CliffordSmoothOn g univ →
      ∀ x, DifferentiableAt ℝ (cliffordCoordinates g) x := fun hg x =>
    hg.differentiableAt isOpen_univ (mem_univ x)
  have hwD : CliffordAnalysis.smoothDirac w = 0 := funext fun x => by
    rw [hwdef, smoothDirac_add_apply (hd hus x) (hd hnu's x), smoothDirac_neg_apply (hd hu's x),
      congrFun hu.2 x, congrFun hu'.2 x, Pi.zero_apply, neg_zero, add_zero]
  -- `w → 0`
  have hwl : Tendsto (cliffordCoordinates w) (cocompact _) (𝓝 0) := by
    have hlim := hv'.sub hv
    rw [sub_zero] at hlim
    refine hlim.congr' (Filter.eventually_of_mem hK.compl_mem_cocompact fun x hx => ?_)
    have := h x hx
    simp only [cliffordCoordinates_apply, hwdef]
    rw [← map_sub]
    congr 1
    calc v' x - v x = (u' x + v' x) - u' x - v x := by abel
      _ = (u x + v x) - u' x - v x := by rw [this]
      _ = u x + -u' x := by abel
  have hconst := eq_const_of_smoothDirac_eq_zero_of_tendsto hn
    (cliffordSmoothOn_univ.1 hws |>.cliffordContDiff 2) hwD hwl
  have hw0 : ∀ x, w x = 0 := fun x => by
    have hlimx : Tendsto (cliffordCoordinates w) (cocompact _) (𝓝 (cliffordCoordinates w x)) := by
      rw [show cliffordCoordinates w = fun _ => cliffordCoordinates w x from
        funext fun y => by rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hconst y x]]
      exact tendsto_const_nhds
    have h0 := tendsto_nhds_unique hlimx hwl
    rw [cliffordCoordinates_apply] at h0
    exact (𝔈).map_eq_zero_iff.1 h0
  have huu : u = u' := funext fun x => by
    have := hw0 x
    rw [hwdef] at this
    exact add_neg_eq_zero.1 this
  refine ⟨huu, fun x hx => ?_⟩
  have := h x hx
  rw [huu] at this
  exact add_left_cancel this

/-- **The removable singularity at infinity, outside any compact set**, `n + 1 ≥ 2`: a function monogenic off a
compact `K` and bounded outside a compact `L` has a limit at infinity. In the decomposition `f = u + v`
(`exists_smoothMonogenic_add_of_isCompact`), `u` is bounded, hence constant by Liouville's theorem
(`eq_const_of_smoothDirac_eq_zero`), and `v → 0`. -/
theorem exists_tendsto_cocompact_of_isCompact (hn : 2 ≤ n + 1) {K L : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hL : IsCompact L) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Kᶜ) {M : ℝ} (hM : ∀ x ∉ L, ‖cliffordCoordinates f x‖ ≤ M) :
    ∃ c, Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 c) := by
  obtain ⟨u, v, hu, -, hvl, hfuv⟩ := exists_smoothMonogenic_add_of_isCompact hn hK hf
  -- `v` is bounded off a compact set
  obtain ⟨Lv, hLv, hLvb⟩ := mem_cocompact.1 (hvl (ball_mem_nhds 0 one_pos))
  -- `u` is bounded
  have huc : Continuous (cliffordCoordinates u) := (hu.1.cliffordContDiff 0).continuous
  obtain ⟨Cu, hCu⟩ := ((hK.union hL).union hLv).exists_bound_of_continuousOn huc.continuousOn
  have hub : ∀ x, ‖cliffordCoordinates u x‖ ≤ max Cu (M + 1) := fun x => by
    by_cases hx : x ∈ (K ∪ L) ∪ Lv
    · exact (hCu x hx).trans (le_max_left _ _)
    · simp only [mem_union, not_or] at hx
      obtain ⟨⟨hxK, hxL⟩, hxLv⟩ := hx
      have h1 := hM x hxL
      have h2 : ‖cliffordCoordinates v x‖ < 1 := by
        have := hLvb hxLv
        simpa [Metric.mem_ball, dist_zero_right] using this
      have h3 : cliffordCoordinates u x = cliffordCoordinates f x - cliffordCoordinates v x := by
        rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinates_apply, hfuv x hxK, map_add,
          add_sub_cancel_right]
      rw [h3]
      exact (norm_sub_le _ _).trans (by linarith) |>.trans (le_max_right _ _)
  have hconst := eq_const_of_smoothDirac_eq_zero hn (hu.1.cliffordContDiff 2) hu.2 hub
  refine ⟨cliffordCoordinates u 0, ?_⟩
  have hlim := (tendsto_const_nhds (x := cliffordCoordinates u 0)).add hvl
  rw [add_zero] at hlim
  refine hlim.congr' (Filter.eventually_of_mem hK.compl_mem_cocompact fun x hx => ?_)
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinates_apply, hfuv x hx, map_add,
    hconst x 0]

/-- **Polynomial growth at infinity outside a compact set**, `n + 1 ≥ 2`: a function monogenic off a compact `K` with
`|f(x)| ≤ C (1 + |x|)^k` off a compact `L` is a monogenic polynomial of degree at most `k` plus a function monogenic
off `K` vanishing at infinity: the entire part of the decomposition (`exists_smoothMonogenic_add_of_isCompact`) grows
like `(1 + |x|)^k`, so is a monogenic polynomial by Liouville's theorem for polynomial growth
(`exists_polynomialMonogenic_realize_eq_of_growth`). -/
theorem exists_polynomialMonogenic_add_of_isCompact (hn : 2 ≤ n + 1) {K L : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hL : IsCompact L) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Kᶜ) {C : ℝ} {k : ℕ}
    (hC : ∀ x ∉ L, ‖cliffordCoordinates f x‖ ≤ C * (1 + euclideanNorm x) ^ k) :
    ∃ (P : CliffordPolynomial (n + 1)) (v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)),
      PolynomialMonogenic P ∧ SmoothMonogenicOnNhd v Kᶜ ∧ Tendsto (cliffordCoordinates v) (cocompact _) (𝓝 0) ∧
      ∀ x ∉ K, f x = cliffordPolynomialRealize (n + 1) P x + v x := by
  obtain ⟨u, v, hu, hv, hvl, hfuv⟩ := exists_smoothMonogenic_add_of_isCompact hn hK hf
  obtain ⟨Lv, hLv, hLvb⟩ := mem_cocompact.1 (hvl (ball_mem_nhds 0 one_pos))
  have huc : Continuous (cliffordCoordinates u) := (hu.1.cliffordContDiff 0).continuous
  obtain ⟨Cu, hCu⟩ := ((hK.union hL).union hLv).exists_bound_of_continuousOn huc.continuousOn
  obtain ⟨C', hC'def⟩ : ∃ C', C' = max (max Cu 0) (C + 1) := ⟨_, rfl⟩
  have hub : ∀ x, ‖cliffordCoordinates u x‖ ≤ C' * (1 + euclideanNorm x) ^ k := fun x => by
    have hpow : 1 ≤ (1 + euclideanNorm x) ^ k := one_le_pow₀ (by linarith [euclideanNorm_nonneg x])
    have hC'0 : 0 ≤ C' := by rw [hC'def]; exact (le_max_right Cu 0).trans (le_max_left _ _)
    by_cases hx : x ∈ (K ∪ L) ∪ Lv
    · calc ‖cliffordCoordinates u x‖ ≤ max Cu 0 := (hCu x hx).trans (le_max_left _ _)
        _ ≤ C' := hC'def ▸ le_max_left _ _
        _ = C' * 1 := (mul_one _).symm
        _ ≤ C' * (1 + euclideanNorm x) ^ k := mul_le_mul_of_nonneg_left hpow hC'0
    · simp only [Set.mem_union, not_or] at hx
      obtain ⟨⟨hxK, hxL⟩, hxLv⟩ := hx
      have h1 := hC x hxL
      have h2 : ‖cliffordCoordinates v x‖ < 1 := by
        have := hLvb hxLv
        simpa [Metric.mem_ball, dist_zero_right] using this
      have h3 : cliffordCoordinates u x = cliffordCoordinates f x - cliffordCoordinates v x := by
        rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinates_apply, hfuv x hxK, map_add,
          add_sub_cancel_right]
      rw [h3]
      calc ‖cliffordCoordinates f x - cliffordCoordinates v x‖
          ≤ ‖cliffordCoordinates f x‖ + ‖cliffordCoordinates v x‖ := norm_sub_le _ _
        _ ≤ C * (1 + euclideanNorm x) ^ k + 1 * (1 + euclideanNorm x) ^ k := by
          have : (1 : ℝ) ≤ 1 * (1 + euclideanNorm x) ^ k := by rw [one_mul]; exact hpow
          linarith
        _ = (C + 1) * (1 + euclideanNorm x) ^ k := by ring
        _ ≤ C' * (1 + euclideanNorm x) ^ k :=
          mul_le_mul_of_nonneg_right (hC'def ▸ le_max_right _ _) (by positivity)
  obtain ⟨Q, -, hQ, hQu⟩ := exists_polynomialMonogenic_realize_eq_of_growth hn (hu.1.cliffordContDiff 2) hu.2
    (C := C') (k := k) fun y => by
      have := hub (euclideanSpaceEquiv (n + 1) y)
      rwa [euclideanNorm_euclideanSpaceEquiv] at this
  exact ⟨_, v, hQ, hv, hvl, fun x hx => by rw [hQu, hfuv x hx]⟩

/-- **The decomposition outside a compact set, on the right**, `n + 1 ≥ 2`: a function right monogenic off a compact
`K` is `u + v` off `K` with `u` right monogenic on `ℝ^{n+1}` and `v` right monogenic off `K` vanishing at infinity; by
reversion from `exists_smoothMonogenic_add_of_isCompact`. -/
theorem exists_smoothRightMonogenic_add_of_isCompact (hn : 2 ≤ n + 1) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothRightMonogenicOnNhd f Kᶜ) :
    ∃ u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothRightMonogenicOnNhd u univ ∧
      SmoothRightMonogenicOnNhd v Kᶜ ∧ Tendsto (cliffordCoordinates v) (cocompact _) (𝓝 0) ∧
      ∀ x ∉ K, f x = u x + v x := by
  obtain ⟨u, v, hu, hv, hvl, hfuv⟩ := exists_smoothMonogenic_add_of_isCompact hn hK
    (smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse.1 hf)
  refine ⟨smoothReverse u, smoothReverse v, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse, smoothReverse_smoothReverse]
    exact smoothMonogenicOnNhd_univ.2 hu
  · rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse, smoothReverse_smoothReverse]
    exact hv
  · rw [cliffordCoordinates_smoothReverse]
    have := ((reverseCoordEquiv (n + 1)).continuous.tendsto 0).comp hvl
    rwa [map_zero] at this
  · have := congrArg CliffordAlgebra.reverse (hfuv x hx)
    simp only [smoothReverse, CliffordAlgebra.reverse_reverse, map_add] at this ⊢
    exact this

end CliffordAnalysis
