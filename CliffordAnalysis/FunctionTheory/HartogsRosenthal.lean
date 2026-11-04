/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Runge

/-!
# The Hartogs–Rosenthal theorem

On a compact set `K` of Lebesgue measure zero whose complement has no bounded component, every continuous
Clifford-valued function is a uniform limit of monogenic polynomials [BDS82, 18.17, p. 157]; for any null compact `K`, of
functions monogenic off finitely many points of a set meeting each bounded component of the
complement.

* `exists_forall_norm_integral_fundamentalSolution_mul_lt` — the Cauchy integral of a bounded density supported near a
  null compact set is uniformly small: `∫_{(K)_η} |E(x − y)| dy → 0` as `η → 0`, uniformly in `x`.
* `exists_contDiff_norm_sub_lt` — a continuous function on a compact set is a uniform limit of smooth functions of
  compact support, by Stone–Weierstrass in coordinates (`denseRange_aeval_of_injective`).
* `exists_sum_norm_sub_lt_of_volume_eq_zero` — on a null compact set, a continuous function is a uniform limit of sums
  of Cauchy kernels with poles off the set.
* `exists_polynomialMonogenic_norm_sub_lt_of_volume_eq_zero` — **the Hartogs–Rosenthal theorem** [BDS82, 18.17]; and
  `exists_norm_sub_lt_of_volume_eq_zero`, with poles in the bounded components of the complement.

## The argument

Not by duality with measures, as in [BDS82, 18.17] through [BDS82, 17.11], but directly. Approximate `φ` on `K` by a
smooth `h` of compact support; then `h = E ⋆ D h` [BDS82, 17.4–17.5]. Split `D h` by a cutoff `χ` into a part vanishing
near `K`, whose Cauchy integral is uniformly on `K` a limit of sums `∑ E(x − aₖ) cₖ`, `aₖ ∉ K`
(`exists_sum_fundamentalSolution_mul_approx_of_integral`), and a part supported in a thin neighbourhood of `K`, whose
Cauchy integral is small since `K` has measure zero. The kernels with pole off `K` are limits of monogenic polynomials
on `K` (`mem_of_not_isBounded`), so `φ` is.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The Cauchy integral of a density near a null compact set is small**: for `K` compact of measure zero and
`C, ε > 0`, there is `η > 0` with `|∫ E(x − y) Ψ(y) dy| < ε` for every `x` and every continuous `Ψ` bounded by `C` and
vanishing off the `η`-thickening of `K`. Near the pole `|E|` has small integral over a small ball; away from it `E`
is bounded, and the thickening has small measure. -/
theorem exists_forall_norm_integral_fundamentalSolution_mul_lt {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hK0 : volume K = 0) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (x : EuclideanPoint (n + 1)) (Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)),
      Continuous Ψ → (∀ y, ‖Ψ y‖ ≤ C) → (∀ y ∉ thickening η K, Ψ y = 0) →
      ‖∫ y, 𝕄 (cliffordCoordinates (fundamentalSolution (n + 1)) (x - y)) (Ψ y)‖ < ε := by
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  rw [← hEkdef]
  have hEkli : LocallyIntegrable Ek := hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  set a := ‖𝕄‖ * max C 0
  have ha : 0 ≤ a := by positivity
  -- a small ball carrying little of `|E|`
  obtain ⟨ρ, hρ, hρint⟩ : ∃ ρ > 0, ∫ z in ball (0 : EuclideanPoint (n + 1)) ρ, ‖Ek z‖ < ε / (2 * (a + 1)) := by
    have hint : IntegrableOn (fun z => ‖Ek z‖) (ball (0 : EuclideanPoint (n + 1)) 1) :=
      IntegrableOn.mono_set (hEkli.integrableOn_isCompact (isCompact_closedBall 0 1)).norm ball_subset_closedBall
    have hanti : Antitone fun k : ℕ => ball (0 : EuclideanPoint (n + 1)) (1 / ((k : ℝ) + 1)) := fun i j hij =>
      ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
    have hinter : (⋂ k : ℕ, ball (0 : EuclideanPoint (n + 1)) (1 / ((k : ℝ) + 1))) = {0} := by
      ext z
      simp only [mem_iInter, mem_ball_zero_iff, mem_singleton_iff]
      refine ⟨fun h => by_contra fun hz => ?_, fun h k => by rw [h, norm_zero]; positivity⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hz)
      exact lt_asymm (h k) hk
    have ht := tendsto_setIntegral_of_antitone (fun k => measurableSet_ball) hanti
      ⟨0, by simpa using hint⟩
    rw [hinter, Measure.restrict_eq_zero.2 (measure_singleton 0), integral_zero_measure] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * (a + 1)) by positivity))).exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
  -- `E` is bounded off that ball
  obtain ⟨B, hB0, hB⟩ := exists_norm_fundamentalSolution_le (n := n) hρ
  rw [← hEkdef] at hB
  -- a thin thickening of `K`
  obtain ⟨η, hη, hηvol⟩ : ∃ η > 0, volume.real (thickening η K) < ε / (2 * (a * B + 1)) := by
    have ht := tendsto_measure_thickening_of_isClosed (μ := volume)
      ⟨1, one_pos, (hK.isBounded.thickening.measure_lt_top).ne⟩ hK.isClosed
    rw [hK0] at ht
    have hpos : (0 : ENNReal) < ENNReal.ofReal (ε / (2 * (a * B + 1))) := by
      rw [ENNReal.ofReal_pos]; positivity
    obtain ⟨η, hη, hηlt⟩ := ((ht.eventually (gt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
    refine ⟨η, hηlt, ?_⟩
    rw [measureReal_def, ← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hK.isBounded.thickening.measure_lt_top).ne]
    exact hη
  refine ⟨η, hη, fun x Ψ hΨc hΨC hΨ0 => ?_⟩
  -- the dominating function
  set A := thickening η K
  have hAm : MeasurableSet A := isOpen_thickening.measurableSet
  have hAfin : volume A ≠ ⊤ := (hK.isBounded.thickening.measure_lt_top).ne
  set G : EuclideanPoint (n + 1) → ℝ := fun y =>
    a * ((ball (0 : EuclideanPoint (n + 1)) ρ).indicator (fun z => ‖Ek z‖) (x - y) + A.indicator (fun _ => B) y)
  have hGint : Integrable G := by
    have h1 : Integrable ((ball (0 : EuclideanPoint (n + 1)) ρ).indicator fun z => ‖Ek z‖) :=
      (integrable_indicator_iff measurableSet_ball).2
        (IntegrableOn.mono_set (hEkli.integrableOn_isCompact (isCompact_closedBall 0 ρ)).norm ball_subset_closedBall)
    exact ((h1.comp_sub_left x).add ((integrable_indicator_iff hAm).2 (integrableOn_const hAfin))).const_mul a
  have hbound : ∀ y, ‖𝕄 (Ek (x - y)) (Ψ y)‖ ≤ G y := by
    intro y
    by_cases hyA : y ∈ A
    · have hΨy : ‖Ψ y‖ ≤ max C 0 := (hΨC y).trans (le_max_left _ _)
      calc ‖𝕄 (Ek (x - y)) (Ψ y)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖Ψ y‖ := (𝕄).le_opNorm₂ _ _
        _ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * max C 0 := by gcongr
        _ = a * ‖Ek (x - y)‖ := by simp only [a]; ring
        _ ≤ G y := by
          refine mul_le_mul_of_nonneg_left ?_ ha
          rw [indicator_of_mem hyA]
          by_cases hb : x - y ∈ ball (0 : EuclideanPoint (n + 1)) ρ
          · rw [indicator_of_mem hb]; linarith
          · rw [indicator_of_notMem hb, zero_add]
            exact hB _ ((not_lt.1 fun h => hb (mem_ball_zero_iff.2 h)).trans (norm_le_euclideanNorm _))
    · rw [hΨ0 y hyA, map_zero, norm_zero]
      exact mul_nonneg ha (add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)
        (indicator_nonneg (fun _ _ => hB0) _))
  have hGval : ∫ y, G y = a * ((∫ z in ball (0 : EuclideanPoint (n + 1)) ρ, ‖Ek z‖) + B * volume.real A) := by
    simp only [G]
    rw [integral_const_mul, integral_add ((integrable_indicator_iff measurableSet_ball).2
        (IntegrableOn.mono_set (hEkli.integrableOn_isCompact (isCompact_closedBall 0 ρ)).norm ball_subset_closedBall)
        |>.comp_sub_left x) ((integrable_indicator_iff hAm).2 (integrableOn_const hAfin)),
      integral_sub_left_eq_self (fun z => (ball (0 : EuclideanPoint (n + 1)) ρ).indicator (fun z => ‖Ek z‖) z),
      integral_indicator measurableSet_ball, integral_indicator_const _ hAm, smul_eq_mul, mul_comm B]
  calc ‖∫ y, 𝕄 (Ek (x - y)) (Ψ y)‖ ≤ ∫ y, ‖𝕄 (Ek (x - y)) (Ψ y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, G y := integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) hGint
        (Eventually.of_forall hbound)
    _ = a * ((∫ z in ball (0 : EuclideanPoint (n + 1)) ρ, ‖Ek z‖) + B * volume.real A) := hGval
    _ ≤ a * (ε / (2 * (a + 1)) + B * (ε / (2 * (a * B + 1)))) := by
        gcongr
    _ < ε := by
        have h1 : a * (ε / (2 * (a + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 : a * (B * (ε / (2 * (a * B + 1)))) < ε / 2 := by
          rw [← mul_assoc, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg ha hB0]
        linarith [mul_add a (ε / (2 * (a + 1))) (B * (ε / (2 * (a * B + 1))))]

/-- A real polynomial in the coordinates is smooth. -/
theorem contDiff_mvPolynomial_eval (p : MvPolynomial (Fin (n + 1)) ℝ) :
    ContDiff ℝ ∞ fun x : EuclideanPoint (n + 1) => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (contDiff_apply ℝ (fun _ => ℝ) i)

/-- **Smooth functions of compact support are dense in `C(K)`**: a function continuous on a compact `K` is, uniformly
on `K`, within `ε` of the coordinates of a smooth Clifford-valued function of compact support — in each coordinate a
real polynomial (Stone–Weierstrass, `denseRange_aeval_of_injective`), times a cutoff equal to `1` near `K`. -/
theorem exists_contDiff_norm_sub_lt {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {φ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hφ : ContinuousOn φ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmoothOn h univ ∧
      HasCompactSupport h ∧ ∀ x ∈ K, ‖φ x - cliffordCoordinates h x‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨c, hcdef⟩ : ∃ c : Fin (n + 1) → C(K, ℝ), c = fun i => ⟨fun x => (x : EuclideanPoint (n + 1)) i,
      (continuous_apply i).comp continuous_subtype_val⟩ := ⟨_, rfl⟩
  have hc : Function.Injective fun (x : K) i => c i x := fun x y h =>
    Subtype.ext (funext fun i => by simpa [hcdef] using congrFun h i)
  have hd := denseRange_aeval_of_injective c hc
  have heval : ∀ (p : MvPolynomial (Fin (n + 1)) ℝ) (x : K),
      (MvPolynomial.aeval c p : C(K, ℝ)) x = MvPolynomial.eval (x : EuclideanPoint (n + 1)) p := by
    intro p x
    induction p using MvPolynomial.induction_on with
    | C r => simp [algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, hcdef]
      rfl
  choose p hp using fun s : Finset (Fin (n + 1)) => Metric.denseRange_iff.1 hd
    ⟨fun x : K => φ x s, (continuous_apply s).comp (hφ.domRestrict)⟩ ε hε
  obtain ⟨δ, hδ, -, χ, hχc, hχs, -, -, hχ1⟩ := exists_contDiff_cutoff hK isOpen_univ (subset_univ K)
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      ψ = fun x => χ x • fun s => MvPolynomial.eval x (p s) := ⟨_, rfl⟩
  have hψs : HasCompactSupport ψ := hψdef ▸ hχs.smul_right
  refine ⟨fun x => (𝔈).symm (ψ x), ?_, hψs.comp_left (map_zero _), fun x hx => ?_⟩
  · rw [CliffordSmoothOn, show cliffordCoordinates (fun x => (𝔈).symm (ψ x)) = ψ by
      funext x; simp [cliffordCoordinates_apply]]
    rw [hψdef]
    exact (hχc.smul (contDiff_pi.2 fun s => contDiff_mvPolynomial_eval (p s))).contDiffOn
  · rw [show cliffordCoordinates (fun x => (𝔈).symm (ψ x)) x = ψ x by simp [cliffordCoordinates_apply], hψdef]
    simp only [hχ1 x (self_subset_thickening hδ K hx), one_smul]
    rw [pi_norm_lt_iff hε]
    intro s
    have h := ContinuousMap.dist_apply_le_dist (f := ⟨fun x : K => φ x s, (continuous_apply s).comp hφ.domRestrict⟩)
      (g := MvPolynomial.aeval c (p s)) ⟨x, hx⟩
    rw [heval, dist_eq_norm] at h
    simpa using h.trans_lt (hp s)

/-- The restrictions of the monogenic polynomials to `K`, as a subspace of `C(K)`. -/
theorem exists_submodule_polynomialMonogenic (K : Set 𝔼) :
    ∃ S : Submodule ℝ C(K, EuclideanCliffordCoordinates (n + 1)),
      (∀ φ ∈ S, ∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧
        ∀ x : K, φ x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x) ∧
      ∀ P : CliffordPolynomial (n + 1), PolynomialMonogenic P → ∀ φ : C(K, EuclideanCliffordCoordinates (n + 1)),
        (∀ x : K, φ x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x) → φ ∈ S := by
  have hρc : ∀ P : CliffordPolynomial (n + 1),
      Continuous fun x : K => cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x := fun P =>
    (cliffordPolynomialRealize_smooth P).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CliffordPolynomial (n + 1) →ₗ[ℝ] C(K, EuclideanCliffordCoordinates (n + 1)),
      ∀ P (x : K), ρ P x = cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x :=
    ⟨{ toFun := fun P => ⟨_, hρc P⟩
       map_add' := fun P Q => by
         ext x s
         simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_add]
       map_smul' := fun r P => by
         ext x s
         simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul] }, fun _ _ => rfl⟩
  refine ⟨(LinearMap.ker (polynomialDiracLinearMap (n := n + 1))).map ρ, fun φ hφ => ?_, fun P hP φ hφ => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hφ
    exact ⟨P, by rw [LinearMap.mem_ker, polynomialDiracLinearMap_apply] at hP; exact hP, hρ P⟩
  · rw [show φ = ρ P from ContinuousMap.ext fun x => by rw [hφ, hρ]]
    exact Submodule.mem_map_of_mem (by rw [LinearMap.mem_ker, polynomialDiracLinearMap_apply]; exact hP)

/-- **On a null compact set, continuous functions are limits of sums of Cauchy kernels**: for `K` compact of measure
zero and `φ` continuous on `K`, some `∑ₖ E(x − aₖ) cₖ`, `aₖ ∉ K`, is uniformly within `δ` of `φ` on `K`. A smooth `h` of
compact support is near `φ` on `K` (`exists_contDiff_norm_sub_lt`) and is `E ⋆ D h`; cut `D h` by `χ`, `1` near `K` and
`0` off its `η`-thickening: the part vanishing near `K` gives the sums
(`exists_sum_fundamentalSolution_mul_approx_of_integral`), the other a uniformly small integral
(`exists_forall_norm_integral_fundamentalSolution_mul_lt`). -/
theorem exists_sum_norm_sub_lt_of_volume_eq_zero {K : Set 𝔼} (hK : IsCompact K) (hK0 : volume K = 0)
    {Φ : EuclideanCliffordAlgebra (n + 1) → 𝔼 → C(K, EuclideanCliffordCoordinates (n + 1))}
    (hΦ : ∀ c, ∀ a ∉ K, ∀ x : K, Φ c a x =
      cliffordCoordinatesL2 (fun w => fundamentalSolution (n + 1) w * c) (x - a))
    {φ : 𝔼 → EuclideanCliffordCoordinates (n + 1)} (hφ : ContinuousOn φ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (a : ℕ → 𝔼) (c : ℕ → EuclideanCliffordAlgebra (n + 1)), (∀ k < N, a k ∉ K) ∧
      ∀ x : K, ‖φ x - (∑ k ∈ Finset.range N, Φ (c k) (a k)) x‖ < δ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ => 0, fun _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim, fun x => x.2.elim⟩
  -- in the coordinate model
  set K' := 𝔢 '' K
  have hK' : IsCompact K' := hK.image (𝔢).continuous
  have hK'0 : volume K' = 0 := by
    rw [show K' = (𝔢).symm ⁻¹' K from (𝔢).image_eq_preimage_symm K]
    rw [measurePreserving_euclideanSpaceEquiv_symm.measure_preimage hK.isClosed.measurableSet.nullMeasurableSet,
      hK0]
  have hφ' : ContinuousOn (fun y => φ ((𝔢).symm y)) K' :=
    hφ.comp (𝔢).symm.continuous.continuousOn fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy; simpa using hx
  -- a smooth `h` near `φ`, and its density `Ψ = D h`
  obtain ⟨h, hhs, hhc, hhφ⟩ := exists_contDiff_norm_sub_lt hK' hφ' (show 0 < δ / 4 by positivity)
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ψ = cliffordCoordinates (smoothDirac h) := ⟨_, rfl⟩
  have hΨc : Continuous Ψ := by
    rw [hΨdef, ← continuousOn_univ]
    exact (show ContDiffOn ℝ ∞ _ _ from hhs.smoothDirac isOpen_univ).continuousOn
  have hΨs : HasCompactSupport Ψ := by
    refine hhc.mono' fun y hy => by_contra fun hy' => hy ?_
    have hev : h =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hy'
    rw [hΨdef, cliffordCoordinates_apply, smoothDirac_congr_of_eventuallyEq hev]
    simp [show (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra (n + 1))) = 0 from rfl]
  have hrep : ∀ x, cliffordCoordinates h x = ∫ y, 𝕄 (cliffordCoordinates (fundamentalSolution (n + 1)) (x - y))
      (Ψ y) := fun x => by
    rw [cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac
      (show ContDiffOn ℝ 1 _ _ from hhs.cliffordContDiffOn 1) hhc x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hΨdef, cliffordCoordinates_apply, cliffordMulCoord_apply]
  obtain ⟨C, hC⟩ := hΨc.bounded_above_of_compact_support hΨs
  -- the thin part
  obtain ⟨η, hη, hηsmall⟩ := exists_forall_norm_integral_fundamentalSolution_mul_lt hK' hK'0 C
    (show 0 < δ / 4 by positivity)
  obtain ⟨χ, hχdef⟩ : ∃ χ : EuclideanPoint (n + 1) → ℝ,
      χ = fun y => min 1 (max 0 (2 - 4 * infDist y K' / η)) := ⟨_, rfl⟩
  have hχc : Continuous χ := by
    rw [hχdef]
    exact continuous_const.min (continuous_const.max (continuous_const.sub
      ((continuous_const.mul (continuous_infDist_pt K')).div_const η)))
  have hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y => by
    rw [hχdef]
    dsimp only
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hK'ne : K'.Nonempty := hKne.image _
  have hχ1 : ∀ y ∈ thickening (η / 4) K', χ y = 1 := fun y hy => by
    rw [mem_thickening_iff_infDist_lt hK'ne] at hy
    rw [hχdef]
    dsimp only
    refine min_eq_left (le_max_of_le_right ?_)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hη]
    linarith
  have hχ0 : ∀ y ∉ thickening η K', χ y = 0 := fun y hy => by
    rw [mem_thickening_iff_infDist_lt hK'ne, not_lt] at hy
    rw [hχdef]
    dsimp only
    have : 2 - 4 * infDist y K' / η ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hη]; linarith
    rw [max_eq_left this, min_eq_right zero_le_one]
  -- the far part, by Riemann sums
  have hsupp : ∀ g : EuclideanPoint (n + 1) → ℝ, HasCompactSupport fun y => g y • Ψ y := fun g =>
    hΨs.mono' fun y hy => subset_tsupport _ fun h0 => hy (by simp [h0])
  have hΨ1c : Continuous fun y => (1 - χ y) • Ψ y := (continuous_const.sub hχc).smul hΨc
  have hΨ2c : Continuous fun y => χ y • Ψ y := hχc.smul hΨc
  obtain ⟨N, a, c, haK, -, happ⟩ := exists_sum_fundamentalSolution_mul_approx_of_integral hK'
    (show 0 < η / 4 by positivity) hΨ1c (hsupp fun y => 1 - χ y)
    (fun y hy => by simp [hχ1 y hy]) (show 0 < δ / 4 by positivity)
  have hnot : ∀ k < N, (𝔢).symm (a k) ∉ K := fun k hk h => haK k hk ⟨_, h, by simp⟩
  refine ⟨N, fun k => (𝔢).symm (a k), c, hnot, fun x => ?_⟩
  -- the three errors at `x`
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkli : LocallyIntegrable Ek := hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  set y₀ := 𝔢 (x : 𝔼)
  have hint : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1), Continuous G →
      HasCompactSupport G → Integrable fun y => 𝕄 (Ek (y₀ - y)) (G y) := fun G hGc hGs => by
    have hconv := hGs.convolutionExists_right 𝕄 hEkli hGc y₀
    have := hconv.comp_sub_left y₀
    simpa only [sub_sub_cancel] using this
  have hsplit : (∫ y, 𝕄 (Ek (y₀ - y)) (Ψ y)) = (∫ y, 𝕄 (Ek (y₀ - y)) ((1 - χ y) • Ψ y)) +
      ∫ y, 𝕄 (Ek (y₀ - y)) (χ y • Ψ y) := by
    rw [← integral_add (hint _ hΨ1c (hsupp fun y => 1 - χ y)) (hint _ hΨ2c (hsupp χ))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [← map_add, ← add_smul, sub_add_cancel, one_smul]
  have h1 : ‖φ x - cliffordCoordinates h y₀‖ < δ / 4 := by
    have := hhφ y₀ ⟨x, x.2, rfl⟩
    simpa [y₀] using this
  have h2 := happ y₀ ⟨x, x.2, rfl⟩
  have h3 := hηsmall y₀ (fun y => χ y • Ψ y) hΨ2c
    (fun y => by
      rw [norm_smul, Real.norm_of_nonneg (hχ01 y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 y).2).trans (hC y))
    (fun y hy => by simp [hχ0 y hy])
  rw [← hEkdef] at h2 h3
  have hsum : (∑ k ∈ Finset.range N, Φ (c k) ((𝔢).symm (a k))) x =
      𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (y₀ - a k) * c k) := by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hΦ _ _ (hnot k (Finset.mem_range.1 hk)) x]
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_sub, y₀]
  rw [hsum]
  refine lt_of_le_of_lt ?_ (show 3 * (δ / 4) < δ by linarith)
  rw [hrep, ← hEkdef, hsplit] at h1
  calc ‖φ x - 𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (y₀ - a k) * c k)‖
      = ‖(φ x - ((∫ y, 𝕄 (Ek (y₀ - y)) ((1 - χ y) • Ψ y)) + ∫ y, 𝕄 (Ek (y₀ - y)) (χ y • Ψ y))) +
          ((∫ y, 𝕄 (Ek (y₀ - y)) ((1 - χ y) • Ψ y)) -
            𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (y₀ - a k) * c k)) +
          ∫ y, 𝕄 (Ek (y₀ - y)) (χ y • Ψ y)‖ := by congr 1; abel
    _ ≤ ‖φ x - ((∫ y, 𝕄 (Ek (y₀ - y)) ((1 - χ y) • Ψ y)) + ∫ y, 𝕄 (Ek (y₀ - y)) (χ y • Ψ y))‖ +
          ‖(∫ y, 𝕄 (Ek (y₀ - y)) ((1 - χ y) • Ψ y)) -
            𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (y₀ - a k) * c k)‖ +
          ‖∫ y, 𝕄 (Ek (y₀ - y)) (χ y • Ψ y)‖ := norm_add₃_le
    _ ≤ 3 * (δ / 4) := by linarith

/-- **The Hartogs–Rosenthal theorem** [BDS82, 18.17, p. 157], `n + 1 ≥ 2`: for `K` compact of Lebesgue measure zero
with no bounded component of `ℝ^{n+1} ∖ K` (for instance with connected complement), every `φ` continuous on `K` is,
uniformly on `K`, within `ε` of a monogenic polynomial: sums of Cauchy kernels approximate `φ`
(`exists_sum_norm_sub_lt_of_volume_eq_zero`), and monogenic polynomials the kernels (`mem_of_not_isBounded`). -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_volume_eq_zero (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K)
    (hK0 : volume K = 0) (hKb : ∀ a ∉ K, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a))
    {φ : 𝔼 → EuclideanCliffordCoordinates (n + 1)} (hφ : ContinuousOn φ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CliffordPolynomial (n + 1), PolynomialMonogenic P ∧
      ∀ x ∈ K, ‖φ x - cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨S, hSP, hPS⟩ := exists_submodule_polynomialMonogenic (n := n) K
  have hM : IsClosed (S.topologicalClosure : Set C(K, EuclideanCliffordCoordinates (n + 1))) :=
    S.isClosed_topologicalClosure
  choose Φ hΦ hΦc using fun c : EuclideanCliffordAlgebra (n + 1) =>
    exists_continuousOn_fundamentalSolution_mul_restrict (K := K) c
  obtain ⟨N, a, c, haK, happ⟩ := exists_sum_norm_sub_lt_of_volume_eq_zero hK hK0 hΦ hφ (half_pos hε)
  have hsum : ∑ k ∈ Finset.range N, Φ (c k) (a k) ∈ S.topologicalClosure :=
    Submodule.sum_mem _ fun k hk => mem_of_not_isBounded hn hK hKb (hΦ _) (hΦc _) hM
      (fun P hP ψ hψ => S.le_topologicalClosure (hPS P hP ψ hψ)) (haK k (Finset.mem_range.1 hk))
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hsum
  obtain ⟨ψ, hψS, hψ⟩ := hsum (ε / 2) (half_pos hε)
  obtain ⟨P, hP, hPψ⟩ := hSP ψ hψS
  refine ⟨P, hP, fun x hx => ?_⟩
  have h := ContinuousMap.dist_apply_le_dist (f := ∑ k ∈ Finset.range N, Φ (c k) (a k)) (g := ψ) ⟨x, hx⟩
  rw [hPψ, dist_eq_norm] at h
  calc ‖φ x - cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖
      ≤ ‖φ x - (∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩‖ +
        ‖(∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩ -
          cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) P) x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (happ ⟨x, hx⟩) (h.trans_lt hψ)
    _ = ε := add_halves ε

/-- **The Hartogs–Rosenthal theorem with poles** [BDS82, 18.17, p. 157], `n + 1 ≥ 2`: for `K` compact of Lebesgue
measure zero and `S` with a point in each bounded component of `ℝ^{n+1} ∖ K`, every `φ` continuous on `K` is, uniformly
on `K`, within `ε` of a function monogenic of class `C¹` off finitely many points of `S`: sums of Cauchy kernels
approximate `φ` (`exists_sum_norm_sub_lt_of_volume_eq_zero`), and such functions the sums
(`exists_norm_sum_sub_lt_of_mem_connectedComponentIn`). -/
theorem exists_norm_sub_lt_of_volume_eq_zero (hn : 2 ≤ n + 1) {K : Set 𝔼} (hK : IsCompact K) (hK0 : volume K = 0)
    {S : Set 𝔼} (hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ s ∈ S, s ∈ connectedComponentIn Kᶜ a)
    {φ : 𝔼 → EuclideanCliffordCoordinates (n + 1)} (hφ : ContinuousOn φ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset 𝔼, (T : Set 𝔼) ⊆ S ∧ ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 g (𝔢 '' T)ᶜ ∧ EqOn (smoothDirac g) 0 (𝔢 '' T)ᶜ ∧
      ∀ x ∈ K, ‖φ x - cliffordCoordinatesL2 g x‖ < ε := by
  choose Φ hΦ hΦc using fun c : EuclideanCliffordAlgebra (n + 1) =>
    exists_continuousOn_fundamentalSolution_mul_restrict (K := K) c
  obtain ⟨N, a, c, haK, happ⟩ := exists_sum_norm_sub_lt_of_volume_eq_zero hK hK0 hΦ hφ (half_pos hε)
  obtain ⟨T, hTS, g, hg1, hgD, hg⟩ :=
    exists_norm_sum_sub_lt_of_mem_connectedComponentIn hn hK hS hΦ hΦc N a c haK (half_pos hε)
  refine ⟨T, hTS, g, hg1, hgD, fun x hx => ?_⟩
  calc ‖φ x - cliffordCoordinatesL2 g x‖
      ≤ ‖φ x - (∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩‖ +
        ‖(∑ k ∈ Finset.range N, Φ (c k) (a k)) ⟨x, hx⟩ - cliffordCoordinatesL2 g x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (happ ⟨x, hx⟩) (hg ⟨x, hx⟩)
    _ = ε := add_halves ε

end CliffordAnalysis
