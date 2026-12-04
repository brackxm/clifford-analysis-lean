/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicSolutionDerivatives
public import ClassicalAnalysis.DistributionTheory.NonExtendableFunction
public import ClassicalAnalysis.DistributionTheory.LocalStructure
public import ClassicalAnalysis.DistributionTheory.Restriction

/-!
# Right-hand sides that are not of slow growth

[BP82, 5.3–5.4], on a bounded open `Ω ⊆ ℝ^{n+1}`: a function `f ∈ L₁^{loc}(Ω; A)` is of slow growth
in `Ω` when it extends to an `A`-distribution on `ℝ^{n+1}` (`IsCKExtendable`).

* `not_isCKExtendable_ckExpInvBoundary` — **5.3**: in general it does not; `exp(1/(R − ‖x − c‖))`
  on the ball `‖x − c‖ < R` is locally integrable there and extends to no distribution.
* `isCKWeakSolution_ckNewtonianPotential_shrink` — **5.4**, with the cut-off read as the
  indicator of `Ω_ε`: for every `f ∈ L₁^{loc}(Ω; A)`, `E_k ∗ (1_{Ω_ε} f)` is a weak solution of
  `D^{k+1}u = f` in `Ω_ε`, `f` being integrable on `Ω_ε`, whose closure is a compact subset of `Ω`.
* `isCKExtendable_tfae` — **5.3's characterization**: `f` is of slow growth iff `f = ∂^βh` in `Ω`
  for a derivative `∂^β` and `h` continuous on `Ω̄`, iff `f` extends to an `A`-distribution
  supported in `Ω̄`; from an extension to `h` by the local structure of a distribution
  (`exists_eq_deriv_of_isCKExtendable`, [Sch66, III §6, Théorème XXI]), from `h` to a distribution
  supported in `Ω̄` as `(−1)^{|β|} ∂^β(1_{Ω̄} h)` (`exists_dsupport_subset_of_eq_deriv`).
* `isCKDistributionalSolution_ckRestrict_ckConvLeft` — **5.3's last paragraph**: for an extension
  `T̃_f` with compact support, `D^{k+1}(E_k ∗ T̃_f) = T̃_f` on `ℝ^{n+1}`
  (`ckDistributionalDirac_iterate_ckConvLeft_ckFundDist`), and its restriction to `Ω`
  (`ckRestrict`, commuting with `D`: `ckDiracOn_iterate_ckRestrict`) is a distributional solution of
  `D^{k+1}u = f` in `Ω`, and so, by Theorem 3.6, a weak solution in `L_{q₀}^{loc}(Ω; A)`
  (`exists_ckDistSolution_ckRestrict_ckConvLeft`).
* `not_forall_isCKWeakSolution_cutoff_printed` — **5.4 as printed**, with "the same mollifier
  `α_ε` as in 3.2", supported in `|x| < ε`, fails: for `Ω` the ball of radius `3` about a point at
  distance `5` from `0` and `f = exp(1/(3 − ‖x − c‖))`, not of slow growth, `α_1f = 0`, and `0` is no
  weak solution of `D^{k+1}u = f` in `Ω_1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped ContDiff Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **[BP82, 5.3]: `f` is of slow growth in `Ω`**: it extends to an `A`-distribution on
`ℝ^{n+1}`, `⟨T, φ⟩ = ∫ φ f` for the test functions supported in `Ω`. -/
def IsCKExtendable (Ω : Opens (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∃ T : CKDistribution n, ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω →
    T φ = ∫ x, φ x • 𝔈 n (f x)

/-- `exp(1/(R − ‖x − c‖))` on `‖x − c‖ < R`, a scalar in `A`. -/
def ckExpInvBoundary (c : EuclideanPoint (n + 1)) (R : ℝ) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  expInvBoundaryDist c R x • (1 : EuclideanCliffordAlgebra n)

theorem coords_ckExpInvBoundary (c : EuclideanPoint (n + 1)) (R : ℝ) (x : EuclideanPoint (n + 1)) :
    𝔈 n (ckExpInvBoundary c R x) = expInvBoundaryDist c R x • Pi.single ∅ 1 := by
  rw [ckExpInvBoundary, map_smul, euclideanCliffordCoordinateEquiv_one]

theorem locallyIntegrableOn_ckExpInvBoundary (c : EuclideanPoint (n + 1)) (R : ℝ) :
    LocallyIntegrableOn (fun x => 𝔈 n (ckExpInvBoundary c R x)) (ball c R) := by
  simp_rw [coords_ckExpInvBoundary]
  exact ((continuousOn_expInvBoundaryDist c R).smul continuousOn_const).locallyIntegrableOn
    measurableSet_ball

/-- **[BP82, 5.3]**: `exp(1/(R − ‖x − c‖))` is not of slow growth in the ball `‖x − c‖ < R`. -/
theorem not_isCKExtendable_ckExpInvBoundary (c : EuclideanPoint (n + 1)) {R : ℝ} (hR : 0 < R) :
    ¬ IsCKExtendable ⟨ball c R, isOpen_ball⟩ (ckExpInvBoundary c R) := by
  rintro ⟨T, hT⟩
  refine not_exists_distribution_eq_expInvBoundaryDist (Nat.succ_pos n) c hR
    ⟨ckDistCoord ∅ T, fun φ hφ => ?_⟩
  rw [ckDistCoord_apply, hT φ hφ]
  have hi : Integrable (fun x => φ x • 𝔈 n (ckExpInvBoundary c R x)) :=
    (testRestrict (Ω' := (⟨ball c R, isOpen_ball⟩ : Opens (EuclideanPoint (n + 1)))) φ
      hφ).integrable_smul
      (locallyIntegrableOn_ckExpInvBoundary c R)
  rw [show (∫ x, φ x • 𝔈 n (ckExpInvBoundary c R x)) ∅ =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) ∅)
        (∫ x, φ x • 𝔈 n (ckExpInvBoundary c R x)) from rfl,
    ← (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) ∅).integral_comp_comm hi]
  simp [coords_ckExpInvBoundary]

/-- **[BP82, 5.4]**, the cut-off read as the indicator of `Ω_ε`: on a bounded `Ω`, for
`f ∈ L₁^{loc}(Ω; A)`, `E_k ∗ (1_{Ω_ε} f)` is a weak solution of `D^{k+1}u = f` in `Ω_ε`. -/
theorem isCKWeakSolution_ckNewtonianPotential_shrink (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) {ε : ℝ} (hε : 0 < ε) :
    IsCKWeakSolution k (shrinkOpens Ω ε)
      (ckNewtonianPotential k ((shrinkOpens Ω ε : Set (EuclideanPoint (n + 1))).indicator f)) f := by
  have hsub := closure_shrinkOpens_subset (Ω := Ω) hε
  have hc : IsCompact (closure (shrinkOpens Ω ε : Set (EuclideanPoint (n + 1)))) :=
    (hΩ.subset (subset_closure.trans hsub)).isCompact_closure
  exact isCKWeakSolution_ckNewtonianPotential_indicator k
    (hΩ.subset (shrinkOpens_subset hε.le)) (shrinkOpens Ω ε).isOpen.measurableSet
    ((hf.integrableOn_compact_subset hsub hc).mono_set subset_closure)

/-- **[BP82, 5.4] as printed fails**: "with the same mollifier `α_ε` as in 3.2", supported in
`|x| < ε`, `E_k ∗ α_εf` need not be a weak solution of `D^{k+1}u = f` in `Ω_ε` for `f` not of slow
growth: for `Ω = B(c, 3)`, `‖c‖ = 5`, `f = exp(1/(3 − ‖x − c‖))` and `ε = 1`, `α_1f = 0`. -/
theorem not_forall_isCKWeakSolution_cutoff_printed (k : ℕ) :
    ¬ ∀ (Ω : Opens (EuclideanPoint (n + 1))), Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))) →
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω → ¬ IsCKExtendable Ω f →
        ∀ (ε : ℝ) (hε : 0 < ε), IsCKWeakSolution k (shrinkOpens Ω ε)
          (ckNewtonianPotential k (fun x => (ckCutoff hε x : ℝ) •
            (Ω : Set (EuclideanPoint (n + 1))).indicator f x)) f := by
  intro h
  set e : EuclideanPoint (n + 1) := Pi.single 0 1
  have he : ‖e‖ = 1 := by rw [Pi.norm_single, norm_one]
  set c : EuclideanPoint (n + 1) := (5 : ℝ) • e
  have hc : ‖c‖ = 5 := by rw [norm_smul, he]; norm_num
  set Ω : Opens (EuclideanPoint (n + 1)) := ⟨ball c 3, isOpen_ball⟩
  set f := ckExpInvBoundary (n := n) c 3
  have hw := h Ω isBounded_ball f (locallyIntegrableOn_ckExpInvBoundary c 3)
    (not_isCKExtendable_ckExpInvBoundary c (by norm_num)) 1 one_pos
  -- `α_1 f = 0`
  have h0 : (fun x => (ckCutoff (n := n) one_pos x : ℝ) •
      (Ω : Set (EuclideanPoint (n + 1))).indicator f x) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ (Ω : Set (EuclideanPoint (n + 1)))
    · have hx' : ‖x - c‖ < 3 := by simpa [Ω, mem_ball, dist_eq_norm] using hx
      have : (ckCutoff (n := n) one_pos x : ℝ) = 0 := (ckCutoff one_pos).zero_of_le_dist (by
        show (1 : ℝ) ≤ dist x 0
        rw [dist_zero_right]
        have := norm_sub_norm_le c x
        rw [hc, norm_sub_rev] at this
        linarith)
      simp [this]
    · simp [hx]
  rw [h0] at hw
  have hP : ckNewtonianPotential (n := n) k (fun _ => 0) = fun _ => 0 := by
    funext y; simp [ckNewtonianPotential]
  rw [hP] at hw
  -- the test function `ψ = b(· − c)`, `b` a bump of radius `1`
  set b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun x => (b x : ℝ) • 1
  have hψc : ContDiff ℝ ∞ (fun y => 𝔈 n (ψ y)) := by
    simp only [ψ, map_smul]
    exact b.contDiff.smul contDiff_const
  have hψs : tsupport ψ ⊆ closedBall c 1 := by
    refine (tsupport_smul_subset_left _ _).trans ?_
    rw [b.tsupport_eq]
  have hψcs : HasCompactSupport ψ :=
    (isCompact_closedBall c 1).of_isClosed_subset (isClosed_tsupport _) hψs
  have hψΩ : tsupport ψ ⊆ shrinkOpens Ω 1 := fun x hx => by
    refine mem_shrinkOpens.2 ⟨3 / 2, by norm_num, fun z hz => ?_⟩
    have hx' := hψs hx
    rw [mem_closedBall, dist_eq_norm] at hx'
    rw [mem_ball, dist_eq_norm] at hz
    show z ∈ ball c 3
    rw [mem_ball, dist_eq_norm]
    calc ‖z - c‖ = ‖(z - x) + (x - c)‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x - c‖ := norm_add_le _ _
      _ < 3 := by linarith
  have hwψ := hw ψ (hψc.of_le (by exact_mod_cast le_top)) hψcs hψΩ
  simp only [mul_zero, map_zero, integral_zero] at hwψ
  -- the right-hand side is not zero
  set g : EuclideanPoint (n + 1) → ℝ := fun x => b x * expInvBoundaryDist c 3 x
  have hcoord : ∀ x, 𝔈 n (ψ x * f x) = g x • Pi.single ∅ 1 := fun x => by
    simp only [ψ, f, ckExpInvBoundary, smul_mul_smul, one_mul, map_smul, euclideanCliffordCoordinateEquiv_one, g]
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ ball c 3
    · exact b.continuous.continuousAt.mul
        ((continuousOn_expInvBoundaryDist c 3).continuousAt (isOpen_ball.mem_nhds hx))
    · have hx1 : x ∉ tsupport (fun x => (b x : ℝ)) := by
        rw [b.tsupport_eq]; intro h'
        exact hx (closedBall_subset_ball (by norm_num) h')
      have hev : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx1] with y hy
        simp [g, hy]
      exact continuousAt_const.congr hev.symm
  have hgcs : HasCompactSupport g := b.hasCompactSupport.mul_right
  have hgpos : 0 < ∫ x, g x :=
    hgc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgcs
      (fun x => mul_nonneg b.nonneg (expInvBoundaryDist_nonneg c 3 x)) (x := c) (by
        simp only [g, b.one_of_mem_closedBall (mem_closedBall_self (by norm_num)), one_mul,
          expInvBoundaryDist, sub_self, norm_zero]
        norm_num)
  have hint : Integrable (fun x => g x • (Pi.single ∅ 1 : EuclideanCliffordCoordinates n)) :=
    (hgc.integrable_of_hasCompactSupport hgcs).smul_const _
  simp_rw [hcoord] at hwψ
  rw [integral_smul_const] at hwψ
  have := congrFun hwψ ∅
  rw [Pi.zero_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
    mul_one] at this
  exact hgpos.ne' ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (by norm_num)))

/-! ## 5.3: the functions of slow growth -/

/-- The restriction of an `A`-distribution on `ℝ^{n+1}` to an open `Ω`. -/
abbrev ckRestrict (Ω : Opens (EuclideanPoint (n + 1))) :
    CKDistribution n →L[ℝ] 𝓓'(Ω, EuclideanCliffordCoordinates n) :=
  distRestrict (le_top : Ω ≤ euclideanOpens (n + 1))

/-- **`D` commutes with the restriction to `Ω`.** -/
theorem ckDiracOn_iterate_ckRestrict (Ω : Opens (EuclideanPoint (n + 1))) (j : ℕ)
    (T : CKDistribution n) :
    (ckDiracOn Ω)^[j] (ckRestrict Ω T) = ckRestrict Ω ((ckDistributionalDirac n)^[j] T) :=
  (distRestrict_distributionalDiracWith_iterate le_top _ _ j T).symm

/-- **[BP82, 5.3], from a function of slow growth to a continuous function**: if `f` extends to
an `A`-distribution `T` on `ℝ^{n+1}`, then in a bounded `Ω`, `f = ∂^βh` for a continuous `h`,
`∂^β = ∂^{(k,…,k)}`: `∫ φ f = (−1)^{|β|} ∫ ∂^βφ h` for the test functions supported in `Ω`
[Sch66, III §6, Théorème XXI]. -/
theorem exists_eq_deriv_of_isCKExtendable {Ω : Opens (EuclideanPoint (n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKExtendable Ω f) :
    ∃ (i : ℕ) (β : Fin i → EuclideanPoint (n + 1))
      (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      Continuous (fun x => 𝔈 n (h x)) ∧
      ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω →
        ∫ x, φ x • 𝔈 n (f x) = ((-1 : ℝ) ^ i) • ∫ x, iteratedFDeriv ℝ i φ x β • 𝔈 n (h x) := by
  obtain ⟨T, hT⟩ := hf
  obtain ⟨k₀, hk₀⟩ := exists_eq_integral_iteratedFDeriv_cubeDirs_pi T hΩ.isCompact_closure
  obtain ⟨hc, hcc, hcT⟩ := hk₀ k₀ le_rfl
  set i := k₀ * (n + 1)
  refine ⟨i, cubeDirs (n + 1) k₀, fun x => (𝔈 n).symm (((-1 : ℝ) ^ i) • hc x), ?_, fun φ hφ => ?_⟩
  · simp only [LinearEquiv.apply_symm_apply]
    exact hcc.const_smul ((-1 : ℝ) ^ i)
  · rw [← hT φ hφ, hcT φ (hφ.trans subset_closure)]
    simp only [LinearEquiv.apply_symm_apply]
    rw [show (fun x => iteratedFDeriv ℝ i φ x (cubeDirs (n + 1) k₀) • ((-1 : ℝ) ^ i • hc x)) =
        fun x => ((-1 : ℝ) ^ i) • (iteratedFDeriv ℝ i φ x (cubeDirs (n + 1) k₀) • hc x) from
      funext fun x => smul_comm _ _ _, integral_smul, smul_smul, ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul]
    rfl

/-- **[BP82, 5.3], from a continuous function to a distribution of slow growth**: if `f = ∂^βh` in
a bounded `Ω`, `h` continuous on `Ω̄`, then `f` extends to an `A`-distribution supported in `Ω̄`,
`(−1)^{|β|} ∂^β(1_{Ω̄} h)`. -/
theorem exists_dsupport_subset_of_eq_deriv {Ω : Opens (EuclideanPoint (n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))))
    {f h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {i : ℕ}
    (β : Fin i → EuclideanPoint (n + 1)) (hh : ContinuousOn (fun x => 𝔈 n (h x)) (closure Ω))
    (hfh : ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω →
      ∫ x, φ x • 𝔈 n (f x) = ((-1 : ℝ) ^ i) • ∫ x, iteratedFDeriv ℝ i φ x β • 𝔈 n (h x)) :
    ∃ T : CKDistribution n, Distribution.dsupport T ⊆ closure Ω ∧
      ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω → T φ = ∫ x, φ x • 𝔈 n (f x) := by
  set H := (closure (Ω : Set (EuclideanPoint (n + 1)))).indicator
    (fun x => ((-1 : ℝ) ^ i) • 𝔈 n (h x))
  have hH : Integrable H :=
    (integrable_indicator_iff isClosed_closure.measurableSet).2
      ((hh.const_smul ((-1 : ℝ) ^ i)).integrableOn_compact hΩ.isCompact_closure)
  refine ⟨derivDist i β hH, dsupport_derivDist_subset i β hH isClosed_closure
    (fun x hx => indicator_of_notMem hx _), fun φ hφ => ?_⟩
  rw [derivDist_apply, hfh φ hφ, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ closure (Ω : Set (EuclideanPoint (n + 1)))
  · simp only [H, indicator_of_mem hx, smul_comm ((-1 : ℝ) ^ i)]
  · have : x ∉ tsupport (fun x => iteratedFDeriv ℝ i φ x β) :=
      fun h' => hx (subset_closure (hφ (tsupport_iteratedFDeriv_apply_subset i β h')))
    simp [image_eq_zero_of_notMem_tsupport this]

/-- **[BP82, 5.3], the characterization of the functions of slow growth**: in a bounded `Ω`, `f`
extends to an `A`-distribution on `ℝ^{n+1}` iff `f = ∂^βh` in `Ω` for some `∂^β` and `h`
continuous on `Ω̄`, iff `f` extends to an `A`-distribution supported in `Ω̄`. -/
theorem isCKExtendable_tfae {Ω : Opens (EuclideanPoint (n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    List.TFAE [IsCKExtendable Ω f,
      ∃ (i : ℕ) (β : Fin i → EuclideanPoint (n + 1))
        (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
        ContinuousOn (fun x => 𝔈 n (h x)) (closure Ω) ∧
        ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω →
          ∫ x, φ x • 𝔈 n (f x) = ((-1 : ℝ) ^ i) • ∫ x, iteratedFDeriv ℝ i φ x β • 𝔈 n (h x),
      ∃ T : CKDistribution n, Distribution.dsupport T ⊆ closure Ω ∧
        ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω → T φ = ∫ x, φ x • 𝔈 n (f x)] := by
  tfae_have 1 → 2 := fun hf => by
    obtain ⟨i, β, h, hc, hh⟩ := exists_eq_deriv_of_isCKExtendable hΩ hf
    exact ⟨i, β, h, hc.continuousOn, hh⟩
  tfae_have 2 → 3 := fun ⟨i, β, h, hc, hh⟩ => exists_dsupport_subset_of_eq_deriv hΩ β hc hh
  tfae_have 3 → 1 := fun ⟨T, _, hT⟩ => ⟨T, hT⟩
  tfae_finish

/-- **`D^{k+1}(E_k ∗ T) = T`** for an `A`-distribution `T` with compact support. -/
theorem ckDistributionalDirac_iterate_ckConvLeft_ckFundDist (k : ℕ) {T : CKDistribution n}
    (hT : IsCompact (Distribution.dsupport T)) :
    (ckDistributionalDirac n)^[k + 1] (ckConvLeft (ckFundDist n k) T) = T := by
  rw [ckDistributionalDirac_iterate_ckConvLeft (k + 1) (Or.inr hT),
    ckDistributionalDirac_iterate_ckPolyFundamentalSolution, ckDelta_eq_ckDeltaC,
    ckConvLeft_ckDeltaC_left, mapCLM_cliffordCoordMulLeft_one]

/-- **[BP82, 5.3], last paragraph**: if `f ∈ L₁^{loc}(Ω; A)` extends to an `A`-distribution `T̃_f`
with compact support, then `D^{k+1}(E_k ∗ T̃_f) = T̃_f` in `𝓓(ℝ^{n+1}; A)` and
`D^{k+1}(E_k ∗ T̃_f) = f` in `𝓓(Ω; A)`: `g = E_k ∗ T̃_f`, restricted to `Ω`, is a distributional
solution of `D^{k+1}u = f`. -/
theorem isCKDistributionalSolution_ckRestrict_ckConvLeft (k : ℕ)
    {Ω : Opens (EuclideanPoint (n + 1))} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) {T : CKDistribution n}
    (hT : IsCompact (Distribution.dsupport T))
    (hTf : ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω → T φ = ∫ x, φ x • 𝔈 n (f x)) :
    (ckDistributionalDirac n)^[k + 1] (ckConvLeft (ckFundDist n k) T) = T ∧
      IsCKDistributionalSolution k Ω (ckRestrict Ω (ckConvLeft (ckFundDist n k) T)) f := by
  have h1 := ckDistributionalDirac_iterate_ckConvLeft_ckFundDist k hT
  refine ⟨h1, ?_⟩
  rw [IsCKDistributionalSolution, ckDiracOn_iterate_ckRestrict, h1]
  ext φ : 1
  rw [distRestrict_apply, ckOfFunOn, Distribution.ofFun_apply hf, hTf _ (by
    rw [show ((TestFunction.monoCLM ℝ φ : 𝓓(euclideanOpens (n + 1), ℝ)) : _ → ℝ) = φ from
      coe_monoCLM le_top φ]
    exact φ.tsupport_subset), coe_monoCLM le_top φ]

/-- **[BP82, 5.3], last paragraph, with Theorem 3.6**, `n ≥ 1`: for an extension `T̃_f` of
`f ∈ L₁^{loc}(Ω; A)` supported in `Ω̄`, `Ω` bounded, `D^{k+1}(E_k ∗ T̃_f) = T̃_f`, and
`E_k ∗ T̃_f` restricted to `Ω` is a distributional solution of `D^{k+1}u = f`, a function
`u ∈ L_{q₀}^{loc}(Ω; A)` and a weak solution. -/
theorem exists_ckDistSolution_ckRestrict_ckConvLeft (hn : 1 ≤ n) (k : ℕ)
    {Ω : Opens (EuclideanPoint (n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) {T : CKDistribution n}
    (hT : Distribution.dsupport T ⊆ closure Ω)
    (hTf : ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω → T φ = ∫ x, φ x • 𝔈 n (f x)) :
    (ckDistributionalDirac n)^[k + 1] (ckConvLeft (ckFundDist n k) T) = T ∧
      IsCKDistributionalSolution k Ω (ckRestrict Ω (ckConvLeft (ckFundDist n k) T)) f ∧
      ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω ∧
        (∀ q : ℝ, 1 ≤ q → q * (n - k) < n + 1 →
          LocallyIntegrableOn (fun x => ‖𝔈 n (u x)‖ ^ q) Ω) ∧
        ckRestrict Ω (ckConvLeft (ckFundDist n k) T) = ckOfFunOn Ω u ∧ IsCKWeakSolution k Ω u f := by
  obtain ⟨h1, h2⟩ := isCKDistributionalSolution_ckRestrict_ckConvLeft k hf
    (hΩ.isCompact_closure.of_isClosed_subset Distribution.isClosed_dsupport hT) hTf
  obtain ⟨u, hu, hq, hUu, -, hw⟩ := exists_ckDistSolution hn k _ hf h2
  exact ⟨h1, h2, u, hu, hq, hUu, hw⟩

end CliffordAnalysis
